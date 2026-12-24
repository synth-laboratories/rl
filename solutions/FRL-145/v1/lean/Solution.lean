import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Integral

set_option autoImplicit false

namespace FrontierRL.ClippedFineTuning145

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Real Topology

noncomputable section

-- Section 1: Elementary Analytic Inequalities

lemma exp_convex_comb {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp ((1 - t) * a + t * b) ≤ (1 - t) * Real.exp a + t * Real.exp b := by
  set m := (1 - t) * a + t * b
  have h1 : 1 + (a - m) ≤ Real.exp (a - m) := by
    simpa [add_comm] using Real.add_one_le_exp (a - m)
  have h2 : 1 + (b - m) ≤ Real.exp (b - m) := by
    simpa [add_comm] using Real.add_one_le_exp (b - m)
  have hcomb : (1 - t) * (1 + (a - m)) + t * (1 + (b - m)) ≤
      (1 - t) * Real.exp (a - m) + t * Real.exp (b - m) := by
    nlinarith
  have hlhs : (1 - t) * (1 + (a - m)) + t * (1 + (b - m)) = 1 := by
    simp only [m]; ring
  have h1le : (1 : ℝ) ≤ (1 - t) * Real.exp (a - m) + t * Real.exp (b - m) := by
    linarith [hlhs, hcomb]
  have hpos : 0 < Real.exp m := Real.exp_pos m
  have hmul : Real.exp m * 1 ≤
      Real.exp m * ((1 - t) * Real.exp (a - m) + t * Real.exp (b - m)) :=
    mul_le_mul_of_nonneg_left h1le hpos.le
  have hrhs : Real.exp m * ((1 - t) * Real.exp (a - m) + t * Real.exp (b - m)) =
      (1 - t) * Real.exp a + t * Real.exp b := by
    have ha : Real.exp m * Real.exp (a - m) = Real.exp a := by
      rw [← Real.exp_add]; ring_nf
    have hb : Real.exp m * Real.exp (b - m) = Real.exp b := by
      rw [← Real.exp_add]; ring_nf
    calc Real.exp m * ((1 - t) * Real.exp (a - m) + t * Real.exp (b - m))
        = (1 - t) * (Real.exp m * Real.exp (a - m)) + t * (Real.exp m * Real.exp (b - m)) := by
          ring
      _ = (1 - t) * Real.exp a + t * Real.exp b := by rw [ha, hb]
  linarith

lemma exp_one_bounds : (8 / 3 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 11 / 4 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, (1 : ℝ) ^ m / (m.factorial : ℝ) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hrem : |(1 : ℝ)| ^ 5 * (((5 : ℕ).succ : ℝ) / ((5 : ℕ).factorial * (5 : ℕ))) = 1 / 100 := by
    norm_num [Nat.factorial]
  rw [hsum, hrem, abs_le] at hb
  constructor <;> linarith

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [exp_one_bounds.2]

lemma exp_neg_one_le_three_eighths : Real.exp (-1) ≤ 3 / 8 := by
  rw [Real.exp_neg]
  have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := exp_one_bounds.1
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

lemma exp_neg_le_one_sub_five_eighths {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - (5 / 8 : ℝ) * u := by
  have h := exp_convex_comb (a := (0 : ℝ)) (b := -1) (t := u) hu0 hu1
  have hlin : (1 - u) * 0 + u * (-1 : ℝ) = -u := by ring
  rw [hlin, Real.exp_zero] at h
  have h38 := exp_neg_one_le_three_eighths
  nlinarith

lemma exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - (1 / 2 : ℝ) * u := by
  linarith [exp_neg_le_one_sub_five_eighths hu0 hu1]

lemma exp_le_one_add_seven_fourths {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + (7 / 4 : ℝ) * u := by
  have h := exp_convex_comb (a := (0 : ℝ)) (b := 1) (t := u) hu0 hu1
  have hlin : (1 - u) * 0 + u * (1 : ℝ) = u := by ring
  rw [hlin, Real.exp_zero] at h
  have h11 := exp_one_bounds.2
  nlinarith

lemma exp_quarter_pow_four : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
  rw [← Real.exp_nat_mul]
  norm_num

lemma exp_quarter_lt_two : Real.exp (1 / 4 : ℝ) < 2 := by
  by_contra h
  push_neg at h
  have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h 4
  rw [exp_quarter_pow_four] at hpow
  linarith [exp_one_lt_three]

lemma two_sqrt_two_exp_quarter_lt_four : 2 * Real.sqrt 2 * Real.exp (1 / 4 : ℝ) < 4 := by
  by_contra h
  push_neg at h
  have hpow : (4 : ℝ) ^ 4 ≤ (2 * Real.sqrt 2 * Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h 4
  have hlhs : (2 * Real.sqrt 2 * Real.exp (1 / 4 : ℝ)) ^ 4 = 64 * Real.exp 1 := by
    have hsq : (Real.sqrt 2) ^ 4 = 4 := by
      have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [this]
        _ = 4 := by norm_num
    calc (2 * Real.sqrt 2 * Real.exp (1 / 4 : ℝ)) ^ 4
        = 16 * (Real.sqrt 2) ^ 4 * (Real.exp (1 / 4 : ℝ)) ^ 4 := by ring
      _ = 16 * 4 * Real.exp 1 := by rw [hsq, exp_quarter_pow_four]
      _ = 64 * Real.exp 1 := by ring
  rw [hlhs] at hpow
  linarith [exp_one_lt_three]

lemma log_two_add_seven_div_forty_lt_one : Real.log 2 + 7 / 40 < 1 := by
  have h2 : (2 : ℝ) < Real.exp (33 / 40 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (33 / 40 : ℝ)) (by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog : Real.log 2 < 33 / 40 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact h2
  linarith

lemma sub_le_log_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    b - a ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : (b - a) / b ≤ Real.log b - Real.log a := by
    have : (b - a) / b = -(a / b - 1) := by field_simp; ring
    linarith
  have h3 : b - a ≤ (b - a) / b := by
    rw [le_div_iff₀ hb]
    nlinarith
  linarith

lemma exp_sum_le_sum_exp {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    Real.exp (∑ i ∈ s, w i * z i) ≤ ∑ i ∈ s, w i * Real.exp (z i) := by
  set m := ∑ i ∈ s, w i * z i
  have hterm : ∀ i ∈ s, w i * (1 + (z i - m)) ≤ w i * Real.exp (z i - m) := fun i hi =>
    mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (z i - m)) (hw0 i hi)
  have hsum := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, w i * (1 + (z i - m)) = 1 := by
    calc ∑ i ∈ s, w i * (1 + (z i - m))
        = ∑ i ∈ s, (w i * (1 - m) + w i * z i) := by
            refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i ∈ s, w i) * (1 - m) + ∑ i ∈ s, w i * z i := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = 1 * (1 - m) + m := by rw [hw1]
      _ = 1 := by ring
  have hpos : 0 < Real.exp m := Real.exp_pos m
  have hmul : Real.exp m * 1 ≤ Real.exp m * ∑ i ∈ s, w i * Real.exp (z i - m) :=
    mul_le_mul_of_nonneg_left (hlhs ▸ hsum) hpos.le
  have hrhs : Real.exp m * ∑ i ∈ s, w i * Real.exp (z i - m) =
      ∑ i ∈ s, w i * Real.exp (z i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  linarith

lemma sum_mul_log_div_le_log_sum {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw0 : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1)
    (ha0 : ∀ i ∈ s, 0 < a i) :
    ∑ i ∈ s, w i * Real.log (a i / w i) ≤ Real.log (∑ i ∈ s, a i) := by
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw1
  set S := ∑ i ∈ s, a i
  have hS : 0 < S := Finset.sum_pos ha0 hne
  have hterm : ∀ i ∈ s, w i * (Real.log (a i / w i) - Real.log S) ≤ a i / S - w i := by
    intro i hi
    have hwi : 0 < w i := hw0 i hi
    have hai : 0 < a i := ha0 i hi
    have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hai hwi) hS)
    rw [Real.log_div (div_pos hai hwi).ne' hS.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hwi.le
    have hrhs : w i * (a i / w i / S - 1) = a i / S - w i := by
      field_simp [hwi.ne', hS.ne']
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs : ∑ i ∈ s, w i * (Real.log (a i / w i) - Real.log S) =
      (∑ i ∈ s, w i * Real.log (a i / w i)) - Real.log S := by
    calc ∑ i ∈ s, w i * (Real.log (a i / w i) - Real.log S)
        = ∑ i ∈ s, (w i * Real.log (a i / w i) - w i * Real.log S) := by
            refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i ∈ s, w i * Real.log (a i / w i)) - (∑ i ∈ s, w i) * Real.log S := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ i ∈ s, w i * Real.log (a i / w i)) - Real.log S := by rw [hw1, one_mul]
  have hrhs : ∑ i ∈ s, (a i / S - w i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hw1, div_self hS.ne', sub_self]
  linarith

lemma integral_log_le_log_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {u : X → ℝ} {C : ℝ}
    (hC : 0 < C) (hu : ∀ x, 0 < u x) (hint_u : Integrable u μ)
    (hint_log : Integrable (fun x => Real.log (u x)) μ)
    (hbound : ∫ x, u x ∂μ ≤ C) :
    ∫ x, Real.log (u x) ∂μ ≤ Real.log C := by
  have hpt : ∀ x, Real.log (u x) - Real.log C ≤ u x / C - 1 := fun x => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hu x) hC)
    rwa [Real.log_div (hu x).ne' hC.ne'] at h
  have hint1 : Integrable (fun x => Real.log (u x) - Real.log C) μ :=
    hint_log.sub (integrable_const _)
  have hint2 : Integrable (fun x => u x / C - 1) μ :=
    (hint_u.div_const C).sub (integrable_const _)
  have hint_le := integral_mono hint1 hint2 hpt
  have hreal_univ : μ.real Set.univ = 1 := by
    simp [Measure.real]
  rw [integral_sub hint_log (integrable_const _), integral_const, hreal_univ, one_smul,
    integral_sub (hint_u.div_const C) (integrable_const _), integral_div, integral_const,
    hreal_univ, one_smul] at hint_le
  have hdiv : (∫ x, u x ∂μ) / C ≤ 1 := by
    rw [div_le_one hC]
    exact hbound
  linarith

lemma integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hfg : Integrable (fun x => f x * g x) μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  set M := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg (fun x => sq_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun x => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * M + B := by
    intro t
    have hpt : ∀ x, 0 ≤ (t * f x - g x) ^ 2 := fun x => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) + (g x) ^ 2 := by
      ext x; ring
    have hint_sq : Integrable (fun x => (t * f x - g x) ^ 2) μ := by
      rw [hexp]
      exact ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))).add hg2
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg hpt
    have hcalc : ∫ x, (t * f x - g x) ^ 2 ∂μ = t ^ 2 * A - 2 * t * M + B := by
      have h1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf2.const_mul (t ^ 2)
      have h2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
      have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) μ := h1.sub h2
      calc ∫ x, (t * f x - g x) ^ 2 ∂μ
          = ∫ x, ((t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) + (g x) ^ 2) ∂μ := by
            rw [hexp]
        _ = (∫ x, (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x)) ∂μ) + ∫ x, (g x) ^ 2 ∂μ :=
            integral_add h12 hg2
        _ = ((∫ x, t ^ 2 * (f x) ^ 2 ∂μ) - ∫ x, 2 * t * (f x * g x) ∂μ) + B := by
            rw [integral_sub h1 h2]
        _ = t ^ 2 * A - 2 * t * M + B := by
            rw [integral_const_mul, integral_const_mul]
    linarith
  have hMsq : M ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * M + B := fun t => by
        have := hquad t; rw [hA0] at this; linarith
      have hM0 : M = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hlin ((B + 1) / (2 * M))
          have hcalc : -2 * ((B + 1) / (2 * M)) * M + B = -1 := by
            field_simp [hne]; ring
          linarith
        · have := hlin ((B + 1) / (2 * M))
          have hcalc : -2 * ((B + 1) / (2 * M)) * M + B = -1 := by
            field_simp [hne]; ring
          linarith
      rw [hM0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (M / A)
      have hcalc : (M / A) ^ 2 * A - 2 * (M / A) * M + B = (A * B - M ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hcalc, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hrhs_sq : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hrhs_nn : 0 ≤ Real.sqrt A * Real.sqrt B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg (M - Real.sqrt A * Real.sqrt B), sq_nonneg (M + Real.sqrt A * Real.sqrt B)]

-- Section 2: Contextual Bandit Softmax-Linear Model

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

instance instMeasurableSpaceVec (d : ℕ) : MeasurableSpace (Vec d) := borel (Vec d)
instance instBorelSpaceVec (d : ℕ) : BorelSpace (Vec d) := ⟨rfl⟩

def softmaxZ {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ : Vec d) (x : X) : ℝ :=
  ∑ y : Y, Real.exp (inner ℝ (φ x y) θ)

def softmaxPolicy {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ : Vec d) (x : X) (y : Y) : ℝ :=
  Real.exp (inner ℝ (φ x y) θ) / softmaxZ φ θ x

def meanFeature {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ : Vec d) (x : X) : Vec d :=
  ∑ y : Y, softmaxPolicy φ θ x y • φ x y

def reward {X Y : Type*} {d : ℕ}
    (φ : X → Y → Vec d) (θ_star : Vec d) (x : X) (y : Y) : ℝ :=
  inner ℝ (φ x y) θ_star

def rStar {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star : Vec d) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y => reward φ θ_star x y)

def isOptimal {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star : Vec d) (x : X) (y : Y) : Prop :=
  reward φ θ_star x y = rStar φ θ_star x

open Classical in
def piOpt {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star θ : Vec d) (x : X) : ℝ :=
  ∑ y : Y, if isOptimal φ θ_star x y then softmaxPolicy φ θ x y else 0

def val {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star θ : Vec d) (x : X) : ℝ :=
  ∑ y : Y, softmaxPolicy φ θ x y * reward φ θ_star x y

def expectedReward {X Y : Type*} [MeasurableSpace X] [Fintype Y] {d : ℕ}
    (μ : Measure X) (φ : X → Y → Vec d) (θ_star θ : Vec d) : ℝ :=
  ∫ x, val φ θ_star θ x ∂μ

def JStar {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (μ : Measure X) (φ : X → Y → Vec d) (θ_star : Vec d) : ℝ :=
  ∫ x, rStar φ θ_star x ∂μ

lemma softmaxZ_pos {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ : Vec d) (x : X) :
    0 < softmaxZ φ θ x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma softmaxPolicy_pos {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ : Vec d) (x : X) (y : Y) :
    0 < softmaxPolicy φ θ x y :=
  div_pos (Real.exp_pos _) (softmaxZ_pos φ θ x)

lemma softmaxPolicy_nonneg {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ : Vec d) (x : X) (y : Y) :
    0 ≤ softmaxPolicy φ θ x y :=
  (softmaxPolicy_pos φ θ x y).le

lemma softmaxPolicy_sum_eq_one {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ : Vec d) (x : X) :
    ∑ y : Y, softmaxPolicy φ θ x y = 1 := by
  unfold softmaxPolicy
  rw [← Finset.sum_div]
  exact div_self (softmaxZ_pos φ θ x).ne'

lemma softmaxPolicy_le_one {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ : Vec d) (x : X) (y : Y) :
    softmaxPolicy φ θ x y ≤ 1 := by
  calc softmaxPolicy φ θ x y
      ≤ ∑ y' : Y, softmaxPolicy φ θ x y' :=
        Finset.single_le_sum (fun y' _ => softmaxPolicy_nonneg φ θ x y') (Finset.mem_univ y)
    _ = 1 := softmaxPolicy_sum_eq_one φ θ x

lemma exists_isOptimal {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star : Vec d) (x : X) :
    ∃ y : Y, isOptimal φ θ_star x y := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun y => reward φ θ_star x y)
  exact ⟨y, hy.symm⟩

lemma reward_le_rStar {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star : Vec d) (x : X) (y : Y) :
    reward φ θ_star x y ≤ rStar φ θ_star x :=
  Finset.le_sup' (fun y' => reward φ θ_star x y') (Finset.mem_univ y)

lemma piOpt_pos {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star θ : Vec d) (x : X) :
    0 < piOpt φ θ_star θ x := by
  classical
  obtain ⟨y₀, hy₀⟩ := exists_isOptimal φ θ_star x
  have hle : softmaxPolicy φ θ x y₀ ≤ piOpt φ θ_star θ x := by
    unfold piOpt
    calc softmaxPolicy φ θ x y₀
        = if isOptimal φ θ_star x y₀ then softmaxPolicy φ θ x y₀ else 0 := by simp [hy₀]
      _ ≤ ∑ y : Y, if isOptimal φ θ_star x y then softmaxPolicy φ θ x y else 0 := by
          refine Finset.single_le_sum (f := fun y : Y => if isOptimal φ θ_star x y then softmaxPolicy φ θ x y else 0) (fun y _ => ?_) (Finset.mem_univ y₀)
          dsimp only
          split_ifs
          · exact softmaxPolicy_nonneg φ θ x y
          · exact le_rfl
  exact lt_of_lt_of_le (softmaxPolicy_pos φ θ x y₀) hle

lemma piOpt_le_one {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star θ : Vec d) (x : X) :
    piOpt φ θ_star θ x ≤ 1 := by
  classical
  calc piOpt φ θ_star θ x
      ≤ ∑ y : Y, softmaxPolicy φ θ x y := by
        unfold piOpt
        refine Finset.sum_le_sum (fun y _ => ?_)
        split_ifs
        · exact le_rfl
        · exact softmaxPolicy_nonneg φ θ x y
    _ = 1 := softmaxPolicy_sum_eq_one φ θ x

lemma val_le_rStar {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_star θ : Vec d) (x : X) :
    val φ θ_star θ x ≤ rStar φ θ_star x := by
  calc val φ θ_star θ x
      ≤ ∑ y : Y, softmaxPolicy φ θ x y * rStar φ θ_star x :=
        Finset.sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (reward_le_rStar φ θ_star x y) (softmaxPolicy_nonneg φ θ x y))
    _ = (∑ y : Y, softmaxPolicy φ θ x y) * rStar φ θ_star x := by rw [← Finset.sum_mul]
    _ = rStar φ θ_star x := by rw [softmaxPolicy_sum_eq_one, one_mul]

structure BanditInstance (X : Type*) (Y : Type*) (d : ℕ)
    [MeasurableSpace X] [Fintype Y] [Nonempty Y] where
  μ : Measure X
  [hμ : IsProbabilityMeasure μ]
  φ : X → Y → Vec d
  B_φ : ℝ
  B_star : ℝ
  C₀ : ℝ
  θ_star : Vec d
  θ₀ : Vec d
  hφ_meas : ∀ y : Y, Measurable (fun x => φ x y)
  hB_φ : 0 ≤ B_φ
  hB_star : 0 ≤ B_star
  hC₀ : 1 ≤ C₀
  hφ_norm : ∀ x y, ‖φ x y‖ ≤ B_φ
  hθ_star_norm : ‖θ_star‖ ≤ B_star
  hr_mem : ∀ x y, 0 ≤ reward φ θ_star x y ∧ reward φ θ_star x y ≤ 1
  hcov : ∫ x, (piOpt φ θ_star θ₀ x)⁻¹ ∂μ ≤ C₀

attribute [instance] BanditInstance.hμ

namespace BanditInstance

variable {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
variable (I : BanditInstance X Y d)

def Bφ' : ℝ := max I.B_φ 1
def Bstar' : ℝ := max I.B_star 1

lemma one_le_Bφ' : 1 ≤ I.Bφ' := le_max_right _ _
lemma Bφ_le_Bφ' : I.B_φ ≤ I.Bφ' := le_max_left _ _
lemma pos_Bφ' : 0 < I.Bφ' := lt_of_lt_of_le zero_lt_one I.one_le_Bφ'
lemma one_le_Bstar' : 1 ≤ I.Bstar' := le_max_right _ _
lemma Bstar_le_Bstar' : I.B_star ≤ I.Bstar' := le_max_left _ _
lemma pos_Bstar' : 0 < I.Bstar' := lt_of_lt_of_le zero_lt_one I.one_le_Bstar'
lemma Bφ'_le_one_add : I.Bφ' ≤ 1 + I.B_φ := max_le (by linarith [I.hB_φ]) (by linarith [I.hB_φ])
lemma Bstar'_le_one_add : I.Bstar' ≤ 1 + I.B_star :=
  max_le (by linarith [I.hB_star]) (by linarith [I.hB_star])

lemma norm_φ_le_Bφ' (x : X) (y : Y) : ‖I.φ x y‖ ≤ I.Bφ' :=
  (I.hφ_norm x y).trans I.Bφ_le_Bφ'

lemma norm_meanFeature_le (θ : Vec d) (x : X) : ‖meanFeature I.φ θ x‖ ≤ I.Bφ' := by
  calc ‖meanFeature I.φ θ x‖
      ≤ ∑ y : Y, ‖softmaxPolicy I.φ θ x y • I.φ x y‖ := norm_sum_le _ _
    _ = ∑ y : Y, softmaxPolicy I.φ θ x y * ‖I.φ x y‖ := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (softmaxPolicy_nonneg I.φ θ x y)]
    _ ≤ ∑ y : Y, softmaxPolicy I.φ θ x y * I.Bφ' :=
        Finset.sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (I.norm_φ_le_Bφ' x y) (softmaxPolicy_nonneg I.φ θ x y))
    _ = I.Bφ' := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]

lemma norm_centeredFeature_le (θ : Vec d) (x : X) (y : Y) :
    ‖I.φ x y - meanFeature I.φ θ x‖ ≤ 2 * I.Bφ' := by
  calc ‖I.φ x y - meanFeature I.φ θ x‖
      ≤ ‖I.φ x y‖ + ‖meanFeature I.φ θ x‖ := norm_sub_le _ _
    _ ≤ I.Bφ' + I.Bφ' := add_le_add (I.norm_φ_le_Bφ' x y) (I.norm_meanFeature_le θ x)
    _ = 2 * I.Bφ' := by ring

lemma rStar_nonneg (x : X) : 0 ≤ rStar I.φ I.θ_star x := by
  obtain ⟨y, hy⟩ := exists_isOptimal I.φ I.θ_star x
  rw [← hy]
  exact (I.hr_mem x y).1

lemma rStar_le_one (x : X) : rStar I.φ I.θ_star x ≤ 1 := by
  obtain ⟨y, hy⟩ := exists_isOptimal I.φ I.θ_star x
  rw [← hy]
  exact (I.hr_mem x y).2

lemma val_nonneg (θ : Vec d) (x : X) : 0 ≤ val I.φ I.θ_star θ x :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg I.φ θ x y) (I.hr_mem x y).1)

lemma val_le_one (θ : Vec d) (x : X) : val I.φ I.θ_star θ x ≤ 1 :=
  (val_le_rStar I.φ I.θ_star θ x).trans (I.rStar_le_one x)

lemma softmaxPolicy_ge_const (θ : Vec d) (x : X) (y : Y) :
    ((Fintype.card Y : ℝ)⁻¹ * Real.exp (-2 * I.Bφ' * ‖θ‖)) ≤ softmaxPolicy I.φ θ x y := by
  have hinner : ∀ y' : Y, |inner ℝ (I.φ x y') θ| ≤ I.Bφ' * ‖θ‖ := fun y' => by
    calc |inner ℝ (I.φ x y') θ|
        ≤ ‖I.φ x y'‖ * ‖θ‖ := abs_real_inner_le_norm _ _
      _ ≤ I.Bφ' * ‖θ‖ := mul_le_mul_of_nonneg_right (I.norm_φ_le_Bφ' x y') (norm_nonneg _)
  have hnum : Real.exp (-(I.Bφ' * ‖θ‖)) ≤ Real.exp (inner ℝ (I.φ x y) θ) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hinner y)).1])
  have hden : softmaxZ I.φ θ x ≤ (Fintype.card Y : ℝ) * Real.exp (I.Bφ' * ‖θ‖) := by
    calc softmaxZ I.φ θ x
        ≤ ∑ _y' : Y, Real.exp (I.Bφ' * ‖θ‖) :=
          Finset.sum_le_sum (fun y' _ => Real.exp_le_exp.mpr (abs_le.mp (hinner y')).2)
      _ = (Fintype.card Y : ℝ) * Real.exp (I.Bφ' * ‖θ‖) := by simp
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hZpos : 0 < softmaxZ I.φ θ x := softmaxZ_pos I.φ θ x
  have hden_pos : 0 < (Fintype.card Y : ℝ) * Real.exp (I.Bφ' * ‖θ‖) :=
    mul_pos hcard (Real.exp_pos _)
  calc (Fintype.card Y : ℝ)⁻¹ * Real.exp (-2 * I.Bφ' * ‖θ‖)
      = Real.exp (-(I.Bφ' * ‖θ‖)) / ((Fintype.card Y : ℝ) * Real.exp (I.Bφ' * ‖θ‖)) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
        have : Real.exp (-(I.Bφ' * ‖θ‖)) * Real.exp (-(I.Bφ' * ‖θ‖)) =
            Real.exp (-2 * I.Bφ' * ‖θ‖) := by rw [← Real.exp_add]; ring_nf
        rw [mul_left_comm, this, mul_comm]
    _ ≤ Real.exp (inner ℝ (I.φ x y) θ) / softmaxZ I.φ θ x :=
        div_le_div₀ (Real.exp_pos _).le hnum hZpos hden

lemma piOpt_ge_const (θ : Vec d) (x : X) :
    ((Fintype.card Y : ℝ)⁻¹ * Real.exp (-2 * I.Bφ' * ‖θ‖)) ≤ piOpt I.φ I.θ_star θ x := by
  classical
  obtain ⟨y₀, hy₀⟩ := exists_isOptimal I.φ I.θ_star x
  have hle : softmaxPolicy I.φ θ x y₀ ≤ piOpt I.φ I.θ_star θ x := by
    unfold piOpt
    calc softmaxPolicy I.φ θ x y₀
        = if isOptimal I.φ I.θ_star x y₀ then softmaxPolicy I.φ θ x y₀ else 0 := by simp [hy₀]
      _ ≤ ∑ y : Y, if isOptimal I.φ I.θ_star x y then softmaxPolicy I.φ θ x y else 0 := by
          refine Finset.single_le_sum (f := fun y : Y => if isOptimal I.φ I.θ_star x y then softmaxPolicy I.φ θ x y else 0) (fun y _ => ?_) (Finset.mem_univ y₀)
          dsimp only
          split_ifs
          · exact softmaxPolicy_nonneg I.φ θ x y
          · exact le_rfl
  exact (I.softmaxPolicy_ge_const θ x y₀).trans hle

lemma measurable_reward (y : Y) : Measurable (fun x => reward I.φ I.θ_star x y) := by
  unfold reward
  exact (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
    (I.hφ_meas y)

lemma measurable_softmaxZ (θ : Vec d) : Measurable (fun x => softmaxZ I.φ θ x) := by
  unfold softmaxZ
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  exact Real.continuous_exp.measurable.comp
    ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
      (I.hφ_meas y))

lemma measurable_softmaxPolicy (θ : Vec d) (y : Y) :
    Measurable (fun x => softmaxPolicy I.φ θ x y) := by
  unfold softmaxPolicy
  refine Measurable.div ?_ (I.measurable_softmaxZ θ)
  exact Real.continuous_exp.measurable.comp
    ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
      (I.hφ_meas y))

lemma measurable_rStar : Measurable (fun x => rStar I.φ I.θ_star x) := by
  classical
  have haux : ∀ (s : Finset Y) (hs : s.Nonempty),
      Measurable (fun x => s.sup' hs (fun y => reward I.φ I.θ_star x y)) := by
    intro s
    refine Finset.induction_on s (fun h => (Finset.not_nonempty_empty h).elim) ?_
    intro a s ha ih _
    by_cases hs : s.Nonempty
    · have heq : (fun x => (insert a s).sup' (Finset.insert_nonempty a s)
          (fun y => reward I.φ I.θ_star x y)) =
          fun x => max (reward I.φ I.θ_star x a)
            (s.sup' hs (fun y => reward I.φ I.θ_star x y)) := by
        ext x; exact Finset.sup'_insert hs _
      rw [heq]
      exact (I.measurable_reward a).max (ih hs)
    · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hemp
      simpa using I.measurable_reward a
  exact haux Finset.univ Finset.univ_nonempty

lemma measurableSet_isOptimal (y : Y) : MeasurableSet {x : X | isOptimal I.φ I.θ_star x y} :=
  measurableSet_eq_fun (I.measurable_reward y) I.measurable_rStar

lemma measurable_piOpt (θ : Vec d) : Measurable (fun x => piOpt I.φ I.θ_star θ x) := by
  unfold piOpt
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  exact Measurable.ite (I.measurableSet_isOptimal y) (I.measurable_softmaxPolicy θ y) measurable_const

lemma measurable_val (θ : Vec d) : Measurable (fun x => val I.φ I.θ_star θ x) := by
  unfold val
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  exact (I.measurable_softmaxPolicy θ y).mul (I.measurable_reward y)

lemma integrable_rStar : Integrable (fun x => rStar I.φ I.θ_star x) I.μ :=
  Integrable.of_bound I.measurable_rStar.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (I.rStar_nonneg x)]; exact I.rStar_le_one x))

lemma integrable_val (θ : Vec d) : Integrable (fun x => val I.φ I.θ_star θ x) I.μ :=
  Integrable.of_bound (I.measurable_val θ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (I.val_nonneg θ x)]; exact I.val_le_one θ x))

lemma integrable_inv_piOpt (θ : Vec d) : Integrable (fun x => (piOpt I.φ I.θ_star θ x)⁻¹) I.μ := by
  set c := (Fintype.card Y : ℝ)⁻¹ * Real.exp (-2 * I.Bφ' * ‖θ‖)
  have hc : 0 < c := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (Real.exp_pos _)
  refine Integrable.of_bound (I.measurable_piOpt θ).inv.aestronglyMeasurable c⁻¹
    (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (piOpt_pos I.φ I.θ_star θ x).le)]
  exact inv_anti₀ hc (I.piOpt_ge_const θ x)

lemma integrable_log_inv_piOpt (θ : Vec d) :
    Integrable (fun x => Real.log ((piOpt I.φ I.θ_star θ x)⁻¹)) I.μ := by
  set c := (Fintype.card Y : ℝ)⁻¹ * Real.exp (-2 * I.Bφ' * ‖θ‖)
  have hc : 0 < c := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (Real.exp_pos _)
  refine Integrable.of_bound (I.measurable_piOpt θ).inv.log.aestronglyMeasurable c⁻¹
    (Filter.Eventually.of_forall (fun x => ?_))
  have h1 : 1 ≤ (piOpt I.φ I.θ_star θ x)⁻¹ :=
    (one_le_inv₀ (piOpt_pos I.φ I.θ_star θ x)).mpr (piOpt_le_one I.φ I.θ_star θ x)
  have hlog_nn : 0 ≤ Real.log ((piOpt I.φ I.θ_star θ x)⁻¹) := Real.log_nonneg h1
  rw [Real.norm_of_nonneg hlog_nn]
  have hle1 : Real.log ((piOpt I.φ I.θ_star θ x)⁻¹) ≤ (piOpt I.φ I.θ_star θ x)⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr (piOpt_pos I.φ I.θ_star θ x))]
  exact hle1.trans (inv_anti₀ hc (I.piOpt_ge_const θ x))

end BanditInstance

-- Section 3: Exact Raw-Reward Clipped Objective and Lemma 1

def clip (a b w : ℝ) : ℝ := min (max w a) b

def importanceRatio {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref θ : Vec d) (x : X) (y : Y) : ℝ :=
  softmaxPolicy φ θ x y / softmaxPolicy φ θ_ref x y

def clippedPairObj {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref : Vec d) (τ_minus τ_plus : ℝ)
    (x : X) (y : Y) (r : ℝ) (θ : Vec d) : ℝ :=
  let w := importanceRatio φ θ_ref θ x y
  min (w * r) (clip (1 - τ_minus) (1 + τ_plus) w * r)

def clippedBatchObj {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref : Vec d) (τ_minus τ_plus : ℝ)
    {m : ℕ} (batch : Fin m → X × Y × ℝ) (θ : Vec d) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    clippedPairObj φ θ_ref τ_minus τ_plus (batch i).1 (batch i).2.1 (batch i).2.2 θ

def unclippedBatchObj {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref : Vec d)
    {m : ℕ} (batch : Fin m → X × Y × ℝ) (θ : Vec d) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    importanceRatio φ θ_ref θ (batch i).1 (batch i).2.1 * (batch i).2.2

def unclippedBatchGrad {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref : Vec d)
    {m : ℕ} (batch : Fin m → X × Y × ℝ) : Vec d :=
  (m : ℝ)⁻¹ • ∑ i : Fin m,
    (batch i).2.2 • (φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1)

lemma importanceRatio_self {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref : Vec d) (x : X) (y : Y) :
    importanceRatio φ θ_ref θ_ref x y = 1 :=
  div_self (softmaxPolicy_pos φ θ_ref x y).ne'

lemma continuous_softmaxZ {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (x : X) : Continuous (fun θ => softmaxZ φ θ x) := by
  unfold softmaxZ
  refine continuous_finset_sum Finset.univ (fun y _ => ?_)
  exact Real.continuous_exp.comp (continuous_inner.comp (continuous_const.prodMk continuous_id))

lemma continuous_softmaxPolicy {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (x : X) (y : Y) : Continuous (fun θ => softmaxPolicy φ θ x y) := by
  unfold softmaxPolicy
  refine Continuous.div ?_ (continuous_softmaxZ φ x) (fun θ => (softmaxZ_pos φ θ x).ne')
  exact Real.continuous_exp.comp (continuous_inner.comp (continuous_const.prodMk continuous_id))

lemma continuous_importanceRatio {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref : Vec d) (x : X) (y : Y) :
    Continuous (fun θ => importanceRatio φ θ_ref θ x y) :=
  (continuous_softmaxPolicy φ x y).div_const _

lemma hasFDerivAt_softmaxPolicy {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (x : X) (y : Y) (θ : Vec d) :
    HasFDerivAt (fun ϑ => softmaxPolicy φ ϑ x y)
      (innerSL ℝ (softmaxPolicy φ θ x y • (φ x y - meanFeature φ θ x))) θ := by
  have hexp : ∀ y' : Y, HasFDerivAt (fun ϑ => Real.exp (inner ℝ (φ x y') ϑ))
      (Real.exp (inner ℝ (φ x y') θ) • innerSL ℝ (φ x y')) θ := fun y' => by
    have hlin : HasFDerivAt (fun ϑ => inner ℝ (φ x y') ϑ) (innerSL ℝ (φ x y')) θ :=
      (innerSL ℝ (φ x y')).hasFDerivAt
    exact hlin.exp
  have hZ : HasFDerivAt (fun ϑ => softmaxZ φ ϑ x)
      (∑ y' : Y, Real.exp (inner ℝ (φ x y') θ) • innerSL ℝ (φ x y')) θ :=
    HasFDerivAt.fun_sum (fun y' _ => hexp y')
  have hZpos : 0 < softmaxZ φ θ x := softmaxZ_pos φ θ x
  have hinv : HasFDerivAt (fun ϑ => (softmaxZ φ ϑ x)⁻¹)
      ((-(softmaxZ φ θ x ^ 2)⁻¹) •
        ∑ y' : Y, Real.exp (inner ℝ (φ x y') θ) • innerSL ℝ (φ x y')) θ :=
    (hasDerivAt_inv hZpos.ne').comp_hasFDerivAt θ hZ
  have hdiv : HasFDerivAt (fun ϑ => softmaxPolicy φ ϑ x y)
      (Real.exp (inner ℝ (φ x y) θ) • ((-(softmaxZ φ θ x ^ 2)⁻¹) •
          ∑ y' : Y, Real.exp (inner ℝ (φ x y') θ) • innerSL ℝ (φ x y')) +
        (softmaxZ φ θ x)⁻¹ • (Real.exp (inner ℝ (φ x y) θ) • innerSL ℝ (φ x y))) θ := by
    simpa [softmaxPolicy, div_eq_mul_inv] using (hexp y).mul hinv
  convert hdiv using 1
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, innerSL_apply, inner_smul_left,
    inner_sub_left, meanFeature, sum_inner, smul_eq_mul, RCLike.conj_to_real]
  unfold softmaxPolicy
  have hZne : softmaxZ φ θ x ≠ 0 := hZpos.ne'
  calc Real.exp (inner ℝ (φ x y) θ) / softmaxZ φ θ x *
        (inner ℝ (φ x y) v - ∑ y' : Y, Real.exp (inner ℝ (φ x y') θ) / softmaxZ φ θ x *
          inner ℝ (φ x y') v)
      = Real.exp (inner ℝ (φ x y) θ) / softmaxZ φ θ x * inner ℝ (φ x y) v -
        Real.exp (inner ℝ (φ x y) θ) / (softmaxZ φ θ x ^ 2) *
          ∑ y' : Y, Real.exp (inner ℝ (φ x y') θ) * inner ℝ (φ x y') v := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y' _ => ?_)
        field_simp [hZne]
    _ = Real.exp (inner ℝ (φ x y) θ) * (-(softmaxZ φ θ x ^ 2)⁻¹ *
          ∑ y' : Y, Real.exp (inner ℝ (φ x y') θ) * inner ℝ (φ x y') v) +
        (softmaxZ φ θ x)⁻¹ * (Real.exp (inner ℝ (φ x y) θ) * inner ℝ (φ x y) v) := by
        field_simp [hZne]; ring

-- Lemma 1(1): Clipped objective agrees with unclipped on a neighborhood of θ_ref and has exact unique gradient
lemma clippedBatchObj_eventuallyEq_unclipped {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref : Vec d) {τ_minus τ_plus : ℝ}
    (hτm : 0 < τ_minus) (hτp : 0 < τ_plus)
    {m : ℕ} (batch : Fin m → X × Y × ℝ) :
    clippedBatchObj φ θ_ref τ_minus τ_plus batch =ᶠ[𝓝 θ_ref]
      unclippedBatchObj φ θ_ref batch := by
  have hall : ∀ i : Fin m, ∀ᶠ θ in 𝓝 θ_ref,
      1 - τ_minus < importanceRatio φ θ_ref θ (batch i).1 (batch i).2.1 ∧
      importanceRatio φ θ_ref θ (batch i).1 (batch i).2.1 < 1 + τ_plus := by
    intro i
    have hcont := (continuous_importanceRatio φ θ_ref (batch i).1 (batch i).2.1).continuousAt
      (x := θ_ref)
    have h1 : 1 - τ_minus < importanceRatio φ θ_ref θ_ref (batch i).1 (batch i).2.1 := by
      rw [importanceRatio_self]; linarith
    have h2 : importanceRatio φ θ_ref θ_ref (batch i).1 (batch i).2.1 < 1 + τ_plus := by
      rw [importanceRatio_self]; linarith
    exact (hcont.eventually (Ioi_mem_nhds h1)).and (hcont.eventually (Iio_mem_nhds h2))
  have hfin : ∀ᶠ θ in 𝓝 θ_ref, ∀ i : Fin m,
      1 - τ_minus < importanceRatio φ θ_ref θ (batch i).1 (batch i).2.1 ∧
      importanceRatio φ θ_ref θ (batch i).1 (batch i).2.1 < 1 + τ_plus :=
    Filter.eventually_all.mpr hall
  filter_upwards [hfin] with θ hθ
  unfold clippedBatchObj unclippedBatchObj clippedPairObj clip
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases hθ i with ⟨hlo, hhi⟩
  dsimp only
  rw [max_eq_left hlo.le, min_eq_left hhi.le, min_self]

lemma hasFDerivAt_clippedBatchObj {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_ref : Vec d) {τ_minus τ_plus : ℝ}
    (hτm : 0 < τ_minus) (hτp : 0 < τ_plus)
    {m : ℕ} (batch : Fin m → X × Y × ℝ) :
    HasFDerivAt (clippedBatchObj φ θ_ref τ_minus τ_plus batch)
      (innerSL ℝ (unclippedBatchGrad φ θ_ref batch)) θ_ref := by
  have hterm : ∀ i : Fin m,
      HasFDerivAt (fun θ => importanceRatio φ θ_ref θ (batch i).1 (batch i).2.1 * (batch i).2.2)
        (innerSL ℝ ((batch i).2.2 • (φ (batch i).1 (batch i).2.1 -
          meanFeature φ θ_ref (batch i).1))) θ_ref := by
    intro i
    have hpi := hasFDerivAt_softmaxPolicy φ (batch i).1 (batch i).2.1 θ_ref
    have hp0 : softmaxPolicy φ θ_ref (batch i).1 (batch i).2.1 ≠ 0 :=
      (softmaxPolicy_pos φ θ_ref (batch i).1 (batch i).2.1).ne'
    have hmul : HasFDerivAt
        (fun θ => ((batch i).2.2 / softmaxPolicy φ θ_ref (batch i).1 (batch i).2.1) *
          softmaxPolicy φ θ (batch i).1 (batch i).2.1)
        (((batch i).2.2 / softmaxPolicy φ θ_ref (batch i).1 (batch i).2.1) •
          innerSL ℝ (softmaxPolicy φ θ_ref (batch i).1 (batch i).2.1 •
            (φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1))) θ_ref :=
      hpi.const_mul _
    have hfun : (fun θ => importanceRatio φ θ_ref θ (batch i).1 (batch i).2.1 * (batch i).2.2) =
        (fun θ => ((batch i).2.2 / softmaxPolicy φ θ_ref (batch i).1 (batch i).2.1) *
          softmaxPolicy φ θ (batch i).1 (batch i).2.1) := by
      ext θ; unfold importanceRatio; ring
    rw [hfun]
    convert hmul using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply, inner_smul_left,
      smul_eq_mul, RCLike.conj_to_real]
    field_simp [hp0]
  have hsum : HasFDerivAt (unclippedBatchObj φ θ_ref batch)
      ((m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ ((batch i).2.2 •
        (φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1))) θ_ref :=
    (HasFDerivAt.fun_sum (fun i _ => hterm i)).const_mul _
  have heq : innerSL ℝ (unclippedBatchGrad φ θ_ref batch) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ ((batch i).2.2 •
        (φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1)) := by
    ext v
    simp [unclippedBatchGrad, Finset.mul_sum]
  rw [heq]
  exact hsum.congr_of_eventuallyEq
    (clippedBatchObj_eventuallyEq_unclipped φ θ_ref hτm hτp batch)

lemma norm_unclippedBatchGrad_le {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    {φ : X → Y → Vec d} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ x y, ‖φ x y‖ ≤ B) (θ_ref : Vec d)
    {m : ℕ} (batch : Fin m → X × Y × ℝ)
    (hr : ∀ i : Fin m, 0 ≤ (batch i).2.2 ∧ (batch i).2.2 ≤ 1) :
    ‖unclippedBatchGrad φ θ_ref batch‖ ≤ 2 * B := by
  by_cases hm : m = 0
  · subst hm; simp [unclippedBatchGrad]; linarith
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hmean : ∀ x, ‖meanFeature φ θ_ref x‖ ≤ B := fun x => by
    calc ‖meanFeature φ θ_ref x‖
        ≤ ∑ y : Y, ‖softmaxPolicy φ θ_ref x y • φ x y‖ := norm_sum_le _ _
      _ = ∑ y : Y, softmaxPolicy φ θ_ref x y * ‖φ x y‖ := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [norm_smul, Real.norm_of_nonneg (softmaxPolicy_nonneg φ θ_ref x y)]
      _ ≤ ∑ y : Y, softmaxPolicy φ θ_ref x y * B :=
          Finset.sum_le_sum (fun y _ =>
            mul_le_mul_of_nonneg_left (hφ x y) (softmaxPolicy_nonneg φ θ_ref x y))
      _ = B := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
  calc ‖unclippedBatchGrad φ θ_ref batch‖
      = (m : ℝ)⁻¹ * ‖∑ i : Fin m, (batch i).2.2 •
          (φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1)‖ := by
        rw [unclippedBatchGrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmpos.le)]
    _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖(batch i).2.2 •
          (φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hmpos.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (2 * B) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_))
          (inv_nonneg.mpr hmpos.le)
        rw [norm_smul, Real.norm_of_nonneg (hr i).1]
        have hdiff : ‖φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1‖ ≤ 2 * B := by
          calc ‖φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1‖
              ≤ ‖φ (batch i).1 (batch i).2.1‖ + ‖meanFeature φ θ_ref (batch i).1‖ :=
                norm_sub_le _ _
            _ ≤ B + B := add_le_add (hφ _ _) (hmean _)
            _ = 2 * B := by ring
        calc (batch i).2.2 * ‖φ (batch i).1 (batch i).2.1 - meanFeature φ θ_ref (batch i).1‖
            ≤ 1 * (2 * B) := mul_le_mul (hr i).2 hdiff (norm_nonneg _) zero_le_one
          _ = 2 * B := one_mul _
    _ = 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hmpos.ne']

-- Lemma 1(2): Log-ratio bound
lemma abs_log_softmax_ratio_le {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    {φ : X → Y → Vec d} {B : ℝ} (hφ : ∀ x y, ‖φ x y‖ ≤ B)
    (u v : Vec d) (x : X) (y : Y) :
    |Real.log (softmaxPolicy φ v x y / softmaxPolicy φ u x y)| ≤ 2 * B * ‖v - u‖ := by
  have hinner : ∀ y' : Y, |inner ℝ (φ x y') (v - u)| ≤ B * ‖v - u‖ := fun y' => by
    calc |inner ℝ (φ x y') (v - u)|
        ≤ ‖φ x y'‖ * ‖v - u‖ := abs_real_inner_le_norm _ _
      _ ≤ B * ‖v - u‖ := mul_le_mul_of_nonneg_right (hφ x y') (norm_nonneg _)
  have hZpos_u : 0 < softmaxZ φ u x := softmaxZ_pos φ u x
  have hZpos_v : 0 < softmaxZ φ v x := softmaxZ_pos φ v x
  have hZ_up : softmaxZ φ v x ≤ Real.exp (B * ‖v - u‖) * softmaxZ φ u x := by
    calc softmaxZ φ v x
        = ∑ y' : Y, Real.exp (inner ℝ (φ x y') (v - u)) * Real.exp (inner ℝ (φ x y') u) := by
          unfold softmaxZ
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          rw [← Real.exp_add, ← inner_add_right, sub_add_cancel]
      _ ≤ ∑ y' : Y, Real.exp (B * ‖v - u‖) * Real.exp (inner ℝ (φ x y') u) :=
          Finset.sum_le_sum (fun y' _ =>
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (abs_le.mp (hinner y')).2) (Real.exp_pos _).le)
      _ = Real.exp (B * ‖v - u‖) * softmaxZ φ u x := by rw [← Finset.mul_sum]; rfl
  have hZ_lo : Real.exp (-(B * ‖v - u‖)) * softmaxZ φ u x ≤ softmaxZ φ v x := by
    calc Real.exp (-(B * ‖v - u‖)) * softmaxZ φ u x
        = ∑ y' : Y, Real.exp (-(B * ‖v - u‖)) * Real.exp (inner ℝ (φ x y') u) := by
          unfold softmaxZ; rw [Finset.mul_sum]
      _ ≤ ∑ y' : Y, Real.exp (inner ℝ (φ x y') (v - u)) * Real.exp (inner ℝ (φ x y') u) :=
          Finset.sum_le_sum (fun y' _ =>
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (abs_le.mp (hinner y')).1) (Real.exp_pos _).le)
      _ = softmaxZ φ v x := by
          unfold softmaxZ
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          rw [← Real.exp_add, ← inner_add_right, sub_add_cancel]
  have hlogZ : |Real.log (softmaxZ φ v x / softmaxZ φ u x)| ≤ B * ‖v - u‖ := by
    rw [abs_le]
    constructor
    · rw [← Real.log_exp (-(B * ‖v - u‖))]
      refine Real.log_le_log (Real.exp_pos _) ?_
      rw [le_div_iff₀ hZpos_u]; exact hZ_lo
    · rw [← Real.log_exp (B * ‖v - u‖)]
      refine Real.log_le_log (div_pos hZpos_v hZpos_u) ?_
      rw [div_le_iff₀ hZpos_u]; exact hZ_up
  have hratio : Real.log (softmaxPolicy φ v x y / softmaxPolicy φ u x y) =
      inner ℝ (φ x y) (v - u) - Real.log (softmaxZ φ v x / softmaxZ φ u x) := by
    unfold softmaxPolicy
    rw [div_div_div_eq, Real.log_div (mul_pos (Real.exp_pos _) hZpos_u).ne'
      (mul_pos hZpos_v (Real.exp_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' hZpos_u.ne',
      Real.log_mul hZpos_v.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_div hZpos_v.ne' hZpos_u.ne', inner_sub_right]
    ring
  rw [hratio]
  calc |inner ℝ (φ x y) (v - u) - Real.log (softmaxZ φ v x / softmaxZ φ u x)|
      ≤ |inner ℝ (φ x y) (v - u)| + |Real.log (softmaxZ φ v x / softmaxZ φ u x)| :=
        abs_sub _ _
    _ ≤ B * ‖v - u‖ + B * ‖v - u‖ := add_le_add (hinner y) hlogZ
    _ = 2 * B * ‖v - u‖ := by ring

-- Lemma 1(3): L1-Lipschitzness of softmax via 1D Mean Value Theorem
lemma softmax_l1_dist_le {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    {φ : X → Y → Vec d} {B : ℝ} (hφ : ∀ x y, ‖φ x y‖ ≤ B)
    (u v : Vec d) (x : X) :
    ∑ y : Y, |softmaxPolicy φ v x y - softmaxPolicy φ u x y| ≤ 2 * B * ‖v - u‖ := by
  let σ : Y → ℝ := fun y => if softmaxPolicy φ u x y ≤ softmaxPolicy φ v x y then 1 else -1
  have hσ_abs : ∀ y, |σ y| = 1 := fun y => by
    dsimp only [σ]; split_ifs <;> norm_num
  let θ_line : ℝ → Vec d := fun s => u + s • (v - u)
  let F : ℝ → ℝ := fun s => ∑ y : Y, σ y * softmaxPolicy φ (θ_line s) x y
  have hF_deriv : ∀ s : ℝ, HasDerivAt F
      (∑ y : Y, σ y * (softmaxPolicy φ (θ_line s) x y *
        inner ℝ (φ x y - meanFeature φ (θ_line s) x) (v - u))) s := by
    intro s
    have hline : HasDerivAt θ_line (v - u) s := by
      have h1 : HasDerivAt (fun t : ℝ => t • (v - u)) ((1 : ℝ) • (v - u)) s :=
        (hasDerivAt_id s).smul_const (v - u)
      simpa [θ_line] using h1.const_add u
    have hterm : ∀ y ∈ (Finset.univ : Finset Y),
        HasDerivAt (fun t => σ y * softmaxPolicy φ (θ_line t) x y)
          (σ y * (softmaxPolicy φ (θ_line s) x y *
            inner ℝ (φ x y - meanFeature φ (θ_line s) x) (v - u))) s := by
      intro y _
      have hcomp := (hasFDerivAt_softmaxPolicy φ x y (θ_line s)).comp_hasDerivAt s hline
      have hmul := hcomp.const_mul (σ y)
      convert hmul using 1
      simp only [innerSL_apply, inner_smul_left, RCLike.conj_to_real]
    exact HasDerivAt.fun_sum hterm
  have hmean : ∀ θ : Vec d, ‖meanFeature φ θ x‖ ≤ B := fun θ => by
    calc ‖meanFeature φ θ x‖
        ≤ ∑ y : Y, ‖softmaxPolicy φ θ x y • φ x y‖ := norm_sum_le _ _
      _ = ∑ y : Y, softmaxPolicy φ θ x y * ‖φ x y‖ := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [norm_smul, Real.norm_of_nonneg (softmaxPolicy_nonneg φ θ x y)]
      _ ≤ ∑ y : Y, softmaxPolicy φ θ x y * B :=
          Finset.sum_le_sum (fun y _ =>
            mul_le_mul_of_nonneg_left (hφ x y) (softmaxPolicy_nonneg φ θ x y))
      _ = B := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv F s‖ ≤ 2 * B * ‖v - u‖ := by
    intro s _
    rw [(hF_deriv s).deriv, Real.norm_eq_abs]
    calc |∑ y : Y, σ y * (softmaxPolicy φ (θ_line s) x y *
            inner ℝ (φ x y - meanFeature φ (θ_line s) x) (v - u))|
        ≤ ∑ y : Y, |σ y * (softmaxPolicy φ (θ_line s) x y *
            inner ℝ (φ x y - meanFeature φ (θ_line s) x) (v - u))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Y, softmaxPolicy φ (θ_line s) x y *
            |inner ℝ (φ x y - meanFeature φ (θ_line s) x) (v - u)| := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [abs_mul, hσ_abs y, one_mul, abs_mul,
            abs_of_nonneg (softmaxPolicy_nonneg φ (θ_line s) x y)]
      _ ≤ ∑ y : Y, softmaxPolicy φ (θ_line s) x y * (2 * B * ‖v - u‖) := by
          refine Finset.sum_le_sum (fun y _ =>
            mul_le_mul_of_nonneg_left ?_ (softmaxPolicy_nonneg φ (θ_line s) x y))
          calc |inner ℝ (φ x y - meanFeature φ (θ_line s) x) (v - u)|
              ≤ ‖φ x y - meanFeature φ (θ_line s) x‖ * ‖v - u‖ := abs_real_inner_le_norm _ _
            _ ≤ (2 * B) * ‖v - u‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                calc ‖φ x y - meanFeature φ (θ_line s) x‖
                    ≤ ‖φ x y‖ + ‖meanFeature φ (θ_line s) x‖ := norm_sub_le _ _
                  _ ≤ B + B := add_le_add (hφ x y) (hmean _)
                  _ = 2 * B := by ring
      _ = 2 * B * ‖v - u‖ := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hF_deriv s).differentiableAt) hbound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hF0 : θ_line 0 = u := by simp [θ_line]
  have hF1 : θ_line 1 = v := by simp [θ_line]
  have hdiff : F 1 - F 0 = ∑ y : Y, |softmaxPolicy φ v x y - softmaxPolicy φ u x y| := by
    simp only [F, hF0, hF1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp only [σ]
    split_ifs with h
    · rw [one_mul, one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
    · push_neg at h
      rw [neg_one_mul, neg_one_mul, abs_of_neg (sub_neg.mpr h)]
      ring
  have hnn : 0 ≤ F 1 - F 0 := hdiff ▸ Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
  rw [h10, mul_one, Real.norm_of_nonneg hnn, hdiff] at hmvt
  exact hmvt

-- Lemma 1(4): Mean feature and value Lipschitzness
lemma norm_meanFeature_sub_le {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    {φ : X → Y → Vec d} {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ x y, ‖φ x y‖ ≤ B)
    (u v : Vec d) (x : X) :
    ‖meanFeature φ v x - meanFeature φ u x‖ ≤ 2 * B ^ 2 * ‖v - u‖ := by
  have heq : meanFeature φ v x - meanFeature φ u x =
      ∑ y : Y, (softmaxPolicy φ v x y - softmaxPolicy φ u x y) • φ x y := by
    unfold meanFeature
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => (sub_smul _ _ _).symm)
  rw [heq]
  calc ‖∑ y : Y, (softmaxPolicy φ v x y - softmaxPolicy φ u x y) • φ x y‖
      ≤ ∑ y : Y, ‖(softmaxPolicy φ v x y - softmaxPolicy φ u x y) • φ x y‖ := norm_sum_le _ _
    _ = ∑ y : Y, |softmaxPolicy φ v x y - softmaxPolicy φ u x y| * ‖φ x y‖ := by
        refine Finset.sum_congr rfl (fun y _ => by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ∑ y : Y, |softmaxPolicy φ v x y - softmaxPolicy φ u x y| * B :=
        Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hφ x y) (abs_nonneg _))
    _ = (∑ y : Y, |softmaxPolicy φ v x y - softmaxPolicy φ u x y|) * B := by rw [← Finset.sum_mul]
    _ ≤ (2 * B * ‖v - u‖) * B :=
        mul_le_mul_of_nonneg_right (softmax_l1_dist_le hφ u v x) hB
    _ = 2 * B ^ 2 * ‖v - u‖ := by ring

lemma abs_val_sub_le {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    {φ : X → Y → Vec d} {θ_star : Vec d} {B : ℝ} (hφ : ∀ x y, ‖φ x y‖ ≤ B)
    (hr : ∀ x y, 0 ≤ reward φ θ_star x y ∧ reward φ θ_star x y ≤ 1)
    (u v : Vec d) (x : X) :
    |val φ θ_star v x - val φ θ_star u x| ≤ 2 * B * ‖v - u‖ := by
  have heq : val φ θ_star v x - val φ θ_star u x =
      ∑ y : Y, (softmaxPolicy φ v x y - softmaxPolicy φ u x y) * reward φ θ_star x y := by
    unfold val
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [heq]
  calc |∑ y : Y, (softmaxPolicy φ v x y - softmaxPolicy φ u x y) * reward φ θ_star x y|
      ≤ ∑ y : Y, |(softmaxPolicy φ v x y - softmaxPolicy φ u x y) * reward φ θ_star x y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Y, |softmaxPolicy φ v x y - softmaxPolicy φ u x y| := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (hr x y).1]
        calc |softmaxPolicy φ v x y - softmaxPolicy φ u x y| * reward φ θ_star x y
            ≤ |softmaxPolicy φ v x y - softmaxPolicy φ u x y| * 1 :=
              mul_le_mul_of_nonneg_left (hr x y).2 (abs_nonneg _)
          _ = |softmaxPolicy φ v x y - softmaxPolicy φ u x y| := mul_one _
    _ ≤ 2 * B * ‖v - u‖ := softmax_l1_dist_le hφ u v x

-- Section 4: Exact Subspace Tracking via Cramer's Rule and Lemma 2

def gramMatrix {d k : ℕ} (u : Fin k → Vec d) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of (fun i j => inner ℝ (u i) (u j))

def gramDet {d k : ℕ} (u : Fin k → Vec d) : ℝ :=
  (gramMatrix u).det

lemma gramMatrix_mulVec_dotProduct {d k : ℕ} (u : Fin k → Vec d) (z : Fin k → ℝ) :
    dotProduct z ((gramMatrix u).mulVec z) = ‖∑ i : Fin k, z i • u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, Matrix.mulVec, gramMatrix, Matrix.of_apply, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma gramMatrix_det_eq_zero_of_not_linearIndependent {d k : ℕ} {u : Fin k → Vec d}
    (hdep : ¬ LinearIndependent ℝ u) : gramDet u = 0 := by
  have hnot_inj : ¬ Function.Injective (gramMatrix u).mulVec := by
    intro hinj
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro z hz
    have hzero : dotProduct z ((gramMatrix u).mulVec z) = 0 := by
      rw [gramMatrix_mulVec_dotProduct, hz, norm_zero, zero_pow (by norm_num)]
    have hmv : (gramMatrix u).mulVec z = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Pi.zero_apply]
      have : ∑ j : Fin k, inner ℝ (u i) (u j) * z j = inner ℝ (u i) (∑ j : Fin k, z j • u j) := by
        rw [inner_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [inner_smul_right]; ring)
      rw [this, hz, inner_zero_right]
    have : z = 0 := hinj (by rw [hmv, Matrix.mulVec_zero])
    exact fun i => congrFun this i
  have hnot_unit : ¬ IsUnit (gramMatrix u) := by
    rwa [← Matrix.mulVec_injective_iff_isUnit]
  rw [Matrix.isUnit_iff_isUnit_det] at hnot_unit
  simpa [gramDet, isUnit_iff_ne_zero] using hnot_unit

lemma gramDet_snoc_eq {d k : ℕ} (u : Fin k → Vec d) (v : Vec d) :
    gramDet (Fin.snoc (α := fun _ => Vec d) u v) =
      gramDet u * ‖v - (Submodule.span ℝ (Set.range u)).starProjection v‖ ^ 2 := by
  set S : Submodule ℝ (Vec d) := Submodule.span ℝ (Set.range u)
  set v_par : Vec d := S.starProjection v
  set v_perp : Vec d := v - v_par
  have hv_par_mem : v_par ∈ S := by
    dsimp only [v_par]
    rw [Submodule.starProjection_apply]; exact (S.orthogonalProjection v).2
  have hv_perp_orth : ∀ i : Fin k, inner ℝ (u i) v_perp = 0 := by
    intro i
    have hmem : v_perp ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
    exact (Submodule.mem_orthogonal S v_perp).mp hmem (u i) (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc⟩ : ∃ c : Fin k → ℝ, ∑ i : Fin k, c i • u i = v_par := by
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hv_par_mem
    exact hv_par_mem
  let e : Fin (k + 1) ≃ Fin k ⊕ Fin 1 :=
    (finSumFinEquiv (m := k) (n := 1)).symm
  let u_snoc : Fin (k + 1) → Vec d := Fin.snoc (α := fun _ => Vec d) u v
  let G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := gramMatrix u_snoc
  let T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of (fun i j =>
      if h : i.1 = k then
        if h' : j.1 < k then -c ⟨j.1, h'⟩ else 1
      else
        if i = j then 1 else 0)
  have hT_low : T.BlockTriangular ⇑OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hi_ne : i.1 ≠ k := by omega
    have hij_ne : i ≠ j := ne_of_lt hlt
    simp [T, hi_ne, hij_ne]
  have hT_det : T.det = 1 := by
    rw [Matrix.det_of_lowerTriangular T hT_low]
    refine Finset.prod_eq_one (fun i _ => ?_)
    by_cases hi : i.1 = k
    · simp [T, hi]
    · simp [T, hi]
  let M_blk : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (gramMatrix u) 0 0 (Matrix.of (fun _ _ => ‖v_perp‖ ^ 2))
  have hreidx : Matrix.reindex e e (T * G * T.transpose) = M_blk := by
    have hvec : ∀ i : Fin (k + 1),
        ∑ p : Fin (k + 1), T i p • u_snoc p =
          if hi : i.1 < k then u ⟨i.1, hi⟩ else v_perp := by
      intro i
      by_cases hi : i.1 < k
      · have hi_ne : i.1 ≠ k := by omega
        have hsum : ∑ p : Fin (k + 1), T i p • u_snoc p = u_snoc i := by
          rw [Finset.sum_eq_single i]
          · simp [T, hi_ne]
          · intro p _ hpi
            have hip : i ≠ p := hpi.symm
            simp [T, hi_ne, hip]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hsum, dif_pos hi]
        have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
        have hsn : u_snoc i = u_snoc (Fin.castSucc ⟨i.1, hi⟩) := congrArg u_snoc hi_eq
        rw [hsn]
        dsimp only [u_snoc]
        exact Fin.snoc_castSucc _ _ _
      · have hi_eq : i.1 = k := by omega
        rw [dif_neg hi, Fin.sum_univ_castSucc]
        have hlast : T i (Fin.last k) = 1 := by simp [T, hi_eq]
        have hinit : ∀ j : Fin k, T i j.castSucc = -c j := fun j => by
          simp [T, hi_eq]
        simp_rw [hinit, hlast, u_snoc, Fin.snoc_castSucc, Fin.snoc_last, one_smul, neg_smul,
          Finset.sum_neg_distrib, hc]
        simp only [v_perp]
        abel
    have hprod_entry : ∀ i j : Fin (k + 1),
        (T * G * T.transpose) i j =
          inner ℝ (∑ p : Fin (k + 1), T i p • u_snoc p)
            (∑ q : Fin (k + 1), T j q • u_snoc q) := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, G, gramMatrix, Matrix.of_apply,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      refine Finset.sum_congr rfl (fun q _ => by ring)
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hprod_entry, hvec]
    cases a with
    | inl ia =>
      cases b with
      | inl ib =>
        have ha : (e.symm (Sum.inl ia)).1 < k := by simp [e, finSumFinEquiv]
        have hb : (e.symm (Sum.inl ib)).1 < k := by simp [e, finSumFinEquiv]
        have ha' : (⟨(e.symm (Sum.inl ia)).1, ha⟩ : Fin k) = ia := by ext; simp [e, finSumFinEquiv]
        have hb' : (⟨(e.symm (Sum.inl ib)).1, hb⟩ : Fin k) = ib := by ext; simp [e, finSumFinEquiv]
        simp [dif_pos ha, dif_pos hb, ha', hb', M_blk, gramMatrix]
      | inr jb =>
        have ha : (e.symm (Sum.inl ia)).1 < k := by simp [e, finSumFinEquiv]
        have hb : ¬ (e.symm (Sum.inr jb)).1 < k := by simp [e, finSumFinEquiv]
        have ha' : (⟨(e.symm (Sum.inl ia)).1, ha⟩ : Fin k) = ia := by ext; simp [e, finSumFinEquiv]
        simp [dif_pos ha, dif_neg hb, ha', M_blk, hv_perp_orth ia]
    | inr ja =>
      cases b with
      | inl ib =>
        have ha : ¬ (e.symm (Sum.inr ja)).1 < k := by simp [e, finSumFinEquiv]
        have hb : (e.symm (Sum.inl ib)).1 < k := by simp [e, finSumFinEquiv]
        have hb' : (⟨(e.symm (Sum.inl ib)).1, hb⟩ : Fin k) = ib := by ext; simp [e, finSumFinEquiv]
        rw [dif_neg ha, dif_pos hb, hb', real_inner_comm]
        simp [M_blk, hv_perp_orth ib]
      | inr jb =>
        have ha : ¬ (e.symm (Sum.inr ja)).1 < k := by simp [e, finSumFinEquiv]
        have hb : ¬ (e.symm (Sum.inr jb)).1 < k := by simp [e, finSumFinEquiv]
        simp [dif_neg ha, dif_neg hb, M_blk, real_inner_self_eq_norm_sq]
  have hdet1 : (T * G * T.transpose).det = G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT_det, one_mul, mul_one]
  have hdet2 : (Matrix.reindex e e (T * G * T.transpose)).det = (T * G * T.transpose).det :=
    Matrix.det_reindex_self e (T * G * T.transpose)
  change G.det = gramDet u * ‖v_perp‖ ^ 2
  rw [← hdet1, ← hdet2, hreidx]
  simp only [M_blk, Matrix.det_fromBlocks_zero₂₁, gramDet]
  have h11 : (Matrix.of (fun (_ _ : Fin 1) => ‖v_perp‖ ^ 2)).det = ‖v_perp‖ ^ 2 := by
    simp [Matrix.det_unique]
  rw [h11]

lemma gramDet_nonneg {d : ℕ} : ∀ {k : ℕ} (u : Fin k → Vec d), 0 ≤ gramDet u
  | 0, u => by simp [gramDet, gramMatrix]
  | k + 1, u => by
    have hsnoc : Fin.snoc (α := fun _ => Vec d) (Fin.init u) (u (Fin.last k)) = u :=
      Fin.snoc_init_self u
    rw [← hsnoc, gramDet_snoc_eq]
    exact mul_nonneg (gramDet_nonneg (Fin.init u)) (sq_nonneg _)

lemma gramDet_pos_iff_linearIndependent {d : ℕ} :
    ∀ {k : ℕ} (u : Fin k → Vec d), 0 < gramDet u ↔ LinearIndependent ℝ u
  | 0, u => by
    constructor
    · intro _; exact linearIndependent_empty_type
    · intro _; simp [gramDet, gramMatrix]
  | k + 1, u => by
    constructor
    · intro hpos
      by_contra hdep
      linarith [gramMatrix_det_eq_zero_of_not_linearIndependent hdep]
    · intro hli
      have hli_init : LinearIndependent ℝ (Fin.init u) :=
        hli.comp Fin.castSucc (Fin.castSucc_injective k)
      have hsnoc : Fin.snoc (α := fun _ => Vec d) (Fin.init u) (u (Fin.last k)) = u :=
        Fin.snoc_init_self u
      rw [← hsnoc, gramDet_snoc_eq]
      have hprev : 0 < gramDet (Fin.init u) :=
        (gramDet_pos_iff_linearIndependent (Fin.init u)).mpr hli_init
      have hnotmem : u (Fin.last k) ∉ Submodule.span ℝ (Set.range (Fin.init u)) := by
        intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hmem
        obtain ⟨c, hc⟩ := hmem
        let z : Fin (k + 1) → ℝ := Fin.snoc c (-1)
        have hsum0 : ∑ i : Fin (k + 1), z i • u i = 0 := by
          rw [Fin.sum_univ_castSucc]
          have hinit_sum : ∑ i : Fin k, z i.castSucc • u i.castSucc = u (Fin.last k) := by
            simpa [z, Fin.init] using hc
          rw [hinit_sum]
          simp [z]
        have hz := Fintype.linearIndependent_iff.mp hli z hsum0 (Fin.last k)
        simp [z] at hz
      have hperp_ne :
          u (Fin.last k) - (Submodule.span ℝ (Set.range (Fin.init u))).starProjection
            (u (Fin.last k)) ≠ 0 := by
        intro h0
        have heq : (Submodule.span ℝ (Set.range (Fin.init u))).starProjection
            (u (Fin.last k)) = u (Fin.last k) := (sub_eq_zero.mp h0).symm
        exact hnotmem ((Submodule.starProjection_eq_self_iff).mp heq)
      exact mul_pos hprev (sq_pos_of_pos (norm_pos_iff.mpr hperp_ne))

structure SubspaceState (d : ℕ) where
  k : Fin (d + 1)
  vecs : Fin d → Vec d
  rews : Fin d → ℝ

namespace SubspaceState

def empty (d : ℕ) : SubspaceState d :=
  ⟨⟨0, Nat.zero_lt_succ d⟩, fun _ => 0, fun _ => 0⟩

def prefixVecs {d : ℕ} (m : Fin (d + 1)) (vecs : Fin d → Vec d) : Fin m.1 → Vec d :=
  fun i => vecs ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩

def prefixRews {d : ℕ} (m : Fin (d + 1)) (rews : Fin d → ℝ) : Fin m.1 → ℝ :=
  fun i => rews ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩

def activeVecs {d : ℕ} (st : SubspaceState d) : Fin st.k.1 → Vec d :=
  prefixVecs st.k st.vecs

def activeRews {d : ℕ} (st : SubspaceState d) : Fin st.k.1 → ℝ :=
  prefixRews st.k st.rews

def span {d : ℕ} (st : SubspaceState d) : Submodule ℝ (Vec d) :=
  Submodule.span ℝ (Set.range st.activeVecs)

def Valid {d : ℕ} (θ_star : Vec d) (st : SubspaceState d) : Prop :=
  LinearIndependent ℝ st.activeVecs ∧
    ∀ i : Fin st.k.1, st.activeRews i = inner ℝ (st.activeVecs i) θ_star

lemma valid_empty {d : ℕ} (θ_star : Vec d) : (empty d).Valid θ_star := by
  refine ⟨?_, fun i => Fin.elim0 i⟩
  change LinearIndependent ℝ (activeVecs (empty d))
  haveI : IsEmpty (Fin (empty d).k.1) := by dsimp [empty]; infer_instance
  exact linearIndependent_empty_type

-- Pure Gram-determinant check (independent of θ_star, manifestly measurable)
def notInSpan {d : ℕ} (st : SubspaceState d) (v : Vec d) : Bool :=
  if st.k.1 < d then
    decide (0 < gramDet (Fin.snoc (α := fun _ => Vec d) st.activeVecs v))
  else
    false

-- Pure Cramer-rule least-squares estimator θ̂_S = Aᵀ (A Aᵀ)⁻¹ b (zero dependence on θ_star)
def cramerTheta {d k : ℕ} (u : Fin k → Vec d) (b : Fin k → ℝ) : Vec d :=
  let G := gramMatrix u
  let c : Fin k → ℝ := (G.det)⁻¹ • (G.adjugate.mulVec b)
  ∑ i : Fin k, c i • u i

def thetaHat {d : ℕ} (st : SubspaceState d) : Vec d :=
  cramerTheta st.activeVecs st.activeRews

def extend {d : ℕ} (st : SubspaceState d) (v : Vec d) (r : ℝ) : SubspaceState d :=
  if h : st.k.1 < d then
    if 0 < gramDet (Fin.snoc st.activeVecs v) then
      ⟨⟨st.k.1 + 1, Nat.succ_lt_succ h⟩,
        Function.update st.vecs ⟨st.k.1, h⟩ v,
        Function.update st.rews ⟨st.k.1, h⟩ r⟩
    else
      st
  else
    st

-- Sequential batch scan matching Step 2(a) of SPMSCA
def extendBatchAux {d : ℕ} :
    ∀ {L : ℕ}, (Fin L → Vec d × ℝ) → SubspaceState d → Bool → SubspaceState d × Bool
  | 0, _, st, changed => (st, changed)
  | L + 1, batch, st, changed =>
    let p := batch 0
    let isNew := st.notInSpan p.1
    let st' := if isNew then st.extend p.1 p.2 else st
    extendBatchAux (fun i : Fin L => batch i.succ) st' (changed || isNew)

def extendBatch {d L : ℕ} (st : SubspaceState d) (batch : Fin L → Vec d × ℝ) :
    SubspaceState d × Bool :=
  extendBatchAux batch st false

lemma notInSpan_eq_true_iff {d : ℕ} {θ_star : Vec d} {st : SubspaceState d}
    (hval : st.Valid θ_star) (v : Vec d) :
    st.notInSpan v = true ↔ v ∉ st.span := by
  unfold notInSpan
  by_cases hk : st.k.1 < d
  · simp only [hk, ↓reduceIte, decide_eq_true_eq]
    rw [gramDet_snoc_eq st.activeVecs v]
    have hdet_pos : 0 < gramDet st.activeVecs :=
      (gramDet_pos_iff_linearIndependent st.activeVecs).mpr hval.1
    constructor
    · intro hpos hmem
      have hproj : st.span.starProjection v = v :=
        (Submodule.starProjection_eq_self_iff).mpr hmem
      change 0 < gramDet st.activeVecs * ‖v - st.span.starProjection v‖ ^ 2 at hpos
      rw [hproj, sub_self, norm_zero, zero_pow (by norm_num), mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro hnot
      have hne : v - st.span.starProjection v ≠ 0 := by
        intro h0
        exact hnot ((Submodule.starProjection_eq_self_iff).mp (sub_eq_zero.mp h0).symm)
      exact mul_pos hdet_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))
  · have hkeq : st.k.1 = d := by omega
    simp only [hk, ↓reduceIte, Bool.false_eq_true, false_iff, not_not]
    by_cases hd0 : d = 0
    · have hv0 : v = 0 := by ext i; exact Fin.elim0 (hd0 ▸ i)
      rw [hv0]; exact Submodule.zero_mem _
    · have hne : Nonempty (Fin st.k.1) := ⟨⟨0, by omega⟩⟩
      have hcard : Fintype.card (Fin st.k.1) = Module.finrank ℝ (Vec d) := by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin, hkeq]
      have htop : st.span = ⊤ :=
        LinearIndependent.span_eq_top_of_card_eq_finrank hval.1 hcard
      rw [htop]; trivial

-- Lemma 2(1): Exact projection θ̂_S = P_S θ_*
lemma thetaHat_eq_starProjection {d : ℕ} {θ_star : Vec d} {st : SubspaceState d}
    (hval : st.Valid θ_star) :
    st.thetaHat = st.span.starProjection θ_star := by
  unfold thetaHat cramerTheta
  set G := gramMatrix st.activeVecs
  set c : Fin st.k.1 → ℝ := (G.det)⁻¹ • (G.adjugate.mulVec st.activeRews)
  set w : Vec d := ∑ i : Fin st.k.1, c i • st.activeVecs i
  have hw_mem : w ∈ st.span := by
    unfold span
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hdet_ne : G.det ≠ 0 :=
    ((gramDet_pos_iff_linearIndependent st.activeVecs).mpr hval.1).ne'
  have hGmul : G.mulVec c = st.activeRews := by
    calc G.mulVec c
        = (G.det)⁻¹ • (G.mulVec (G.adjugate.mulVec st.activeRews)) := Matrix.mulVec_smul _ _ _
      _ = (G.det)⁻¹ • ((G * G.adjugate).mulVec st.activeRews) := by rw [Matrix.mulVec_mulVec]
      _ = (G.det)⁻¹ • ((G.det • (1 : Matrix (Fin st.k.1) (Fin st.k.1) ℝ)).mulVec st.activeRews) := by
          rw [Matrix.mul_adjugate]
      _ = (G.det)⁻¹ • (G.det • st.activeRews) := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = st.activeRews := by
          rw [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
  have hinner_eq : ∀ j : Fin st.k.1, inner ℝ (st.activeVecs j) w =
      inner ℝ (st.activeVecs j) (st.span.starProjection θ_star) := by
    intro j
    have hlhs : inner ℝ (st.activeVecs j) w = (G.mulVec c) j := by
      simp only [w, inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, G, gramMatrix,
        Matrix.of_apply]
      refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hlhs, hGmul, hval.2 j]
    have hself : st.span.starProjection (st.activeVecs j) = st.activeVecs j :=
      (Submodule.starProjection_eq_self_iff).mpr (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hself, Submodule.inner_starProjection_left_eq_right, hself]
  have hdiff_mem : w - st.span.starProjection θ_star ∈ st.span := by
    refine Submodule.sub_mem _ hw_mem ?_
    rw [Submodule.starProjection_apply]; exact (st.span.orthogonalProjection θ_star).2
  have hdiff_orth : w - st.span.starProjection θ_star ∈ st.spanᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    unfold span at hu
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hu
    obtain ⟨a, rfl⟩ := hu
    rw [sum_inner]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [inner_smul_left, inner_sub_right, hinner_eq j, sub_self, mul_zero]
  have hzero : w - st.span.starProjection θ_star = 0 := by
    have hinner0 : inner ℝ (w - st.span.starProjection θ_star) (w - st.span.starProjection θ_star) = 0 :=
      (Submodule.mem_orthogonal _ _).mp hdiff_orth _ hdiff_mem
    exact inner_self_eq_zero.mp hinner0
  exact sub_eq_zero.mp hzero

-- Lemma 2(2): Norm bounds
lemma norm_thetaHat_le {d : ℕ} {θ_star : Vec d} {st : SubspaceState d}
    (hval : st.Valid θ_star) :
    ‖st.thetaHat‖ ≤ ‖θ_star‖ := by
  rw [thetaHat_eq_starProjection hval]
  exact Submodule.norm_starProjection_apply_le st.span θ_star

lemma norm_thetaHat_sub_le {d : ℕ} {θ_star : Vec d} {st : SubspaceState d}
    (hval : st.Valid θ_star) :
    ‖st.thetaHat - θ_star‖ ≤ ‖θ_star‖ := by
  rw [thetaHat_eq_starProjection hval, norm_sub_rev]
  have horth : inner ℝ (st.span.starProjection θ_star)
      (θ_star - st.span.starProjection θ_star) = 0 := by
    refine (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal θ_star) _ ?_
    rw [Submodule.starProjection_apply]; exact (st.span.orthogonalProjection θ_star).2
  have hpyth : ‖st.span.starProjection θ_star‖ ^ 2 +
      ‖θ_star - st.span.starProjection θ_star‖ ^ 2 = ‖θ_star‖ ^ 2 := by
    have hsplit : st.span.starProjection θ_star + (θ_star - st.span.starProjection θ_star) =
        θ_star := add_sub_cancel _ _
    have := norm_add_sq_real (st.span.starProjection θ_star)
      (θ_star - st.span.starProjection θ_star)
    rw [hsplit, horth] at this
    linarith
  have hsq : ‖θ_star - st.span.starProjection θ_star‖ ^ 2 ≤ ‖θ_star‖ ^ 2 := by
    nlinarith [sq_nonneg ‖st.span.starProjection θ_star‖]
  nlinarith [norm_nonneg (θ_star - st.span.starProjection θ_star), norm_nonneg θ_star]

-- Lemma 2(3): Exact reward recovery on S_j
lemma inner_thetaHat_eq_inner_star {d : ℕ} {θ_star : Vec d} {st : SubspaceState d}
    (hval : st.Valid θ_star) {v : Vec d} (hv : v ∈ st.span) :
    inner ℝ v st.thetaHat = inner ℝ v θ_star := by
  have hself : st.span.starProjection v = v := (Submodule.starProjection_eq_self_iff).mpr hv
  rw [thetaHat_eq_starProjection hval, ← Submodule.inner_starProjection_left_eq_right, hself]

-- Lemma 2(4): Uniform reward error bound
lemma abs_inner_thetaHat_sub_le {d : ℕ} {θ_star : Vec d} {st : SubspaceState d}
    (hval : st.Valid θ_star) {B_φ B_star : ℝ} (hθ : ‖θ_star‖ ≤ B_star)
    {v : Vec d} (hv : ‖v‖ ≤ B_φ) :
    |inner ℝ v (st.thetaHat - θ_star)| ≤ B_φ * B_star := by
  calc |inner ℝ v (st.thetaHat - θ_star)|
      ≤ ‖v‖ * ‖st.thetaHat - θ_star‖ := abs_real_inner_le_norm _ _
    _ ≤ B_φ * B_star :=
        mul_le_mul hv ((norm_thetaHat_sub_le hval).trans hθ) (norm_nonneg _)
          ((norm_nonneg v).trans hv)

lemma extend_spec {d : ℕ} {θ_star : Vec d} {st : SubspaceState d}
    (hval : st.Valid θ_star) (v : Vec d) :
    let st' := st.extend v (inner ℝ v θ_star)
    st'.Valid θ_star ∧
    st.span ≤ st'.span ∧
    (st.notInSpan v = true → st'.k.1 = st.k.1 + 1) ∧
    (st.notInSpan v = false → st' = st) := by
  unfold extend notInSpan
  by_cases hk : st.k.1 < d
  · simp only [hk, ↓reduceDIte, ↓reduceIte]
    by_cases hpos : 0 < gramDet (Fin.snoc (α := fun _ => Vec d) st.activeVecs v)
    · simp only [hpos, ↓reduceIte, decide_true]
      let st' : SubspaceState d :=
        ⟨⟨st.k.1 + 1, Nat.succ_lt_succ hk⟩,
          Function.update st.vecs ⟨st.k.1, hk⟩ v,
          Function.update st.rews ⟨st.k.1, hk⟩ (inner ℝ v θ_star)⟩
      have hvecs_eq : st'.activeVecs = Fin.snoc (α := fun _ => Vec d) st.activeVecs v := by
        ext i j
        have hi_lt : i.1 < st.k.1 + 1 := i.2
        by_cases hi : i.1 < st.k.1
        · have hne : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ st'.k.2)⟩ : Fin d) ≠
              ⟨st.k.1, hk⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          rw [hi_eq, Fin.snoc_castSucc]
          simp [st', activeVecs, prefixVecs, Function.update, hne]
        · have hi_eq : i = Fin.last st.k.1 := by
            ext; dsimp [Fin.last]; omega
          rw [hi_eq, Fin.snoc_last]
          simp [st', activeVecs, prefixVecs, Function.update]
      have hrews_eq : st'.activeRews = Fin.snoc (α := fun _ => ℝ) st.activeRews (inner ℝ v θ_star) := by
        ext i
        have hi_lt : i.1 < st.k.1 + 1 := i.2
        by_cases hi : i.1 < st.k.1
        · have hne : (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ st'.k.2)⟩ : Fin d) ≠
              ⟨st.k.1, hk⟩ := fun h => by
            have hv := congrArg Fin.val h; dsimp at hv; omega
          have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          rw [hi_eq, Fin.snoc_castSucc]
          simp [st', activeRews, prefixRews, Function.update, hne]
        · have hi_eq : i = Fin.last st.k.1 := by
            ext; dsimp [Fin.last]; omega
          rw [hi_eq, Fin.snoc_last]
          simp [st', activeRews, prefixRews, Function.update]
      refine ⟨⟨?_, ?_⟩, ?_, fun _ => trivial, fun h => by simp at h⟩
      · change LinearIndependent ℝ st'.activeVecs
        rw [hvecs_eq]
        exact (gramDet_pos_iff_linearIndependent _).mp hpos
      · intro i
        change st'.activeRews i = inner ℝ (st'.activeVecs i) θ_star
        rw [hvecs_eq, hrews_eq]
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp [hval.2 j]
      · change st.span ≤ st'.span
        unfold span
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        refine ⟨j.castSucc, ?_⟩
        rw [hvecs_eq, Fin.snoc_castSucc]
    · simp only [hpos, ↓reduceIte, decide_false]
      exact ⟨hval, le_rfl, fun h => by simp at h, fun _ => trivial⟩
  · simp only [hk, ↓reduceDIte, ↓reduceIte]
    exact ⟨hval, le_rfl, fun h => by simp at h, fun _ => trivial⟩

lemma extendBatchAux_spec {d : ℕ} {θ_star : Vec d} :
    ∀ {L : ℕ} (batch : Fin L → Vec d × ℝ) (st : SubspaceState d) (changed : Bool),
      st.Valid θ_star →
      (∀ i : Fin L, (batch i).2 = inner ℝ (batch i).1 θ_star) →
      let res := extendBatchAux batch st changed
      res.1.Valid θ_star ∧
      st.span ≤ res.1.span ∧
      st.k.1 ≤ res.1.k.1 ∧
      (res.2 = true ↔ changed = true ∨ ∃ i : Fin L, (batch i).1 ∉ st.span) ∧
      ((∃ i : Fin L, (batch i).1 ∉ st.span) → st.k.1 < res.1.k.1)
  | 0, batch, st, changed, hval, _ => by
    simp [extendBatchAux, hval]
  | L + 1, batch, st, changed, hval, hr => by
    dsimp only [extendBatchAux]
    set p := batch 0
    set isNew := st.notInSpan p.1
    set st' := if isNew then st.extend p.1 p.2 else st
    have hr0 : p.2 = inner ℝ p.1 θ_star := hr 0
    have hext := extend_spec hval p.1
    have hst'_val : st'.Valid θ_star := by
      dsimp only [st']
      split_ifs with h
      · rw [hr0]; exact hext.1
      · exact hval
    have hst'_span : st.span ≤ st'.span := by
      dsimp only [st']
      split_ifs with h
      · rw [hr0]; exact hext.2.1
      · exact le_rfl
    have hst'_k : st.k.1 ≤ st'.k.1 := by
      dsimp only [st']
      split_ifs with h
      · rw [hr0, hext.2.2.1 h]; omega
      · exact le_rfl
    have hst'_k_lt : isNew = true → st.k.1 < st'.k.1 := fun h => by
      dsimp only [st']
      rw [if_pos h, hr0, hext.2.2.1 h]
      omega
    have hst'_eq_of_false : isNew = false → st' = st := fun h => by
      dsimp only [st']; rw [if_neg (by simp [h])]
    have hih := extendBatchAux_spec (fun i : Fin L => batch i.succ) st' (changed || isNew)
      hst'_val (fun i => hr i.succ)
    rcases hih with ⟨hval2, hspan2, hk2, hchg2, hklt2⟩
    refine ⟨hval2, hst'_span.trans hspan2, hst'_k.trans hk2, ?_, ?_⟩
    · rw [hchg2]
      constructor
      · intro h
        rcases h with hor | ⟨i, hi⟩
        · rw [Bool.or_eq_true] at hor
          rcases hor with hc | hn
          · exact Or.inl hc
          · exact Or.inr ⟨0, (notInSpan_eq_true_iff hval p.1).mp hn⟩
        · exact Or.inr ⟨i.succ, fun hmem => hi (hst'_span hmem)⟩
      · intro h
        rcases h with hc | ⟨i, hi⟩
        · exact Or.inl (by simp [hc])
        · by_cases hn : isNew = true
          · exact Or.inl (by simp [hn])
          · have hnf : isNew = false := Bool.eq_false_iff.mpr hn
            have hst_eq : st' = st := hst'_eq_of_false hnf
            have h0_mem : p.1 ∈ st.span := by
              by_contra hnot
              exact hn ((notInSpan_eq_true_iff hval p.1).mpr hnot)
            revert hi
            refine Fin.cases ?_ ?_ i
            · intro hi0; exact (hi0 h0_mem).elim
            · intro j hij; exact Or.inr ⟨j, hst_eq.symm ▸ hij⟩
    · rintro ⟨i, hi⟩
      by_cases hn : isNew = true
      · exact lt_of_lt_of_le (hst'_k_lt hn) hk2
      · have hnf : isNew = false := Bool.eq_false_iff.mpr hn
        have hst_eq : st' = st := hst'_eq_of_false hnf
        have h0_mem : p.1 ∈ st.span := by
          by_contra hnot
          exact hn ((notInSpan_eq_true_iff hval p.1).mpr hnot)
        revert hi
        refine Fin.cases ?_ ?_ i
        · intro hi0; exact (hi0 h0_mem).elim
        · intro j hij
          have hlt := hklt2 ⟨j, hst_eq.symm ▸ hij⟩
          rwa [hst_eq] at hlt ⊢

lemma extendBatch_spec {d L : ℕ} {θ_star : Vec d} {st : SubspaceState d}
    (hval : st.Valid θ_star) (batch : Fin L → Vec d × ℝ)
    (hr : ∀ i : Fin L, (batch i).2 = inner ℝ (batch i).1 θ_star) :
    let res := st.extendBatch batch
    res.1.Valid θ_star ∧
    st.span ≤ res.1.span ∧
    st.k.1 ≤ res.1.k.1 ∧
    (res.2 = true ↔ ∃ i : Fin L, (batch i).1 ∉ st.span) ∧
    (res.2 = true → st.k.1 < res.1.k.1) := by
  have h := extendBatchAux_spec batch st false hval hr
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  simp only [Bool.false_eq_true, false_or] at h4
  exact ⟨h1, h2, h3, h4, fun ht => h5 (h4.mp ht)⟩

end SubspaceState

-- Section 5: Lemma 3 — Fundamental Softmax Mirror Identity

def klDiv {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ θ' : Vec d) (x : X) : ℝ :=
  ∑ y : Y, softmaxPolicy φ θ x y * Real.log (softmaxPolicy φ θ x y / softmaxPolicy φ θ' x y)

lemma klDiv_nonneg {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ θ' : Vec d) (x : X) :
    0 ≤ klDiv φ θ θ' x := by
  have h := sum_mul_log_div_le_log_sum Finset.univ
    (fun y => softmaxPolicy φ θ x y) (fun y => softmaxPolicy φ θ' x y)
    (fun y _ => softmaxPolicy_pos φ θ x y) (softmaxPolicy_sum_eq_one φ θ x)
    (fun y _ => softmaxPolicy_pos φ θ' x y)
  rw [softmaxPolicy_sum_eq_one, Real.log_one] at h
  have hneg : klDiv φ θ θ' x = -(∑ y : Y, softmaxPolicy φ θ x y *
      Real.log (softmaxPolicy φ θ' x y / softmaxPolicy φ θ x y)) := by
    unfold klDiv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← mul_neg, ← Real.log_inv, inv_div]
  linarith

-- Lemma 3: Exact softmax mirror identity
lemma softmax_mirror_identity {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ θ' v : Vec d) (ΔΛ : ℝ) (x : X) (y : Y) :
    inner ℝ (φ x y - meanFeature φ θ x) (θ' + ΔΛ • v - θ) =
      ΔΛ * (inner ℝ (φ x y) v - inner ℝ (meanFeature φ θ x) v) +
        klDiv φ θ θ' x - Real.log (softmaxPolicy φ θ x y / softmaxPolicy φ θ' x y) := by
  have hlog : ∀ y' : Y, inner ℝ (φ x y') (θ - θ') =
      Real.log (softmaxPolicy φ θ x y' / softmaxPolicy φ θ' x y') +
        Real.log (softmaxZ φ θ x / softmaxZ φ θ' x) := by
    intro y'
    have hZ1 : 0 < softmaxZ φ θ x := softmaxZ_pos φ θ x
    have hZ2 : 0 < softmaxZ φ θ' x := softmaxZ_pos φ θ' x
    unfold softmaxPolicy
    rw [div_div_div_eq, Real.log_div (mul_pos (Real.exp_pos _) hZ2).ne'
      (mul_pos hZ1 (Real.exp_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' hZ2.ne',
      Real.log_mul hZ1.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, Real.log_div hZ1.ne' hZ2.ne', inner_sub_right]
    ring
  have hmean_diff : inner ℝ (meanFeature φ θ x) (θ - θ') =
      klDiv φ θ θ' x + Real.log (softmaxZ φ θ x / softmaxZ φ θ' x) := by
    unfold meanFeature klDiv
    rw [sum_inner]
    calc ∑ y' : Y, inner ℝ (softmaxPolicy φ θ x y' • φ x y') (θ - θ')
        = ∑ y' : Y, (softmaxPolicy φ θ x y' *
            Real.log (softmaxPolicy φ θ x y' / softmaxPolicy φ θ' x y') +
            softmaxPolicy φ θ x y' * Real.log (softmaxZ φ θ x / softmaxZ φ θ' x)) := by
          refine Finset.sum_congr rfl (fun y' _ => ?_)
          rw [inner_smul_left, RCLike.conj_to_real, hlog y', mul_add]
      _ = (∑ y' : Y, softmaxPolicy φ θ x y' *
            Real.log (softmaxPolicy φ θ x y' / softmaxPolicy φ θ' x y')) +
          (∑ y' : Y, softmaxPolicy φ θ x y') * Real.log (softmaxZ φ θ x / softmaxZ φ θ' x) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ y' : Y, softmaxPolicy φ θ x y' *
            Real.log (softmaxPolicy φ θ x y' / softmaxPolicy φ θ' x y')) +
          Real.log (softmaxZ φ θ x / softmaxZ φ θ' x) := by
          rw [softmaxPolicy_sum_eq_one, one_mul]
  have hsplit : θ' + ΔΛ • v - θ = ΔΛ • v - (θ - θ') := by abel
  rw [hsplit, inner_sub_right, inner_smul_right, inner_sub_left, inner_sub_left,
    hlog y, hmean_diff]
  ring

-- Section 6: Explicit SPMSCA Hyperparameters and Polynomial Budget Bounds

structure SPMSCAInput where
  C₀ : ℝ
  d : ℕ
  B_φ : ℝ
  B_star : ℝ
  ε : ℝ
  δ : ℝ
  hC₀ : 1 ≤ C₀
  hd : 1 ≤ d
  hB_φ : 0 ≤ B_φ
  hB_star : 0 ≤ B_star
  hε0 : 0 < ε
  hε1 : ε < 1
  hδ0 : 0 < δ
  hδ1 : δ < 1

namespace SPMSCAInput

variable (p : SPMSCAInput)

def Bφ' : ℝ := max p.B_φ 1
def Bstar' : ℝ := max p.B_star 1
def L₀ : ℝ := Real.log p.C₀ + 1
def ΔΛ : ℝ := p.ε / (60 * (p.d : ℝ) * p.Bφ' * p.Bstar')
def R₀ : ℝ := p.ΔΛ * p.Bstar'
def M : ℕ := Nat.ceil (5 * p.L₀ / (p.ε * p.ΔΛ))
def rMin : ℝ := p.ε / (40 * (p.M : ℝ))
def ν : ℝ := p.ε / (40 * (p.M : ℝ))
def γVer : ℝ := p.ε ^ 2 / (3600 * p.C₀ * (p.M : ℝ) ^ 2)
def τStop : ℝ := p.ε ^ 2 * p.ν ^ 2 / (14400 * p.C₀ * p.Bφ' ^ 2 * (p.M : ℝ) ^ 2)
def numStages : ℕ := p.M + p.d
def BMax : ℕ :=
  Nat.ceil ((16 * p.R₀ ^ 2 / p.τStop) * (1 + Real.log (4 * (p.numStages : ℝ) / p.δ)))
def LTest : ℕ :=
  Nat.ceil ((16 * p.R₀ ^ 2 / p.τStop) *
    Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ))
def ηTiny : ℝ :=
  min (p.R₀ / (16 * (p.BMax : ℝ) * p.Bφ'))
    (min (p.τStop / (48 * p.Bφ' * p.R₀)) (p.ε / (320 * (p.M : ℝ) * p.Bφ' ^ 2)))
def εTiny : ℝ := 4 * p.Bφ' * p.R₀ * p.ηTiny
def μSm : ℝ := p.τStop / 8
def numBlocks : ℕ := p.numStages * p.BMax

lemma one_le_Bφ' : 1 ≤ p.Bφ' := le_max_right _ _
lemma Bφ_le_Bφ' : p.B_φ ≤ p.Bφ' := le_max_left _ _
lemma pos_Bφ' : 0 < p.Bφ' := lt_of_lt_of_le zero_lt_one p.one_le_Bφ'
lemma Bφ'_le_one_add : p.Bφ' ≤ 1 + p.B_φ := max_le (by linarith [p.hB_φ]) (by linarith [p.hB_φ])

lemma one_le_Bstar' : 1 ≤ p.Bstar' := le_max_right _ _
lemma Bstar_le_Bstar' : p.B_star ≤ p.Bstar' := le_max_left _ _
lemma pos_Bstar' : 0 < p.Bstar' := lt_of_lt_of_le zero_lt_one p.one_le_Bstar'
lemma Bstar'_le_one_add : p.Bstar' ≤ 1 + p.B_star :=
  max_le (by linarith [p.hB_star]) (by linarith [p.hB_star])

lemma pos_C₀ : 0 < p.C₀ := lt_of_lt_of_le zero_lt_one p.hC₀
lemma pos_d : (0 : ℝ) < (p.d : ℝ) := Nat.cast_pos.mpr (by have := p.hd; omega)
lemma one_le_d_real : (1 : ℝ) ≤ (p.d : ℝ) := Nat.one_le_cast.mpr p.hd

lemma one_le_L₀ : 1 ≤ p.L₀ := by
  unfold L₀
  linarith [Real.log_nonneg p.hC₀]

lemma pos_L₀ : 0 < p.L₀ := lt_of_lt_of_le zero_lt_one p.one_le_L₀

lemma L₀_le_C₀ : p.L₀ ≤ p.C₀ := by
  unfold L₀
  linarith [Real.log_le_sub_one_of_pos p.pos_C₀]

lemma pos_ΔΛ : 0 < p.ΔΛ := by
  unfold ΔΛ
  have := p.hε0; have := p.pos_d; have := p.pos_Bφ'; have := p.pos_Bstar'
  positivity

lemma ΔΛ_le : p.ΔΛ ≤ 1 / 60 := by
  unfold ΔΛ
  have hden : 0 < 60 * (p.d : ℝ) * p.Bφ' * p.Bstar' := by
    have := p.pos_d; have := p.pos_Bφ'; have := p.pos_Bstar'; positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  have h1 : (1 : ℝ) ≤ (p.d : ℝ) * p.Bφ' * p.Bstar' := by
    have hdb : (1 : ℝ) ≤ (p.d : ℝ) * p.Bφ' :=
      one_le_mul_of_one_le_of_one_le p.one_le_d_real p.one_le_Bφ'
    exact one_le_mul_of_one_le_of_one_le hdb p.one_le_Bstar'
  nlinarith [p.hε1]

lemma ΔΛ_lt_one : p.ΔΛ < 1 := lt_of_le_of_lt p.ΔΛ_le (by norm_num)

lemma R₀_eq : p.R₀ = p.ε / (60 * (p.d : ℝ) * p.Bφ') := by
  unfold R₀ ΔΛ
  have hbs : p.Bstar' ≠ 0 := p.pos_Bstar'.ne'
  field_simp [hbs]

lemma pos_R₀ : 0 < p.R₀ := mul_pos p.pos_ΔΛ p.pos_Bstar'

lemma Bφ'_mul_R₀ : p.Bφ' * p.R₀ = p.ε / (60 * (p.d : ℝ)) := by
  rw [p.R₀_eq]
  have hb : p.Bφ' ≠ 0 := p.pos_Bφ'.ne'
  field_simp [hb]

lemma Bφ'_mul_R₀_le : p.Bφ' * p.R₀ ≤ 1 / 60 := by
  have hd : 0 < 60 * (p.d : ℝ) := by have := p.pos_d; positivity
  rw [p.Bφ'_mul_R₀, div_le_div_iff₀ hd (by norm_num)]
  nlinarith [p.hε1, p.one_le_d_real]

lemma M_inner_eq : 5 * p.L₀ / (p.ε * p.ΔΛ) = 300 * (p.d : ℝ) * p.Bφ' * p.Bstar' * p.L₀ / p.ε ^ 2 := by
  unfold ΔΛ
  have hε : p.ε ≠ 0 := p.hε0.ne'
  have hd : (p.d : ℝ) ≠ 0 := p.pos_d.ne'
  have hb : p.Bφ' ≠ 0 := p.pos_Bφ'.ne'
  have hs : p.Bstar' ≠ 0 := p.pos_Bstar'.ne'
  field_simp [hε, hd, hb, hs]
  ring

lemma M_ge_300d_real : 300 * (p.d : ℝ) ≤ (p.M : ℝ) := by
  have hle : 5 * p.L₀ / (p.ε * p.ΔΛ) ≤ (p.M : ℝ) := Nat.le_ceil _
  rw [p.M_inner_eq] at hle
  have h1 : 1 ≤ p.Bφ' * p.Bstar' * p.L₀ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le p.one_le_Bφ' p.one_le_Bstar') p.one_le_L₀
  have hε2 : p.ε ^ 2 ≤ 1 := by nlinarith [p.hε0, p.hε1]
  have h2 : 300 * (p.d : ℝ) ≤ 300 * (p.d : ℝ) * p.Bφ' * p.Bstar' * p.L₀ / p.ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos p.hε0)]
    have h3 : 300 * (p.d : ℝ) * p.ε ^ 2 ≤ 300 * (p.d : ℝ) := by nlinarith [p.pos_d]
    have h4 : 300 * (p.d : ℝ) ≤ 300 * (p.d : ℝ) * (p.Bφ' * p.Bstar' * p.L₀) := by
      nlinarith [p.pos_d]
    linarith
  exact h2.trans hle

lemma M_ge_300d : 300 * p.d ≤ p.M := by
  have h := p.M_ge_300d_real
  exact_mod_cast h

lemma M_ge_300 : 300 ≤ p.M := by
  have h1 := p.M_ge_300d
  have h2 := p.hd
  omega
lemma pos_M_nat : 0 < p.M := by have := p.M_ge_300; omega
lemma pos_M : (0 : ℝ) < (p.M : ℝ) := Nat.cast_pos.mpr p.pos_M_nat
lemma pos_numStages_nat : 0 < p.numStages := by unfold numStages; have := p.pos_M_nat; omega
lemma pos_numStages : (0 : ℝ) < (p.numStages : ℝ) := Nat.cast_pos.mpr p.pos_numStages_nat

lemma M_mul_ΔΛ_ge : 5 * p.L₀ / p.ε ≤ (p.M : ℝ) * p.ΔΛ := by
  have hle : 5 * p.L₀ / (p.ε * p.ΔΛ) ≤ (p.M : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ (mul_pos p.hε0 p.pos_ΔΛ)] at hle
  rw [div_le_iff₀ p.hε0]
  linarith

lemma pos_rMin : 0 < p.rMin := by
  unfold rMin; have := p.hε0; have := p.pos_M; positivity
lemma pos_ν : 0 < p.ν := by
  unfold ν; have := p.hε0; have := p.pos_M; positivity
lemma pos_γVer : 0 < p.γVer := by
  unfold γVer; have := p.hε0; have := p.pos_C₀; have := p.pos_M; positivity

lemma γVer_lt_one : p.γVer < 1 := by
  unfold γVer
  have hden_pos : 0 < 3600 * p.C₀ * (p.M : ℝ) ^ 2 := by
    have := p.pos_C₀; have := p.pos_M; positivity
  rw [div_lt_one hden_pos]
  have hM1 : (1 : ℝ) ≤ (p.M : ℝ) := by have := p.M_ge_300; exact_mod_cast (by omega : 1 ≤ p.M)
  have hε2 : p.ε ^ 2 < 1 := by nlinarith [p.hε0, p.hε1]
  have hden : 3600 ≤ 3600 * p.C₀ * (p.M : ℝ) ^ 2 := by
    have : 1 ≤ p.C₀ * (p.M : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le p.hC₀ (by nlinarith)
    linarith
  linarith

lemma pos_τStop : 0 < p.τStop := by
  unfold τStop
  have := p.hε0; have := p.pos_ν; have := p.pos_C₀; have := p.pos_Bφ'; have := p.pos_M
  positivity

lemma τStop_eq : p.τStop = p.ε ^ 4 / (23040000 * p.C₀ * p.Bφ' ^ 2 * (p.M : ℝ) ^ 4) := by
  unfold τStop ν
  have hM : (p.M : ℝ) ≠ 0 := p.pos_M.ne'
  have hC : p.C₀ ≠ 0 := p.pos_C₀.ne'
  have hB : p.Bφ' ≠ 0 := p.pos_Bφ'.ne'
  field_simp [hM, hC, hB]
  ring

lemma sixteen_R₀_sq_div_τStop_eq :
    16 * p.R₀ ^ 2 / p.τStop = 102400 * p.C₀ * (p.M : ℝ) ^ 4 / ((p.d : ℝ) ^ 2 * p.ε ^ 2) := by
  rw [p.R₀_eq, p.τStop_eq]
  have hd : (p.d : ℝ) ≠ 0 := p.pos_d.ne'
  have hb : p.Bφ' ≠ 0 := p.pos_Bφ'.ne'
  have hε : p.ε ≠ 0 := p.hε0.ne'
  have hC : p.C₀ ≠ 0 := p.pos_C₀.ne'
  have hM : (p.M : ℝ) ≠ 0 := p.pos_M.ne'
  field_simp [hd, hb, hε, hC, hM]
  ring

lemma inv_γVer_le : 1 / p.γVer ≤ 16 * p.R₀ ^ 2 / p.τStop := by
  rw [p.sixteen_R₀_sq_div_τStop_eq]
  unfold γVer
  have hC : 0 < p.C₀ := p.pos_C₀
  have hM : 0 < (p.M : ℝ) := p.pos_M
  have hd : 0 < (p.d : ℝ) := p.pos_d
  have hε : 0 < p.ε := p.hε0
  rw [one_div_div, div_le_div_iff₀ (sq_pos_of_pos hε) (mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos hε))]
  have hMd : 300 * (p.d : ℝ) ≤ (p.M : ℝ) := p.M_ge_300d_real
  have hMd2 : 90000 * (p.d : ℝ) ^ 2 ≤ (p.M : ℝ) ^ 2 := by nlinarith
  have hfactor : 3600 * (p.d : ℝ) ^ 2 ≤ 102400 * (p.M : ℝ) ^ 2 := by nlinarith
  have hnonneg : 0 ≤ p.C₀ * (p.M : ℝ) ^ 2 * p.ε ^ 2 := by positivity
  nlinarith

lemma pos_sixteen_R₀_sq_div_τStop : 0 < 16 * p.R₀ ^ 2 / p.τStop :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos p.pos_R₀)) p.pos_τStop

lemma one_le_sixteen_R₀_sq_div_τStop : 1 ≤ 16 * p.R₀ ^ 2 / p.τStop := by
  have h1 : 1 ≤ 1 / p.γVer := by
    rw [le_div_iff₀ p.pos_γVer, one_mul]
    exact p.γVer_lt_one.le
  exact h1.trans p.inv_γVer_le

lemma log_four_stages_div_δ_pos : 0 < Real.log (4 * (p.numStages : ℝ) / p.δ) := by
  refine Real.log_pos ?_
  rw [one_lt_div p.hδ0]
  have hs : (1 : ℝ) ≤ (p.numStages : ℝ) := Nat.one_le_cast.mpr p.pos_numStages_nat
  linarith [p.hδ1]

lemma pos_BMax_nat : 0 < p.BMax := by
  unfold BMax
  refine Nat.ceil_pos.mpr ?_
  exact mul_pos p.pos_sixteen_R₀_sq_div_τStop (by linarith [p.log_four_stages_div_δ_pos])

lemma pos_BMax : (0 : ℝ) < (p.BMax : ℝ) := Nat.cast_pos.mpr p.pos_BMax_nat
lemma one_le_BMax : (1 : ℝ) ≤ (p.BMax : ℝ) := Nat.one_le_cast.mpr p.pos_BMax_nat

lemma log_twelve_stages_BMax_div_δ_pos :
    0 < Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) := by
  refine Real.log_pos ?_
  rw [one_lt_div p.hδ0]
  have hs : (1 : ℝ) ≤ (p.numStages : ℝ) := Nat.one_le_cast.mpr p.pos_numStages_nat
  have hb : (1 : ℝ) ≤ (p.BMax : ℝ) := p.one_le_BMax
  have hsb : (1 : ℝ) ≤ (p.numStages : ℝ) * (p.BMax : ℝ) := one_le_mul_of_one_le_of_one_le hs hb
  nlinarith [p.hδ1]

lemma pos_LTest_nat : 0 < p.LTest := by
  unfold LTest
  exact Nat.ceil_pos.mpr (mul_pos p.pos_sixteen_R₀_sq_div_τStop p.log_twelve_stages_BMax_div_δ_pos)

lemma pos_LTest : (0 : ℝ) < (p.LTest : ℝ) := Nat.cast_pos.mpr p.pos_LTest_nat

lemma pos_ηTiny : 0 < p.ηTiny := by
  unfold ηTiny
  have := p.pos_R₀; have := p.pos_BMax; have := p.pos_Bφ'
  have := p.pos_τStop; have := p.hε0; have := p.pos_M
  refine lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma pos_εTiny : 0 < p.εTiny := by
  unfold εTiny
  exact mul_pos (mul_pos (mul_pos (by norm_num) p.pos_Bφ') p.pos_R₀) p.pos_ηTiny

lemma pos_μSm : 0 < p.μSm := div_pos p.pos_τStop (by norm_num)

lemma μSm_lt_R₀_sq : p.μSm < p.R₀ ^ 2 := by
  unfold μSm
  have h3600 : (3600 : ℝ) ≤ 1 / p.γVer := by
    unfold γVer
    rw [one_div_div, le_div_iff₀ (sq_pos_of_pos p.hε0)]
    have hM1 : (1 : ℝ) ≤ (p.M : ℝ) := by have := p.M_ge_300; exact_mod_cast (by omega : 1 ≤ p.M)
    have hε2 : p.ε ^ 2 ≤ 1 := by nlinarith [p.hε0, p.hε1]
    have h1 : 1 ≤ p.C₀ * (p.M : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le p.hC₀ (by nlinarith)
    nlinarith
  have h16 : (16 : ℝ) ≤ 16 * p.R₀ ^ 2 / p.τStop := by linarith [p.inv_γVer_le]
  rw [le_div_iff₀ p.pos_τStop] at h16
  linarith [p.pos_τStop]

lemma ηTiny_le_first : p.ηTiny ≤ p.R₀ / (16 * (p.BMax : ℝ) * p.Bφ') := min_le_left _ _
lemma ηTiny_le_second : p.ηTiny ≤ p.τStop / (48 * p.Bφ' * p.R₀) :=
  (min_le_right _ _).trans (min_le_left _ _)
lemma ηTiny_le_third : p.ηTiny ≤ p.ε / (320 * (p.M : ℝ) * p.Bφ' ^ 2) :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma two_Bφ'_ηTiny_le_R₀ : 2 * p.Bφ' * p.ηTiny ≤ p.R₀ := by
  have h1 := p.ηTiny_le_first
  have hden : 0 < 16 * (p.BMax : ℝ) * p.Bφ' := by
    have := p.pos_BMax; have := p.pos_Bφ'; positivity
  rw [le_div_iff₀ hden] at h1
  have hB : 1 ≤ (p.BMax : ℝ) := p.one_le_BMax
  have h2 : 2 * p.Bφ' * p.ηTiny ≤ p.ηTiny * (16 * (p.BMax : ℝ) * p.Bφ') := by
    have hnn : 0 ≤ p.Bφ' * p.ηTiny := mul_nonneg p.pos_Bφ'.le p.pos_ηTiny.le
    nlinarith
  exact h2.trans h1

lemma two_BMax_εTiny_le : 2 * (p.BMax : ℝ) * p.εTiny ≤ p.R₀ ^ 2 / 2 := by
  unfold εTiny
  have h1 := p.ηTiny_le_first
  have hden : 0 < 16 * (p.BMax : ℝ) * p.Bφ' := by
    have := p.pos_BMax; have := p.pos_Bφ'; positivity
  rw [le_div_iff₀ hden] at h1
  have hmul : (p.ηTiny * (16 * (p.BMax : ℝ) * p.Bφ')) * p.R₀ ≤ p.R₀ * p.R₀ :=
    mul_le_mul_of_nonneg_right h1 p.pos_R₀.le
  linarith

lemma six_Bφ'_R₀_ηTiny_le : 6 * p.Bφ' * p.R₀ * p.ηTiny ≤ p.τStop / 8 := by
  have h2 := p.ηTiny_le_second
  have hden : 0 < 48 * p.Bφ' * p.R₀ := by
    have := p.pos_Bφ'; have := p.pos_R₀; positivity
  rw [le_div_iff₀ hden] at h2
  linarith

lemma eight_Bφ'_sq_ηTiny_le_ν : 8 * p.Bφ' ^ 2 * p.ηTiny ≤ p.ν := by
  unfold ν
  have h3 := p.ηTiny_le_third
  have hden : 0 < 320 * (p.M : ℝ) * p.Bφ' ^ 2 := by
    have := p.pos_M; have := p.pos_Bφ'; positivity
  rw [le_div_iff₀ hden] at h3
  have h40 : 0 < 40 * (p.M : ℝ) := by have := p.pos_M; positivity
  rw [le_div_iff₀ h40]
  linarith

lemma BMax_τStop_div_16_ge :
    1 + Real.log (4 * (p.numStages : ℝ) / p.δ) ≤ (p.BMax : ℝ) * p.τStop / (16 * p.R₀ ^ 2) := by
  have h := Nat.le_ceil ((16 * p.R₀ ^ 2 / p.τStop) * (1 + Real.log (4 * (p.numStages : ℝ) / p.δ)))
  change (16 * p.R₀ ^ 2 / p.τStop) * (1 + Real.log (4 * (p.numStages : ℝ) / p.δ)) ≤ (p.BMax : ℝ) at h
  have hR : 0 < 16 * p.R₀ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos p.pos_R₀)
  rw [le_div_iff₀ hR]
  have hmul := mul_le_mul_of_nonneg_right h p.pos_τStop.le
  have hlhs : 16 * p.R₀ ^ 2 / p.τStop * (1 + Real.log (4 * (p.numStages : ℝ) / p.δ)) * p.τStop =
      (1 + Real.log (4 * (p.numStages : ℝ) / p.δ)) * (16 * p.R₀ ^ 2) := by
    field_simp [p.pos_τStop.ne']
  linarith

lemma LTest_τStop_div_16_ge :
    Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) ≤
      (p.LTest : ℝ) * p.τStop / (16 * p.R₀ ^ 2) := by
  have h := Nat.le_ceil
    ((16 * p.R₀ ^ 2 / p.τStop) * Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ))
  change (16 * p.R₀ ^ 2 / p.τStop) * Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) ≤
    (p.LTest : ℝ) at h
  have hR : 0 < 16 * p.R₀ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos p.pos_R₀)
  rw [le_div_iff₀ hR]
  have hmul := mul_le_mul_of_nonneg_right h p.pos_τStop.le
  have hlhs : 16 * p.R₀ ^ 2 / p.τStop *
        Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) * p.τStop =
      Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) * (16 * p.R₀ ^ 2) := by
    field_simp [p.pos_τStop.ne']
  linarith

lemma LTest_τStop_div_8_ge :
    Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) ≤
      (p.LTest : ℝ) * p.τStop / (8 * p.R₀ ^ 2) := by
  have h := p.LTest_τStop_div_16_ge
  have hpos : 0 ≤ (p.LTest : ℝ) * p.τStop / (16 * p.R₀ ^ 2) := by
    have := p.pos_LTest; have := p.pos_τStop; have := p.pos_R₀; positivity
  have h2 : (p.LTest : ℝ) * p.τStop / (8 * p.R₀ ^ 2) =
      2 * ((p.LTest : ℝ) * p.τStop / (16 * p.R₀ ^ 2)) := by
    ring
  linarith

lemma LTest_γVer_ge :
    Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) ≤ (p.LTest : ℝ) * p.γVer := by
  have h1 := p.LTest_τStop_div_16_ge
  have h2 := p.inv_γVer_le
  have hR : 0 < 16 * p.R₀ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos p.pos_R₀)
  have hle : p.τStop / (16 * p.R₀ ^ 2) ≤ p.γVer := by
    rw [div_le_iff₀ hR]
    have hmul := mul_le_mul_of_nonneg_left h2 p.pos_γVer.le
    rw [mul_one_div_cancel p.pos_γVer.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul p.pos_τStop.le
    have hrhs : p.γVer * (16 * p.R₀ ^ 2 / p.τStop) * p.τStop = p.γVer * (16 * p.R₀ ^ 2) := by
      field_simp [p.pos_τStop.ne']
    linarith
  have h3 : (p.LTest : ℝ) * p.τStop / (16 * p.R₀ ^ 2) ≤ (p.LTest : ℝ) * p.γVer := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hle p.pos_LTest.le
  exact h1.trans h3

-- Closed-form deterministic polynomial budget bounds (Section 3.8)
private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private def polyP1 (p : SPMSCAInput) : ℝ :=
  302 * (p.C₀ * (p.d : ℝ) * p.Bφ' * p.Bstar' * p.ε⁻¹ ^ 2)

private def polyP2 (p : SPMSCAInput) : ℝ :=
  (10 : ℝ) ^ 15 * p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * p.ε⁻¹ ^ 10

private lemma budget_intermediate :
    (p.numStages : ℝ) ≤ p.polyP1 ∧
    (p.BMax : ℝ) ≤ 4 * p.polyP2 * (p.polyP1 + Real.log (1 / p.δ)) ∧
    (p.LTest : ℝ) + 1 ≤ 8 * p.polyP2 * (p.polyP1 + Real.log (1 / p.δ)) ∧
    302 ≤ p.polyP1 ∧
    1 ≤ p.polyP2 := by
  set invε := p.ε⁻¹
  set logδ := Real.log (1 / p.δ)
  have hinvε_gt : 1 < invε := one_lt_inv_iff₀.mpr ⟨p.hε0, p.hε1⟩
  have hinvε_pos : 0 < invε := inv_pos.mpr p.hε0
  have hlogδ_pos : 0 < logδ := Real.log_pos (by rw [one_lt_div p.hδ0]; exact p.hδ1)
  have hC : 1 ≤ p.C₀ := p.hC₀
  have hd : (1 : ℝ) ≤ (p.d : ℝ) := p.one_le_d_real
  have hBφ : 1 ≤ p.Bφ' := p.one_le_Bφ'
  have hBs : 1 ≤ p.Bstar' := p.one_le_Bstar'
  set base := p.C₀ * (p.d : ℝ) * p.Bφ' * p.Bstar' * invε ^ 2
  have hbase_ge : 1 ≤ base := by
    have h1 : 1 ≤ p.C₀ * (p.d : ℝ) := one_le_mul_of_one_le_of_one_le hC hd
    have h2 : 1 ≤ p.C₀ * (p.d : ℝ) * p.Bφ' := one_le_mul_of_one_le_of_one_le h1 hBφ
    have h3 : 1 ≤ p.C₀ * (p.d : ℝ) * p.Bφ' * p.Bstar' := one_le_mul_of_one_le_of_one_le h2 hBs
    have h4 : 1 ≤ invε ^ 2 := one_le_pow₀ hinvε_gt.le
    exact one_le_mul_of_one_le_of_one_le h3 h4
  have hd_le_base : (p.d : ℝ) ≤ base := by
    have h1 : 1 ≤ p.C₀ * p.Bφ' * p.Bstar' * invε ^ 2 := by
      have a1 : 1 ≤ p.C₀ * p.Bφ' := one_le_mul_of_one_le_of_one_le hC hBφ
      have a2 : 1 ≤ p.C₀ * p.Bφ' * p.Bstar' := one_le_mul_of_one_le_of_one_le a1 hBs
      exact one_le_mul_of_one_le_of_one_le a2 (one_le_pow₀ hinvε_gt.le)
    have hmul : (p.d : ℝ) * 1 ≤ (p.d : ℝ) * (p.C₀ * p.Bφ' * p.Bstar' * invε ^ 2) :=
      mul_le_mul_of_nonneg_left h1 p.pos_d.le
    calc (p.d : ℝ) ≤ (p.d : ℝ) * (p.C₀ * p.Bφ' * p.Bstar' * invε ^ 2) := by linarith
      _ = base := by ring
  set P1 : ℝ := 302 * base
  set P2 : ℝ := (10 : ℝ) ^ 15 * p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10
  have hP1_ge : 302 ≤ P1 := by linarith
  have hP1_pos : 0 < P1 := by linarith
  have hP2_ge : 1 ≤ P2 := by
    have hpow : 1 ≤ p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10 := by
      have a1 : 1 ≤ p.C₀ ^ 5 := one_le_pow₀ hC
      have a2 : 1 ≤ (p.d : ℝ) ^ 2 := one_le_pow₀ hd
      have a3 : 1 ≤ p.Bφ' ^ 4 := one_le_pow₀ hBφ
      have a4 : 1 ≤ p.Bstar' ^ 4 := one_le_pow₀ hBs
      have a5 : 1 ≤ invε ^ 10 := one_le_pow₀ hinvε_gt.le
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3) a4) a5
    have h15 : (1 : ℝ) ≤ (10 : ℝ) ^ 15 := by norm_num
    calc (1 : ℝ) ≤ (10 : ℝ) ^ 15 * (p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10) :=
          one_le_mul_of_one_le_of_one_le h15 hpow
      _ = P2 := by ring
  have hP2_pos : 0 < P2 := by linarith
  -- Step 1: M ≤ 301 * base and M + d ≤ P1
  have hM_le : (p.M : ℝ) ≤ 301 * base := by
    have hceil : (p.M : ℝ) < 5 * p.L₀ / (p.ε * p.ΔΛ) + 1 :=
      Nat.ceil_lt_add_one (by have := p.pos_L₀; have := p.hε0; have := p.pos_ΔΛ; positivity)
    rw [p.M_inner_eq] at hceil
    have hdiv : 300 * (p.d : ℝ) * p.Bφ' * p.Bstar' * p.L₀ / p.ε ^ 2 ≤ 300 * base := by
      have heq : 300 * (p.d : ℝ) * p.Bφ' * p.Bstar' * p.L₀ / p.ε ^ 2 =
          300 * p.L₀ * ((p.d : ℝ) * p.Bφ' * p.Bstar' * invε ^ 2) := by
        simp only [invε, div_eq_mul_inv, inv_pow]; ring
      rw [heq]
      have hnn : 0 ≤ (p.d : ℝ) * p.Bφ' * p.Bstar' * invε ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right p.L₀_le_C₀ hnn
      calc 300 * p.L₀ * ((p.d : ℝ) * p.Bφ' * p.Bstar' * invε ^ 2)
          = 300 * (p.L₀ * ((p.d : ℝ) * p.Bφ' * p.Bstar' * invε ^ 2)) := by ring
        _ ≤ 300 * (p.C₀ * ((p.d : ℝ) * p.Bφ' * p.Bstar' * invε ^ 2)) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 300 * base := by ring
    linarith
  have hstages_le : (p.numStages : ℝ) ≤ P1 := by
    unfold numStages
    push_cast
    linarith
  -- Step 2: 16 * R₀^2 / τStop ≤ P2
  have hratio_le : 16 * p.R₀ ^ 2 / p.τStop ≤ P2 := by
    rw [p.sixteen_R₀_sq_div_τStop_eq]
    have hM4 : (p.M : ℝ) ^ 4 ≤ (301 * base) ^ 4 := pow_le_pow_left₀ p.pos_M.le hM_le 4
    have h1 : 102400 * p.C₀ * (p.M : ℝ) ^ 4 / ((p.d : ℝ) ^ 2 * p.ε ^ 2) ≤
        102400 * p.C₀ * (301 * base) ^ 4 / ((p.d : ℝ) ^ 2 * p.ε ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hM4 (by have := p.pos_C₀; positivity)
    have heq : 102400 * p.C₀ * (301 * base) ^ 4 / ((p.d : ℝ) ^ 2 * p.ε ^ 2) =
        (102400 * 301 ^ 4 : ℝ) * p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10 := by
      simp only [base, invε]
      have hd0 : (p.d : ℝ) ≠ 0 := p.pos_d.ne'
      have hε0 : p.ε ≠ 0 := p.hε0.ne'
      field_simp [hd0, hε0]
    rw [heq] at h1
    have hconst : (102400 * 301 ^ 4 : ℝ) ≤ (10 : ℝ) ^ 15 := by norm_num
    have hnn : 0 ≤ p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10 := by positivity
    have h2 : (102400 * 301 ^ 4 : ℝ) *
          (p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10) ≤
        (10 : ℝ) ^ 15 * (p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10) :=
      mul_le_mul_of_nonneg_right hconst hnn
    calc 102400 * p.C₀ * (p.M : ℝ) ^ 4 / ((p.d : ℝ) ^ 2 * p.ε ^ 2)
        ≤ (102400 * 301 ^ 4 : ℝ) * p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10 := h1
      _ = (102400 * 301 ^ 4 : ℝ) * (p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10) := by ring
      _ ≤ (10 : ℝ) ^ 15 * (p.C₀ ^ 5 * (p.d : ℝ) ^ 2 * p.Bφ' ^ 4 * p.Bstar' ^ 4 * invε ^ 10) := h2
      _ = P2 := by ring
  -- Step 3: BMax ≤ 2 * P2 * (2 * P1 + logδ) ≤ 4 * P2 * (P1 + logδ)
  have hlog4_le : 1 + Real.log (4 * (p.numStages : ℝ) / p.δ) ≤ 2 * P1 + logδ := by
    have hsplit : Real.log (4 * (p.numStages : ℝ) / p.δ) =
        Real.log 4 + Real.log (p.numStages : ℝ) + logδ := by
      have h1 : 4 * (p.numStages : ℝ) / p.δ = (4 * (p.numStages : ℝ)) * (1 / p.δ) := by ring
      have h4s : (4 * (p.numStages : ℝ)) ≠ 0 := by have := p.pos_numStages; positivity
      rw [h1, Real.log_mul h4s (one_div_pos.mpr p.hδ0).ne',
        Real.log_mul (by norm_num) p.pos_numStages.ne']
    have hlog4 : Real.log 4 ≤ 4 := log_le_self_of_pos (by norm_num)
    have hlogs : Real.log (p.numStages : ℝ) ≤ (p.numStages : ℝ) :=
      log_le_self_of_pos p.pos_numStages
    rw [hsplit]
    linarith
  have hBMax_le_mid : (p.BMax : ℝ) ≤ 2 * P2 * (2 * P1 + logδ) := by
    have hceil : (p.BMax : ℝ) <
        (16 * p.R₀ ^ 2 / p.τStop) * (1 + Real.log (4 * (p.numStages : ℝ) / p.δ)) + 1 :=
      Nat.ceil_lt_add_one
        (mul_nonneg p.pos_sixteen_R₀_sq_div_τStop.le (by linarith [p.log_four_stages_div_δ_pos]))
    have hprod : (16 * p.R₀ ^ 2 / p.τStop) * (1 + Real.log (4 * (p.numStages : ℝ) / p.δ)) ≤
        P2 * (2 * P1 + logδ) :=
      mul_le_mul hratio_le hlog4_le (by linarith [p.log_four_stages_div_δ_pos]) hP2_pos.le
    have h1_le : 1 ≤ P2 * (2 * P1 + logδ) :=
      one_le_mul_of_one_le_of_one_le hP2_ge (by linarith)
    linarith
  have hBMax_le : (p.BMax : ℝ) ≤ 4 * P2 * (P1 + logδ) := by
    nlinarith [hP2_pos, hlogδ_pos]
  -- Step 4: LTest + 1 ≤ 8 * P2 * (P1 + logδ)
  have hlog24 : Real.log (24 * P1 * P2) ≤ P1 := by
    have hCpos : 0 < p.C₀ := p.pos_C₀
    have hdpos : (0 : ℝ) < (p.d : ℝ) := p.pos_d
    have hBφpos : 0 < p.Bφ' := p.pos_Bφ'
    have hBspos : 0 < p.Bstar' := p.pos_Bstar'
    have hprod_eq : 24 * P1 * P2 =
        (((7248 : ℝ) * (10 : ℝ) ^ 15) * (p.C₀ ^ 6 * (p.d : ℝ) ^ 3)) *
          ((p.Bφ' ^ 5 * p.Bstar' ^ 5) * invε ^ 12) := by
      simp only [P1, P2, base]; ring
    rw [hprod_eq]
    have hlog7248 : Real.log 7248 ≤ 10 := by
      have hlt : (7248 : ℝ) ≤ (8 / 3 : ℝ) ^ 10 := by norm_num
      have hexp : (8 / 3 : ℝ) ^ 10 ≤ Real.exp 10 := by
        calc (8 / 3 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
              pow_le_pow_left₀ (by norm_num) exp_one_bounds.1 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [← Real.log_exp 10]
      exact Real.log_le_log (by norm_num) (hlt.trans hexp)
    have hlog10 : Real.log 10 ≤ 3 := by
      have hlt : (10 : ℝ) ≤ (8 / 3 : ℝ) ^ 3 := by norm_num
      have hexp : (8 / 3 : ℝ) ^ 3 ≤ Real.exp 3 := by
        calc (8 / 3 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
              pow_le_pow_left₀ (by norm_num) exp_one_bounds.1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [← Real.log_exp 3]
      exact Real.log_le_log (by norm_num) (hlt.trans hexp)
    have hlog_expand :
        Real.log ((((7248 : ℝ) * (10 : ℝ) ^ 15) * (p.C₀ ^ 6 * (p.d : ℝ) ^ 3)) *
          ((p.Bφ' ^ 5 * p.Bstar' ^ 5) * invε ^ 12)) =
        Real.log 7248 + 15 * Real.log 10 + 6 * Real.log p.C₀ + 3 * Real.log (p.d : ℝ) +
          5 * Real.log p.Bφ' + 5 * Real.log p.Bstar' + 12 * Real.log invε := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog_expand]
    have hC_base : p.C₀ ≤ base := by
      have h1 : 1 ≤ (p.d : ℝ) * p.Bφ' * p.Bstar' * invε ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hBφ) hBs)
          (one_le_pow₀ hinvε_gt.le)
      calc p.C₀ = p.C₀ * 1 := (mul_one _).symm
        _ ≤ p.C₀ * ((p.d : ℝ) * p.Bφ' * p.Bstar' * invε ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hCpos.le
        _ = base := by ring
    have hBφ_base : p.Bφ' ≤ base := by
      have h1 : 1 ≤ p.C₀ * (p.d : ℝ) * p.Bstar' * invε ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hd) hBs)
          (one_le_pow₀ hinvε_gt.le)
      calc p.Bφ' = p.Bφ' * 1 := (mul_one _).symm
        _ ≤ p.Bφ' * (p.C₀ * (p.d : ℝ) * p.Bstar' * invε ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hBφpos.le
        _ = base := by ring
    have hBs_base : p.Bstar' ≤ base := by
      have h1 : 1 ≤ p.C₀ * (p.d : ℝ) * p.Bφ' * invε ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hd) hBφ)
          (one_le_pow₀ hinvε_gt.le)
      calc p.Bstar' = p.Bstar' * 1 := (mul_one _).symm
        _ ≤ p.Bstar' * (p.C₀ * (p.d : ℝ) * p.Bφ' * invε ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hBspos.le
        _ = base := by ring
    have hinv_base : invε ≤ base := by
      have h1 : 1 ≤ p.C₀ * (p.d : ℝ) * p.Bφ' * p.Bstar' * invε :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hd) hBφ) hBs)
          hinvε_gt.le
      calc invε = invε * 1 := (mul_one _).symm
        _ ≤ invε * (p.C₀ * (p.d : ℝ) * p.Bφ' * p.Bstar' * invε) :=
            mul_le_mul_of_nonneg_left h1 hinvε_pos.le
        _ = base := by ring
    have l1 := (log_le_self_of_pos hCpos).trans hC_base
    have l2 := (log_le_self_of_pos hdpos).trans hd_le_base
    have l3 := (log_le_self_of_pos hBφpos).trans hBφ_base
    have l4 := (log_le_self_of_pos hBspos).trans hBs_base
    have l5 := (log_le_self_of_pos hinvε_pos).trans hinv_base
    linarith
  have hlog12_le : Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) ≤ 4 * (P1 + logδ) := by
    have harg_le : 12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ ≤
        (24 * P1 * P2 * (2 * P1 + logδ)) * (1 / p.δ) := by
      rw [div_eq_mul_inv, one_div]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr p.hδ0.le)
      have hmul := mul_le_mul hstages_le hBMax_le_mid p.pos_BMax.le hP1_pos.le
      linarith
    have hle := Real.log_le_log (by have := p.pos_numStages; have := p.pos_BMax; have := p.hδ0; positivity) harg_le
    rw [Real.log_mul (by positivity) (one_div_pos.mpr p.hδ0).ne',
      Real.log_mul (by positivity) (by positivity)] at hle
    have hlog_mid : Real.log (2 * P1 + logδ) ≤ 2 * P1 + logδ := log_le_self_of_pos (by positivity)
    linarith
  have hLTest_le : (p.LTest : ℝ) + 1 ≤ 8 * P2 * (P1 + logδ) := by
    have hceil : (p.LTest : ℝ) <
        (16 * p.R₀ ^ 2 / p.τStop) * Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) + 1 :=
      Nat.ceil_lt_add_one
        (mul_nonneg p.pos_sixteen_R₀_sq_div_τStop.le p.log_twelve_stages_BMax_div_δ_pos.le)
    have hprod : (16 * p.R₀ ^ 2 / p.τStop) *
          Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ) ≤
        P2 * (4 * (P1 + logδ)) :=
      mul_le_mul hratio_le hlog12_le p.log_twelve_stages_BMax_div_δ_pos.le hP2_pos.le
    have h2_le : 2 ≤ 4 * P2 * (P1 + logδ) := by
      have : 1 ≤ P2 * (P1 + logδ) := one_le_mul_of_one_le_of_one_le hP2_ge (by linarith)
      linarith
    linarith
  exact ⟨hstages_le, hBMax_le, hLTest_le, hP1_ge, hP2_ge⟩

lemma budget_poly_bounds :
    ((2 * p.numStages * p.BMax : ℕ) : ℝ) ≤
      (10 : ℝ) ^ 21 * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * (1 + p.B_φ) ^ 6 * (1 + p.B_star) ^ 6 *
        p.ε ^ (-14 : ℤ) * (1 + Real.log (1 / p.δ)) ∧
    ((p.numStages * p.BMax * (p.LTest + 1) : ℕ) : ℝ) ≤
      (10 : ℝ) ^ 39 * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * (1 + p.B_φ) ^ 11 * (1 + p.B_star) ^ 11 *
        p.ε ^ (-26 : ℤ) * (1 + Real.log (1 / p.δ)) ^ 2 := by
  rcases p.budget_intermediate with ⟨hstages_le, hBMax_le, hLTest_le, hP1_ge, hP2_ge⟩
  set invε := p.ε⁻¹
  set logδ := Real.log (1 / p.δ)
  set P1 := p.polyP1
  set P2 := p.polyP2
  have hlogδ_pos : 0 < logδ := Real.log_pos (by rw [one_lt_div p.hδ0]; exact p.hδ1)
  have hP1_pos : 0 < P1 := by linarith
  have hP2_pos : 0 < P2 := by linarith
  have hP1_plus : P1 + logδ ≤ P1 * (1 + logδ) := by nlinarith
  have hBφ_pow6 : p.Bφ' ^ 6 ≤ (1 + p.B_φ) ^ 6 := pow_le_pow_left₀ p.pos_Bφ'.le p.Bφ'_le_one_add 6
  have hBs_pow6 : p.Bstar' ^ 6 ≤ (1 + p.B_star) ^ 6 :=
    pow_le_pow_left₀ p.pos_Bstar'.le p.Bstar'_le_one_add 6
  have hBφ_pow11 : p.Bφ' ^ 11 ≤ (1 + p.B_φ) ^ 11 :=
    pow_le_pow_left₀ p.pos_Bφ'.le p.Bφ'_le_one_add 11
  have hBs_pow11 : p.Bstar' ^ 11 ≤ (1 + p.B_star) ^ 11 :=
    pow_le_pow_left₀ p.pos_Bstar'.le p.Bstar'_le_one_add 11
  have hz14 : invε ^ 14 = p.ε ^ (-14 : ℤ) := by
    rw [show (-14 : ℤ) = -(14 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  have hz26 : invε ^ 26 = p.ε ^ (-26 : ℤ) := by
    rw [show (-26 : ℤ) = -(26 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_pow]
  have hCpos : 0 < p.C₀ := p.pos_C₀
  have hdpos : (0 : ℝ) < (p.d : ℝ) := p.pos_d
  have hBφpos : 0 < p.Bφ' := p.pos_Bφ'
  have hBspos : 0 < p.Bstar' := p.pos_Bstar'
  constructor
  · push_cast
    have hstep1 : 2 * (p.numStages : ℝ) * (p.BMax : ℝ) ≤ 8 * P1 ^ 2 * P2 * (1 + logδ) := by
      have h1 : (p.numStages : ℝ) * (p.BMax : ℝ) ≤ P1 * (4 * P2 * (P1 + logδ)) :=
        mul_le_mul hstages_le hBMax_le p.pos_BMax.le hP1_pos.le
      have h2 : P1 * (4 * P2 * (P1 + logδ)) ≤ P1 * (4 * P2 * (P1 * (1 + logδ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hP1_pos.le
        exact mul_le_mul_of_nonneg_left hP1_plus (by positivity)
      linarith
    have hstep2 : 8 * P1 ^ 2 * P2 * (1 + logδ) =
        (8 * 302 ^ 2 * (10 : ℝ) ^ 15) * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * p.Bφ' ^ 6 * p.Bstar' ^ 6 *
          invε ^ 14 * (1 + logδ) := by
      simp only [P1, P2, polyP1, polyP2, invε]
      generalize (10 : ℝ) ^ 15 = c15
      ring
    rw [hstep2, hz14] at hstep1
    have hconst : (8 * 302 ^ 2 * (10 : ℝ) ^ 15 : ℝ) ≤ (10 : ℝ) ^ 21 := by
      have h6 : (8 * 302 ^ 2 : ℝ) ≤ (10 : ℝ) ^ 6 := by norm_num
      have h21 : (10 : ℝ) ^ 6 * (10 : ℝ) ^ 15 = (10 : ℝ) ^ 21 := by rw [← pow_add]
      rw [← h21]; exact mul_le_mul_of_nonneg_right h6 (by positivity)
    have hstep3 : (8 * 302 ^ 2 * (10 : ℝ) ^ 15 : ℝ) * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 *
          p.Bφ' ^ 6 * p.Bstar' ^ 6 * p.ε ^ (-14 : ℤ) * (1 + logδ) ≤
        (10 : ℝ) ^ 21 * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * (1 + p.B_φ) ^ 6 * (1 + p.B_star) ^ 6 *
          p.ε ^ (-14 : ℤ) * (1 + logδ) := by
      have hε14 : 0 ≤ p.ε ^ (-14 : ℤ) := by have := p.hε0; positivity
      have hmul1 : (8 * 302 ^ 2 * (10 : ℝ) ^ 15 : ℝ) * p.Bφ' ^ 6 * p.Bstar' ^ 6 ≤
          (10 : ℝ) ^ 21 * (1 + p.B_φ) ^ 6 * (1 + p.B_star) ^ 6 :=
        mul_le_mul (mul_le_mul hconst hBφ_pow6 (by positivity) (by positivity))
          hBs_pow6 (by positivity) (by have := p.hB_φ; positivity)
      have hrest : 0 ≤ p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * p.ε ^ (-14 : ℤ) * (1 + logδ) := by positivity
      have hlhs : (8 * 302 ^ 2 * (10 : ℝ) ^ 15 : ℝ) * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 *
            p.Bφ' ^ 6 * p.Bstar' ^ 6 * p.ε ^ (-14 : ℤ) * (1 + logδ) =
          ((8 * 302 ^ 2 * (10 : ℝ) ^ 15 : ℝ) * p.Bφ' ^ 6 * p.Bstar' ^ 6) *
            (p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * p.ε ^ (-14 : ℤ) * (1 + logδ)) := by
        generalize (8 * 302 ^ 2 * (10 : ℝ) ^ 15 : ℝ) = cA; ring
      have hrhs : ((10 : ℝ) ^ 21 * (1 + p.B_φ) ^ 6 * (1 + p.B_star) ^ 6) *
            (p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * p.ε ^ (-14 : ℤ) * (1 + logδ)) =
          (10 : ℝ) ^ 21 * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * (1 + p.B_φ) ^ 6 * (1 + p.B_star) ^ 6 *
            p.ε ^ (-14 : ℤ) * (1 + logδ) := by
        generalize (10 : ℝ) ^ 21 = cB; ring
      rw [hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_right hmul1 hrest
    exact hstep1.trans hstep3
  · push_cast
    have hsamp1 : (p.numStages : ℝ) * (p.BMax : ℝ) * ((p.LTest : ℝ) + 1) ≤
        32 * P1 ^ 3 * P2 ^ 2 * (1 + logδ) ^ 2 := by
      have h1 : (p.numStages : ℝ) * (p.BMax : ℝ) ≤ P1 * (4 * P2 * (P1 + logδ)) :=
        mul_le_mul hstages_le hBMax_le p.pos_BMax.le hP1_pos.le
      have h2 : (p.numStages : ℝ) * (p.BMax : ℝ) * ((p.LTest : ℝ) + 1) ≤
          (P1 * (4 * P2 * (P1 + logδ))) * (8 * P2 * (P1 + logδ)) :=
        mul_le_mul h1 hLTest_le (by positivity) (by positivity)
      have h3 : (P1 + logδ) ^ 2 ≤ (P1 * (1 + logδ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hP1_plus 2
      calc (p.numStages : ℝ) * (p.BMax : ℝ) * ((p.LTest : ℝ) + 1)
          ≤ (P1 * (4 * P2 * (P1 + logδ))) * (8 * P2 * (P1 + logδ)) := h2
        _ = 32 * P1 * P2 ^ 2 * (P1 + logδ) ^ 2 := by ring
        _ ≤ 32 * P1 * P2 ^ 2 * (P1 * (1 + logδ)) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 32 * P1 ^ 3 * P2 ^ 2 * (1 + logδ) ^ 2 := by ring
    have hsamp2 : 32 * P1 ^ 3 * P2 ^ 2 * (1 + logδ) ^ 2 =
        (32 * 302 ^ 3 * (10 : ℝ) ^ 30) * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * p.Bφ' ^ 11 * p.Bstar' ^ 11 *
          invε ^ 26 * (1 + logδ) ^ 2 := by
      have h30 : ((10 : ℝ) ^ 15) ^ 2 = (10 : ℝ) ^ 30 := by rw [← pow_mul]
      rw [← h30]
      simp only [P1, P2, polyP1, polyP2, invε]
      generalize (10 : ℝ) ^ 15 = c15
      ring
    rw [hsamp2, hz26] at hsamp1
    have hconst : (32 * 302 ^ 3 * (10 : ℝ) ^ 30 : ℝ) ≤ (10 : ℝ) ^ 39 := by
      have h9 : (32 * 302 ^ 3 : ℝ) ≤ (10 : ℝ) ^ 9 := by norm_num
      have h39 : (10 : ℝ) ^ 9 * (10 : ℝ) ^ 30 = (10 : ℝ) ^ 39 := by rw [← pow_add]
      rw [← h39]
      exact mul_le_mul_of_nonneg_right h9 (by positivity)
    have hsamp3 : (32 * 302 ^ 3 * (10 : ℝ) ^ 30 : ℝ) * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 *
          p.Bφ' ^ 11 * p.Bstar' ^ 11 * p.ε ^ (-26 : ℤ) * (1 + logδ) ^ 2 ≤
        (10 : ℝ) ^ 39 * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * (1 + p.B_φ) ^ 11 * (1 + p.B_star) ^ 11 *
          p.ε ^ (-26 : ℤ) * (1 + logδ) ^ 2 := by
      have hε26 : 0 ≤ p.ε ^ (-26 : ℤ) := by have := p.hε0; positivity
      have hmul1 : (32 * 302 ^ 3 * (10 : ℝ) ^ 30 : ℝ) * p.Bφ' ^ 11 * p.Bstar' ^ 11 ≤
          (10 : ℝ) ^ 39 * (1 + p.B_φ) ^ 11 * (1 + p.B_star) ^ 11 :=
        mul_le_mul (mul_le_mul hconst hBφ_pow11 (by positivity) (by positivity))
          hBs_pow11 (by positivity) (by have := p.hB_φ; positivity)
      have hrest : 0 ≤ p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * p.ε ^ (-26 : ℤ) * (1 + logδ) ^ 2 := by positivity
      have hlhs : (32 * 302 ^ 3 * (10 : ℝ) ^ 30 : ℝ) * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 *
            p.Bφ' ^ 11 * p.Bstar' ^ 11 * p.ε ^ (-26 : ℤ) * (1 + logδ) ^ 2 =
          ((32 * 302 ^ 3 * (10 : ℝ) ^ 30 : ℝ) * p.Bφ' ^ 11 * p.Bstar' ^ 11) *
            (p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * p.ε ^ (-26 : ℤ) * (1 + logδ) ^ 2) := by
        generalize (32 * 302 ^ 3 * (10 : ℝ) ^ 30 : ℝ) = cA; ring
      have hrhs : ((10 : ℝ) ^ 39 * (1 + p.B_φ) ^ 11 * (1 + p.B_star) ^ 11) *
            (p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * p.ε ^ (-26 : ℤ) * (1 + logδ) ^ 2) =
          (10 : ℝ) ^ 39 * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * (1 + p.B_φ) ^ 11 * (1 + p.B_star) ^ 11 *
            p.ε ^ (-26 : ℤ) * (1 + logδ) ^ 2 := by
        generalize (10 : ℝ) ^ 39 = cB; ring
      rw [hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_right hmul1 hrest
    exact hsamp1.trans hsamp3

end SPMSCAInput

-- Section 7: Potential Functions, Allowed Clipped Update Rule, and SPMSCA State Machine

def ValidClippedStep {X Y : Type*} [Fintype Y] [Nonempty Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_cur θ_next : Vec d)
    {m : ℕ} (batch : Fin m → X × Y × ℝ)
    (τ_minus τ_plus η : ℝ) : Prop :=
  1 ≤ m ∧
  0 < τ_minus ∧ τ_minus < 1 ∧ 0 < τ_plus ∧
  0 < η ∧
  ∃ g : Vec d,
    HasFDerivAt (clippedBatchObj φ θ_cur τ_minus τ_plus batch) (innerSL ℝ g) θ_cur ∧
    θ_next = θ_cur + η • g

def potential {d : ℕ} (θ_target θ : Vec d) : ℝ :=
  (1 / 2 : ℝ) * ‖θ - θ_target‖ ^ 2

def sTilde {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (θ_target θ : Vec d) (x : X) (y : Y) : ℝ :=
  inner ℝ (φ x y - meanFeature φ θ x) (θ_target - θ)

def hDropVal (rMin Bφ' r sVal : ℝ) : ℝ :=
  if rMin ≤ r then (max 0 sVal) ^ 2 / (8 * Bφ' ^ 2) else 0

def hDrop {X Y : Type*} [Fintype Y] (p : SPMSCAInput)
    (φ : X → Y → Vec p.d) (θ_star θ_target θ : Vec p.d) (x : X) (y : Y) : ℝ :=
  hDropVal p.rMin p.Bφ' (reward φ θ_star x y) (sTilde φ θ_target θ x y)

def EDrop {X Y : Type*} [MeasurableSpace X] [Fintype Y] (p : SPMSCAInput)
    (μ : Measure X) (φ : X → Y → Vec p.d) (θ_star θ_target θ : Vec p.d) : ℝ :=
  ∫ x, ∑ y : Y, softmaxPolicy φ θ x y * hDrop p φ θ_star θ_target θ x y ∂μ

def empiricalDrop {X Y : Type*} [Fintype Y] (p : SPMSCAInput)
    (φ : X → Y → Vec p.d) (θ_target θ : Vec p.d)
    (batch : Fin p.LTest → X × Y × ℝ) : ℝ :=
  (p.LTest : ℝ)⁻¹ * ∑ i : Fin p.LTest,
    hDropVal p.rMin p.Bφ' (batch i).2.2 (sTilde φ θ_target θ (batch i).1 (batch i).2.1)

-- Zero-oracle SPMSCA algorithm state (contains no reference to θ_star or μ)
structure SPMSCAState (p : SPMSCAInput) where
  θ : Vec p.d
  subspace : SubspaceState p.d
  u : ℕ
  stageActive : Bool
  stageInterrupted : Bool
  stageAccepted : Bool
  θ_stage_start : Vec p.d
  subspace_stage : SubspaceState p.d
  θ_target : Vec p.d
  stageRounds : ℕ
  totalSteps : ℕ
  totalSamples : ℕ
  stagesDone : ℕ
  stageStartTheta : Fin p.numStages → Vec p.d
  stageEndTheta : Fin p.numStages → Vec p.d
  stageAcceptPreTheta : Fin p.numStages → Vec p.d
  stageSubspace : Fin p.numStages → SubspaceState p.d
  stageReached : Fin p.numStages → Bool
  stageUninterrupted : Fin p.numStages → Bool
  stageInterruptedFlag : Fin p.numStages → Bool
  stageAcceptedFlag : Fin p.numStages → Bool

namespace SPMSCAState

def init (p : SPMSCAInput) (θ₀ : Vec p.d) : SPMSCAState p :=
  { θ := θ₀
    subspace := SubspaceState.empty p.d
    u := 0
    stageActive := false
    stageInterrupted := false
    stageAccepted := false
    θ_stage_start := θ₀
    subspace_stage := SubspaceState.empty p.d
    θ_target := θ₀
    stageRounds := 0
    totalSteps := 0
    totalSamples := 0
    stagesDone := 0
    stageStartTheta := fun _ => θ₀
    stageEndTheta := fun _ => θ₀
    stageAcceptPreTheta := fun _ => θ₀
    stageSubspace := fun _ => SubspaceState.empty p.d
    stageReached := fun _ => false
    stageUninterrupted := fun _ => false
    stageInterruptedFlag := fun _ => false
    stageAcceptedFlag := fun _ => false }

def startStageIfNeeded (p : SPMSCAInput) (j : Fin p.numStages) (b : Fin p.BMax)
    (st : SPMSCAState p) : SPMSCAState p :=
  if b.1 = 0 then
    if st.u < p.M then
      let θ_tgt := st.θ + p.ΔΛ • st.subspace.thetaHat
      { st with
        stageActive := true
        stageInterrupted := false
        stageAccepted := false
        θ_stage_start := st.θ
        subspace_stage := st.subspace
        θ_target := θ_tgt
        stageRounds := 0
        stageStartTheta := Function.update st.stageStartTheta j st.θ
        stageSubspace := Function.update st.stageSubspace j st.subspace
        stageReached := Function.update st.stageReached j true }
    else
      { st with
        stageActive := false
        stageInterrupted := false
        stageAccepted := false }
  else
    st

def freezeStep (p : SPMSCAInput) {X Y : Type*} [Fintype Y]
    (φ : X → Y → Vec p.d) (j : Fin p.numStages) (b : Fin p.BMax)
    (st₀ : SPMSCAState p) (batch : Fin p.LTest → X × Y × ℝ) : SPMSCAState p :=
  let st := startStageIfNeeded p j b st₀
  if !st.stageActive then
    st
  else
    let g := unclippedBatchGrad φ st.θ batch
    let θ' := st.θ + p.ηTiny • g
    let Ehat := empiricalDrop p φ st.θ_target st.θ batch
    let ext := st.subspace.extendBatch (fun i => (φ (batch i).1 (batch i).2.1, (batch i).2.2))
    if ext.2 then
      { st with
        θ := θ'
        subspace := ext.1
        stageActive := false
        stageInterrupted := true
        stageRounds := st.stageRounds + 1
        totalSteps := st.totalSteps + 1
        totalSamples := st.totalSamples + p.LTest
        stagesDone := j.1 + 1
        stageEndTheta := Function.update st.stageEndTheta j θ'
        stageInterruptedFlag := Function.update st.stageInterruptedFlag j true }
    else if Ehat ≤ p.τStop / 2 then
      { st with
        θ := θ'
        u := st.u + 1
        stageActive := false
        stageAccepted := true
        stageRounds := st.stageRounds + 1
        totalSteps := st.totalSteps + 1
        totalSamples := st.totalSamples + p.LTest
        stagesDone := j.1 + 1
        stageAcceptPreTheta := Function.update st.stageAcceptPreTheta j st.θ
        stageEndTheta := Function.update st.stageEndTheta j θ'
        stageUninterrupted := Function.update st.stageUninterrupted j true
        stageAcceptedFlag := Function.update st.stageAcceptedFlag j true }
    else
      { st with
        θ := θ'
        stageRounds := st.stageRounds + 1
        totalSteps := st.totalSteps + 1
        totalSamples := st.totalSamples + p.LTest }

def updateStepSize (p : SPMSCAInput) {X Y : Type*} [Fintype Y]
    (φ : X → Y → Vec p.d) (st : SPMSCAState p) (sample : X × Y × ℝ) : ℝ :=
  if st.subspace_stage.notInSpan (φ sample.1 sample.2.1) then
    p.ηTiny
  else
    let sVal := sTilde φ st.θ_target st.θ sample.1 sample.2.1
    if p.rMin ≤ sample.2.2 ∧ 0 < sVal then
      sVal / (4 * p.Bφ' ^ 2 * sample.2.2)
    else
      p.ηTiny

def updateStep (p : SPMSCAInput) {X Y : Type*} [Fintype Y]
    (φ : X → Y → Vec p.d) (j : Fin p.numStages) (b : Fin p.BMax)
    (st : SPMSCAState p) (sample : X × Y × ℝ) : SPMSCAState p :=
  if !st.stageActive then
    st
  else
    let ψ := φ sample.1 sample.2.1 - meanFeature φ st.θ sample.1
    let g := sample.2.2 • ψ
    let η := updateStepSize p φ st sample
    let θ' := st.θ + η • g
    if st.subspace_stage.notInSpan (φ sample.1 sample.2.1) then
      let sub' := st.subspace.extend (φ sample.1 sample.2.1) sample.2.2
      { st with
        θ := θ'
        subspace := sub'
        stageActive := false
        stageInterrupted := true
        stageRounds := st.stageRounds + 1
        totalSteps := st.totalSteps + 1
        totalSamples := st.totalSamples + 1
        stagesDone := j.1 + 1
        stageEndTheta := Function.update st.stageEndTheta j θ'
        stageInterruptedFlag := Function.update st.stageInterruptedFlag j true }
    else if b.1 + 1 = p.BMax then
      { st with
        θ := θ'
        u := st.u + 1
        stageActive := false
        stageRounds := st.stageRounds + 1
        totalSteps := st.totalSteps + 1
        totalSamples := st.totalSamples + 1
        stagesDone := j.1 + 1
        stageEndTheta := Function.update st.stageEndTheta j θ'
        stageUninterrupted := Function.update st.stageUninterrupted j true }
    else
      { st with
        θ := θ'
        stageRounds := st.stageRounds + 1
        totalSteps := st.totalSteps + 1
        totalSamples := st.totalSamples + 1 }

lemma updateStepSize_pos (p : SPMSCAInput) {X Y : Type*} [Fintype Y]
    (φ : X → Y → Vec p.d) (st : SPMSCAState p) (sample : X × Y × ℝ) :
    0 < updateStepSize p φ st sample := by
  unfold updateStepSize
  by_cases h1 : st.subspace_stage.notInSpan (φ sample.1 sample.2.1) = true
  · simp [h1, p.pos_ηTiny]
  · simp only [h1]
    by_cases h2 : p.rMin ≤ sample.2.2 ∧ 0 < sTilde φ st.θ_target st.θ sample.1 sample.2.1
    · simp only [h2, and_self, ↓reduceIte]
      have hr : 0 < sample.2.2 := lt_of_lt_of_le p.pos_rMin h2.1
      have hb : 0 < p.Bφ' := p.pos_Bφ'
      exact div_pos h2.2 (by positivity)
    · simp [h2, p.pos_ηTiny]

-- Exact literal compliance of every active freeze-test round with ValidClippedStep
lemma freezeStep_validClippedStep (p : SPMSCAInput) {X Y : Type*} [Fintype Y] [Nonempty Y]
    (φ : X → Y → Vec p.d) (j : Fin p.numStages) (b : Fin p.BMax)
    (st₀ : SPMSCAState p) (batch : Fin p.LTest → X × Y × ℝ)
    (hact : (startStageIfNeeded p j b st₀).stageActive = true) :
    ValidClippedStep φ (startStageIfNeeded p j b st₀).θ
      (freezeStep p φ j b st₀ batch).θ batch (1 / 2) (1 / 2) p.ηTiny := by
  set st := startStageIfNeeded p j b st₀
  have hθ_next : (freezeStep p φ j b st₀ batch).θ =
      st.θ + p.ηTiny • unclippedBatchGrad φ st.θ batch := by
    unfold freezeStep
    change (if !st.stageActive then st else _).θ = _
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  refine ⟨p.pos_LTest_nat, by norm_num, by norm_num, by norm_num, p.pos_ηTiny,
    unclippedBatchGrad φ st.θ batch,
    hasFDerivAt_clippedBatchObj φ st.θ (by norm_num) (by norm_num) batch, hθ_next⟩

-- Exact literal compliance of every active single-sample update round with ValidClippedStep
lemma updateStep_validClippedStep (p : SPMSCAInput) {X Y : Type*} [Fintype Y] [Nonempty Y]
    (φ : X → Y → Vec p.d) (j : Fin p.numStages) (b : Fin p.BMax)
    (st : SPMSCAState p) (sample : X × Y × ℝ) (hact : st.stageActive = true) :
    ValidClippedStep φ st.θ (updateStep p φ j b st sample).θ
      (fun _ : Fin 1 => sample) (1 / 2) (1 / 2) (updateStepSize p φ st sample) := by
  have hgrad : unclippedBatchGrad φ st.θ (fun _ : Fin 1 => sample) =
      sample.2.2 • (φ sample.1 sample.2.1 - meanFeature φ st.θ sample.1) := by
    simp [unclippedBatchGrad]
  have hθ_next : (updateStep p φ j b st sample).θ =
      st.θ + updateStepSize p φ st sample •
        unclippedBatchGrad φ st.θ (fun _ : Fin 1 => sample) := by
    unfold updateStep
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgrad]
    split_ifs <;> rfl
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, updateStepSize_pos p φ st sample,
    unclippedBatchGrad φ st.θ (fun _ : Fin 1 => sample),
    hasFDerivAt_clippedBatchObj φ st.θ (by norm_num) (by norm_num) _, hθ_next⟩

end SPMSCAState

-- Section 8: Lemma 4 — Potential Descent, Within-Stage Invariant, and Stability of E_j

lemma potential_nonneg {d : ℕ} (θ_target θ : Vec d) : 0 ≤ potential θ_target θ := by
  unfold potential; positivity

lemma norm_sub_le_sqrt_two_mul_R₀_of_potential_le {d : ℕ} {θ_target θ : Vec d} {R₀ : ℝ}
    (hR : 0 ≤ R₀) (hΦ : potential θ_target θ ≤ R₀ ^ 2) :
    ‖θ - θ_target‖ ≤ Real.sqrt 2 * R₀ := by
  unfold potential at hΦ
  have hsq : ‖θ - θ_target‖ ^ 2 ≤ (Real.sqrt 2 * R₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [norm_nonneg (θ - θ_target), mul_nonneg (Real.sqrt_nonneg 2) hR]

lemma norm_sub_start_le_three_R₀ {d : ℕ} {θ_start θ_target θ : Vec d} {R₀ : ℝ}
    (hR : 0 ≤ R₀) (htgt : ‖θ_target - θ_start‖ ≤ R₀)
    (hΦ : potential θ_target θ ≤ R₀ ^ 2) :
    ‖θ - θ_start‖ ≤ 3 * R₀ := by
  have h1 := norm_sub_le_sqrt_two_mul_R₀_of_potential_le hR hΦ
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  calc ‖θ - θ_start‖
      = ‖(θ - θ_target) + (θ_target - θ_start)‖ := by abel_nf
    _ ≤ ‖θ - θ_target‖ + ‖θ_target - θ_start‖ := norm_add_le _ _
    _ ≤ Real.sqrt 2 * R₀ + R₀ := add_le_add h1 htgt
    _ ≤ 2 * R₀ + R₀ := by nlinarith
    _ = 3 * R₀ := by ring

-- Lemma 4(1) Step A: Tiny-step potential drift bound
lemma potential_tiny_step_le (p : SPMSCAInput) {θ_target θ g : Vec p.d}
    (hΦ : potential θ_target θ ≤ p.R₀ ^ 2) (hg : ‖g‖ ≤ 2 * p.Bφ') :
    potential θ_target (θ + p.ηTiny • g) ≤ potential θ_target θ + p.εTiny := by
  have hdist : ‖θ - θ_target‖ ≤ Real.sqrt 2 * p.R₀ :=
    norm_sub_le_sqrt_two_mul_R₀_of_potential_le p.pos_R₀.le hΦ
  have hexp : potential θ_target (θ + p.ηTiny • g) - potential θ_target θ =
      p.ηTiny * inner ℝ (θ - θ_target) g + (1 / 2 : ℝ) * p.ηTiny ^ 2 * ‖g‖ ^ 2 := by
    unfold potential
    have hsplit : θ + p.ηTiny • g - θ_target = (θ - θ_target) + p.ηTiny • g := by abel
    rw [hsplit, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg p.pos_ηTiny.le]
    ring
  have hlin : p.ηTiny * inner ℝ (θ - θ_target) g ≤
      2 * Real.sqrt 2 * p.Bφ' * p.R₀ * p.ηTiny := by
    have hcs : inner ℝ (θ - θ_target) g ≤ ‖θ - θ_target‖ * ‖g‖ := real_inner_le_norm _ _
    have hmul : ‖θ - θ_target‖ * ‖g‖ ≤ (Real.sqrt 2 * p.R₀) * (2 * p.Bφ') :=
      mul_le_mul hdist hg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) p.pos_R₀.le)
    nlinarith [p.pos_ηTiny]
  have hquad : (1 / 2 : ℝ) * p.ηTiny ^ 2 * ‖g‖ ^ 2 ≤ p.Bφ' * p.R₀ * p.ηTiny := by
    have hg2 : ‖g‖ ^ 2 ≤ (2 * p.Bφ') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
    have h1 : (1 / 2 : ℝ) * p.ηTiny ^ 2 * ‖g‖ ^ 2 ≤ 2 * p.Bφ' ^ 2 * p.ηTiny ^ 2 := by
      nlinarith [sq_nonneg p.ηTiny]
    have h2 : 2 * p.Bφ' * p.ηTiny ≤ p.R₀ := p.two_Bφ'_ηTiny_le_R₀
    have h3 : 2 * p.Bφ' ^ 2 * p.ηTiny ^ 2 = (p.Bφ' * p.ηTiny) * (2 * p.Bφ' * p.ηTiny) := by ring
    have h4 : (p.Bφ' * p.ηTiny) * (2 * p.Bφ' * p.ηTiny) ≤ (p.Bφ' * p.ηTiny) * p.R₀ :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg p.pos_Bφ'.le p.pos_ηTiny.le)
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hcoeff : (2 * Real.sqrt 2 + 1) * (p.Bφ' * p.R₀ * p.ηTiny) ≤ p.εTiny := by
    unfold SPMSCAInput.εTiny
    have hnn : 0 ≤ p.Bφ' * p.R₀ * p.ηTiny := by
      have := p.pos_Bφ'; have := p.pos_R₀; have := p.pos_ηTiny; positivity
    nlinarith
  linarith

-- Lemma 4(1) Step B: Active single-sample potential descent
lemma potential_active_step_le (p : SPMSCAInput) {X Y : Type*} [Fintype Y] [Nonempty Y]
    {φ : X → Y → Vec p.d} (hφ : ∀ x y, ‖φ x y‖ ≤ p.Bφ')
    {θ_target θ : Vec p.d} {x : X} {y : Y} {r : ℝ}
    (hr : p.rMin ≤ r) (hs : 0 < sTilde φ θ_target θ x y) :
    let ψ := φ x y - meanFeature φ θ x
    let η := sTilde φ θ_target θ x y / (4 * p.Bφ' ^ 2 * r)
    potential θ_target (θ + η • (r • ψ)) ≤
      potential θ_target θ - hDropVal p.rMin p.Bφ' r (sTilde φ θ_target θ x y) := by
  intro ψ η
  have hr_pos : 0 < r := lt_of_lt_of_le p.pos_rMin hr
  have hstep : η • (r • ψ) = (sTilde φ θ_target θ x y / (4 * p.Bφ' ^ 2)) • ψ := by
    rw [smul_smul]
    congr 1
    dsimp only [η]
    field_simp [hr_pos.ne', p.pos_Bφ'.ne']
  have hψ_norm : ‖ψ‖ ≤ 2 * p.Bφ' := by
    have hmean : ‖meanFeature φ θ x‖ ≤ p.Bφ' := by
      calc ‖meanFeature φ θ x‖
          ≤ ∑ y' : Y, ‖softmaxPolicy φ θ x y' • φ x y'‖ := norm_sum_le _ _
        _ = ∑ y' : Y, softmaxPolicy φ θ x y' * ‖φ x y'‖ := by
            refine Finset.sum_congr rfl (fun y' _ => by
              rw [norm_smul, Real.norm_of_nonneg (softmaxPolicy_nonneg φ θ x y')])
        _ ≤ ∑ y' : Y, softmaxPolicy φ θ x y' * p.Bφ' :=
            Finset.sum_le_sum (fun y' _ =>
              mul_le_mul_of_nonneg_left (hφ x y') (softmaxPolicy_nonneg φ θ x y'))
        _ = p.Bφ' := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
    calc ‖φ x y - meanFeature φ θ x‖
        ≤ ‖φ x y‖ + ‖meanFeature φ θ x‖ := norm_sub_le _ _
      _ ≤ p.Bφ' + p.Bφ' := add_le_add (hφ x y) hmean
      _ = 2 * p.Bφ' := by ring
  set s := sTilde φ θ_target θ x y
  have hinner : inner ℝ (θ - θ_target) ψ = -s := by
    have : θ - θ_target = -(θ_target - θ) := by abel
    rw [this, inner_neg_left, real_inner_comm]
    rfl
  have hexp : potential θ_target (θ + η • (r • ψ)) - potential θ_target θ =
      -(s ^ 2 / (4 * p.Bφ' ^ 2)) + s ^ 2 * ‖ψ‖ ^ 2 / (32 * p.Bφ' ^ 4) := by
    rw [hstep]
    unfold potential
    have hsplit : θ + (s / (4 * p.Bφ' ^ 2)) • ψ - θ_target =
        (θ - θ_target) + (s / (4 * p.Bφ' ^ 2)) • ψ := by abel
    rw [hsplit, norm_add_sq_real, inner_smul_right, hinner, norm_smul,
      Real.norm_of_nonneg (div_nonneg hs.le (by have := p.pos_Bφ'; positivity))]
    ring
  have hψ2 : ‖ψ‖ ^ 2 ≤ 4 * p.Bφ' ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hψ_norm 2
    linarith
  have hquad : s ^ 2 * ‖ψ‖ ^ 2 / (32 * p.Bφ' ^ 4) ≤ s ^ 2 / (8 * p.Bφ' ^ 2) := by
    have h1 : s ^ 2 * ‖ψ‖ ^ 2 ≤ s ^ 2 * (4 * p.Bφ' ^ 2) :=
      mul_le_mul_of_nonneg_left hψ2 (sq_nonneg s)
    have h2 : s ^ 2 * (4 * p.Bφ' ^ 2) / (32 * p.Bφ' ^ 4) = s ^ 2 / (8 * p.Bφ' ^ 2) := by
      field_simp [p.pos_Bφ'.ne']; ring
    calc s ^ 2 * ‖ψ‖ ^ 2 / (32 * p.Bφ' ^ 4)
        ≤ s ^ 2 * (4 * p.Bφ' ^ 2) / (32 * p.Bφ' ^ 4) :=
          div_le_div_of_nonneg_right h1 (by have := p.pos_Bφ'; positivity)
      _ = s ^ 2 / (8 * p.Bφ' ^ 2) := h2
  have hhdrop : hDropVal p.rMin p.Bφ' r s = s ^ 2 / (8 * p.Bφ' ^ 2) := by
    unfold hDropVal
    rw [if_pos hr, max_eq_right hs.le]
  have hhalf : s ^ 2 / (4 * p.Bφ' ^ 2) = 2 * (s ^ 2 / (8 * p.Bφ' ^ 2)) := by ring
  rw [hhdrop]
  linarith

-- Lemma 4(2): Bounds 0 ≤ hDrop ≤ R₀^2 and 0 ≤ EDrop ≤ R₀^2
lemma abs_sTilde_le (p : SPMSCAInput) {X Y : Type*} [Fintype Y] [Nonempty Y]
    {φ : X → Y → Vec p.d} (hφ : ∀ x y, ‖φ x y‖ ≤ p.Bφ')
    {θ_target θ : Vec p.d} (hdist : ‖θ - θ_target‖ ≤ Real.sqrt 2 * p.R₀)
    (x : X) (y : Y) :
    |sTilde φ θ_target θ x y| ≤ 2 * Real.sqrt 2 * p.Bφ' * p.R₀ := by
  have hmean : ‖meanFeature φ θ x‖ ≤ p.Bφ' := by
    calc ‖meanFeature φ θ x‖
        ≤ ∑ y' : Y, ‖softmaxPolicy φ θ x y' • φ x y'‖ := norm_sum_le _ _
      _ = ∑ y' : Y, softmaxPolicy φ θ x y' * ‖φ x y'‖ := by
          refine Finset.sum_congr rfl (fun y' _ => by
            rw [norm_smul, Real.norm_of_nonneg (softmaxPolicy_nonneg φ θ x y')])
      _ ≤ ∑ y' : Y, softmaxPolicy φ θ x y' * p.Bφ' :=
          Finset.sum_le_sum (fun y' _ =>
            mul_le_mul_of_nonneg_left (hφ x y') (softmaxPolicy_nonneg φ θ x y'))
      _ = p.Bφ' := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
  have hψ : ‖φ x y - meanFeature φ θ x‖ ≤ 2 * p.Bφ' := by
    calc ‖φ x y - meanFeature φ θ x‖
        ≤ ‖φ x y‖ + ‖meanFeature φ θ x‖ := norm_sub_le _ _
      _ ≤ p.Bφ' + p.Bφ' := add_le_add (hφ x y) hmean
      _ = 2 * p.Bφ' := by ring
  unfold sTilde
  calc |inner ℝ (φ x y - meanFeature φ θ x) (θ_target - θ)|
      ≤ ‖φ x y - meanFeature φ θ x‖ * ‖θ_target - θ‖ := abs_real_inner_le_norm _ _
    _ = ‖φ x y - meanFeature φ θ x‖ * ‖θ - θ_target‖ := by rw [norm_sub_rev θ_target θ]
    _ ≤ (2 * p.Bφ') * (Real.sqrt 2 * p.R₀) :=
        mul_le_mul hψ hdist (norm_nonneg _) (by have := p.pos_Bφ'; positivity)
    _ = 2 * Real.sqrt 2 * p.Bφ' * p.R₀ := by ring

lemma hDropVal_nonneg (rMin Bφ' r sVal : ℝ) : 0 ≤ hDropVal rMin Bφ' r sVal := by
  unfold hDropVal
  split_ifs
  · positivity
  · exact le_rfl

lemma hDrop_nonneg (p : SPMSCAInput) {X Y : Type*} [Fintype Y]
    (φ : X → Y → Vec p.d) (θ_star θ_target θ : Vec p.d) (x : X) (y : Y) :
    0 ≤ hDrop p φ θ_star θ_target θ x y :=
  hDropVal_nonneg _ _ _ _

lemma hDrop_le_R₀_sq (p : SPMSCAInput) {X Y : Type*} [Fintype Y] [Nonempty Y]
    {φ : X → Y → Vec p.d} (hφ : ∀ x y, ‖φ x y‖ ≤ p.Bφ')
    (θ_star : Vec p.d) {θ_target θ : Vec p.d}
    (hdist : ‖θ - θ_target‖ ≤ Real.sqrt 2 * p.R₀) (x : X) (y : Y) :
    hDrop p φ θ_star θ_target θ x y ≤ p.R₀ ^ 2 := by
  unfold hDrop hDropVal
  split_ifs
  · have habs := abs_sTilde_le p hφ hdist x y
    have hmax : max 0 (sTilde φ θ_target θ x y) ≤ 2 * Real.sqrt 2 * p.Bφ' * p.R₀ :=
      max_le (by have := p.pos_Bφ'; have := p.pos_R₀; positivity) (le_trans (le_abs_self _) habs)
    have hsq : (max 0 (sTilde φ θ_target θ x y)) ^ 2 ≤ (2 * Real.sqrt 2 * p.Bφ' * p.R₀) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hmax 2
    have hcalc : (2 * Real.sqrt 2 * p.Bφ' * p.R₀) ^ 2 / (8 * p.Bφ' ^ 2) = p.R₀ ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (2 * Real.sqrt 2 * p.Bφ' * p.R₀) ^ 2 / (8 * p.Bφ' ^ 2)
          = (4 * (Real.sqrt 2) ^ 2 * p.Bφ' ^ 2 * p.R₀ ^ 2) / (8 * p.Bφ' ^ 2) := by ring
        _ = (4 * 2 * p.Bφ' ^ 2 * p.R₀ ^ 2) / (8 * p.Bφ' ^ 2) := by rw [h2]
        _ = p.R₀ ^ 2 := by field_simp [p.pos_Bφ'.ne']; ring
    calc (max 0 (sTilde φ θ_target θ x y)) ^ 2 / (8 * p.Bφ' ^ 2)
        ≤ (2 * Real.sqrt 2 * p.Bφ' * p.R₀) ^ 2 / (8 * p.Bφ' ^ 2) :=
          div_le_div_of_nonneg_right hsq (by have := p.pos_Bφ'; positivity)
      _ = p.R₀ ^ 2 := hcalc
  · exact sq_nonneg _

lemma EDrop_nonneg {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] (p : SPMSCAInput)
    (μ : Measure X) (φ : X → Y → Vec p.d) (θ_star θ_target θ : Vec p.d) :
    0 ≤ EDrop p μ φ θ_star θ_target θ := by
  unfold EDrop
  exact integral_nonneg (fun x => Finset.sum_nonneg (fun y _ =>
    mul_nonneg (softmaxPolicy_nonneg φ θ x y) (hDrop_nonneg p φ θ_star θ_target θ x y)))

lemma integrable_sum_hDrop {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d)
    (hBφ : I.B_φ = p.B_φ) (θ_target θ : Vec p.d)
    (hdist : ‖θ - θ_target‖ ≤ Real.sqrt 2 * p.R₀) :
    Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ θ x y *
      hDrop p I.φ I.θ_star θ_target θ x y) I.μ := by
  have hφ : ∀ x y, ‖I.φ x y‖ ≤ p.Bφ' := fun x y => by
    have : I.Bφ' = p.Bφ' := by simp [BanditInstance.Bφ', SPMSCAInput.Bφ', hBφ]
    rw [← this]; exact I.norm_φ_le_Bφ' x y
  have hmeas_mean : Measurable (fun x => meanFeature I.φ θ x) := by
    unfold meanFeature
    refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
    exact (I.measurable_softmaxPolicy θ y).smul (I.hφ_meas y)
  have hmeas_h : ∀ y : Y, Measurable (fun x => hDrop p I.φ I.θ_star θ_target θ x y) := fun y => by
    unfold hDrop hDropVal sTilde
    refine Measurable.ite (measurableSet_le measurable_const (I.measurable_reward y)) ?_ measurable_const
    have hs : Measurable (fun x => inner ℝ (I.φ x y - meanFeature I.φ θ x) (θ_target - θ)) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.comp
        ((I.hφ_meas y).sub hmeas_mean)
    exact ((measurable_const.max hs).pow_const 2).div_const _
  have hmeas : Measurable (fun x => ∑ y : Y, softmaxPolicy I.φ θ x y *
      hDrop p I.φ I.θ_star θ_target θ x y) :=
    Finset.measurable_sum Finset.univ (fun y _ => (I.measurable_softmaxPolicy θ y).mul (hmeas_h y))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (p.R₀ ^ 2)
    (Filter.Eventually.of_forall (fun x => ?_))
  have hnn : 0 ≤ ∑ y : Y, softmaxPolicy I.φ θ x y * hDrop p I.φ I.θ_star θ_target θ x y :=
    Finset.sum_nonneg (fun y _ =>
      mul_nonneg (softmaxPolicy_nonneg I.φ θ x y) (hDrop_nonneg p I.φ I.θ_star θ_target θ x y))
  rw [Real.norm_of_nonneg hnn]
  calc ∑ y : Y, softmaxPolicy I.φ θ x y * hDrop p I.φ I.θ_star θ_target θ x y
      ≤ ∑ y : Y, softmaxPolicy I.φ θ x y * p.R₀ ^ 2 :=
        Finset.sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (hDrop_le_R₀_sq p hφ I.θ_star hdist x y)
            (softmaxPolicy_nonneg I.φ θ x y))
    _ = p.R₀ ^ 2 := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]

lemma EDrop_le_R₀_sq {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d)
    (hBφ : I.B_φ = p.B_φ) (θ_target θ : Vec p.d)
    (hdist : ‖θ - θ_target‖ ≤ Real.sqrt 2 * p.R₀) :
    EDrop p I.μ I.φ I.θ_star θ_target θ ≤ p.R₀ ^ 2 := by
  have hφ : ∀ x y, ‖I.φ x y‖ ≤ p.Bφ' := fun x y => by
    have : I.Bφ' = p.Bφ' := by simp [BanditInstance.Bφ', SPMSCAInput.Bφ', hBφ]
    rw [← this]; exact I.norm_φ_le_Bφ' x y
  unfold EDrop
  have hle := integral_mono (integrable_sum_hDrop p I hBφ θ_target θ hdist)
    (integrable_const (p.R₀ ^ 2)) (fun x => by
      calc ∑ y : Y, softmaxPolicy I.φ θ x y * hDrop p I.φ I.θ_star θ_target θ x y
          ≤ ∑ y : Y, softmaxPolicy I.φ θ x y * p.R₀ ^ 2 :=
            Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_left (hDrop_le_R₀_sq p hφ I.θ_star hdist x y)
                (softmaxPolicy_nonneg I.φ θ x y))
        _ = p.R₀ ^ 2 := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul])
  simpa [Measure.real] using hle

-- Lemma 4(4): Lipschitz stability of E_j on the √2 R₀ ball around θ_target
lemma abs_EDrop_sub_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (hBφ : I.B_φ = p.B_φ)
    (θ_target u v : Vec p.d)
    (hu : ‖u - θ_target‖ ≤ Real.sqrt 2 * p.R₀)
    (hv : ‖v - θ_target‖ ≤ Real.sqrt 2 * p.R₀) :
    |EDrop p I.μ I.φ I.θ_star θ_target v - EDrop p I.μ I.φ I.θ_star θ_target u| ≤
      3 * p.R₀ * ‖v - u‖ := by
  have hφ : ∀ x y, ‖I.φ x y‖ ≤ p.Bφ' := fun x y => by
    have : I.Bφ' = p.Bφ' := by simp [BanditInstance.Bφ', SPMSCAInput.Bφ', hBφ]
    rw [← this]; exact I.norm_φ_le_Bφ' x y
  have hφ_mean_u : ∀ x, ‖meanFeature I.φ u x‖ ≤ p.Bφ' := fun x => by
    have : I.Bφ' = p.Bφ' := by simp [BanditInstance.Bφ', SPMSCAInput.Bφ', hBφ]
    rw [← this]; exact I.norm_meanFeature_le u x
  set ρ := ‖v - u‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hpt_h : ∀ x y,
      |hDrop p I.φ I.θ_star θ_target v x y - hDrop p I.φ I.θ_star θ_target u x y| ≤
        (2 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ := by
    intro x y
    unfold hDrop hDropVal
    split_ifs
    · set sv := sTilde I.φ θ_target v x y
      set su := sTilde I.φ θ_target u x y
      have hdiff_s : |sv - su| ≤ (2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ + 2 * p.Bφ') * ρ := by
        have hdecomp : sv - su =
            inner ℝ (meanFeature I.φ u x - meanFeature I.φ v x) (θ_target - v) +
              inner ℝ (I.φ x y - meanFeature I.φ u x) (u - v) := by
          simp only [sv, su, sTilde, inner_sub_left, inner_sub_right]
          ring
        rw [hdecomp]
        have ht1 : |inner ℝ (meanFeature I.φ u x - meanFeature I.φ v x) (θ_target - v)| ≤
            2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ * ρ := by
          calc |inner ℝ (meanFeature I.φ u x - meanFeature I.φ v x) (θ_target - v)|
              ≤ ‖meanFeature I.φ u x - meanFeature I.φ v x‖ * ‖θ_target - v‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖meanFeature I.φ v x - meanFeature I.φ u x‖ * ‖v - θ_target‖ := by
                rw [norm_sub_rev (meanFeature I.φ u x), norm_sub_rev θ_target v]
            _ ≤ (2 * p.Bφ' ^ 2 * ρ) * (Real.sqrt 2 * p.R₀) :=
                mul_le_mul (norm_meanFeature_sub_le p.pos_Bφ'.le hφ u v x) hv (norm_nonneg _)
                  (by have := p.pos_Bφ'; positivity)
            _ = 2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ * ρ := by ring
        have ht2 : |inner ℝ (I.φ x y - meanFeature I.φ u x) (u - v)| ≤ 2 * p.Bφ' * ρ := by
          calc |inner ℝ (I.φ x y - meanFeature I.φ u x) (u - v)|
              ≤ ‖I.φ x y - meanFeature I.φ u x‖ * ‖u - v‖ := abs_real_inner_le_norm _ _
            _ = ‖I.φ x y - meanFeature I.φ u x‖ * ρ := by rw [norm_sub_rev u v]
            _ ≤ (2 * p.Bφ') * ρ := by
                refine mul_le_mul_of_nonneg_right ?_ hρ
                calc ‖I.φ x y - meanFeature I.φ u x‖
                    ≤ ‖I.φ x y‖ + ‖meanFeature I.φ u x‖ := norm_sub_le _ _
                  _ ≤ p.Bφ' + p.Bφ' := add_le_add (hφ x y) (hφ_mean_u x)
                  _ = 2 * p.Bφ' := by ring
        calc |inner ℝ (meanFeature I.φ u x - meanFeature I.φ v x) (θ_target - v) +
                inner ℝ (I.φ x y - meanFeature I.φ u x) (u - v)|
            ≤ |inner ℝ (meanFeature I.φ u x - meanFeature I.φ v x) (θ_target - v)| +
                |inner ℝ (I.φ x y - meanFeature I.φ u x) (u - v)| := abs_add_le _ _
          _ ≤ 2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ * ρ + 2 * p.Bφ' * ρ := add_le_add ht1 ht2
          _ = (2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ + 2 * p.Bφ') * ρ := by ring
      set av := max 0 sv
      set au := max 0 su
      have hav_le : av ≤ 2 * Real.sqrt 2 * p.Bφ' * p.R₀ :=
        max_le (by have := p.pos_Bφ'; have := p.pos_R₀; positivity)
          (le_trans (le_abs_self _) (abs_sTilde_le p hφ hv x y))
      have hau_le : au ≤ 2 * Real.sqrt 2 * p.Bφ' * p.R₀ :=
        max_le (by have := p.pos_Bφ'; have := p.pos_R₀; positivity)
          (le_trans (le_abs_self _) (abs_sTilde_le p hφ hu x y))
      have hmax_lip : |av - au| ≤ |sv - su| := by
        dsimp only [av, au]
        rw [abs_le]
        constructor
        · have : sv - su ≥ -|sv - su| := neg_abs_le (sv - su)
          have h1 : (0 : ℝ) - max 0 su ≤ -max 0 su := by linarith
          have h2 : max 0 su ≤ max 0 sv + |sv - su| := max_le (by positivity) (by
            have : su ≤ sv + |sv - su| := by linarith [le_abs_self (su - sv), abs_sub_comm su sv]
            linarith [le_max_right 0 sv])
          linarith
        · have h2 : max 0 sv ≤ max 0 su + |sv - su| := max_le (by positivity) (by
            have : sv ≤ su + |sv - su| := by linarith [le_abs_self (sv - su)]
            linarith [le_max_right 0 su])
          linarith
      have hsq_diff : |av ^ 2 / (8 * p.Bφ' ^ 2) - au ^ 2 / (8 * p.Bφ' ^ 2)| =
          (av + au) * |av - au| / (8 * p.Bφ' ^ 2) := by
        have h8pos : 0 < 8 * p.Bφ' ^ 2 := by have := p.pos_Bφ'; positivity
        rw [← sub_div, abs_div, abs_of_pos h8pos]
        have hfac : av ^ 2 - au ^ 2 = (av + au) * (av - au) := by ring
        have hsum_nn : 0 ≤ av + au := add_nonneg (le_max_left 0 sv) (le_max_left 0 su)
        rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
      rw [hsq_diff]
      have hsum_le : av + au ≤ 4 * Real.sqrt 2 * p.Bφ' * p.R₀ := by linarith
      have hnum_le : (av + au) * |av - au| ≤
          (4 * Real.sqrt 2 * p.Bφ' * p.R₀) * ((2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ + 2 * p.Bφ') * ρ) :=
        mul_le_mul hsum_le (hmax_lip.trans hdiff_s) (abs_nonneg _)
          (by have := p.pos_Bφ'; have := p.pos_R₀; positivity)
      have hsimp : (4 * Real.sqrt 2 * p.Bφ' * p.R₀) *
            ((2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ + 2 * p.Bφ') * ρ) / (8 * p.Bφ' ^ 2) =
          (2 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ := by
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (4 * Real.sqrt 2 * p.Bφ' * p.R₀) *
                ((2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ + 2 * p.Bφ') * ρ) / (8 * p.Bφ' ^ 2)
            = (8 * (Real.sqrt 2) ^ 2 * p.Bφ' ^ 3 * p.R₀ ^ 2 * ρ +
                8 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ * ρ) / (8 * p.Bφ' ^ 2) := by ring
          _ = (8 * 2 * p.Bφ' ^ 3 * p.R₀ ^ 2 * ρ +
                8 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ * ρ) / (8 * p.Bφ' ^ 2) := by rw [h2]
          _ = (2 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ := by
              field_simp [p.pos_Bφ'.ne']
      calc (av + au) * |av - au| / (8 * p.Bφ' ^ 2)
          ≤ (4 * Real.sqrt 2 * p.Bφ' * p.R₀) *
              ((2 * Real.sqrt 2 * p.Bφ' ^ 2 * p.R₀ + 2 * p.Bφ') * ρ) / (8 * p.Bφ' ^ 2) :=
            div_le_div_of_nonneg_right hnum_le (by have := p.pos_Bφ'; positivity)
        _ = (2 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ := hsimp
    · simp only [sub_self, abs_zero]
      have := p.pos_Bφ'; have := p.pos_R₀; positivity
  have hpt_x : ∀ x : X,
      |(∑ y : Y, softmaxPolicy I.φ v x y * hDrop p I.φ I.θ_star θ_target v x y) -
        (∑ y : Y, softmaxPolicy I.φ u x y * hDrop p I.φ I.θ_star θ_target u x y)| ≤
        3 * p.R₀ * ρ := by
    intro x
    have hsplit :
        (∑ y : Y, softmaxPolicy I.φ v x y * hDrop p I.φ I.θ_star θ_target v x y) -
        (∑ y : Y, softmaxPolicy I.φ u x y * hDrop p I.φ I.θ_star θ_target u x y) =
        (∑ y : Y, softmaxPolicy I.φ v x y *
          (hDrop p I.φ I.θ_star θ_target v x y - hDrop p I.φ I.θ_star θ_target u x y)) +
        (∑ y : Y, (softmaxPolicy I.φ v x y - softmaxPolicy I.φ u x y) *
          hDrop p I.φ I.θ_star θ_target u x y) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hsplit]
    have ht1 : |∑ y : Y, softmaxPolicy I.φ v x y *
          (hDrop p I.φ I.θ_star θ_target v x y - hDrop p I.φ I.θ_star θ_target u x y)| ≤
        (2 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ := by
      calc |∑ y : Y, softmaxPolicy I.φ v x y *
              (hDrop p I.φ I.θ_star θ_target v x y - hDrop p I.φ I.θ_star θ_target u x y)|
          ≤ ∑ y : Y, |softmaxPolicy I.φ v x y *
              (hDrop p I.φ I.θ_star θ_target v x y - hDrop p I.φ I.θ_star θ_target u x y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : Y, softmaxPolicy I.φ v x y *
              |hDrop p I.φ I.θ_star θ_target v x y - hDrop p I.φ I.θ_star θ_target u x y| := by
            refine Finset.sum_congr rfl (fun y _ => by
              rw [abs_mul, abs_of_nonneg (softmaxPolicy_nonneg I.φ v x y)])
        _ ≤ ∑ y : Y, softmaxPolicy I.φ v x y *
              ((2 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ) :=
            Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_left (hpt_h x y) (softmaxPolicy_nonneg I.φ v x y))
        _ = (2 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ := by
            rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
    have ht2 : |∑ y : Y, (softmaxPolicy I.φ v x y - softmaxPolicy I.φ u x y) *
          hDrop p I.φ I.θ_star θ_target u x y| ≤ 2 * p.Bφ' * p.R₀ ^ 2 * ρ := by
      calc |∑ y : Y, (softmaxPolicy I.φ v x y - softmaxPolicy I.φ u x y) *
              hDrop p I.φ I.θ_star θ_target u x y|
          ≤ ∑ y : Y, |(softmaxPolicy I.φ v x y - softmaxPolicy I.φ u x y) *
              hDrop p I.φ I.θ_star θ_target u x y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : Y, |softmaxPolicy I.φ v x y - softmaxPolicy I.φ u x y| *
              hDrop p I.φ I.θ_star θ_target u x y := by
            refine Finset.sum_congr rfl (fun y _ => by
              rw [abs_mul, abs_of_nonneg (hDrop_nonneg p I.φ I.θ_star θ_target u x y)])
        _ ≤ ∑ y : Y, |softmaxPolicy I.φ v x y - softmaxPolicy I.φ u x y| * p.R₀ ^ 2 :=
            Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_left (hDrop_le_R₀_sq p hφ I.θ_star hu x y) (abs_nonneg _))
        _ = (∑ y : Y, |softmaxPolicy I.φ v x y - softmaxPolicy I.φ u x y|) * p.R₀ ^ 2 := by
            rw [← Finset.sum_mul]
        _ ≤ (2 * p.Bφ' * ρ) * p.R₀ ^ 2 :=
            mul_le_mul_of_nonneg_right (softmax_l1_dist_le hφ u v x) (sq_nonneg _)
        _ = 2 * p.Bφ' * p.R₀ ^ 2 * ρ := by ring
    have hcoeff : 4 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀ ≤ 3 * p.R₀ := by
      have hBR := p.Bφ'_mul_R₀_le
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
        have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
      nlinarith [p.pos_R₀]
    calc |(∑ y : Y, softmaxPolicy I.φ v x y *
            (hDrop p I.φ I.θ_star θ_target v x y - hDrop p I.φ I.θ_star θ_target u x y)) +
          (∑ y : Y, (softmaxPolicy I.φ v x y - softmaxPolicy I.φ u x y) *
            hDrop p I.φ I.θ_star θ_target u x y)|
        ≤ (2 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ + 2 * p.Bφ' * p.R₀ ^ 2 * ρ :=
          (abs_add_le _ _).trans (add_le_add ht1 ht2)
      _ = (4 * p.Bφ' * p.R₀ ^ 2 + Real.sqrt 2 * p.R₀) * ρ := by ring
      _ ≤ (3 * p.R₀) * ρ := mul_le_mul_of_nonneg_right hcoeff hρ
  have hint_v := integrable_sum_hDrop p I hBφ θ_target v hv
  have hint_u := integrable_sum_hDrop p I hBφ θ_target u hu
  unfold EDrop
  rw [← integral_sub hint_v hint_u]
  calc |∫ x, ((∑ y : Y, softmaxPolicy I.φ v x y * hDrop p I.φ I.θ_star θ_target v x y) -
          (∑ y : Y, softmaxPolicy I.φ u x y * hDrop p I.φ I.θ_star θ_target u x y)) ∂I.μ|
      ≤ ∫ x, |(∑ y : Y, softmaxPolicy I.φ v x y * hDrop p I.φ I.θ_star θ_target v x y) -
          (∑ y : Y, softmaxPolicy I.φ u x y * hDrop p I.φ I.θ_star θ_target u x y)| ∂I.μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _x, (3 * p.R₀ * ρ) ∂I.μ :=
        integral_mono (hint_v.sub hint_u).abs (integrable_const _) hpt_x
    _ = 3 * p.R₀ * ρ := by simp [Measure.real]

lemma abs_EDrop_tiny_shift_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (hBφ : I.B_φ = p.B_φ)
    (θ_target u v : Vec p.d)
    (hu : ‖u - θ_target‖ ≤ Real.sqrt 2 * p.R₀)
    (hv : ‖v - θ_target‖ ≤ Real.sqrt 2 * p.R₀)
    (hstep : ‖v - u‖ ≤ 2 * p.Bφ' * p.ηTiny) :
    |EDrop p I.μ I.φ I.θ_star θ_target v - EDrop p I.μ I.φ I.θ_star θ_target u| ≤ p.τStop / 8 := by
  calc |EDrop p I.μ I.φ I.θ_star θ_target v - EDrop p I.μ I.φ I.θ_star θ_target u|
      ≤ 3 * p.R₀ * ‖v - u‖ := abs_EDrop_sub_le p I hBφ θ_target u v hu hv
    _ ≤ 3 * p.R₀ * (2 * p.Bφ' * p.ηTiny) :=
        mul_le_mul_of_nonneg_left hstep (by have := p.pos_R₀; positivity)
    _ = 6 * p.Bφ' * p.R₀ * p.ηTiny := by ring
    _ ≤ p.τStop / 8 := p.six_Bφ'_R₀_ηTiny_le

-- Deterministic trajectory invariants along the block execution (Lemmas 2(5) & 4(1,3))
def blockStage (p : SPMSCAInput) (n : ℕ) (hn : n < p.numBlocks) : Fin p.numStages :=
  ⟨n / p.BMax, (Nat.div_lt_iff_lt_mul p.pos_BMax_nat).mpr hn⟩

def blockIdx (p : SPMSCAInput) (n : ℕ) : Fin p.BMax :=
  ⟨n % p.BMax, Nat.mod_lt n p.pos_BMax_nat⟩

-- Compatibility hypothesis linking a BanditInstance to its supplied SPMSCAInput
structure MatchesInput {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) : Prop where
  hC₀ : I.C₀ = p.C₀
  hB_φ : I.B_φ = p.B_φ
  hB_star : I.B_star = p.B_star

lemma MatchesInput.Bφ'_eq {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (h : MatchesInput p I) :
    I.Bφ' = p.Bφ' := by
  simp [BanditInstance.Bφ', SPMSCAInput.Bφ', h.hB_φ]

lemma MatchesInput.Bstar'_eq {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (h : MatchesInput p I) :
    I.Bstar' = p.Bstar' := by
  simp [BanditInstance.Bstar', SPMSCAInput.Bstar', h.hB_star]

lemma MatchesInput.norm_φ_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (h : MatchesInput p I) (x : X) (y : Y) :
    ‖I.φ x y‖ ≤ p.Bφ' := by
  rw [← h.Bφ'_eq]; exact I.norm_φ_le_Bφ' x y

lemma MatchesInput.norm_θ_star_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (h : MatchesInput p I) :
    ‖I.θ_star‖ ≤ p.Bstar' := by
  rw [← h.Bstar'_eq]; exact I.hθ_star_norm.trans I.Bstar_le_Bstar'

-- Invariant maintained at block boundary n = j * BMax + b (0 ≤ n ≤ numBlocks)
structure StateInvariant {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (st : SPMSCAState p) : Prop where
  hsub_valid : st.subspace.Valid I.θ_star
  hsub_stage_valid : st.subspace_stage.Valid I.θ_star
  hu_le : st.u ≤ p.M
  hsteps_le : st.totalSteps ≤ 2 * n
  hsamples_le : st.totalSamples ≤ n * (p.LTest + 1)
  hprogress : st.u = p.M ∨ n / p.BMax ≤ st.u + st.subspace.k.1
  hdone_le : st.stagesDone ≤ n / p.BMax + (if n % p.BMax = 0 then 0 else 1)
  hdone_eq_cur : st.u < p.M →
    st.stagesDone = n / p.BMax + (if n % p.BMax = 0 ∨ st.stageActive then 0 else 1)
  hactive_iff_u : st.stageActive = true → st.u < p.M
  hactive_zero : n % p.BMax = 0 → st.stageActive = false
  hactive_sub : st.stageActive = true → st.subspace = st.subspace_stage
  hactive_tgt : st.stageActive = true →
    st.θ_target = st.θ_stage_start + p.ΔΛ • st.subspace_stage.thetaHat
  hactive_rounds : st.stageActive = true → st.stageRounds = 2 * (n % p.BMax)
  hactive_pot : st.stageActive = true →
    potential st.θ_target st.θ ≤ p.R₀ ^ 2 / 2 + (st.stageRounds : ℝ) * p.εTiny
  hactive_j : ∀ (hn : n < p.numBlocks), st.stageActive = true →
    st.stageStartTheta (blockStage p n hn) = st.θ_stage_start ∧
    st.stageSubspace (blockStage p n hn) = st.subspace_stage ∧
    st.stageReached (blockStage p n hn) = true
  htheta_eq_done : st.stageActive = false →
    ∀ j : Fin p.numStages, st.stagesDone = j.1 + 1 → st.θ = st.stageEndTheta j
  htheta_eq_init : st.stagesDone = 0 → st.stageActive = false → st.θ = I.θ₀
  hreached_lt : ∀ j : Fin p.numStages,
    st.stageReached j = true ↔
      j.1 < st.stagesDone ∨ (st.stageActive = true ∧ j.1 = n / p.BMax)
  hflags_done : ∀ j : Fin p.numStages,
    j.1 < st.stagesDone →
      (st.stageUninterrupted j = true ↔ st.stageInterruptedFlag j = false) ∧
      (st.stageAcceptedFlag j = true → st.stageUninterrupted j = true) ∧
      (st.stageSubspace j).Valid I.θ_star ∧
      ‖st.stageEndTheta j - st.stageStartTheta j‖ ≤ 3 * p.R₀ ∧
      (st.stageAcceptedFlag j = true →
        ‖st.stageAcceptPreTheta j - st.stageStartTheta j‖ ≤ 3 * p.R₀ ∧
        ‖st.stageEndTheta j - st.stageAcceptPreTheta j‖ ≤ 2 * p.Bφ' * p.ηTiny)
  hflags_not_done : ∀ j : Fin p.numStages,
    st.stagesDone ≤ j.1 →
      st.stageUninterrupted j = false ∧
      st.stageInterruptedFlag j = false ∧
      st.stageAcceptedFlag j = false
  hchain_zero : ∀ (h0 : 0 < p.numStages),
    st.stageReached ⟨0, h0⟩ = true → st.stageStartTheta ⟨0, h0⟩ = I.θ₀
  hchain_succ : ∀ (j : Fin p.numStages) (hj : j.1 + 1 < p.numStages),
    st.stageReached ⟨j.1 + 1, hj⟩ = true →
      st.stageStartTheta ⟨j.1 + 1, hj⟩ = st.stageEndTheta j
  hu_count : (Finset.univ.filter (fun j : Fin p.numStages => st.stageUninterrupted j = true)).card = st.u
  hi_count : (Finset.univ.filter (fun j : Fin p.numStages => st.stageInterruptedFlag j = true)).card ≤
    st.subspace.k.1

lemma stateInvariant_init {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    StateInvariant p I 0 (SPMSCAState.init p I.θ₀) := by
  refine
    { hsub_valid := SubspaceState.valid_empty I.θ_star
      hsub_stage_valid := SubspaceState.valid_empty I.θ_star
      hu_le := Nat.zero_le _
      hsteps_le := by simp [SPMSCAState.init]
      hsamples_le := by simp [SPMSCAState.init]
      hprogress := Or.inr (by simp [SPMSCAState.init])
      hdone_le := by simp [SPMSCAState.init]
      hdone_eq_cur := fun _ => by simp [SPMSCAState.init]
      hactive_iff_u := fun h => by simp [SPMSCAState.init] at h
      hactive_zero := fun _ => rfl
      hactive_sub := fun h => by simp [SPMSCAState.init] at h
      hactive_tgt := fun h => by simp [SPMSCAState.init] at h
      hactive_rounds := fun h => by simp [SPMSCAState.init] at h
      hactive_pot := fun h => by simp [SPMSCAState.init] at h
      hactive_j := fun _ h => by simp [SPMSCAState.init] at h
      htheta_eq_done := fun _ _ h => by simp [SPMSCAState.init] at h
      htheta_eq_init := fun _ _ => rfl
      hreached_lt := fun _ => by simp [SPMSCAState.init]
      hflags_done := fun _ h => by simp [SPMSCAState.init] at h
      hflags_not_done := fun _ _ => by simp [SPMSCAState.init]
      hchain_zero := fun _ h => by simp [SPMSCAState.init] at h
      hchain_succ := fun _ _ h => by simp [SPMSCAState.init] at h
      hu_count := by simp [SPMSCAState.init]
      hi_count := by simp [SPMSCAState.init] }

-- Mid-block invariant after freezeStep and before updateStep
structure MidInvariant {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks)
    (st : SPMSCAState p) : Prop where
  hsub_valid : st.subspace.Valid I.θ_star
  hsub_stage_valid : st.subspace_stage.Valid I.θ_star
  hu_le : st.u ≤ p.M
  hsteps_le : st.totalSteps ≤ 2 * n + 1
  hsamples_le : st.totalSamples ≤ n * (p.LTest + 1) + p.LTest
  hprogress_done : st.stageActive = false → st.u = p.M ∨ n / p.BMax + 1 ≤ st.u + st.subspace.k.1
  hprogress_act : st.stageActive = true → n / p.BMax ≤ st.u + st.subspace.k.1
  hdone_le : st.stagesDone ≤ n / p.BMax + (if st.stageActive then 0 else 1)
  hdone_eq_cur : st.u < p.M → st.stagesDone = n / p.BMax + (if st.stageActive then 0 else 1)
  hactive_iff_u : st.stageActive = true → st.u < p.M
  hactive_sub : st.stageActive = true → st.subspace = st.subspace_stage
  hactive_tgt : st.stageActive = true →
    st.θ_target = st.θ_stage_start + p.ΔΛ • st.subspace_stage.thetaHat
  hactive_rounds : st.stageActive = true → st.stageRounds = 2 * (n % p.BMax) + 1
  hactive_pot : st.stageActive = true →
    potential st.θ_target st.θ ≤ p.R₀ ^ 2 / 2 + (st.stageRounds : ℝ) * p.εTiny
  hactive_j : st.stageActive = true →
    st.stageStartTheta (blockStage p n hn) = st.θ_stage_start ∧
    st.stageSubspace (blockStage p n hn) = st.subspace_stage ∧
    st.stageReached (blockStage p n hn) = true
  htheta_eq_done : st.stageActive = false →
    ∀ j : Fin p.numStages, st.stagesDone = j.1 + 1 → st.θ = st.stageEndTheta j
  htheta_eq_init : st.stagesDone = 0 → st.stageActive = false → st.θ = I.θ₀
  hreached_lt : ∀ j : Fin p.numStages,
    st.stageReached j = true ↔
      j.1 < st.stagesDone ∨ (st.stageActive = true ∧ j.1 = n / p.BMax)
  hflags_done : ∀ j : Fin p.numStages,
    j.1 < st.stagesDone →
      (st.stageUninterrupted j = true ↔ st.stageInterruptedFlag j = false) ∧
      (st.stageAcceptedFlag j = true → st.stageUninterrupted j = true) ∧
      (st.stageSubspace j).Valid I.θ_star ∧
      ‖st.stageEndTheta j - st.stageStartTheta j‖ ≤ 3 * p.R₀ ∧
      (st.stageAcceptedFlag j = true →
        ‖st.stageAcceptPreTheta j - st.stageStartTheta j‖ ≤ 3 * p.R₀ ∧
        ‖st.stageEndTheta j - st.stageAcceptPreTheta j‖ ≤ 2 * p.Bφ' * p.ηTiny)
  hflags_not_done : ∀ j : Fin p.numStages,
    st.stagesDone ≤ j.1 →
      st.stageUninterrupted j = false ∧
      st.stageInterruptedFlag j = false ∧
      st.stageAcceptedFlag j = false
  hchain_zero : ∀ (h0 : 0 < p.numStages),
    st.stageReached ⟨0, h0⟩ = true → st.stageStartTheta ⟨0, h0⟩ = I.θ₀
  hchain_succ : ∀ (j : Fin p.numStages) (hj : j.1 + 1 < p.numStages),
    st.stageReached ⟨j.1 + 1, hj⟩ = true →
      st.stageStartTheta ⟨j.1 + 1, hj⟩ = st.stageEndTheta j
  hu_count : (Finset.univ.filter (fun j : Fin p.numStages => st.stageUninterrupted j = true)).card = st.u
  hi_count : (Finset.univ.filter (fun j : Fin p.numStages => st.stageInterruptedFlag j = true)).card ≤
    st.subspace.k.1

private lemma filter_card_update_true {m : ℕ} (f : Fin m → Bool) (j : Fin m) (hf : f j = false) :
    (Finset.univ.filter (fun i : Fin m => Function.update f j true i = true)).card =
      (Finset.univ.filter (fun i : Fin m => f i = true)).card + 1 := by
  have heq : Finset.univ.filter (fun i : Fin m => Function.update f j true i = true) =
      insert j (Finset.univ.filter (fun i : Fin m => f i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update, hij]
  rw [heq, Finset.card_insert_of_notMem]
  simp [hf]

lemma startStageIfNeeded_pot_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {n : ℕ} (hn : n < p.numBlocks) {st₀ : SPMSCAState p}
    (hinv : StateInvariant p I n st₀)
    (hact : (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).stageActive = true) :
    let st := SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀
    potential st.θ_target st.θ ≤ p.R₀ ^ 2 / 2 + (st.stageRounds : ℝ) * p.εTiny ∧
    st.stageRounds = 2 * (n % p.BMax) ∧
    st.θ_target = st.θ_stage_start + p.ΔΛ • st.subspace_stage.thetaHat ∧
    st.subspace = st.subspace_stage ∧
    st.subspace.Valid I.θ_star ∧
    st.u < p.M := by
  set st := SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀
  by_cases hb0 : n % p.BMax = 0
  · by_cases hu : st₀.u < p.M
    · have hst_eq : st =
          { st₀ with
            stageActive := true
            stageInterrupted := false
            stageAccepted := false
            θ_stage_start := st₀.θ
            subspace_stage := st₀.subspace
            θ_target := st₀.θ + p.ΔΛ • st₀.subspace.thetaHat
            stageRounds := 0
            stageStartTheta := Function.update st₀.stageStartTheta (blockStage p n hn) st₀.θ
            stageSubspace := Function.update st₀.stageSubspace (blockStage p n hn) st₀.subspace
            stageReached := Function.update st₀.stageReached (blockStage p n hn) true } := by
        simp [st, SPMSCAState.startStageIfNeeded, blockIdx, hb0, hu]
      have hnorm : ‖st₀.subspace.thetaHat‖ ≤ p.Bstar' :=
        (SubspaceState.norm_thetaHat_le hinv.hsub_valid).trans hm.norm_θ_star_le
      have hpot0 : potential (st₀.θ + p.ΔΛ • st₀.subspace.thetaHat) st₀.θ ≤ p.R₀ ^ 2 / 2 := by
        unfold potential SPMSCAInput.R₀
        have hsub : st₀.θ - (st₀.θ + p.ΔΛ • st₀.subspace.thetaHat) =
            -(p.ΔΛ • st₀.subspace.thetaHat) := by abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg p.pos_ΔΛ.le]
        have hsq : (p.ΔΛ * ‖st₀.subspace.thetaHat‖) ^ 2 ≤ (p.ΔΛ * p.Bstar') ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg p.pos_ΔΛ.le (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hnorm p.pos_ΔΛ.le) 2
        linarith
      rw [hst_eq]
      exact ⟨by simpa using hpot0, by simp [hb0], rfl, rfl, hinv.hsub_valid, hu⟩
    · have hst_eq : st =
          { st₀ with stageActive := false, stageInterrupted := false, stageAccepted := false } := by
        simp [st, SPMSCAState.startStageIfNeeded, blockIdx, hb0, hu]
      rw [hst_eq] at hact
      exact (Bool.false_ne_true hact).elim
  · have hst_eq : st = st₀ := by
      simp [st, SPMSCAState.startStageIfNeeded, blockIdx, hb0]
    rw [hst_eq] at hact ⊢
    exact ⟨hinv.hactive_pot hact, hinv.hactive_rounds hact, hinv.hactive_tgt hact,
      hinv.hactive_sub hact, hinv.hsub_valid, hinv.hactive_iff_u hact⟩

lemma stateInvariant_to_midInvariant {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {n : ℕ} (hn : n < p.numBlocks) {st₀ : SPMSCAState p}
    (hinv : StateInvariant p I n st₀)
    (batch : Fin p.LTest → X × Y × ℝ)
    (hbatch : ∀ i : Fin p.LTest, (batch i).2.2 = reward I.φ I.θ_star (batch i).1 (batch i).2.1) :
    MidInvariant p I n hn
      (SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀ batch) := by
  set j := blockStage p n hn
  set b := blockIdx p n
  set st := SPMSCAState.startStageIfNeeded p j b st₀
  have hj_val : j.1 = n / p.BMax := rfl
  have hb_val : b.1 = n % p.BMax := rfl
  have hst_facts :
      st.subspace.Valid I.θ_star ∧
      st.subspace_stage.Valid I.θ_star ∧
      st.u ≤ p.M ∧
      st.totalSteps ≤ 2 * n ∧
      st.totalSamples ≤ n * (p.LTest + 1) ∧
      (st.stageActive = false → st.u = p.M ∨ j.1 + 1 ≤ st.u + st.subspace.k.1) ∧
      (st.stageActive = true → j.1 ≤ st.u + st.subspace.k.1) ∧
      st.stagesDone ≤ j.1 + (if st.stageActive then 0 else 1) ∧
      (st.u < p.M → st.stagesDone = j.1 + (if st.stageActive then 0 else 1)) ∧
      (st.stageActive = true → st.u < p.M) ∧
      (st.stageActive = true → st.subspace = st.subspace_stage) ∧
      (st.stageActive = true → st.θ_target = st.θ_stage_start + p.ΔΛ • st.subspace_stage.thetaHat) ∧
      (st.stageActive = true → st.stageRounds = 2 * b.1) ∧
      (st.stageActive = true → potential st.θ_target st.θ ≤ p.R₀ ^ 2 / 2 + (st.stageRounds : ℝ) * p.εTiny) ∧
      (st.stageActive = true →
        st.stageStartTheta j = st.θ_stage_start ∧
        st.stageSubspace j = st.subspace_stage ∧
        st.stageReached j = true) ∧
      (st.stageActive = false → ∀ i : Fin p.numStages, st.stagesDone = i.1 + 1 → st.θ = st.stageEndTheta i) ∧
      (st.stagesDone = 0 → st.stageActive = false → st.θ = I.θ₀) ∧
      (∀ i : Fin p.numStages, st.stageReached i = true ↔ i.1 < st.stagesDone ∨ (st.stageActive = true ∧ i.1 = j.1)) ∧
      (∀ i : Fin p.numStages, i.1 < st.stagesDone →
        (st.stageUninterrupted i = true ↔ st.stageInterruptedFlag i = false) ∧
        (st.stageAcceptedFlag i = true → st.stageUninterrupted i = true) ∧
        (st.stageSubspace i).Valid I.θ_star ∧
        ‖st.stageEndTheta i - st.stageStartTheta i‖ ≤ 3 * p.R₀ ∧
        (st.stageAcceptedFlag i = true →
          ‖st.stageAcceptPreTheta i - st.stageStartTheta i‖ ≤ 3 * p.R₀ ∧
          ‖st.stageEndTheta i - st.stageAcceptPreTheta i‖ ≤ 2 * p.Bφ' * p.ηTiny)) ∧
      (∀ i : Fin p.numStages, st.stagesDone ≤ i.1 →
        st.stageUninterrupted i = false ∧ st.stageInterruptedFlag i = false ∧ st.stageAcceptedFlag i = false) ∧
      (∀ (h0 : 0 < p.numStages), st.stageReached ⟨0, h0⟩ = true → st.stageStartTheta ⟨0, h0⟩ = I.θ₀) ∧
      (∀ (i : Fin p.numStages) (hi : i.1 + 1 < p.numStages),
        st.stageReached ⟨i.1 + 1, hi⟩ = true → st.stageStartTheta ⟨i.1 + 1, hi⟩ = st.stageEndTheta i) ∧
      (Finset.univ.filter (fun i : Fin p.numStages => st.stageUninterrupted i = true)).card = st.u ∧
      (Finset.univ.filter (fun i : Fin p.numStages => st.stageInterruptedFlag i = true)).card ≤ st.subspace.k.1 := by
    by_cases hb0 : n % p.BMax = 0
    · have hb0' : b.1 = 0 := hb0
      have hst0_act : st₀.stageActive = false := hinv.hactive_zero hb0
      by_cases hu : st₀.u < p.M
      · have hst_eq : st =
            { st₀ with
              stageActive := true
              stageInterrupted := false
              stageAccepted := false
              θ_stage_start := st₀.θ
              subspace_stage := st₀.subspace
              θ_target := st₀.θ + p.ΔΛ • st₀.subspace.thetaHat
              stageRounds := 0
              stageStartTheta := Function.update st₀.stageStartTheta j st₀.θ
              stageSubspace := Function.update st₀.stageSubspace j st₀.subspace
              stageReached := Function.update st₀.stageReached j true } := by
          simp [st, SPMSCAState.startStageIfNeeded, hb0', hu]
        have hdone0 : st₀.stagesDone = j.1 := by
          have := hinv.hdone_eq_cur hu
          simp [hb0] at this; rw [hj_val]; exact this
        have hpot0 := startStageIfNeeded_pot_le hm hn hinv (by change st.stageActive = true; rw [hst_eq])
        refine ⟨by rw [hst_eq]; exact hinv.hsub_valid,
          by rw [hst_eq]; exact hinv.hsub_valid,
          by rw [hst_eq]; exact hinv.hu_le,
          by rw [hst_eq]; exact hinv.hsteps_le,
          by rw [hst_eq]; exact hinv.hsamples_le,
          fun hf => by rw [hst_eq] at hf; simp at hf,
          fun _ => by
            rw [hst_eq]; dsimp
            rcases hinv.hprogress with hM | hle
            · omega
            · rw [hj_val]; exact hle,
          by rw [hst_eq]; dsimp; omega,
          fun _ => by rw [hst_eq]; dsimp; omega,
          fun _ => by rw [hst_eq]; exact hu,
          fun _ => by rw [hst_eq],
          fun _ => by rw [hst_eq],
          fun _ => by rw [hst_eq]; simp [hb0'],
          fun _ => hpot0.1,
          fun _ => by rw [hst_eq]; simp,
          fun hf => by rw [hst_eq] at hf; simp at hf,
          fun _ hf => by rw [hst_eq] at hf; simp at hf,
          fun i => by
            rw [hst_eq]; dsimp
            by_cases hij : i = j
            · subst hij; simp
            · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
              rw [Function.update_of_ne hij, hinv.hreached_lt i, hst0_act]; simp [hne],
          fun i hi => by
            rw [hst_eq] at hi ⊢; dsimp at hi ⊢
            have hne : i ≠ j := fun h => by subst h; omega
            have hf := hinv.hflags_done i hi
            simpa [Function.update_of_ne hne] using hf,
          fun i hi => by rw [hst_eq] at hi ⊢; exact hinv.hflags_not_done i hi,
          fun h0 hr => by
            rw [hst_eq] at hr ⊢; dsimp at hr ⊢
            by_cases hj0 : (⟨0, h0⟩ : Fin p.numStages) = j
            · rw [hj0, Function.update_self]
              have hjv : j.1 = 0 := by have := congrArg Fin.val hj0; exact this.symm
              exact hinv.htheta_eq_init (by omega) hst0_act
            · rw [Function.update_of_ne hj0] at hr ⊢
              exact hinv.hchain_zero h0 hr,
          fun i hi hr => by
            rw [hst_eq] at hr ⊢; dsimp at hr ⊢
            by_cases hij : (⟨i.1 + 1, hi⟩ : Fin p.numStages) = j
            · rw [hij, Function.update_self]
              have hjv : j.1 = i.1 + 1 := by have := congrArg Fin.val hij; exact this.symm
              exact hinv.htheta_eq_done hst0_act i (by omega)
            · rw [Function.update_of_ne hij] at hr ⊢
              exact hinv.hchain_succ i hi hr,
          by rw [hst_eq]; exact hinv.hu_count,
          by rw [hst_eq]; exact hinv.hi_count⟩
      · have huM : st₀.u = p.M := by have := hinv.hu_le; omega
        have hst_eq : st =
            { st₀ with stageActive := false, stageInterrupted := false, stageAccepted := false } := by
          simp [st, SPMSCAState.startStageIfNeeded, hb0', hu]
        have hdone_le0 : st₀.stagesDone ≤ j.1 := by
          have := hinv.hdone_le; simp [hb0] at this; rw [hj_val]; exact this
        refine ⟨by rw [hst_eq]; exact hinv.hsub_valid,
          by rw [hst_eq]; exact hinv.hsub_stage_valid,
          by rw [hst_eq]; exact hinv.hu_le,
          by rw [hst_eq]; exact hinv.hsteps_le,
          by rw [hst_eq]; exact hinv.hsamples_le,
          fun _ => Or.inl (by rw [hst_eq]; exact huM),
          fun ht => by rw [hst_eq] at ht; simp at ht,
          by rw [hst_eq]; dsimp; omega,
          fun hlt => by rw [hst_eq] at hlt; dsimp at hlt; omega,
          fun ht => by rw [hst_eq] at ht; simp at ht,
          fun ht => by rw [hst_eq] at ht; simp at ht,
          fun ht => by rw [hst_eq] at ht; simp at ht,
          fun ht => by rw [hst_eq] at ht; simp at ht,
          fun ht => by rw [hst_eq] at ht; simp at ht,
          fun ht => by rw [hst_eq] at ht; simp at ht,
          fun _ i hi => by rw [hst_eq] at hi ⊢; exact hinv.htheta_eq_done hst0_act i hi,
          fun h0 _ => by rw [hst_eq] at h0 ⊢; exact hinv.htheta_eq_init h0 hst0_act,
          fun i => by rw [hst_eq]; dsimp; rw [hinv.hreached_lt i, hst0_act]; simp,
          fun i hi => by rw [hst_eq] at hi ⊢; exact hinv.hflags_done i hi,
          fun i hi => by rw [hst_eq] at hi ⊢; exact hinv.hflags_not_done i hi,
          fun h0 hr => by rw [hst_eq] at hr ⊢; exact hinv.hchain_zero h0 hr,
          fun i hi hr => by rw [hst_eq] at hr ⊢; exact hinv.hchain_succ i hi hr,
          by rw [hst_eq]; exact hinv.hu_count,
          by rw [hst_eq]; exact hinv.hi_count⟩
    · have hb0' : b.1 ≠ 0 := hb0
      have hst_eq : st = st₀ := by simp [st, SPMSCAState.startStageIfNeeded, hb0']
      have hprog_f : st₀.stageActive = false → st₀.u = p.M ∨ j.1 + 1 ≤ st₀.u + st₀.subspace.k.1 := by
        intro hfa
        by_cases hu : st₀.u < p.M
        · right
          have hdone1 : st₀.stagesDone = j.1 + 1 := by
            have := hinv.hdone_eq_cur hu; simp [hb0, hfa] at this; rw [hj_val]; exact this
          have hsum_card :
              (Finset.univ.filter (fun i : Fin p.numStages => i.1 < st₀.stagesDone)).card ≤
              (Finset.univ.filter (fun i : Fin p.numStages => st₀.stageUninterrupted i = true)).card +
              (Finset.univ.filter (fun i : Fin p.numStages => st₀.stageInterruptedFlag i = true)).card := by
            have hsub : Finset.univ.filter (fun i : Fin p.numStages => i.1 < st₀.stagesDone) ⊆
                Finset.univ.filter (fun i : Fin p.numStages => st₀.stageUninterrupted i = true) ∪
                Finset.univ.filter (fun i : Fin p.numStages => st₀.stageInterruptedFlag i = true) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
              have hf := (hinv.hflags_done i hi).1
              cases hflag : st₀.stageInterruptedFlag i
              · exact Or.inl (hf.mpr hflag)
              · exact Or.inr rfl
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hcard_lt : (Finset.univ.filter (fun i : Fin p.numStages => i.1 < j.1 + 1)).card = j.1 + 1 := by
            let emb : Fin (j.1 + 1) → Fin p.numStages := fun m => ⟨m.1, by omega⟩
            have hinj : Function.Injective emb := fun a b h =>
              Fin.ext (by simpa [emb] using congrArg Fin.val h)
            have hbij : Finset.univ.filter (fun i : Fin p.numStages => i.1 < j.1 + 1) =
                Finset.image emb Finset.univ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
              · rintro ⟨m, rfl⟩; exact m.2
            rw [hbij, Finset.card_image_of_injective Finset.univ hinj]
            simp
          rw [hdone1, hcard_lt, hinv.hu_count] at hsum_card
          have := hinv.hi_count
          omega
        · exact Or.inl (by have := hinv.hu_le; omega)
      refine ⟨by rw [hst_eq]; exact hinv.hsub_valid,
        by rw [hst_eq]; exact hinv.hsub_stage_valid,
        by rw [hst_eq]; exact hinv.hu_le,
        by rw [hst_eq]; exact hinv.hsteps_le,
        by rw [hst_eq]; exact hinv.hsamples_le,
        by rw [hst_eq]; exact hprog_f,
        fun ha => by
          rw [hst_eq] at ha ⊢
          rcases hinv.hprogress with hM | hle
          · exact (Nat.ne_of_lt (hinv.hactive_iff_u ha) hM).elim
          · rw [hj_val]; exact hle,
        by
          rw [hst_eq]
          cases hact : st₀.stageActive
          · have := hinv.hdone_le; simp [hb0] at this; rw [hj_val]; simpa [hact] using this
          · have hu := hinv.hactive_iff_u hact
            have := hinv.hdone_eq_cur hu; simp [hb0, hact] at this; rw [hj_val]; simp [this],
        fun hu => by
          rw [hst_eq] at hu ⊢
          have := hinv.hdone_eq_cur hu
          rw [hj_val]
          cases hact : st₀.stageActive <;> simp [hb0, hact] at this ⊢ <;> exact this,
        by rw [hst_eq]; exact hinv.hactive_iff_u,
        by rw [hst_eq]; exact hinv.hactive_sub,
        by rw [hst_eq]; exact hinv.hactive_tgt,
        by rw [hst_eq]; exact hinv.hactive_rounds,
        by rw [hst_eq]; exact hinv.hactive_pot,
        by rw [hst_eq]; exact hinv.hactive_j hn,
        by rw [hst_eq]; exact hinv.htheta_eq_done,
        by rw [hst_eq]; exact hinv.htheta_eq_init,
        by rw [hst_eq]; exact hinv.hreached_lt,
        by rw [hst_eq]; exact hinv.hflags_done,
        by rw [hst_eq]; exact hinv.hflags_not_done,
        by rw [hst_eq]; exact hinv.hchain_zero,
        by rw [hst_eq]; exact hinv.hchain_succ,
        by rw [hst_eq]; exact hinv.hu_count,
        by rw [hst_eq]; exact hinv.hi_count⟩
  rcases hst_facts with ⟨hsub_v, hsub_sv, hu_le, hsteps_le, hsamples_le, hprog_f, hprog_a,
    hdone_le, hdone_cur, hact_u, hact_sub, hact_tgt, hact_rnd, hact_pot, hact_j,
    htheta_done, htheta_init, hreached, hflags_d, hflags_nd, hchain0, hchains, hu_cnt, hi_cnt⟩
  unfold SPMSCAState.freezeStep
  change MidInvariant p I n hn (if !st.stageActive then st else _)
  by_cases hact : st.stageActive = true
  · have hdone_eq : st.stagesDone = j.1 := by
      have := hdone_cur (hact_u hact); simp [hact] at this; exact this
    have hrnd : st.stageRounds = 2 * b.1 := hact_rnd hact
    have hpot : potential st.θ_target st.θ ≤ p.R₀ ^ 2 / 2 + (st.stageRounds : ℝ) * p.εTiny :=
      hact_pot hact
    have hpot_le_R₀_sq : potential st.θ_target st.θ ≤ p.R₀ ^ 2 := by
      have h2b : (st.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
        rw [hrnd]; exact_mod_cast (by have := b.2; omega : 2 * b.1 ≤ 2 * p.BMax)
      have hmul : (st.stageRounds : ℝ) * p.εTiny ≤ 2 * (p.BMax : ℝ) * p.εTiny :=
        mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
      linarith [p.two_BMax_εTiny_le]
    set g := unclippedBatchGrad I.φ st.θ batch
    set θ' := st.θ + p.ηTiny • g
    have hg_norm : ‖g‖ ≤ 2 * p.Bφ' :=
      norm_unclippedBatchGrad_le p.pos_Bφ'.le hm.norm_φ_le st.θ batch (fun i => by
        rw [hbatch i]; exact I.hr_mem _ _)
    have hpot' : potential st.θ_target θ' ≤ p.R₀ ^ 2 / 2 + ((st.stageRounds + 1 : ℕ) : ℝ) * p.εTiny := by
      have hstep := potential_tiny_step_le p hpot_le_R₀_sq hg_norm
      push_cast; linarith
    have hpot'_le : potential st.θ_target θ' ≤ p.R₀ ^ 2 := by
      have h2b : ((st.stageRounds + 1 : ℕ) : ℝ) ≤ 2 * (p.BMax : ℝ) := by
        rw [hrnd]; exact_mod_cast (by have := b.2; omega : 2 * b.1 + 1 ≤ 2 * p.BMax)
      have hmul : ((st.stageRounds + 1 : ℕ) : ℝ) * p.εTiny ≤ 2 * (p.BMax : ℝ) * p.εTiny :=
        mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
      linarith [p.two_BMax_εTiny_le]
    have htgt_dist : ‖st.θ_target - st.θ_stage_start‖ ≤ p.R₀ := by
      rw [hact_tgt hact]
      have hsub : st.θ_stage_start + p.ΔΛ • st.subspace_stage.thetaHat - st.θ_stage_start =
          p.ΔΛ • st.subspace_stage.thetaHat := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg p.pos_ΔΛ.le]
      unfold SPMSCAInput.R₀
      exact mul_le_mul_of_nonneg_left
        ((SubspaceState.norm_thetaHat_le hsub_sv).trans hm.norm_θ_star_le) p.pos_ΔΛ.le
    have hdist_cur : ‖st.θ - st.θ_stage_start‖ ≤ 3 * p.R₀ :=
      norm_sub_start_le_three_R₀ p.pos_R₀.le htgt_dist hpot_le_R₀_sq
    have hdist_next : ‖θ' - st.θ_stage_start‖ ≤ 3 * p.R₀ :=
      norm_sub_start_le_three_R₀ p.pos_R₀.le htgt_dist hpot'_le
    have hstep_dist : ‖θ' - st.θ‖ ≤ 2 * p.Bφ' * p.ηTiny := by
      have hsub : θ' - st.θ = p.ηTiny • g := by dsimp only [θ']; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg p.pos_ηTiny.le]
      nlinarith [p.pos_ηTiny]
    set ext := st.subspace.extendBatch (fun i => (I.φ (batch i).1 (batch i).2.1, (batch i).2.2))
    have hext := SubspaceState.extendBatch_spec hsub_v
      (fun i => (I.φ (batch i).1 (batch i).2.1, (batch i).2.2)) (fun i => hbatch i)
    have hnd_j := hflags_nd j (by omega)
    have hj_info := hact_j hact
    by_cases hnew : ext.2 = true
    · have hres_eq : (if !st.stageActive then st else
          if ext.2 = true then
            { st with
              θ := θ'
              subspace := ext.1
              stageActive := false
              stageInterrupted := true
              stageRounds := st.stageRounds + 1
              totalSteps := st.totalSteps + 1
              totalSamples := st.totalSamples + p.LTest
              stagesDone := j.1 + 1
              stageEndTheta := Function.update st.stageEndTheta j θ'
              stageInterruptedFlag := Function.update st.stageInterruptedFlag j true }
          else if empiricalDrop p I.φ st.θ_target st.θ batch ≤ p.τStop / 2 then
            { st with
              θ := θ'
              u := st.u + 1
              stageActive := false
              stageAccepted := true
              stageRounds := st.stageRounds + 1
              totalSteps := st.totalSteps + 1
              totalSamples := st.totalSamples + p.LTest
              stagesDone := j.1 + 1
              stageAcceptPreTheta := Function.update st.stageAcceptPreTheta j st.θ
              stageEndTheta := Function.update st.stageEndTheta j θ'
              stageUninterrupted := Function.update st.stageUninterrupted j true
              stageAcceptedFlag := Function.update st.stageAcceptedFlag j true }
          else
            { st with
              θ := θ'
              stageRounds := st.stageRounds + 1
              totalSteps := st.totalSteps + 1
              totalSamples := st.totalSamples + p.LTest }) =
          { st with
            θ := θ'
            subspace := ext.1
            stageActive := false
            stageInterrupted := true
            stageRounds := st.stageRounds + 1
            totalSteps := st.totalSteps + 1
            totalSamples := st.totalSamples + p.LTest
            stagesDone := j.1 + 1
            stageEndTheta := Function.update st.stageEndTheta j θ'
            stageInterruptedFlag := Function.update st.stageInterruptedFlag j true } := by
        simp [hact, hnew]
      change MidInvariant p I n hn (if !st.stageActive then st else _)
      rw [hres_eq]
      have hk_lt : st.subspace.k.1 < ext.1.k.1 := hext.2.2.2.2 hnew
      refine
        { hsub_valid := hext.1
          hsub_stage_valid := hsub_sv
          hu_le := hu_le
          hsteps_le := by dsimp only; omega
          hsamples_le := by dsimp only; omega
          hprogress_done := fun _ => Or.inr (by dsimp only; have := hprog_a hact; omega)
          hprogress_act := fun h => by simp at h
          hdone_le := by simp [hj_val]
          hdone_eq_cur := fun _ => by simp [hj_val]
          hactive_iff_u := fun h => by simp at h
          hactive_sub := fun h => by simp at h
          hactive_tgt := fun h => by simp at h
          hactive_rounds := fun h => by simp at h
          hactive_pot := fun h => by simp at h
          hactive_j := fun h => by simp at h
          htheta_eq_done := fun _ i hi => by
            dsimp only at hi ⊢
            have hij : i = j := Fin.ext (by omega)
            subst hij; simp
          htheta_eq_init := fun h _ => by dsimp only at h; omega
          hreached_lt := fun i => by
            dsimp only
            rw [hreached i, hdone_eq, hact]
            simp only [true_and, Bool.false_eq_true, false_and, or_false]
            omega
          hflags_done := fun i hi => by
            dsimp only at hi ⊢
            by_cases hij : i = j
            · subst hij
              simp only [Function.update_self, Bool.true_eq_false, hnd_j.1, hnd_j.2.2,
                Bool.false_eq_true, false_implies, true_and, and_true, hj_info.1, hj_info.2.1]
              exact ⟨hsub_sv, hdist_next⟩
            · have hilt : i.1 < st.stagesDone := by
                have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
                omega
              simpa [Function.update_of_ne hij] using hflags_d i hilt
          hflags_not_done := fun i hi => by
            dsimp only at hi ⊢
            have hij : i ≠ j := fun h => by subst h; omega
            have hge : st.stagesDone ≤ i.1 := by omega
            simpa [Function.update_of_ne hij] using hflags_nd i hge
          hchain_zero := fun h0 hr => hchain0 h0 hr
          hchain_succ := fun i hi hr => by
            dsimp only at hr ⊢
            have hlt : i.1 + 1 ≤ j.1 := by
              have := (hreached ⟨i.1 + 1, hi⟩).mp hr
              rw [hdone_eq, hact] at this
              simp only [true_and] at this
              omega
            have hij : i ≠ j := fun h => by subst h; omega
            simpa [Function.update_of_ne hij] using hchains i hi hr
          hu_count := hu_cnt
          hi_count := by
            dsimp only
            rw [filter_card_update_true _ j hnd_j.2.1]
            omega }
    · have hnewf : ext.2 = false := Bool.eq_false_iff.mpr hnew
      by_cases hacc : empiricalDrop p I.φ st.θ_target st.θ batch ≤ p.τStop / 2
      · have hres_eq : (if !st.stageActive then st else
            if ext.2 = true then
              { st with
                θ := θ'
                subspace := ext.1
                stageActive := false
                stageInterrupted := true
                stageRounds := st.stageRounds + 1
                totalSteps := st.totalSteps + 1
                totalSamples := st.totalSamples + p.LTest
                stagesDone := j.1 + 1
                stageEndTheta := Function.update st.stageEndTheta j θ'
                stageInterruptedFlag := Function.update st.stageInterruptedFlag j true }
            else if empiricalDrop p I.φ st.θ_target st.θ batch ≤ p.τStop / 2 then
              { st with
                θ := θ'
                u := st.u + 1
                stageActive := false
                stageAccepted := true
                stageRounds := st.stageRounds + 1
                totalSteps := st.totalSteps + 1
                totalSamples := st.totalSamples + p.LTest
                stagesDone := j.1 + 1
                stageAcceptPreTheta := Function.update st.stageAcceptPreTheta j st.θ
                stageEndTheta := Function.update st.stageEndTheta j θ'
                stageUninterrupted := Function.update st.stageUninterrupted j true
                stageAcceptedFlag := Function.update st.stageAcceptedFlag j true }
            else
              { st with
                θ := θ'
                stageRounds := st.stageRounds + 1
                totalSteps := st.totalSteps + 1
                totalSamples := st.totalSamples + p.LTest }) =
            { st with
              θ := θ'
              u := st.u + 1
              stageActive := false
              stageAccepted := true
              stageRounds := st.stageRounds + 1
              totalSteps := st.totalSteps + 1
              totalSamples := st.totalSamples + p.LTest
              stagesDone := j.1 + 1
              stageAcceptPreTheta := Function.update st.stageAcceptPreTheta j st.θ
              stageEndTheta := Function.update st.stageEndTheta j θ'
              stageUninterrupted := Function.update st.stageUninterrupted j true
              stageAcceptedFlag := Function.update st.stageAcceptedFlag j true } := by
          simp [hact, hnewf, hacc]
        change MidInvariant p I n hn (if !st.stageActive then st else _)
        rw [hres_eq]
        refine
          { hsub_valid := hsub_v
            hsub_stage_valid := hsub_sv
            hu_le := by dsimp only; have := hact_u hact; omega
            hsteps_le := by dsimp only; omega
            hsamples_le := by dsimp only; omega
            hprogress_done := fun _ => Or.inr (by dsimp only; have := hprog_a hact; omega)
            hprogress_act := fun h => by simp at h
            hdone_le := by simp [hj_val]
            hdone_eq_cur := fun _ => by simp [hj_val]
            hactive_iff_u := fun h => by simp at h
            hactive_sub := fun h => by simp at h
            hactive_tgt := fun h => by simp at h
            hactive_rounds := fun h => by simp at h
            hactive_pot := fun h => by simp at h
            hactive_j := fun h => by simp at h
            htheta_eq_done := fun _ i hi => by
              dsimp only at hi ⊢
              have hij : i = j := Fin.ext (by omega)
              subst hij; simp
            htheta_eq_init := fun h _ => by dsimp only at h; omega
            hreached_lt := fun i => by
              dsimp only
              rw [hreached i, hdone_eq, hact]
              simp only [true_and, Bool.false_eq_true, false_and, or_false]
              omega
            hflags_done := fun i hi => by
              dsimp only at hi ⊢
              by_cases hij : i = j
              · subst hij
                simp only [Function.update_self, hnd_j.2.1, implies_true, true_and,
                  hj_info.1, hj_info.2.1]
                exact ⟨hsub_sv, hdist_next, fun _ => ⟨hdist_cur, hstep_dist⟩⟩
              · have hilt : i.1 < st.stagesDone := by
                  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
                  omega
                simpa [Function.update_of_ne hij] using hflags_d i hilt
            hflags_not_done := fun i hi => by
              dsimp only at hi ⊢
              have hij : i ≠ j := fun h => by subst h; omega
              have hge : st.stagesDone ≤ i.1 := by omega
              simpa [Function.update_of_ne hij] using hflags_nd i hge
            hchain_zero := fun h0 hr => hchain0 h0 hr
            hchain_succ := fun i hi hr => by
              dsimp only at hr ⊢
              have hlt : i.1 + 1 ≤ j.1 := by
                have := (hreached ⟨i.1 + 1, hi⟩).mp hr
                rw [hdone_eq, hact] at this
                simp only [true_and] at this
                omega
              have hij : i ≠ j := fun h => by subst h; omega
              simpa [Function.update_of_ne hij] using hchains i hi hr
            hu_count := by
              dsimp only
              rw [filter_card_update_true _ j hnd_j.1, hu_cnt]
            hi_count := hi_cnt }
      · have hres_eq : (if !st.stageActive then st else
            if ext.2 = true then
              { st with
                θ := θ'
                subspace := ext.1
                stageActive := false
                stageInterrupted := true
                stageRounds := st.stageRounds + 1
                totalSteps := st.totalSteps + 1
                totalSamples := st.totalSamples + p.LTest
                stagesDone := j.1 + 1
                stageEndTheta := Function.update st.stageEndTheta j θ'
                stageInterruptedFlag := Function.update st.stageInterruptedFlag j true }
            else if empiricalDrop p I.φ st.θ_target st.θ batch ≤ p.τStop / 2 then
              { st with
                θ := θ'
                u := st.u + 1
                stageActive := false
                stageAccepted := true
                stageRounds := st.stageRounds + 1
                totalSteps := st.totalSteps + 1
                totalSamples := st.totalSamples + p.LTest
                stagesDone := j.1 + 1
                stageAcceptPreTheta := Function.update st.stageAcceptPreTheta j st.θ
                stageEndTheta := Function.update st.stageEndTheta j θ'
                stageUninterrupted := Function.update st.stageUninterrupted j true
                stageAcceptedFlag := Function.update st.stageAcceptedFlag j true }
            else
              { st with
                θ := θ'
                stageRounds := st.stageRounds + 1
                totalSteps := st.totalSteps + 1
                totalSamples := st.totalSamples + p.LTest }) =
            { st with
              θ := θ'
              stageRounds := st.stageRounds + 1
              totalSteps := st.totalSteps + 1
              totalSamples := st.totalSamples + p.LTest } := by
          simp [hact, hnewf, hacc]
        change MidInvariant p I n hn (if !st.stageActive then st else _)
        rw [hres_eq]
        refine
          { hsub_valid := hsub_v
            hsub_stage_valid := hsub_sv
            hu_le := hu_le
            hsteps_le := by dsimp only; omega
            hsamples_le := by dsimp only; omega
            hprogress_done := fun h => by simp [hact] at h
            hprogress_act := fun _ => hprog_a hact
            hdone_le := by simpa [hact] using hdone_le
            hdone_eq_cur := fun hu => by simpa [hact] using hdone_cur hu
            hactive_iff_u := fun _ => hact_u hact
            hactive_sub := fun _ => hact_sub hact
            hactive_tgt := fun _ => hact_tgt hact
            hactive_rounds := fun _ => by dsimp only; omega
            hactive_pot := fun _ => hpot'
            hactive_j := fun _ => hj_info
            htheta_eq_done := fun h => by simp [hact] at h
            htheta_eq_init := fun _ h => by simp [hact] at h
            hreached_lt := fun i => hreached i
            hflags_done := fun i hi => hflags_d i hi
            hflags_not_done := fun i hi => hflags_nd i hi
            hchain_zero := fun h0 hr => hchain0 h0 hr
            hchain_succ := fun i hi hr => hchains i hi hr
            hu_count := hu_cnt
            hi_count := hi_cnt }
  · have hfa : st.stageActive = false := Bool.eq_false_iff.mpr hact
    simp only [hfa, Bool.not_false, ↓reduceIte]
    refine
      { hsub_valid := hsub_v
        hsub_stage_valid := hsub_sv
        hu_le := hu_le
        hsteps_le := by omega
        hsamples_le := by omega
        hprogress_done := fun _ => hprog_f hfa
        hprogress_act := fun h => by simp [hfa] at h
        hdone_le := by simpa [hfa] using hdone_le
        hdone_eq_cur := fun hu => by simpa [hfa] using hdone_cur hu
        hactive_iff_u := fun h => by simp [hfa] at h
        hactive_sub := fun h => by simp [hfa] at h
        hactive_tgt := fun h => by simp [hfa] at h
        hactive_rounds := fun h => by simp [hfa] at h
        hactive_pot := fun h => by simp [hfa] at h
        hactive_j := fun h => by simp [hfa] at h
        htheta_eq_done := fun _ => htheta_done hfa
        htheta_eq_init := fun h0 _ => htheta_init h0 hfa
        hreached_lt := fun i => hreached i
        hflags_done := fun i hi => hflags_d i hi
        hflags_not_done := fun i hi => hflags_nd i hi
        hchain_zero := fun h0 hr => hchain0 h0 hr
        hchain_succ := fun i hi hr => hchains i hi hr
        hu_count := hu_cnt
        hi_count := hi_cnt }

lemma midInvariant_to_stateInvariant {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {n : ℕ} (hn : n < p.numBlocks) {st : SPMSCAState p}
    (hmid : MidInvariant p I n hn st)
    (sample : X × Y × ℝ)
    (hsample : sample.2.2 = reward I.φ I.θ_star sample.1 sample.2.1) :
    StateInvariant p I (n + 1)
      (SPMSCAState.updateStep p I.φ (blockStage p n hn) (blockIdx p n) st sample) := by
  set j := blockStage p n hn
  set b := blockIdx p n
  have hj_val : j.1 = n / p.BMax := rfl
  have hb_val : b.1 = n % p.BMax := rfl
  have hdiv_succ : (n + 1) / p.BMax = if b.1 + 1 = p.BMax then j.1 + 1 else j.1 := by
    have hsplit : n = j.1 * p.BMax + b.1 := by
      rw [hj_val, hb_val, mul_comm]; exact (Nat.div_add_mod n p.BMax).symm
    split_ifs with hlast
    · have heq : n + 1 = (j.1 + 1) * p.BMax := by nlinarith
      rw [heq, Nat.mul_div_cancel _ p.pos_BMax_nat]
    · have hlt : b.1 + 1 < p.BMax := by have := b.2; omega
      have heq : n + 1 = b.1 + 1 + p.BMax * j.1 := by linarith
      rw [heq, Nat.add_mul_div_left _ _ p.pos_BMax_nat, Nat.div_eq_of_lt hlt, zero_add]
  have hmod_succ : (n + 1) % p.BMax = if b.1 + 1 = p.BMax then 0 else b.1 + 1 := by
    have hsplit : n = j.1 * p.BMax + b.1 := by
      rw [hj_val, hb_val, mul_comm]; exact (Nat.div_add_mod n p.BMax).symm
    split_ifs with hlast
    · have heq : n + 1 = (j.1 + 1) * p.BMax := by nlinarith
      rw [heq, Nat.mul_mod_left]
    · have hlt : b.1 + 1 < p.BMax := by have := b.2; omega
      have heq : n + 1 = b.1 + 1 + p.BMax * j.1 := by linarith
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  unfold SPMSCAState.updateStep
  by_cases hact : st.stageActive = true
  · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hdone_eq : st.stagesDone = j.1 := by
      have := hmid.hdone_eq_cur (hmid.hactive_iff_u hact); simp [hact] at this; exact this
    have hrnd : st.stageRounds = 2 * b.1 + 1 := hmid.hactive_rounds hact
    have hpot : potential st.θ_target st.θ ≤ p.R₀ ^ 2 / 2 + (st.stageRounds : ℝ) * p.εTiny :=
      hmid.hactive_pot hact
    have hpot_le_R₀_sq : potential st.θ_target st.θ ≤ p.R₀ ^ 2 := by
      have h2b : (st.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
        rw [hrnd]; exact_mod_cast (by have := b.2; omega : 2 * b.1 + 1 ≤ 2 * p.BMax)
      have hmul : (st.stageRounds : ℝ) * p.εTiny ≤ 2 * (p.BMax : ℝ) * p.εTiny :=
        mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
      linarith [p.two_BMax_εTiny_le]
    set ψ := I.φ sample.1 sample.2.1 - meanFeature I.φ st.θ sample.1
    set g := sample.2.2 • ψ
    set η := SPMSCAState.updateStepSize p I.φ st sample
    set θ' := st.θ + η • g
    have hg_norm : ‖g‖ ≤ 2 * p.Bφ' := by
      have hgrad_eq : g = unclippedBatchGrad I.φ st.θ (fun _ : Fin 1 => sample) := by
        simp [g, ψ, unclippedBatchGrad]
      rw [hgrad_eq]
      exact norm_unclippedBatchGrad_le p.pos_Bφ'.le hm.norm_φ_le st.θ _ (fun _ => by
        rw [hsample]; exact I.hr_mem _ _)
    have hpot' : potential st.θ_target θ' ≤
        p.R₀ ^ 2 / 2 + ((st.stageRounds + 1 : ℕ) : ℝ) * p.εTiny := by
      by_cases hnot : st.subspace_stage.notInSpan (I.φ sample.1 sample.2.1) = true
      · have hη : η = p.ηTiny := by simp [η, SPMSCAState.updateStepSize, hnot]
        have hstep := potential_tiny_step_le p hpot_le_R₀_sq hg_norm
        rw [show θ' = st.θ + p.ηTiny • g by simp [θ', hη]]
        push_cast; linarith
      · have hnotf : st.subspace_stage.notInSpan (I.φ sample.1 sample.2.1) = false :=
          Bool.eq_false_iff.mpr hnot
        by_cases hcond : p.rMin ≤ sample.2.2 ∧ 0 < sTilde I.φ st.θ_target st.θ sample.1 sample.2.1
        · have hη : η = sTilde I.φ st.θ_target st.θ sample.1 sample.2.1 /
              (4 * p.Bφ' ^ 2 * sample.2.2) := by
            simp [η, SPMSCAState.updateStepSize, hnotf, hcond]
          have hstep := potential_active_step_le p hm.norm_φ_le hcond.1 hcond.2
          have hhh := hDropVal_nonneg p.rMin p.Bφ' sample.2.2
            (sTilde I.φ st.θ_target st.θ sample.1 sample.2.1)
          have hθ'_eq : θ' = st.θ + (sTilde I.φ st.θ_target st.θ sample.1 sample.2.1 /
              (4 * p.Bφ' ^ 2 * sample.2.2)) • (sample.2.2 • ψ) := by simp [θ', g, hη]
          rw [hθ'_eq]
          push_cast; linarith [p.pos_εTiny]
        · have hη : η = p.ηTiny := by simp [η, SPMSCAState.updateStepSize, hnotf, hcond]
          have hstep := potential_tiny_step_le p hpot_le_R₀_sq hg_norm
          rw [show θ' = st.θ + p.ηTiny • g by simp [θ', hη]]
          push_cast; linarith
    have hpot'_le : potential st.θ_target θ' ≤ p.R₀ ^ 2 := by
      have h2b : ((st.stageRounds + 1 : ℕ) : ℝ) ≤ 2 * (p.BMax : ℝ) := by
        rw [hrnd]; exact_mod_cast (by have := b.2; omega : 2 * b.1 + 1 + 1 ≤ 2 * p.BMax)
      have hmul : ((st.stageRounds + 1 : ℕ) : ℝ) * p.εTiny ≤ 2 * (p.BMax : ℝ) * p.εTiny :=
        mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
      linarith [p.two_BMax_εTiny_le]
    have htgt_dist : ‖st.θ_target - st.θ_stage_start‖ ≤ p.R₀ := by
      rw [hmid.hactive_tgt hact]
      have hsub : st.θ_stage_start + p.ΔΛ • st.subspace_stage.thetaHat - st.θ_stage_start =
          p.ΔΛ • st.subspace_stage.thetaHat := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg p.pos_ΔΛ.le]
      unfold SPMSCAInput.R₀
      exact mul_le_mul_of_nonneg_left
        ((SubspaceState.norm_thetaHat_le hmid.hsub_stage_valid).trans hm.norm_θ_star_le)
        p.pos_ΔΛ.le
    have hdist_next : ‖θ' - st.θ_stage_start‖ ≤ 3 * p.R₀ :=
      norm_sub_start_le_three_R₀ p.pos_R₀.le htgt_dist hpot'_le
    have hnd_j := hmid.hflags_not_done j (by omega)
    have hj_info := hmid.hactive_j hact
    by_cases hnot : st.subspace_stage.notInSpan (I.φ sample.1 sample.2.1) = true
    · simp only [hnot, ↓reduceIte]
      have hnot_sub : st.subspace.notInSpan (I.φ sample.1 sample.2.1) = true := by
        rwa [hmid.hactive_sub hact]
      have hext := SubspaceState.extend_spec hmid.hsub_valid (I.φ sample.1 sample.2.1)
      have hk_eq : (st.subspace.extend (I.φ sample.1 sample.2.1) sample.2.2).k.1 =
          st.subspace.k.1 + 1 := by
        rw [hsample]; exact hext.2.2.1 hnot_sub
      have hval' : (st.subspace.extend (I.φ sample.1 sample.2.1) sample.2.2).Valid I.θ_star := by
        rw [hsample]; exact hext.1
      refine
        { hsub_valid := hval'
          hsub_stage_valid := hmid.hsub_stage_valid
          hu_le := hmid.hu_le
          hsteps_le := by dsimp only; have := hmid.hsteps_le; omega
          hsamples_le := by
            dsimp only
            have := hmid.hsamples_le
            have : (n + 1) * (p.LTest + 1) = n * (p.LTest + 1) + p.LTest + 1 := by ring
            omega
          hprogress := Or.inr (by
            dsimp only
            rw [hdiv_succ, hk_eq]
            have := hmid.hprogress_act hact
            rw [← hj_val] at this
            split_ifs <;> omega)
          hdone_le := by
            dsimp only; rw [hdiv_succ, hmod_succ]
            by_cases hlast : b.1 + 1 = p.BMax
            · simp [hlast]
            · simp [hlast]
          hdone_eq_cur := fun _ => by
            dsimp only; rw [hdiv_succ, hmod_succ]
            by_cases hlast : b.1 + 1 = p.BMax
            · simp [hlast]
            · simp [hlast]
          hactive_iff_u := fun h => by simp at h
          hactive_zero := fun _ => rfl
          hactive_sub := fun h => by simp at h
          hactive_tgt := fun h => by simp at h
          hactive_rounds := fun h => by simp at h
          hactive_pot := fun h => by simp at h
          hactive_j := fun _ h => by simp at h
          htheta_eq_done := fun _ i hi => by
            dsimp only at hi ⊢
            have hij : i = j := Fin.ext (by omega)
            subst hij; simp [θ', η, g, ψ]
          htheta_eq_init := fun h _ => by dsimp only at h; omega
          hreached_lt := fun i => by
            dsimp only
            rw [hmid.hreached_lt i, hdone_eq, hact]
            simp only [true_and, Bool.false_eq_true, false_and, or_false]
            omega
          hflags_done := fun i hi => by
            dsimp only at hi ⊢
            by_cases hij : i = j
            · subst hij
              have hj1 : st.stageStartTheta j = st.θ_stage_start := hj_info.1
              have hj2 : st.stageSubspace j = st.subspace_stage := hj_info.2.1
              simp only [Function.update_self, Bool.true_eq_false, hnd_j.1, hnd_j.2.2,
                Bool.false_eq_true, false_implies, true_and, and_true]
              rw [hj1, hj2]
              exact ⟨hmid.hsub_stage_valid, hdist_next⟩
            · have hilt : i.1 < st.stagesDone := by
                have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
                omega
              simpa [Function.update_of_ne hij] using hmid.hflags_done i hilt
          hflags_not_done := fun i hi => by
            dsimp only at hi ⊢
            have hij : i ≠ j := fun h => by subst h; omega
            have hge : st.stagesDone ≤ i.1 := by omega
            simpa [Function.update_of_ne hij] using hmid.hflags_not_done i hge
          hchain_zero := fun h0 hr => hmid.hchain_zero h0 hr
          hchain_succ := fun i hi hr => by
            dsimp only at hr ⊢
            have hlt : i.1 + 1 ≤ j.1 := by
              have := (hmid.hreached_lt ⟨i.1 + 1, hi⟩).mp hr
              rw [hdone_eq, hact] at this
              simp only [true_and] at this
              omega
            have hij : i ≠ j := fun h => by subst h; omega
            simpa [Function.update_of_ne hij] using hmid.hchain_succ i hi hr
          hu_count := hmid.hu_count
          hi_count := by
            dsimp only
            rw [filter_card_update_true _ j hnd_j.2.1, hk_eq]
            have := hmid.hi_count; omega }
    · have hnotf : st.subspace_stage.notInSpan (I.φ sample.1 sample.2.1) = false :=
        Bool.eq_false_iff.mpr hnot
      simp only [hnotf, Bool.false_eq_true, ↓reduceIte]
      by_cases hlast : b.1 + 1 = p.BMax
      · simp only [hlast, ↓reduceIte]
        refine
          { hsub_valid := hmid.hsub_valid
            hsub_stage_valid := hmid.hsub_stage_valid
            hu_le := by dsimp only; have := hmid.hactive_iff_u hact; omega
            hsteps_le := by dsimp only; have := hmid.hsteps_le; omega
            hsamples_le := by
              dsimp only
              have := hmid.hsamples_le
              have : (n + 1) * (p.LTest + 1) = n * (p.LTest + 1) + p.LTest + 1 := by ring
              omega
            hprogress := Or.inr (by
              dsimp only
              rw [hdiv_succ, if_pos hlast]
              have := hmid.hprogress_act hact
              rw [← hj_val] at this; omega)
            hdone_le := by dsimp only; rw [hdiv_succ, hmod_succ, if_pos hlast, if_pos hlast]; simp
            hdone_eq_cur := fun _ => by
              dsimp only; rw [hdiv_succ, hmod_succ, if_pos hlast, if_pos hlast]; simp
            hactive_iff_u := fun h => by simp at h
            hactive_zero := fun _ => rfl
            hactive_sub := fun h => by simp at h
            hactive_tgt := fun h => by simp at h
            hactive_rounds := fun h => by simp at h
            hactive_pot := fun h => by simp at h
            hactive_j := fun _ h => by simp at h
            htheta_eq_done := fun _ i hi => by
              dsimp only at hi ⊢
              have hij : i = j := Fin.ext (by omega)
              subst hij; simp [θ', η, g, ψ]
            htheta_eq_init := fun h _ => by dsimp only at h; omega
            hreached_lt := fun i => by
              dsimp only
              rw [hmid.hreached_lt i, hdone_eq, hact]
              simp only [true_and, Bool.false_eq_true, false_and, or_false]
              omega
            hflags_done := fun i hi => by
              dsimp only at hi ⊢
              by_cases hij : i = j
              · subst hij
                have hj1 : st.stageStartTheta j = st.θ_stage_start := hj_info.1
                have hj2 : st.stageSubspace j = st.subspace_stage := hj_info.2.1
                simp only [Function.update_self, hnd_j.2.1, hnd_j.2.2, Bool.false_eq_true,
                  false_implies, true_and, and_true]
                rw [hj1, hj2]
                exact ⟨hmid.hsub_stage_valid, hdist_next⟩
              · have hilt : i.1 < st.stagesDone := by
                  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
                  omega
                simpa [Function.update_of_ne hij] using hmid.hflags_done i hilt
            hflags_not_done := fun i hi => by
              dsimp only at hi ⊢
              have hij : i ≠ j := fun h => by subst h; omega
              have hge : st.stagesDone ≤ i.1 := by omega
              simpa [Function.update_of_ne hij] using hmid.hflags_not_done i hge
            hchain_zero := fun h0 hr => hmid.hchain_zero h0 hr
            hchain_succ := fun i hi hr => by
              dsimp only at hr ⊢
              have hlt : i.1 + 1 ≤ j.1 := by
                have := (hmid.hreached_lt ⟨i.1 + 1, hi⟩).mp hr
                rw [hdone_eq, hact] at this
                simp only [true_and] at this
                omega
              have hij : i ≠ j := fun h => by subst h; omega
              simpa [Function.update_of_ne hij] using hmid.hchain_succ i hi hr
            hu_count := by
              dsimp only
              rw [filter_card_update_true _ j hnd_j.1, hmid.hu_count]
            hi_count := hmid.hi_count }
      · simp only [hlast, ↓reduceIte]
        have hmod_ne0 : (n + 1) % p.BMax ≠ 0 := by rw [hmod_succ, if_neg hlast]; omega
        refine
          { hsub_valid := hmid.hsub_valid
            hsub_stage_valid := hmid.hsub_stage_valid
            hu_le := hmid.hu_le
            hsteps_le := by dsimp only; have := hmid.hsteps_le; omega
            hsamples_le := by
              dsimp only
              have := hmid.hsamples_le
              have : (n + 1) * (p.LTest + 1) = n * (p.LTest + 1) + p.LTest + 1 := by ring
              omega
            hprogress := Or.inr (by dsimp only; rw [hdiv_succ, if_neg hlast, hj_val]; exact hmid.hprogress_act hact)
            hdone_le := by
              dsimp only; rw [hdiv_succ, if_neg hlast, hdone_eq]; omega
            hdone_eq_cur := fun _ => by
              dsimp only; rw [hdiv_succ, if_neg hlast, hdone_eq]; simp
            hactive_iff_u := fun _ => hmid.hactive_iff_u hact
            hactive_zero := fun h0 => (hmod_ne0 h0).elim
            hactive_sub := fun _ => hmid.hactive_sub hact
            hactive_tgt := fun _ => hmid.hactive_tgt hact
            hactive_rounds := fun _ => by
              dsimp only; rw [hmod_succ, if_neg hlast]; omega
            hactive_pot := fun _ => hpot'
            hactive_j := fun hn' _ => by
              have hjeq : blockStage p (n + 1) hn' = j :=
                Fin.ext (by dsimp [blockStage]; rw [hdiv_succ, if_neg hlast])
              rw [hjeq]; exact hj_info
            htheta_eq_done := fun h => by simp at h
            htheta_eq_init := fun _ h => by simp at h
            hreached_lt := fun i => by
              dsimp only; rw [hdiv_succ, if_neg hlast, hj_val]; simpa [hact] using hmid.hreached_lt i
            hflags_done := fun i hi => hmid.hflags_done i hi
            hflags_not_done := fun i hi => hmid.hflags_not_done i hi
            hchain_zero := fun h0 hr => hmid.hchain_zero h0 hr
            hchain_succ := fun i hi hr => hmid.hchain_succ i hi hr
            hu_count := hmid.hu_count
            hi_count := hmid.hi_count }
  · have hfa : st.stageActive = false := Bool.eq_false_iff.mpr hact
    simp only [hfa, Bool.not_false, ↓reduceIte]
    refine
      { hsub_valid := hmid.hsub_valid
        hsub_stage_valid := hmid.hsub_stage_valid
        hu_le := hmid.hu_le
        hsteps_le := by have := hmid.hsteps_le; omega
        hsamples_le := by
          have := hmid.hsamples_le
          have : (n + 1) * (p.LTest + 1) = n * (p.LTest + 1) + p.LTest + 1 := by ring
          omega
        hprogress := by
          rw [hdiv_succ]
          rcases hmid.hprogress_done hfa with hM | hle
          · exact Or.inl hM
          · exact Or.inr (by split_ifs <;> omega)
        hdone_le := by
          rw [hdiv_succ, hmod_succ]
          have := hmid.hdone_le; simp [hfa] at this
          rw [← hj_val] at this
          by_cases hlast : b.1 + 1 = p.BMax
          · simp [hlast]; omega
          · simp [hlast]; exact this
        hdone_eq_cur := fun hu => by
          rw [hdiv_succ, hmod_succ]
          have := hmid.hdone_eq_cur hu; simp [hfa] at this
          rw [← hj_val] at this
          by_cases hlast : b.1 + 1 = p.BMax
          · simp [hlast]; exact this
          · simp [hlast, hfa]; exact this
        hactive_iff_u := fun h => by simp [hfa] at h
        hactive_zero := fun _ => hfa
        hactive_sub := fun h => by simp [hfa] at h
        hactive_tgt := fun h => by simp [hfa] at h
        hactive_rounds := fun h => by simp [hfa] at h
        hactive_pot := fun h => by simp [hfa] at h
        hactive_j := fun _ h => by simp [hfa] at h
        htheta_eq_done := fun _ => hmid.htheta_eq_done hfa
        htheta_eq_init := fun h0 _ => hmid.htheta_eq_init h0 hfa
        hreached_lt := fun i => by
          rw [hmid.hreached_lt i, hfa]; simp
        hflags_done := fun i hi => hmid.hflags_done i hi
        hflags_not_done := fun i hi => hmid.hflags_not_done i hi
        hchain_zero := fun h0 hr => hmid.hchain_zero h0 hr
        hchain_succ := fun i hi hr => hmid.hchain_succ i hi hr
        hu_count := hmid.hu_count
        hi_count := hmid.hi_count }

-- Lemma 2(5): At the end of numBlocks = (M + d) * BMax blocks, SPMSCA has finished all M uninterrupted stages
lemma stateInvariant_terminal {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} {st : SPMSCAState p}
    (hinv : StateInvariant p I p.numBlocks st) :
    st.u = p.M ∧
    st.stageActive = false ∧
    p.M ≤ st.stagesDone ∧
    st.stagesDone ≤ p.numStages ∧
    st.totalSteps ≤ 2 * p.numStages * p.BMax ∧
    st.totalSamples ≤ p.numStages * p.BMax * (p.LTest + 1) ∧
    (Finset.univ.filter (fun j : Fin p.numStages => st.stageUninterrupted j = true)).card = p.M ∧
    (Finset.univ.filter (fun j : Fin p.numStages => st.stageInterruptedFlag j = true)).card ≤ p.d := by
  have hdiv : p.numBlocks / p.BMax = p.numStages := by
    unfold SPMSCAInput.numBlocks
    exact Nat.mul_div_cancel _ p.pos_BMax_nat
  have hmod : p.numBlocks % p.BMax = 0 := by
    unfold SPMSCAInput.numBlocks
    exact Nat.mul_mod_left _ _
  have huM : st.u = p.M := by
    rcases hinv.hprogress with hM | hle
    · exact hM
    · rw [hdiv] at hle
      have hk : st.subspace.k.1 ≤ p.d := Nat.le_of_lt_succ st.subspace.k.2
      have hu : st.u ≤ p.M := hinv.hu_le
      unfold SPMSCAInput.numStages at hle
      omega
  have hfa : st.stageActive = false := hinv.hactive_zero hmod
  have hdone_le : st.stagesDone ≤ p.numStages := by
    have := hinv.hdone_le; rw [hdiv, hmod] at this; simpa using this
  have hdone_ge : p.M ≤ st.stagesDone := by
    have hsub : Finset.univ.filter (fun j : Fin p.numStages => st.stageUninterrupted j = true) ⊆
        Finset.univ.filter (fun j : Fin p.numStages => j.1 < st.stagesDone) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push_neg at hge
      have := (hinv.hflags_not_done j hge).1
      rw [hj] at this; exact (by simp : (true : Bool) ≠ false) this
    have hcard_lt : (Finset.univ.filter (fun j : Fin p.numStages => j.1 < st.stagesDone)).card ≤
        st.stagesDone := by
      have hsub_nat : (Finset.univ.filter (fun j : Fin p.numStages => j.1 < st.stagesDone)).image Fin.val ⊆
          Finset.range st.stagesDone := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      have := Finset.card_le_card hsub_nat
      rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
      exact this
    have hcard_u : (Finset.univ.filter (fun j : Fin p.numStages => st.stageUninterrupted j = true)).card =
        p.M := by rw [hinv.hu_count, huM]
    exact hcard_u ▸ (Finset.card_le_card hsub).trans hcard_lt
  have hi_le : (Finset.univ.filter (fun j : Fin p.numStages => st.stageInterruptedFlag j = true)).card ≤
      p.d := by
    exact hinv.hi_count.trans (Nat.le_of_lt_succ st.subspace.k.2)
  have hsteps : st.totalSteps ≤ 2 * p.numStages * p.BMax := by
    have := hinv.hsteps_le; unfold SPMSCAInput.numBlocks at this; linarith
  have hsamp : st.totalSamples ≤ p.numStages * p.BMax * (p.LTest + 1) := by
    have := hinv.hsamples_le; unfold SPMSCAInput.numBlocks at this; exact this
  exact ⟨huM, hfa, hdone_ge, hdone_le, hsteps, hsamp, by rw [hinv.hu_count, huM], hi_le⟩

-- Lemma 4(3): Per-block potential descent for non-interrupting blocks
lemma block_potential_descent {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {n : ℕ} (hn : n < p.numBlocks) {st₀ : SPMSCAState p}
    (hinv : StateInvariant p I n st₀)
    (batch : Fin p.LTest → X × Y × ℝ)
    (hbatch : ∀ i : Fin p.LTest, (batch i).2.2 = reward I.φ I.θ_star (batch i).1 (batch i).2.1)
    (sample : X × Y × ℝ)
    (hsample : sample.2.2 = reward I.φ I.θ_star sample.1 sample.2.1)
    (hact_mid : (SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀ batch).stageActive = true)
    (hnot_int : (SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀ batch).subspace_stage.notInSpan
      (I.φ sample.1 sample.2.1) = false) :
    let st_pre := SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀
    let st_mid := SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀ batch
    let st_post := SPMSCAState.updateStep p I.φ (blockStage p n hn) (blockIdx p n) st_mid sample
    let Y_b := hDrop p I.φ I.θ_star st_pre.θ_target st_mid.θ sample.1 sample.2.1
    st_mid.θ_target = st_pre.θ_target ∧
    st_post.θ_target = st_pre.θ_target ∧
    potential st_pre.θ_target st_post.θ ≤ potential st_pre.θ_target st_mid.θ - Y_b + p.εTiny ∧
    potential st_pre.θ_target st_post.θ ≤ potential st_pre.θ_target st_pre.θ - Y_b + 2 * p.εTiny := by
  intro st_pre st_mid st_post Y_b
  have hact_mid' : st_mid.stageActive = true := hact_mid
  have hnot_mid : st_mid.subspace_stage.notInSpan (I.φ sample.1 sample.2.1) = false := hnot_int
  have hact_pre : st_pre.stageActive = true := by
    by_contra h
    have hf : st_pre.stageActive = false := Bool.eq_false_iff.mpr h
    have hmid_eq : st_mid = st_pre := by
      simp [st_mid, SPMSCAState.freezeStep, st_pre, hf]
    rw [hmid_eq, hf] at hact_mid'
    exact Bool.false_ne_true hact_mid'
  have hpot_pre_le : potential st_pre.θ_target st_pre.θ ≤ p.R₀ ^ 2 := by
    have hstart := startStageIfNeeded_pot_le hm hn hinv hact_pre
    have h2b : (st_pre.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
      rw [hstart.2.1]
      exact_mod_cast (by have := (blockIdx p n).2; dsimp [blockIdx] at this; omega : 2 * (n % p.BMax) ≤ 2 * p.BMax)
    have hmul : (st_pre.stageRounds : ℝ) * p.εTiny ≤ 2 * (p.BMax : ℝ) * p.εTiny :=
      mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
    linarith [hstart.1, p.two_BMax_εTiny_le]
  have hmid := stateInvariant_to_midInvariant hm hn hinv batch hbatch
  have hpot_mid_le : potential st_mid.θ_target st_mid.θ ≤ p.R₀ ^ 2 := by
    have hrnd := hmid.hactive_rounds hact_mid'
    have h2b : (st_mid.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
      rw [hrnd]
      exact_mod_cast (by have := (blockIdx p n).2; dsimp [blockIdx] at this; omega : 2 * (n % p.BMax) + 1 ≤ 2 * p.BMax)
    have hmul : (st_mid.stageRounds : ℝ) * p.εTiny ≤ 2 * (p.BMax : ℝ) * p.εTiny :=
      mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
    linarith [hmid.hactive_pot hact_mid', p.two_BMax_εTiny_le]
  have htgt_mid : st_mid.θ_target = st_pre.θ_target := by
    dsimp only [st_mid, SPMSCAState.freezeStep]
    change (if !st_pre.stageActive then st_pre else _).θ_target = st_pre.θ_target
    simp only [hact_pre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  have hθ_mid : st_mid.θ = st_pre.θ + p.ηTiny • unclippedBatchGrad I.φ st_pre.θ batch := by
    dsimp only [st_mid, SPMSCAState.freezeStep]
    change (if !st_pre.stageActive then st_pre else _).θ = _
    simp only [hact_pre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  have htgt_post : st_post.θ_target = st_pre.θ_target := by
    dsimp only [st_post, SPMSCAState.updateStep]
    rw [if_neg (by simp [hact_mid']), if_neg (by simp [hnot_mid])]
    split_ifs <;> exact htgt_mid
  have hstep1 : potential st_pre.θ_target st_mid.θ ≤ potential st_pre.θ_target st_pre.θ + p.εTiny := by
    rw [hθ_mid]
    refine potential_tiny_step_le p hpot_pre_le ?_
    exact norm_unclippedBatchGrad_le p.pos_Bφ'.le hm.norm_φ_le st_pre.θ batch (fun i => by
      rw [hbatch i]; exact I.hr_mem _ _)
  have hθ_post : st_post.θ = st_mid.θ +
      SPMSCAState.updateStepSize p I.φ st_mid sample •
        (sample.2.2 • (I.φ sample.1 sample.2.1 - meanFeature I.φ st_mid.θ sample.1)) := by
    dsimp only [st_post, SPMSCAState.updateStep]
    rw [if_neg (by simp [hact_mid']), if_neg (by simp [hnot_mid])]
    split_ifs <;> rfl
  have hstep2 : potential st_pre.θ_target st_post.θ ≤
      potential st_pre.θ_target st_mid.θ - Y_b + p.εTiny := by
    rw [hθ_post, ← htgt_mid]
    rw [htgt_mid] at hpot_mid_le
    by_cases hcond : p.rMin ≤ sample.2.2 ∧ 0 < sTilde I.φ st_mid.θ_target st_mid.θ sample.1 sample.2.1
    · have hη : SPMSCAState.updateStepSize p I.φ st_mid sample =
          sTilde I.φ st_mid.θ_target st_mid.θ sample.1 sample.2.1 /
            (4 * p.Bφ' ^ 2 * sample.2.2) := by
        simp [SPMSCAState.updateStepSize, hnot_mid, hcond]
      rw [hη]
      have hact_step := potential_active_step_le p hm.norm_φ_le hcond.1 hcond.2
      dsimp only at hact_step
      have hYeq : Y_b = hDropVal p.rMin p.Bφ' sample.2.2
          (sTilde I.φ st_mid.θ_target st_mid.θ sample.1 sample.2.1) := by
        simp [Y_b, hDrop, htgt_mid, hsample]
      rw [hYeq]
      linarith [p.pos_εTiny]
    · have hη : SPMSCAState.updateStepSize p I.φ st_mid sample = p.ηTiny := by
        simp [SPMSCAState.updateStepSize, hnot_mid, hcond]
      have hY0 : Y_b = 0 := by
        dsimp only [Y_b, hDrop, hDropVal]
        rw [← hsample, ← htgt_mid]
        split_ifs with hr
        · have hs_le : sTilde I.φ st_mid.θ_target st_mid.θ sample.1 sample.2.1 ≤ 0 := by
            by_contra hpos; push_neg at hpos; exact hcond ⟨hr, hpos⟩
          rw [max_eq_left hs_le]; ring
        · rfl
      rw [hη, hY0, sub_zero, htgt_mid]
      refine potential_tiny_step_le p hpot_mid_le ?_
      have hgrad_eq : sample.2.2 • (I.φ sample.1 sample.2.1 - meanFeature I.φ st_mid.θ sample.1) =
          unclippedBatchGrad I.φ st_mid.θ (fun _ : Fin 1 => sample) := by
        simp [unclippedBatchGrad]
      rw [hgrad_eq]
      exact norm_unclippedBatchGrad_le p.pos_Bφ'.le hm.norm_φ_le st_mid.θ _ (fun _ => by
        rw [hsample]; exact I.hr_mem _ _)
  exact ⟨htgt_mid, htgt_post, hstep2, by linarith⟩

open ProbabilityTheory

-- Section 9: Measurable Structure, Gram-Determinant & Tonelli Measurability

structure Disc (Y : Type*) where
  val : Y

instance instMeasurableSpaceDisc (Y : Type*) : MeasurableSpace (Disc Y) := ⊤
instance instDiscreteMeasurableSpaceDisc (Y : Type*) : DiscreteMeasurableSpace (Disc Y) := ⟨fun _ => trivial⟩
instance instFintypeDisc (Y : Type*) [Fintype Y] : Fintype (Disc Y) :=
  Fintype.ofEquiv Y ⟨Disc.mk, Disc.val, fun _ => rfl, fun _ => rfl⟩
instance instNonemptyDisc (Y : Type*) [Nonempty Y] : Nonempty (Disc Y) :=
  ⟨⟨Classical.arbitrary Y⟩⟩

lemma measurable_comp₂ {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {h : β × γ → δ} {f : α → β} {g : α → γ}
    (hh : Measurable h) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => h (f a, g a)) :=
  hh.comp (f := fun a => (f a, g a)) (hf.prodMk hg)

lemma measurable_of_fin_case {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} (tag : α → Fin m) (htag : Measurable tag)
    (f : α → β) (g : Fin m → α → β)
    (hg : ∀ i : Fin m, Measurable (g i))
    (heq : ∀ a, f a = g (tag a) a) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ i : Fin m, (tag ⁻¹' {i}) ∩ (g i ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro ha; exact ⟨tag a, rfl, by rwa [← heq a]⟩
    · rintro ⟨i, rfl, ha⟩; rwa [heq a]
  rw [hpre]
  exact MeasurableSet.iUnion (fun i => (htag (measurableSet_singleton i)).inter (hg i hs))

def subspaceStateEquiv (d : ℕ) :
    SubspaceState d ≃ Fin (d + 1) × (Fin d → Vec d) × (Fin d → ℝ) where
  toFun st := (st.k, st.vecs, st.rews)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instMeasurableSpaceSubspaceState (d : ℕ) : MeasurableSpace (SubspaceState d) :=
  MeasurableSpace.comap (subspaceStateEquiv d) inferInstance

lemma measurable_subspaceState_iff {α : Type*} [MeasurableSpace α] {d : ℕ}
    (f : α → SubspaceState d) :
    Measurable f ↔
      Measurable (fun a => (f a).k) ∧
      Measurable (fun a => (f a).vecs) ∧
      Measurable (fun a => (f a).rews) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceSubspaceState, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  constructor
  · intro h
    exact ⟨measurable_fst.comp h, (measurable_fst.comp measurable_snd).comp h,
      (measurable_snd.comp measurable_snd).comp h⟩
  · rintro ⟨h1, h2, h3⟩
    exact h1.prodMk (h2.prodMk h3)

lemma measurable_subspace_k (d : ℕ) : Measurable (fun st : SubspaceState d => st.k) :=
  ((measurable_subspaceState_iff id).mp measurable_id).1

lemma measurable_subspace_vecs (d : ℕ) : Measurable (fun st : SubspaceState d => st.vecs) :=
  ((measurable_subspaceState_iff id).mp measurable_id).2.1

lemma measurable_subspace_rews (d : ℕ) : Measurable (fun st : SubspaceState d => st.rews) :=
  ((measurable_subspaceState_iff id).mp measurable_id).2.2

lemma measurable_matrix_det {α : Type*} [MeasurableSpace α] {k : ℕ}
    (M : α → Matrix (Fin k) (Fin k) ℝ)
    (hM : ∀ i j : Fin k, Measurable (fun a => M a i j)) :
    Measurable (fun a => (M a).det) := by
  have heq : (fun a => (M a).det) =
      fun a => ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M a (σ i) i := by
    ext a
    simp only [Matrix.det_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum Finset.univ (fun σ _ =>
    measurable_const.mul (Finset.measurable_prod Finset.univ (fun i _ => hM (σ i) i)))

lemma measurable_gramDet {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (u : α → Fin k → Vec d) (hu : ∀ i : Fin k, Measurable (fun a => u a i)) :
    Measurable (fun a => gramDet (u a)) := by
  unfold gramDet gramMatrix
  refine measurable_matrix_det _ (fun i j => ?_)
  exact continuous_inner.measurable.comp ((hu i).prodMk (hu j))

lemma measurable_cramerTheta {α : Type*} [MeasurableSpace α] {d k : ℕ}
    (u : α → Fin k → Vec d) (b : α → Fin k → ℝ)
    (hu : ∀ i : Fin k, Measurable (fun a => u a i))
    (hb : ∀ i : Fin k, Measurable (fun a => b a i)) :
    Measurable (fun a => SubspaceState.cramerTheta (u a) (b a)) := by
  unfold SubspaceState.cramerTheta
  have hdet : Measurable (fun a => (gramMatrix (u a)).det) := measurable_gramDet u hu
  have hadj : ∀ i j : Fin k, Measurable (fun a => (gramMatrix (u a)).adjugate i j) := by
    intro i j
    have heq : (fun a => (gramMatrix (u a)).adjugate i j) =
        fun a => (Matrix.updateRow (gramMatrix (u a)) j (Pi.single i 1)).det := by
      ext a; rw [Matrix.adjugate_apply]
    rw [heq]
    refine measurable_matrix_det _ (fun r c => ?_)
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hr, gramMatrix, Matrix.of_apply]
      exact continuous_inner.measurable.comp ((hu r).prodMk (hu c))
  refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
  have hcoeff : Measurable (fun a =>
      ((gramMatrix (u a)).det)⁻¹ * ((gramMatrix (u a)).adjugate.mulVec (b a) i)) := by
    refine hdet.inv.mul ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ (fun j _ => (hadj i j).mul (hb j))
  exact hcoeff.smul (hu i)

lemma measurable_prefixVecs {d : ℕ} (m : Fin (d + 1)) (i : Fin m.1) :
    Measurable (fun vecs : Fin d → Vec d => SubspaceState.prefixVecs m vecs i) :=
  measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩ : Fin d)

lemma measurable_prefixRews {d : ℕ} (m : Fin (d + 1)) (i : Fin m.1) :
    Measurable (fun rews : Fin d → ℝ => SubspaceState.prefixRews m rews i) :=
  measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩ : Fin d)

lemma measurable_notInSpan (d : ℕ) :
    Measurable (fun q : SubspaceState d × Vec d => q.1.notInSpan q.2) := by
  refine measurable_of_fin_case (fun q => q.1.k) ((measurable_subspace_k d).comp measurable_fst)
    _ (fun m q => if m.1 < d then
      decide (0 < gramDet (Fin.snoc (α := fun _ => Vec d) (SubspaceState.prefixVecs m q.1.vecs) q.2))
      else false) ?_ ?_
  · intro m
    by_cases hm : m.1 < d
    · simp only [hm, ↓reduceIte]
      have hdet : Measurable (fun q : SubspaceState d × Vec d =>
          gramDet (Fin.snoc (α := fun _ => Vec d) (SubspaceState.prefixVecs m q.1.vecs) q.2)) := by
        refine measurable_gramDet _ (fun i => ?_)
        refine Fin.lastCases ?_ ?_ i
        · simpa using measurable_snd
        · intro j
          simpa using (measurable_prefixVecs m j).comp ((measurable_subspace_vecs d).comp measurable_fst)
      exact Measurable.ite (measurableSet_lt measurable_const hdet) measurable_const measurable_const
    · simp only [hm, ↓reduceIte]; exact measurable_const
  · intro q; rfl

lemma measurable_thetaHat (d : ℕ) :
    Measurable (fun st : SubspaceState d => st.thetaHat) := by
  refine measurable_of_fin_case (fun st => st.k) (measurable_subspace_k d) _
    (fun m st => SubspaceState.cramerTheta
      (SubspaceState.prefixVecs m st.vecs) (SubspaceState.prefixRews m st.rews)) ?_ ?_
  · intro m
    exact measurable_cramerTheta _ _
      (fun i => (measurable_prefixVecs m i).comp (measurable_subspace_vecs d))
      (fun i => (measurable_prefixRews m i).comp (measurable_subspace_rews d))
  · intro st; rfl

lemma measurable_update_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : ℕ}
    (i : Fin m) {f : α → Fin m → β} {v : α → β} (hf : Measurable f) (hv : Measurable v) :
    Measurable (fun a => Function.update (f a) i (v a)) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  by_cases hij : j = i
  · subst hij; simpa using hv
  · simpa [Function.update_of_ne hij] using (measurable_pi_apply j).comp hf

lemma measurable_extend (d : ℕ) :
    Measurable (fun q : SubspaceState d × Vec d × ℝ => q.1.extend q.2.1 q.2.2) := by
  refine measurable_of_fin_case (fun q => q.1.k) ((measurable_subspace_k d).comp measurable_fst) _
    (fun m q =>
      if hm : m.1 < d then
        if 0 < gramDet (Fin.snoc (α := fun _ => Vec d) (SubspaceState.prefixVecs m q.1.vecs) q.2.1) then
          ⟨⟨m.1 + 1, Nat.succ_lt_succ hm⟩,
            Function.update q.1.vecs ⟨m.1, hm⟩ q.2.1,
            Function.update q.1.rews ⟨m.1, hm⟩ q.2.2⟩
        else q.1
      else q.1) ?_ ?_
  · intro m
    by_cases hm : m.1 < d
    · simp only [hm, ↓reduceDIte]
      have hdet : Measurable (fun q : SubspaceState d × Vec d × ℝ =>
          gramDet (Fin.snoc (α := fun _ => Vec d) (SubspaceState.prefixVecs m q.1.vecs) q.2.1)) := by
        refine measurable_gramDet _ (fun i => ?_)
        refine Fin.lastCases ?_ ?_ i
        · simpa using measurable_fst.comp measurable_snd
        · intro j
          simpa using (measurable_prefixVecs m j).comp ((measurable_subspace_vecs d).comp measurable_fst)
      refine Measurable.ite (measurableSet_lt measurable_const hdet) ?_ measurable_fst
      rw [measurable_subspaceState_iff]
      exact ⟨measurable_const,
        measurable_update_fin ⟨m.1, hm⟩ ((measurable_subspace_vecs d).comp measurable_fst)
          (measurable_fst.comp measurable_snd),
        measurable_update_fin ⟨m.1, hm⟩ ((measurable_subspace_rews d).comp measurable_fst)
          (measurable_snd.comp measurable_snd)⟩
    · simp only [hm, ↓reduceDIte]; exact measurable_fst
  · intro q; rfl

lemma measurable_extendBatchAux (d : ℕ) :
    ∀ (L : ℕ), Measurable (fun q : (Fin L → Vec d × ℝ) × SubspaceState d × Bool =>
      SubspaceState.extendBatchAux q.1 q.2.1 q.2.2)
  | 0 => (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  | L + 1 => by
    have h0 : Measurable (fun q : (Fin (L + 1) → Vec d × ℝ) × SubspaceState d × Bool => q.1 0) :=
      (measurable_pi_apply 0).comp measurable_fst
    have hst : Measurable (fun q : (Fin (L + 1) → Vec d × ℝ) × SubspaceState d × Bool => q.2.1) :=
      measurable_fst.comp measurable_snd
    have hchg : Measurable (fun q : (Fin (L + 1) → Vec d × ℝ) × SubspaceState d × Bool => q.2.2) :=
      measurable_snd.comp measurable_snd
    have hisNew : Measurable (fun q : (Fin (L + 1) → Vec d × ℝ) × SubspaceState d × Bool =>
        q.2.1.notInSpan (q.1 0).1) :=
      (measurable_notInSpan d).comp (hst.prodMk (measurable_fst.comp h0))
    have hst' : Measurable (fun q : (Fin (L + 1) → Vec d × ℝ) × SubspaceState d × Bool =>
        if q.2.1.notInSpan (q.1 0).1 = true then q.2.1.extend (q.1 0).1 (q.1 0).2 else q.2.1) :=
      Measurable.ite (hisNew (measurableSet_singleton true))
        ((measurable_extend d).comp (hst.prodMk h0)) hst
    have htail : Measurable (fun q : (Fin (L + 1) → Vec d × ℝ) × SubspaceState d × Bool =>
        fun i : Fin L => q.1 i.succ) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_fst)
    have hchg' : Measurable (fun q : (Fin (L + 1) → Vec d × ℝ) × SubspaceState d × Bool =>
        q.2.2 || q.2.1.notInSpan (q.1 0).1) :=
      (measurable_of_countable (fun b : Bool × Bool => b.1 || b.2)).comp (hchg.prodMk hisNew)
    exact (measurable_extendBatchAux d L).comp (htail.prodMk (hst'.prodMk hchg'))

lemma measurable_extendBatch (d L : ℕ) :
    Measurable (fun q : SubspaceState d × (Fin L → Vec d × ℝ) => q.1.extendBatch q.2) :=
  (measurable_extendBatchAux d L).comp
    (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))

-- MeasurableSpace on SPMSCAState p via tuple equivalence
abbrev SPMSCAStateTuple (p : SPMSCAInput) :=
  (Vec p.d × SubspaceState p.d × ℕ × Bool × Bool × Bool) ×
  (Vec p.d × SubspaceState p.d × Vec p.d × ℕ × ℕ × ℕ × ℕ) ×
  ((Fin p.numStages → Vec p.d) × (Fin p.numStages → Vec p.d) × (Fin p.numStages → Vec p.d) ×
    (Fin p.numStages → SubspaceState p.d) × (Fin p.numStages → Bool) ×
    (Fin p.numStages → Bool) × (Fin p.numStages → Bool) × (Fin p.numStages → Bool))

def spmscaStateEquiv (p : SPMSCAInput) : SPMSCAState p ≃ SPMSCAStateTuple p where
  toFun st :=
    ((st.θ, st.subspace, st.u, st.stageActive, st.stageInterrupted, st.stageAccepted),
     (st.θ_stage_start, st.subspace_stage, st.θ_target, st.stageRounds,
      st.totalSteps, st.totalSamples, st.stagesDone),
     (st.stageStartTheta, st.stageEndTheta, st.stageAcceptPreTheta, st.stageSubspace,
      st.stageReached, st.stageUninterrupted, st.stageInterruptedFlag, st.stageAcceptedFlag))
  invFun t :=
    { θ := t.1.1
      subspace := t.1.2.1
      u := t.1.2.2.1
      stageActive := t.1.2.2.2.1
      stageInterrupted := t.1.2.2.2.2.1
      stageAccepted := t.1.2.2.2.2.2
      θ_stage_start := t.2.1.1
      subspace_stage := t.2.1.2.1
      θ_target := t.2.1.2.2.1
      stageRounds := t.2.1.2.2.2.1
      totalSteps := t.2.1.2.2.2.2.1
      totalSamples := t.2.1.2.2.2.2.2.1
      stagesDone := t.2.1.2.2.2.2.2.2
      stageStartTheta := t.2.2.1
      stageEndTheta := t.2.2.2.1
      stageAcceptPreTheta := t.2.2.2.2.1
      stageSubspace := t.2.2.2.2.2.1
      stageReached := t.2.2.2.2.2.2.1
      stageUninterrupted := t.2.2.2.2.2.2.2.1
      stageInterruptedFlag := t.2.2.2.2.2.2.2.2.1
      stageAcceptedFlag := t.2.2.2.2.2.2.2.2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

instance instMeasurableSpaceSPMSCAState (p : SPMSCAInput) : MeasurableSpace (SPMSCAState p) :=
  MeasurableSpace.comap (spmscaStateEquiv p) inferInstance

lemma measurable_spmscaState_of {α : Type*} [MeasurableSpace α] {p : SPMSCAInput}
    (f : α → SPMSCAState p)
    (h1 : Measurable (fun a => (f a).θ))
    (h2 : Measurable (fun a => (f a).subspace))
    (h3 : Measurable (fun a => (f a).u))
    (h4 : Measurable (fun a => (f a).stageActive))
    (h5 : Measurable (fun a => (f a).stageInterrupted))
    (h6 : Measurable (fun a => (f a).stageAccepted))
    (h7 : Measurable (fun a => (f a).θ_stage_start))
    (h8 : Measurable (fun a => (f a).subspace_stage))
    (h9 : Measurable (fun a => (f a).θ_target))
    (h10 : Measurable (fun a => (f a).stageRounds))
    (h11 : Measurable (fun a => (f a).totalSteps))
    (h12 : Measurable (fun a => (f a).totalSamples))
    (h13 : Measurable (fun a => (f a).stagesDone))
    (h14 : Measurable (fun a => (f a).stageStartTheta))
    (h15 : Measurable (fun a => (f a).stageEndTheta))
    (h16 : Measurable (fun a => (f a).stageAcceptPreTheta))
    (h17 : Measurable (fun a => (f a).stageSubspace))
    (h18 : Measurable (fun a => (f a).stageReached))
    (h19 : Measurable (fun a => (f a).stageUninterrupted))
    (h20 : Measurable (fun a => (f a).stageInterruptedFlag))
    (h21 : Measurable (fun a => (f a).stageAcceptedFlag)) :
    Measurable f := by
  rw [measurable_iff_comap_le, instMeasurableSpaceSPMSCAState, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  exact (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk h6))))).prodMk
    ((h7.prodMk (h8.prodMk (h9.prodMk (h10.prodMk (h11.prodMk (h12.prodMk h13)))))).prodMk
      (h14.prodMk (h15.prodMk (h16.prodMk (h17.prodMk (h18.prodMk (h19.prodMk (h20.prodMk h21))))))))

lemma measurable_spmscaState_mk {α : Type*} [MeasurableSpace α] {p : SPMSCAInput}
    {f1 : α → Vec p.d} {f2 : α → SubspaceState p.d} {f3 : α → ℕ}
    {f4 f5 f6 : α → Bool} {f7 : α → Vec p.d} {f8 : α → SubspaceState p.d}
    {f9 : α → Vec p.d} {f10 f11 f12 f13 : α → ℕ}
    {f14 f15 f16 : α → Fin p.numStages → Vec p.d}
    {f17 : α → Fin p.numStages → SubspaceState p.d}
    {f18 f19 f20 f21 : α → Fin p.numStages → Bool}
    (h1 : Measurable f1) (h2 : Measurable f2) (h3 : Measurable f3)
    (h4 : Measurable f4) (h5 : Measurable f5) (h6 : Measurable f6)
    (h7 : Measurable f7) (h8 : Measurable f8) (h9 : Measurable f9)
    (h10 : Measurable f10) (h11 : Measurable f11) (h12 : Measurable f12) (h13 : Measurable f13)
    (h14 : Measurable f14) (h15 : Measurable f15) (h16 : Measurable f16) (h17 : Measurable f17)
    (h18 : Measurable f18) (h19 : Measurable f19) (h20 : Measurable f20) (h21 : Measurable f21) :
    Measurable (fun a => SPMSCAState.mk (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a)
      (f7 a) (f8 a) (f9 a) (f10 a) (f11 a) (f12 a) (f13 a)
      (f14 a) (f15 a) (f16 a) (f17 a) (f18 a) (f19 a) (f20 a) (f21 a)) :=
  measurable_spmscaState_of _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21

lemma measurable_spmscaStateEquiv (p : SPMSCAInput) :
    Measurable (spmscaStateEquiv p) :=
  measurable_iff_comap_le.mpr le_rfl

-- Field projections of SPMSCAState are measurable
lemma measurable_st_θ (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.θ) :=
  (measurable_fst.comp measurable_fst).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_subspace (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.subspace) :=
  (measurable_fst.comp (measurable_snd.comp measurable_fst)).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_u (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.u) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stageActive (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageActive) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stageInterrupted (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageInterrupted) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp measurable_fst))))).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_stageAccepted (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageAccepted) :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp measurable_fst))))).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_θ_stage_start (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.θ_stage_start) :=
  (measurable_fst.comp (measurable_fst.comp measurable_snd)).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_subspace_stage (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.subspace_stage) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_θ_target (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.θ_target) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stageRounds (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageRounds) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_fst.comp measurable_snd))))).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_totalSteps (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.totalSteps) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_fst.comp measurable_snd)))))).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_totalSamples (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.totalSamples) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stagesDone (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stagesDone) :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stageStartTheta (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageStartTheta) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_stageEndTheta (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageEndTheta) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stageAcceptPreTheta (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageAcceptPreTheta) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stageSubspace (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageSubspace) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp measurable_snd))))).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_stageReached (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageReached) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).comp (measurable_spmscaStateEquiv p)
lemma measurable_st_stageUninterrupted (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageUninterrupted) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stageInterruptedFlag (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageInterruptedFlag) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))).comp
    (measurable_spmscaStateEquiv p)
lemma measurable_st_stageAcceptedFlag (p : SPMSCAInput) : Measurable (fun st : SPMSCAState p => st.stageAcceptedFlag) :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))).comp
    (measurable_spmscaStateEquiv p)

-- Joint measurability of φ, softmaxPolicy, meanFeature, reward, and SPMSCA transitions
lemma measurable_φ_pair {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) :
    Measurable (fun q : X × Disc Y => I.φ q.1 q.2.val) := by
  intro s hs
  have hpre : (fun q : X × Disc Y => I.φ q.1 q.2.val) ⁻¹' s =
      ⋃ y : Y, ((fun x => I.φ x y) ⁻¹' s) ×ˢ {Disc.mk y} := by
    ext ⟨x, ⟨y⟩⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion (fun y => (I.hφ_meas y hs).prod trivial)

lemma measurable_softmaxPolicy_joint {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {d : ℕ} (I : BanditInstance X Y d) (y : Y) :
    Measurable (fun q : Vec d × X => softmaxPolicy I.φ q.1 q.2 y) := by
  unfold softmaxPolicy softmaxZ
  have hterm : ∀ y' : Y, Measurable (fun q : Vec d × X => Real.exp (inner ℝ (I.φ q.2 y') q.1)) :=
    fun y' => Real.continuous_exp.measurable.comp
      (continuous_inner.measurable.comp (((I.hφ_meas y').comp measurable_snd).prodMk measurable_fst))
  exact (hterm y).div (Finset.measurable_sum Finset.univ (fun y' _ => hterm y'))

lemma measurable_meanFeature_joint {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {d : ℕ} (I : BanditInstance X Y d) :
    Measurable (fun q : Vec d × X => meanFeature I.φ q.1 q.2) := by
  unfold meanFeature
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  exact (measurable_softmaxPolicy_joint I y).smul ((I.hφ_meas y).comp measurable_snd)

lemma measurable_reward_pair {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) :
    Measurable (fun q : X × Disc Y => reward I.φ I.θ_star q.1 q.2.val) := by
  unfold reward
  exact continuous_inner.measurable.comp ((measurable_φ_pair I).prodMk measurable_const)

-- Tonelli measurability for nonnegative bounded μ-integrals
def probOutsideSpan {X Y : Type*} [MeasurableSpace X] [Fintype Y] {d : ℕ}
    (μ : Measure X) (φ : X → Y → Vec d) (θ : Vec d) (st : SubspaceState d) : ℝ :=
  ∫ x, ∑ y : Y, softmaxPolicy φ θ x y * (if st.notInSpan (φ x y) then (1 : ℝ) else 0) ∂μ

lemma measurable_integral_nonneg {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {F : α × X → ℝ}
    (hF : Measurable F) (hnn : ∀ a x, 0 ≤ F (a, x)) :
    Measurable (fun a => ∫ x, F (a, x) ∂μ) := by
  have heq : (fun a => ∫ x, F (a, x) ∂μ) =
      fun a => (∫⁻ x, ENNReal.ofReal (F (a, x)) ∂μ).toReal := by
    ext a
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x => hnn a x))
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [heq]
  exact ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp hF).lintegral_prod_right'

lemma measurable_EDrop {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    Measurable (fun q : Vec p.d × Vec p.d => EDrop p I.μ I.φ I.θ_star q.1 q.2) := by
  unfold EDrop
  refine measurable_integral_nonneg
    (F := fun r : (Vec p.d × Vec p.d) × X =>
      ∑ y : Y, softmaxPolicy I.φ r.1.2 r.2 y * hDrop p I.φ I.θ_star r.1.1 r.1.2 r.2 y) ?_
    (fun q x =>
      Finset.sum_nonneg (fun y _ =>
        mul_nonneg (softmaxPolicy_nonneg I.φ q.2 x y) (hDrop_nonneg p I.φ I.θ_star q.1 q.2 x y)))
  have h1 : Measurable (fun r : (Vec p.d × Vec p.d) × X => r.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun r : (Vec p.d × Vec p.d) × X => r.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun r : (Vec p.d × Vec p.d) × X => r.2) := measurable_snd
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  have hpi : Measurable (fun r : (Vec p.d × Vec p.d) × X => softmaxPolicy I.φ r.1.2 r.2 y) :=
    measurable_comp₂ (measurable_softmaxPolicy_joint I y) h2 hx
  have hmean : Measurable (fun r : (Vec p.d × Vec p.d) × X => meanFeature I.φ r.1.2 r.2) :=
    measurable_comp₂ (measurable_meanFeature_joint I) h2 hx
  have hs : Measurable (fun r : (Vec p.d × Vec p.d) × X =>
      sTilde I.φ r.1.1 r.1.2 r.2 y) :=
    measurable_comp₂ continuous_inner.measurable (((I.hφ_meas y).comp hx).sub hmean) (h1.sub h2)
  have hdrop : Measurable (fun r : (Vec p.d × Vec p.d) × X =>
      hDrop p I.φ I.θ_star r.1.1 r.1.2 r.2 y) := by
    unfold hDrop hDropVal
    refine Measurable.ite
      (measurableSet_le measurable_const ((I.measurable_reward y).comp hx))
      (((measurable_const.max hs).pow_const 2).div_const _) measurable_const
  exact hpi.mul hdrop

lemma measurable_probOutsideSpan {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {d : ℕ} (I : BanditInstance X Y d) :
    Measurable (fun q : Vec d × SubspaceState d => probOutsideSpan I.μ I.φ q.1 q.2) := by
  unfold probOutsideSpan
  refine measurable_integral_nonneg
    (F := fun r : (Vec d × SubspaceState d) × X =>
      ∑ y : Y, softmaxPolicy I.φ r.1.1 r.2 y * (if r.1.2.notInSpan (I.φ r.2 y) then (1 : ℝ) else 0)) ?_
    (fun q x =>
      Finset.sum_nonneg (fun y _ => by
        refine mul_nonneg (softmaxPolicy_nonneg I.φ q.1 x y) ?_
        split_ifs <;> norm_num))
  have h1 : Measurable (fun r : (Vec d × SubspaceState d) × X => r.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun r : (Vec d × SubspaceState d) × X => r.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun r : (Vec d × SubspaceState d) × X => r.2) := measurable_snd
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  have hpi : Measurable (fun r : (Vec d × SubspaceState d) × X => softmaxPolicy I.φ r.1.1 r.2 y) :=
    measurable_comp₂ (measurable_softmaxPolicy_joint I y) h1 hx
  have hns : Measurable (fun r : (Vec d × SubspaceState d) × X => r.1.2.notInSpan (I.φ r.2 y)) :=
    measurable_comp₂ (measurable_notInSpan d) h2 ((I.hφ_meas y).comp hx)
  exact hpi.mul (Measurable.ite (hns (measurableSet_singleton true)) measurable_const measurable_const)

-- Measurability of SPMSCA transitions on raw observations (rewards attached by environment)
def attachRewPair {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (z : X × Disc Y) : X × Y × ℝ :=
  (z.1, z.2.val, reward I.φ I.θ_star z.1 z.2.val)

def attachRewBatch {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d L : ℕ}
    (I : BanditInstance X Y d) (b : Fin L → X × Disc Y) : Fin L → X × Y × ℝ :=
  fun i => attachRewPair I (b i)

lemma measurable_empiricalDrop {α X Y : Type*} [MeasurableSpace α] [MeasurableSpace X]
    [Fintype Y] [Nonempty Y] (p : SPMSCAInput) (I : BanditInstance X Y p.d)
    {ftgt fθ : α → Vec p.d} {fb : α → Fin p.LTest → X × Disc Y}
    (htgt : Measurable ftgt) (hθ : Measurable fθ) (hb : Measurable fb) :
    Measurable (fun a => empiricalDrop p I.φ (ftgt a) (fθ a) (attachRewBatch I (fb a))) := by
  unfold empiricalDrop attachRewBatch attachRewPair hDropVal sTilde
  refine measurable_const.mul (Finset.measurable_sum Finset.univ (fun i _ => ?_))
  have hp : Measurable (fun a => fb a i) := (measurable_pi_apply i).comp hb
  have hri : Measurable (fun a => reward I.φ I.θ_star (fb a i).1 (fb a i).2.val) :=
    (measurable_reward_pair I).comp hp
  have hφi : Measurable (fun a => I.φ (fb a i).1 (fb a i).2.val) :=
    (measurable_φ_pair I).comp hp
  have hmean : Measurable (fun a => meanFeature I.φ (fθ a) (fb a i).1) :=
    measurable_comp₂ (measurable_meanFeature_joint I) hθ (measurable_fst.comp hp)
  have hsi : Measurable (fun a =>
      inner ℝ (I.φ (fb a i).1 (fb a i).2.val - meanFeature I.φ (fθ a) (fb a i).1) (ftgt a - fθ a)) :=
    measurable_comp₂ continuous_inner.measurable (hφi.sub hmean) (htgt.sub hθ)
  exact Measurable.ite (measurableSet_le measurable_const hri)
    (((measurable_const.max hsi).pow_const 2).div_const _) measurable_const

lemma measurable_startStageIfNeeded (p : SPMSCAInput) (j : Fin p.numStages) (b : Fin p.BMax) :
    Measurable (SPMSCAState.startStageIfNeeded p j b) := by
  unfold SPMSCAState.startStageIfNeeded
  by_cases hb : b.1 = 0
  · simp only [hb, ↓reduceIte]
    refine Measurable.ite (measurableSet_lt (measurable_st_u p) measurable_const) ?_ ?_
    · refine measurable_spmscaState_mk
        (measurable_st_θ p) (measurable_st_subspace p) (measurable_st_u p)
        measurable_const measurable_const measurable_const
        (measurable_st_θ p) (measurable_st_subspace p)
        ((measurable_st_θ p).add (measurable_const.smul ((measurable_thetaHat p.d).comp (measurable_st_subspace p))))
        measurable_const (measurable_st_totalSteps p) (measurable_st_totalSamples p)
        (measurable_st_stagesDone p)
        (measurable_update_fin j (measurable_st_stageStartTheta p) (measurable_st_θ p))
        (measurable_st_stageEndTheta p) (measurable_st_stageAcceptPreTheta p)
        (measurable_update_fin j (measurable_st_stageSubspace p) (measurable_st_subspace p))
        (measurable_update_fin j (measurable_st_stageReached p) measurable_const)
        (measurable_st_stageUninterrupted p) (measurable_st_stageInterruptedFlag p)
        (measurable_st_stageAcceptedFlag p)
    · refine measurable_spmscaState_mk
        (measurable_st_θ p) (measurable_st_subspace p) (measurable_st_u p)
        measurable_const measurable_const measurable_const
        (measurable_st_θ_stage_start p) (measurable_st_subspace_stage p) (measurable_st_θ_target p)
        (measurable_st_stageRounds p) (measurable_st_totalSteps p) (measurable_st_totalSamples p)
        (measurable_st_stagesDone p) (measurable_st_stageStartTheta p) (measurable_st_stageEndTheta p)
        (measurable_st_stageAcceptPreTheta p) (measurable_st_stageSubspace p)
        (measurable_st_stageReached p) (measurable_st_stageUninterrupted p)
        (measurable_st_stageInterruptedFlag p) (measurable_st_stageAcceptedFlag p)
  · simp only [hb, ↓reduceIte]; exact measurable_id

lemma measurable_freezeStep_obs {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages) (b : Fin p.BMax) :
    Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) =>
      SPMSCAState.freezeStep p I.φ j b q.1 (attachRewBatch I q.2)) := by
  have hst : Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) =>
      SPMSCAState.startStageIfNeeded p j b q.1) :=
    (measurable_startStageIfNeeded p j b).comp measurable_fst
  have hθ := (measurable_st_θ p).comp hst
  have hsub := (measurable_st_subspace p).comp hst
  have hu := (measurable_st_u p).comp hst
  have hact := (measurable_st_stageActive p).comp hst
  have htgt := (measurable_st_θ_target p).comp hst
  have hpair : ∀ i : Fin p.LTest,
      Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) => q.2 i) :=
    fun i => (measurable_pi_apply i).comp measurable_snd
  have hφi : ∀ i : Fin p.LTest,
      Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) => I.φ (q.2 i).1 (q.2 i).2.val) :=
    fun i => (measurable_φ_pair I).comp (hpair i)
  have hri : ∀ i : Fin p.LTest,
      Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) =>
        reward I.φ I.θ_star (q.2 i).1 (q.2 i).2.val) :=
    fun i => (measurable_reward_pair I).comp (hpair i)
  have hmeani : ∀ i : Fin p.LTest,
      Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) =>
        meanFeature I.φ (SPMSCAState.startStageIfNeeded p j b q.1).θ (q.2 i).1) :=
    fun i => measurable_comp₂ (measurable_meanFeature_joint I) hθ (measurable_fst.comp (hpair i))
  have hg : Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) =>
      unclippedBatchGrad I.φ (SPMSCAState.startStageIfNeeded p j b q.1).θ (attachRewBatch I q.2)) := by
    unfold unclippedBatchGrad attachRewBatch attachRewPair
    exact measurable_const.smul
      (Finset.measurable_sum Finset.univ (fun i _ => (hri i).smul ((hφi i).sub (hmeani i))))
  have hθ' : Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) =>
      (SPMSCAState.startStageIfNeeded p j b q.1).θ +
        p.ηTiny • unclippedBatchGrad I.φ (SPMSCAState.startStageIfNeeded p j b q.1).θ (attachRewBatch I q.2)) :=
    hθ.add (measurable_const.smul hg)
  have hEhat : Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) =>
      empiricalDrop p I.φ (SPMSCAState.startStageIfNeeded p j b q.1).θ_target
        (SPMSCAState.startStageIfNeeded p j b q.1).θ (attachRewBatch I q.2)) :=
    measurable_empiricalDrop p I htgt hθ measurable_snd
  have hext : Measurable (fun q : SPMSCAState p × (Fin p.LTest → X × Disc Y) =>
      (SPMSCAState.startStageIfNeeded p j b q.1).subspace.extendBatch
        (fun i => (I.φ (q.2 i).1 (q.2 i).2.val, reward I.φ I.θ_star (q.2 i).1 (q.2 i).2.val))) :=
    measurable_comp₂ (measurable_extendBatch p.d p.LTest) hsub
      (measurable_pi_lambda _ (fun i => (hφi i).prodMk (hri i)))
  unfold SPMSCAState.freezeStep
  refine Measurable.ite (((measurable_of_countable Bool.not).comp hact) (measurableSet_singleton true)) hst ?_
  refine Measurable.ite ((measurable_snd.comp hext) (measurableSet_singleton true)) ?_ ?_
  · refine measurable_spmscaState_mk hθ' (measurable_fst.comp hext) hu
      measurable_const measurable_const ((measurable_st_stageAccepted p).comp hst)
      ((measurable_st_θ_stage_start p).comp hst) ((measurable_st_subspace_stage p).comp hst) htgt
      (((measurable_st_stageRounds p).comp hst).add measurable_const)
      (((measurable_st_totalSteps p).comp hst).add measurable_const)
      (((measurable_st_totalSamples p).comp hst).add measurable_const)
      measurable_const ((measurable_st_stageStartTheta p).comp hst)
      (measurable_update_fin j ((measurable_st_stageEndTheta p).comp hst) hθ')
      ((measurable_st_stageAcceptPreTheta p).comp hst) ((measurable_st_stageSubspace p).comp hst)
      ((measurable_st_stageReached p).comp hst) ((measurable_st_stageUninterrupted p).comp hst)
      (measurable_update_fin j ((measurable_st_stageInterruptedFlag p).comp hst) measurable_const)
      ((measurable_st_stageAcceptedFlag p).comp hst)
  · refine Measurable.ite (measurableSet_le hEhat measurable_const) ?_ ?_
    · refine measurable_spmscaState_mk hθ' hsub (hu.add measurable_const)
        measurable_const ((measurable_st_stageInterrupted p).comp hst) measurable_const
        ((measurable_st_θ_stage_start p).comp hst) ((measurable_st_subspace_stage p).comp hst) htgt
        (((measurable_st_stageRounds p).comp hst).add measurable_const)
        (((measurable_st_totalSteps p).comp hst).add measurable_const)
        (((measurable_st_totalSamples p).comp hst).add measurable_const)
        measurable_const ((measurable_st_stageStartTheta p).comp hst)
        (measurable_update_fin j ((measurable_st_stageEndTheta p).comp hst) hθ')
        (measurable_update_fin j ((measurable_st_stageAcceptPreTheta p).comp hst) hθ)
        ((measurable_st_stageSubspace p).comp hst) ((measurable_st_stageReached p).comp hst)
        (measurable_update_fin j ((measurable_st_stageUninterrupted p).comp hst) measurable_const)
        ((measurable_st_stageInterruptedFlag p).comp hst)
        (measurable_update_fin j ((measurable_st_stageAcceptedFlag p).comp hst) measurable_const)
    · refine measurable_spmscaState_mk hθ' hsub hu
        hact ((measurable_st_stageInterrupted p).comp hst) ((measurable_st_stageAccepted p).comp hst)
        ((measurable_st_θ_stage_start p).comp hst) ((measurable_st_subspace_stage p).comp hst) htgt
        (((measurable_st_stageRounds p).comp hst).add measurable_const)
        (((measurable_st_totalSteps p).comp hst).add measurable_const)
        (((measurable_st_totalSamples p).comp hst).add measurable_const)
        ((measurable_st_stagesDone p).comp hst) ((measurable_st_stageStartTheta p).comp hst)
        ((measurable_st_stageEndTheta p).comp hst) ((measurable_st_stageAcceptPreTheta p).comp hst)
        ((measurable_st_stageSubspace p).comp hst) ((measurable_st_stageReached p).comp hst)
        ((measurable_st_stageUninterrupted p).comp hst)
        ((measurable_st_stageInterruptedFlag p).comp hst)
        ((measurable_st_stageAcceptedFlag p).comp hst)

lemma measurable_updateStepSize_obs {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      SPMSCAState.updateStepSize p I.φ q.1 (attachRewPair I q.2)) := by
  have hfst : Measurable (Prod.fst : SPMSCAState p × (X × Disc Y) → SPMSCAState p) := measurable_fst
  have hθ := (measurable_st_θ p).comp hfst
  have hsubs := (measurable_st_subspace_stage p).comp hfst
  have htgt := (measurable_st_θ_target p).comp hfst
  have hφ : Measurable (fun q : SPMSCAState p × (X × Disc Y) => I.φ q.2.1 q.2.2.val) :=
    (measurable_φ_pair I).comp measurable_snd
  have hr : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      reward I.φ I.θ_star q.2.1 q.2.2.val) :=
    (measurable_reward_pair I).comp measurable_snd
  have hmean : Measurable (fun q : SPMSCAState p × (X × Disc Y) => meanFeature I.φ q.1.θ q.2.1) :=
    measurable_comp₂ (measurable_meanFeature_joint I) hθ (measurable_fst.comp measurable_snd)
  have hψ : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      I.φ q.2.1 q.2.2.val - meanFeature I.φ q.1.θ q.2.1) := hφ.sub hmean
  have hns : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      q.1.subspace_stage.notInSpan (I.φ q.2.1 q.2.2.val)) :=
    measurable_comp₂ (measurable_notInSpan p.d) hsubs hφ
  have hs : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      sTilde I.φ q.1.θ_target q.1.θ q.2.1 q.2.2.val) :=
    measurable_comp₂ continuous_inner.measurable hψ (htgt.sub hθ)
  unfold SPMSCAState.updateStepSize attachRewPair
  refine Measurable.ite (hns (measurableSet_singleton true)) measurable_const ?_
  exact Measurable.ite
    ((measurableSet_le measurable_const hr).inter (measurableSet_lt measurable_const hs))
    (hs.div (measurable_const.mul hr)) measurable_const

lemma measurable_updateStep_theta {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      q.1.θ + SPMSCAState.updateStepSize p I.φ q.1 (attachRewPair I q.2) •
        ((attachRewPair I q.2).2.2 •
          (I.φ (attachRewPair I q.2).1 (attachRewPair I q.2).2.1 -
            meanFeature I.φ q.1.θ (attachRewPair I q.2).1))) := by
  have hfst : Measurable (Prod.fst : SPMSCAState p × (X × Disc Y) → SPMSCAState p) := measurable_fst
  have hθ := (measurable_st_θ p).comp hfst
  have hφ : Measurable (fun q : SPMSCAState p × (X × Disc Y) => I.φ q.2.1 q.2.2.val) :=
    (measurable_φ_pair I).comp measurable_snd
  have hr : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      reward I.φ I.θ_star q.2.1 q.2.2.val) :=
    (measurable_reward_pair I).comp measurable_snd
  have hmean : Measurable (fun q : SPMSCAState p × (X × Disc Y) => meanFeature I.φ q.1.θ q.2.1) :=
    measurable_comp₂ (measurable_meanFeature_joint I) hθ (measurable_fst.comp measurable_snd)
  have hψ : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      I.φ q.2.1 q.2.2.val - meanFeature I.φ q.1.θ q.2.1) := hφ.sub hmean
  exact hθ.add ((measurable_updateStepSize_obs p I).smul (hr.smul hψ))

lemma measurable_updateStep_obs_inSpan {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages) (b : Fin p.BMax) :
    Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      let sample := attachRewPair I q.2
      let ψ := I.φ sample.1 sample.2.1 - meanFeature I.φ q.1.θ sample.1
      let θ' := q.1.θ + SPMSCAState.updateStepSize p I.φ q.1 sample • (sample.2.2 • ψ)
      if b.1 + 1 = p.BMax then
        { q.1 with
          θ := θ'
          u := q.1.u + 1
          stageActive := false
          stageRounds := q.1.stageRounds + 1
          totalSteps := q.1.totalSteps + 1
          totalSamples := q.1.totalSamples + 1
          stagesDone := j.1 + 1
          stageEndTheta := Function.update q.1.stageEndTheta j θ'
          stageUninterrupted := Function.update q.1.stageUninterrupted j true }
      else
        { q.1 with
          θ := θ'
          stageRounds := q.1.stageRounds + 1
          totalSteps := q.1.totalSteps + 1
          totalSamples := q.1.totalSamples + 1 }) := by
  have hfst : Measurable (Prod.fst : SPMSCAState p × (X × Disc Y) → SPMSCAState p) := measurable_fst
  have hsub := (measurable_st_subspace p).comp hfst
  have hsubs := (measurable_st_subspace_stage p).comp hfst
  have hu := (measurable_st_u p).comp hfst
  have hact := (measurable_st_stageActive p).comp hfst
  have htgt := (measurable_st_θ_target p).comp hfst
  have hθ' := measurable_updateStep_theta p I
  by_cases hlast : b.1 + 1 = p.BMax
  · simp_rw [if_pos hlast]
    exact measurable_spmscaState_mk hθ' hsub (hu.add measurable_const)
      measurable_const ((measurable_st_stageInterrupted p).comp hfst)
      ((measurable_st_stageAccepted p).comp hfst)
      ((measurable_st_θ_stage_start p).comp hfst) hsubs htgt
      (((measurable_st_stageRounds p).comp hfst).add measurable_const)
      (((measurable_st_totalSteps p).comp hfst).add measurable_const)
      (((measurable_st_totalSamples p).comp hfst).add measurable_const)
      measurable_const ((measurable_st_stageStartTheta p).comp hfst)
      (measurable_update_fin j ((measurable_st_stageEndTheta p).comp hfst) hθ')
      ((measurable_st_stageAcceptPreTheta p).comp hfst)
      ((measurable_st_stageSubspace p).comp hfst)
      ((measurable_st_stageReached p).comp hfst)
      (measurable_update_fin j ((measurable_st_stageUninterrupted p).comp hfst) measurable_const)
      ((measurable_st_stageInterruptedFlag p).comp hfst)
      ((measurable_st_stageAcceptedFlag p).comp hfst)
  · simp_rw [if_neg hlast]
    exact measurable_spmscaState_mk hθ' hsub hu
      hact ((measurable_st_stageInterrupted p).comp hfst)
      ((measurable_st_stageAccepted p).comp hfst)
      ((measurable_st_θ_stage_start p).comp hfst) hsubs htgt
      (((measurable_st_stageRounds p).comp hfst).add measurable_const)
      (((measurable_st_totalSteps p).comp hfst).add measurable_const)
      (((measurable_st_totalSamples p).comp hfst).add measurable_const)
      ((measurable_st_stagesDone p).comp hfst)
      ((measurable_st_stageStartTheta p).comp hfst)
      ((measurable_st_stageEndTheta p).comp hfst)
      ((measurable_st_stageAcceptPreTheta p).comp hfst)
      ((measurable_st_stageSubspace p).comp hfst)
      ((measurable_st_stageReached p).comp hfst)
      ((measurable_st_stageUninterrupted p).comp hfst)
      ((measurable_st_stageInterruptedFlag p).comp hfst)
      ((measurable_st_stageAcceptedFlag p).comp hfst)

lemma measurable_ite_bool {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {b : α → Bool} {f g : α → β} (hb : Measurable b) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => if b a = true then f a else g a) := by
  intro s hs
  have hpre : (fun a => if b a = true then f a else g a) ⁻¹' s =
      ((b ⁻¹' {true}) ∩ (f ⁻¹' s)) ∪ ((b ⁻¹' {false}) ∩ (g ⁻¹' s)) := by
    ext a; cases h : b a <;> simp [h]
  rw [hpre]
  exact ((hb (measurableSet_singleton true)).inter (hf hs)).union
    ((hb (measurableSet_singleton false)).inter (hg hs))

lemma measurable_updateStep_obs_outSpan {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages) :
    Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      let sample := attachRewPair I q.2
      let ψ := I.φ sample.1 sample.2.1 - meanFeature I.φ q.1.θ sample.1
      let θ' := q.1.θ + SPMSCAState.updateStepSize p I.φ q.1 sample • (sample.2.2 • ψ)
      let sub' := q.1.subspace.extend (I.φ sample.1 sample.2.1) sample.2.2
      { q.1 with
        θ := θ'
        subspace := sub'
        stageActive := false
        stageInterrupted := true
        stageRounds := q.1.stageRounds + 1
        totalSteps := q.1.totalSteps + 1
        totalSamples := q.1.totalSamples + 1
        stagesDone := j.1 + 1
        stageEndTheta := Function.update q.1.stageEndTheta j θ'
        stageInterruptedFlag := Function.update q.1.stageInterruptedFlag j true }) := by
  have hfst : Measurable (Prod.fst : SPMSCAState p × (X × Disc Y) → SPMSCAState p) := measurable_fst
  have hsub : Measurable (fun q : SPMSCAState p × (X × Disc Y) => q.1.subspace) :=
    (measurable_st_subspace p).comp hfst
  have hsubs := (measurable_st_subspace_stage p).comp hfst
  have hu := (measurable_st_u p).comp hfst
  have htgt := (measurable_st_θ_target p).comp hfst
  have hφ : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      I.φ (attachRewPair I q.2).1 (attachRewPair I q.2).2.1) :=
    (measurable_φ_pair I).comp measurable_snd
  have hr : Measurable (fun q : SPMSCAState p × (X × Disc Y) => (attachRewPair I q.2).2.2) :=
    (measurable_reward_pair I).comp measurable_snd
  have hθ' := measurable_updateStep_theta p I
  have hext : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      q.1.subspace.extend (I.φ (attachRewPair I q.2).1 (attachRewPair I q.2).2.1)
        (attachRewPair I q.2).2.2) :=
    (measurable_extend p.d).comp
      (f := fun q : SPMSCAState p × (X × Disc Y) =>
        (q.1.subspace, (I.φ (attachRewPair I q.2).1 (attachRewPair I q.2).2.1, (attachRewPair I q.2).2.2)))
      (hsub.prodMk (hφ.prodMk hr))
  exact measurable_spmscaState_mk hθ' hext hu
    measurable_const measurable_const ((measurable_st_stageAccepted p).comp hfst)
    ((measurable_st_θ_stage_start p).comp hfst) hsubs htgt
    (((measurable_st_stageRounds p).comp hfst).add measurable_const)
    (((measurable_st_totalSteps p).comp hfst).add measurable_const)
    (((measurable_st_totalSamples p).comp hfst).add measurable_const)
    measurable_const ((measurable_st_stageStartTheta p).comp hfst)
    (measurable_update_fin j ((measurable_st_stageEndTheta p).comp hfst) hθ')
    ((measurable_st_stageAcceptPreTheta p).comp hfst)
    ((measurable_st_stageSubspace p).comp hfst)
    ((measurable_st_stageReached p).comp hfst)
    ((measurable_st_stageUninterrupted p).comp hfst)
    (measurable_update_fin j ((measurable_st_stageInterruptedFlag p).comp hfst) measurable_const)
    ((measurable_st_stageAcceptedFlag p).comp hfst)

lemma measurable_updateStep_obs {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages) (b : Fin p.BMax) :
    Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      SPMSCAState.updateStep p I.φ j b q.1 (attachRewPair I q.2)) := by
  have hfst : Measurable (Prod.fst : SPMSCAState p × (X × Disc Y) → SPMSCAState p) := measurable_fst
  have hsubs := (measurable_st_subspace_stage p).comp hfst
  have hact := (measurable_st_stageActive p).comp hfst
  have hφ : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      I.φ (attachRewPair I q.2).1 (attachRewPair I q.2).2.1) :=
    (measurable_φ_pair I).comp measurable_snd
  have hns_att : Measurable (fun q : SPMSCAState p × (X × Disc Y) =>
      q.1.subspace_stage.notInSpan (I.φ (attachRewPair I q.2).1 (attachRewPair I q.2).2.1)) :=
    measurable_comp₂ (measurable_notInSpan p.d) hsubs hφ
  have hnot_act : Measurable (fun q : SPMSCAState p × (X × Disc Y) => !q.1.stageActive) :=
    (measurable_of_countable Bool.not).comp hact
  unfold SPMSCAState.updateStep
  exact measurable_ite_bool hnot_act hfst
    (measurable_ite_bool hns_att
      (measurable_updateStep_obs_outSpan p I j)
      (measurable_updateStep_obs_inSpan p I j b))

-- Section 10: Canonical Fixed-Horizon Markov-Kernel Trajectory Space & Nested Filtration

def pairMeasure {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (θ : Vec d) : Measure (X × Disc Y) :=
  (I.μ.prod Measure.count).withDensity (fun q => ENNReal.ofReal (softmaxPolicy I.φ θ q.1 q.2.val))

lemma lintegral_pairMeasure {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (θ : Vec d) {f : X × Disc Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(pairMeasure I θ) =
      ∫⁻ x, ∑ y : Y, ENNReal.ofReal (softmaxPolicy I.φ θ x y) * f (x, ⟨y⟩) ∂I.μ := by
  have hd_meas : Measurable (fun q : X × Disc Y =>
      ENNReal.ofReal (softmaxPolicy I.φ θ q.1 q.2.val)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    intro s hs
    have hpre : (fun q : X × Disc Y => softmaxPolicy I.φ θ q.1 q.2.val) ⁻¹' s =
        ⋃ y : Y, ((fun x => softmaxPolicy I.φ θ x y) ⁻¹' s) ×ˢ {Disc.mk y} := by
      ext ⟨x, ⟨y⟩⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion (fun y => (I.measurable_softmaxPolicy θ y hs).prod trivial)
  unfold pairMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hd_meas hf]
  simp only [Pi.mul_apply]
  haveI : SFinite (Measure.count : Measure (Disc Y)) := inferInstance
  rw [lintegral_prod _ (hd_meas.mul hf).aemeasurable]
  refine lintegral_congr (fun x => ?_)
  rw [lintegral_count, tsum_fintype]
  exact Fintype.sum_equiv ⟨Disc.val, Disc.mk, fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

lemma isProbabilityMeasure_pairMeasure {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {d : ℕ} (I : BanditInstance X Y d) (θ : Vec d) :
    IsProbabilityMeasure (pairMeasure I θ) := by
  constructor
  rw [← lintegral_one, lintegral_pairMeasure I θ measurable_const]
  have h1 : ∀ x : X, ∑ y : Y, ENNReal.ofReal (softmaxPolicy I.φ θ x y) * 1 = 1 := fun x => by
    simp only [mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => softmaxPolicy_nonneg I.φ θ x y),
      softmaxPolicy_sum_eq_one, ENNReal.ofReal_one]
  simp_rw [h1, lintegral_one, measure_univ]

def pairKernel {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) : Kernel (Vec d) (X × Disc Y) where
  toFun := pairMeasure I
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have heq : (fun θ => pairMeasure I θ s) =
        fun θ => ∫⁻ x, ∑ y : Y,
          ENNReal.ofReal (softmaxPolicy I.φ θ x y) * s.indicator 1 (x, ⟨y⟩) ∂I.μ := by
      ext θ
      rw [← lintegral_indicator_one hs]
      exact lintegral_pairMeasure I θ (f := s.indicator (1 : X × Disc Y → ℝ≥0∞))
        (measurable_const.indicator hs)
    rw [heq]
    have hjoint : Measurable (fun q : Vec d × X => ∑ y : Y,
        ENNReal.ofReal (softmaxPolicy I.φ q.1 q.2 y) * s.indicator 1 (q.2, ⟨y⟩)) := by
      refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
      have hpi := ENNReal.measurable_ofReal.comp (measurable_softmaxPolicy_joint I y)
      have hind : Measurable (fun q : Vec d × X => s.indicator (1 : X × Disc Y → ℝ≥0∞) (q.2, ⟨y⟩)) :=
        (measurable_const.indicator hs).comp (measurable_snd.prodMk measurable_const)
      exact hpi.mul hind
    exact hjoint.lintegral_prod_right'

instance instIsMarkovKernelPairKernel {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {d : ℕ} (I : BanditInstance X Y d) : IsMarkovKernel (pairKernel I) :=
  ⟨fun θ => isProbabilityMeasure_pairMeasure I θ⟩

-- L-fold i.i.d. product Markov kernel
def iidKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] : ∀ L : ℕ, Kernel α (Fin L → β)
  | 0 => Kernel.deterministic (fun _ => Fin.elim0) measurable_const
  | L + 1 => (κ.prod (iidKernel κ L)).map (fun q => Fin.cons q.1 q.2)

lemma measurable_finCons {β : Type*} [MeasurableSpace β] {L : ℕ} :
    Measurable (fun q : β × (Fin L → β) => Fin.cons (α := fun _ => β) q.1 q.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  refine Fin.cases ?_ ?_ i
  · simpa using measurable_fst
  · intro j; simpa using (measurable_pi_apply j).comp measurable_snd

instance instIsMarkovKernelIidKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] : ∀ L : ℕ, IsMarkovKernel (iidKernel κ L)
  | 0 => by
    dsimp only [iidKernel]
    infer_instance
  | L + 1 => by
    dsimp only [iidKernel]
    haveI : IsMarkovKernel (iidKernel κ L) := instIsMarkovKernelIidKernel κ L
    haveI : IsMarkovKernel (κ.prod (iidKernel κ L)) := inferInstance
    exact ⟨fun a => by
      rw [Kernel.map_apply _ (@measurable_finCons β _ L)]
      exact Measure.isProbabilityMeasure_map (@measurable_finCons β _ L).aemeasurable⟩

lemma lintegral_iidKernel_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    ∀ (L : ℕ) (a : α) {f : β → ℝ≥0∞}, Measurable f →
      ∫⁻ b, ∏ i : Fin L, f (b i) ∂(iidKernel κ L a) = (∫⁻ z, f z ∂(κ a)) ^ L
  | 0, a, _, _ => by
    simp [iidKernel, Kernel.deterministic_apply]
  | L + 1, a, f, hf => by
    haveI : IsMarkovKernel (iidKernel κ L) := instIsMarkovKernelIidKernel κ L
    dsimp only [iidKernel]
    have hprod_meas : Measurable (fun b : Fin (L + 1) → β => ∏ i : Fin (L + 1), f (b i)) :=
      Finset.measurable_prod Finset.univ (fun i _ => hf.comp (measurable_pi_apply i))
    rw [Kernel.lintegral_map _ (@measurable_finCons β _ L) a hprod_meas]
    have hcomp_meas : Measurable (fun q : β × (Fin L → β) =>
        ∏ i : Fin (L + 1), f (Fin.cons (α := fun _ => β) q.1 q.2 i)) :=
      hprod_meas.comp (@measurable_finCons β _ L)
    rw [Kernel.lintegral_prod _ _ a hcomp_meas]
    have hsplit : ∀ (z : β) (b : Fin L → β),
        ∏ i : Fin (L + 1), f (Fin.cons (α := fun _ => β) z b i) = f z * ∏ i : Fin L, f (b i) :=
      fun z b => by simp [Fin.prod_univ_succ]
    simp_rw [hsplit]
    have hinner : ∀ z : β,
        ∫⁻ b, f z * ∏ i : Fin L, f (b i) ∂(iidKernel κ L a) = f z * (∫⁻ w, f w ∂(κ a)) ^ L := by
      intro z
      have hpm : Measurable (fun b : Fin L → β => ∏ i : Fin L, f (b i)) :=
        Finset.measurable_prod Finset.univ (fun i _ => hf.comp (measurable_pi_apply i))
      rw [lintegral_const_mul _ hpm, lintegral_iidKernel_prod κ L a hf]
    simp_rw [hinner]
    rw [lintegral_mul_const _ hf, pow_succ']

-- Canonical fixed-horizon history space over the numBlocks = (M + d) * BMax blocks
abbrev BatchObs (X : Type*) (Y : Type*) (L : ℕ) := Fin L → X × Disc Y
abbrev PairObs (X : Type*) (Y : Type*) := X × Disc Y

def Hist.{u, v} (X : Type u) (Y : Type v) (L : ℕ) : ℕ → Type (max u v)
  | 0 => PUnit.{max u v + 1}
  | n + 1 => Hist X Y L n × (BatchObs X Y L × PairObs X Y)

instance instMeasurableSpaceHist (X Y : Type*) [MeasurableSpace X] (L : ℕ) :
    ∀ n : ℕ, MeasurableSpace (Hist X Y L n)
  | 0 => ⊤
  | n + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceHist X Y L n) inferInstance

def runHist {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    ∀ (n : ℕ), n ≤ p.numBlocks → Hist X Y p.LTest n → SPMSCAState p
  | 0, _, _ => SPMSCAState.init p I.θ₀
  | n + 1, hn, (h, (batch, sample)) =>
    let st₀ := runHist p I n (Nat.le_of_succ_le hn) h
    let st_mid := SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀
      (attachRewBatch I batch)
    SPMSCAState.updateStep p I.φ (blockStage p n hn) (blockIdx p n) st_mid (attachRewPair I sample)

def runPre {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks)
    (h : Hist X Y p.LTest n) : SPMSCAState p :=
  SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
    (runHist p I n (Nat.le_of_lt hn) h)

def runMid {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks)
    (hb : Hist X Y p.LTest n × BatchObs X Y p.LTest) : SPMSCAState p :=
  SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n)
    (runHist p I n (Nat.le_of_lt hn) hb.1) (attachRewBatch I hb.2)

lemma measurable_runHist {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    ∀ (n : ℕ) (hn : n ≤ p.numBlocks), Measurable (runHist p I n hn)
  | 0, _ => measurable_const
  | n + 1, hn => by
    have hprev := measurable_runHist p I n (Nat.le_of_succ_le hn)
    have hmid : Measurable (fun q : Hist X Y p.LTest (n + 1) =>
        SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n)
          (runHist p I n (Nat.le_of_succ_le hn) q.1) (attachRewBatch I q.2.1)) :=
      (measurable_freezeStep_obs p I (blockStage p n hn) (blockIdx p n)).comp
        ((hprev.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    exact (measurable_updateStep_obs p I (blockStage p n hn) (blockIdx p n)).comp
      (hmid.prodMk (measurable_snd.comp measurable_snd))

lemma measurable_runPre {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    Measurable (runPre p I n hn) :=
  (measurable_startStageIfNeeded p (blockStage p n hn) (blockIdx p n)).comp
    (measurable_runHist p I n (Nat.le_of_lt hn))

lemma measurable_runMid {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    Measurable (runMid p I n hn) :=
  (measurable_freezeStep_obs p I (blockStage p n hn) (blockIdx p n)).comp
    (((measurable_runHist p I n (Nat.le_of_lt hn)).comp measurable_fst).prodMk measurable_snd)

lemma stateInvariant_runHist {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I) :
    ∀ (n : ℕ) (hn : n ≤ p.numBlocks) (h : Hist X Y p.LTest n),
      StateInvariant p I n (runHist p I n hn h)
  | 0, _, _ => stateInvariant_init p I
  | n + 1, hn, (h, (batch, sample)) => by
    have hprev := stateInvariant_runHist hm n (Nat.le_of_succ_le hn) h
    have hmid := stateInvariant_to_midInvariant hm hn hprev (attachRewBatch I batch) (fun _ => rfl)
    exact midInvariant_to_stateInvariant hm hn hmid (attachRewPair I sample) rfl

def activeTheta {d : ℕ} {p : SPMSCAInput} (hd : p.d = d) (θ₀ : Vec d) (st : SPMSCAState p) : Vec d :=
  if st.stageActive then hd ▸ st.θ else θ₀

def freezeKernel {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    Kernel (Hist X Y p.LTest n) (BatchObs X Y p.LTest) :=
  (iidKernel (pairKernel I) p.LTest).comap
    (fun h => let st := runPre p I n hn h; if st.stageActive then st.θ else I.θ₀)
    (Measurable.ite (((measurable_st_stageActive p).comp (measurable_runPre p I n hn)) (measurableSet_singleton true))
      ((measurable_st_θ p).comp (measurable_runPre p I n hn)) measurable_const)

def updKernel {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    Kernel (Hist X Y p.LTest n × BatchObs X Y p.LTest) (PairObs X Y) :=
  (pairKernel I).comap
    (fun hb => let st := runMid p I n hn hb; if st.stageActive then st.θ else I.θ₀)
    (Measurable.ite (((measurable_st_stageActive p).comp (measurable_runMid p I n hn)) (measurableSet_singleton true))
      ((measurable_st_θ p).comp (measurable_runMid p I n hn)) measurable_const)

instance instIsMarkovKernelFreeze {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    IsMarkovKernel (freezeKernel p I n hn) := by
  dsimp only [freezeKernel]
  infer_instance

instance instIsMarkovKernelUpd {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    IsMarkovKernel (updKernel p I n hn) := by
  dsimp only [updKernel]
  infer_instance

def assocRight {α β γ : Type*} (q : (α × β) × γ) : α × (β × γ) := (q.1.1, (q.1.2, q.2))

lemma measurable_assocRight {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] : Measurable (@assocRight α β γ) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

def trajMeasure {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    ∀ (n : ℕ), n ≤ p.numBlocks → Measure (Hist X Y p.LTest n)
  | 0, _ => Measure.dirac PUnit.unit
  | n + 1, hn =>
    (((trajMeasure p I n (Nat.le_of_succ_le hn)).compProd (freezeKernel p I n hn)).compProd
      (updKernel p I n hn)).map assocRight

instance instIsProbabilityMeasureTraj {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    ∀ (n : ℕ) (hn : n ≤ p.numBlocks), IsProbabilityMeasure (trajMeasure p I n hn)
  | 0, _ => by
    dsimp only [trajMeasure]
    infer_instance
  | n + 1, hn => by
    dsimp only [trajMeasure]
    haveI : IsProbabilityMeasure (trajMeasure p I n (Nat.le_of_succ_le hn)) :=
      instIsProbabilityMeasureTraj p I n (Nat.le_of_succ_le hn)
    haveI : IsProbabilityMeasure
        ((trajMeasure p I n (Nat.le_of_succ_le hn)).compProd (freezeKernel p I n hn)) := inferInstance
    haveI : IsProbabilityMeasure
        (((trajMeasure p I n (Nat.le_of_succ_le hn)).compProd (freezeKernel p I n hn)).compProd
          (updKernel p I n hn)) := inferInstance
    exact Measure.isProbabilityMeasure_map measurable_assocRight.aemeasurable

-- Canonical full-horizon probability space, projections, and nested deterministic filtration
abbrev TrajSpace (X Y : Type*) (p : SPMSCAInput) := Hist X Y p.LTest p.numBlocks

def trajProb {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) : Measure (TrajSpace X Y p) :=
  trajMeasure p I p.numBlocks le_rfl

instance instIsProbabilityMeasureTrajProb {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) : IsProbabilityMeasure (trajProb p I) :=
  instIsProbabilityMeasureTraj p I p.numBlocks le_rfl

def projStep {X Y : Type*} {L : ℕ} : ∀ {k n : ℕ}, n ≤ k → Hist X Y L k → Hist X Y L n
  | 0, 0, _, h => h
  | k + 1, n, hnk, h =>
    if heq : n = k + 1 then heq ▸ h
    else projStep (Nat.le_of_lt_succ (lt_of_le_of_ne hnk heq)) h.1

lemma measurable_projStep {X Y : Type*} [MeasurableSpace X] {L : ℕ} :
    ∀ {k n : ℕ} (hnk : n ≤ k), Measurable (@projStep X Y L k n hnk)
  | 0, 0, _ => measurable_id
  | k + 1, n, hnk => by
    dsimp only [projStep]
    by_cases heq : n = k + 1
    · subst heq; simp only [↓reduceDIte]; exact measurable_id
    · simp only [heq, ↓reduceDIte]
      exact (measurable_projStep _).comp measurable_fst

lemma projStep_self {X Y : Type*} {L : ℕ} :
    ∀ (k : ℕ) (h : Hist X Y L k), projStep (le_refl k) h = h
  | 0, _ => rfl
  | k + 1, _ => by simp [projStep]

lemma projStep_succ_left {X Y : Type*} {L : ℕ} {k n : ℕ} (hnk : n ≤ k)
    (h : Hist X Y L (k + 1)) :
    projStep (Nat.le_succ_of_le hnk) h = projStep hnk h.1 := by
  have hne : n ≠ k + 1 := by omega
  simp [projStep, hne]

lemma projStep_comp {X Y : Type*} {L : ℕ} :
    ∀ {k m n : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (h : Hist X Y L k),
      projStep hnm (projStep hmk h) = projStep (hnm.trans hmk) h
  | 0, 0, 0, _, _, _ => rfl
  | k + 1, m, n, hnm, hmk, h => by
    by_cases hm : m = k + 1
    · subst hm; simp [projStep]
    · have hmk' : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hmk hm)
      have hnk' : n ≤ k := hnm.trans hmk'
      rw [projStep_succ_left hmk', projStep_succ_left hnk']
      exact projStep_comp hnm hmk' h.1

def projHist {X Y : Type*} (p : SPMSCAInput) (n : ℕ) (hn : n ≤ p.numBlocks) :
    TrajSpace X Y p → Hist X Y p.LTest n :=
  projStep hn

lemma projHist_succ_fst {X Y : Type*} (p : SPMSCAInput) (n : ℕ) (hn : n < p.numBlocks)
    (ω : TrajSpace X Y p) :
    (projHist p (n + 1) hn ω).1 = projHist p n (Nat.le_of_lt hn) ω := by
  have h := projStep_comp (Nat.le_succ n) hn ω
  rw [projStep_succ_left (le_refl n), projStep_self] at h
  exact h

def projTest {X Y : Type*} (p : SPMSCAInput) (n : ℕ) (hn : n < p.numBlocks) :
    TrajSpace X Y p → Hist X Y p.LTest n × BatchObs X Y p.LTest :=
  fun ω => let h := projHist p (n + 1) hn ω; (h.1, h.2.1)

def blockBatch {X Y : Type*} (p : SPMSCAInput) (n : ℕ) (hn : n < p.numBlocks)
    (ω : TrajSpace X Y p) : BatchObs X Y p.LTest :=
  (projTest p n hn ω).2

def blockSample {X Y : Type*} (p : SPMSCAInput) (n : ℕ) (hn : n < p.numBlocks)
    (ω : TrajSpace X Y p) : PairObs X Y :=
  (projHist p (n + 1) hn ω).2.2

lemma measurable_projHist {X Y : Type*} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ)
    (hn : n ≤ p.numBlocks) : Measurable (projHist (X := X) (Y := Y) p n hn) :=
  measurable_projStep hn

lemma measurable_projTest {X Y : Type*} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ)
    (hn : n < p.numBlocks) : Measurable (projTest (X := X) (Y := Y) p n hn) :=
  (measurable_fst.comp (measurable_projHist p (n + 1) hn)).prodMk
    ((measurable_fst.comp measurable_snd).comp (measurable_projHist p (n + 1) hn))

-- Nested deterministic filtration 𝒢_n ≤ ℋ_n ≤ 𝒢_{n+1} ≤ ambient σ-algebra
def filtG {X Y : Type*} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ) (hn : n ≤ p.numBlocks) :
    MeasurableSpace (TrajSpace X Y p) :=
  MeasurableSpace.comap (projHist (X := X) (Y := Y) p n hn) inferInstance

def filtH {X Y : Type*} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ) (hn : n < p.numBlocks) :
    MeasurableSpace (TrajSpace X Y p) :=
  MeasurableSpace.comap (projTest (X := X) (Y := Y) p n hn) inferInstance

lemma filtG_le_filtH {X Y : Type*} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ)
    (hn : n < p.numBlocks) :
    filtG (X := X) (Y := Y) p n (Nat.le_of_lt hn) ≤ filtH p n hn := by
  have heq : projHist (X := X) (Y := Y) p n (Nat.le_of_lt hn) = Prod.fst ∘ projTest p n hn := by
    funext ω; exact (projHist_succ_fst p n hn ω).symm
  unfold filtG filtH
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

lemma filtH_le_filtG_succ {X Y : Type*} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ)
    (hn : n < p.numBlocks) :
    filtH (X := X) (Y := Y) p n hn ≤ filtG p (n + 1) hn := by
  have heq : projTest (X := X) (Y := Y) p n hn =
      (fun q : Hist X Y p.LTest (n + 1) => (q.1, q.2.1)) ∘ projHist p (n + 1) hn := rfl
  unfold filtH filtG
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comap_le

lemma filtG_le_ambient {X Y : Type*} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ)
    (hn : n ≤ p.numBlocks) :
    filtG (X := X) (Y := Y) p n hn ≤ (inferInstance : MeasurableSpace (TrajSpace X Y p)) :=
  (measurable_projHist p n hn).comap_le

lemma runPre_pot_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {n : ℕ} (hn : n < p.numBlocks) (h : Hist X Y p.LTest n)
    (hact : (runPre p I n hn h).stageActive = true) :
    let st := runPre p I n hn h
    potential st.θ_target st.θ ≤ p.R₀ ^ 2 / 2 + (st.stageRounds : ℝ) * p.εTiny ∧
    st.stageRounds = 2 * (n % p.BMax) ∧
    st.θ_target = st.θ_stage_start + p.ΔΛ • st.subspace_stage.thetaHat ∧
    st.subspace = st.subspace_stage ∧ SubspaceState.Valid I.θ_star st.subspace ∧ st.u < p.M :=
  startStageIfNeeded_pot_le hm hn (stateInvariant_runHist hm n (Nat.le_of_lt hn) h) hact

lemma runMid_projTest_eq {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks)
    (ω : TrajSpace X Y p) :
    runMid p I n hn (projTest p n hn ω) =
      SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n)
        (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))
        (attachRewBatch I (blockBatch p n hn ω)) := by
  dsimp only [runMid, blockBatch, projTest]
  rw [projHist_succ_fst]

lemma runHist_succ_projHist_eq {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks)
    (ω : TrajSpace X Y p) :
    runHist p I (n + 1) hn (projHist p (n + 1) hn ω) =
      SPMSCAState.updateStep p I.φ (blockStage p n hn) (blockIdx p n)
        (runMid p I n hn (projTest p n hn ω))
        (attachRewPair I (blockSample p n hn ω)) := rfl

-- Exact pushforward laws of the canonical trajectory measure
lemma map_fst_trajMeasure_succ {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (k : ℕ) (hk : k < p.numBlocks) :
    (trajMeasure p I (k + 1) hk).map Prod.fst = trajMeasure p I k (Nat.le_of_lt hk) := by
  dsimp only [trajMeasure]
  rw [Measure.map_map measurable_fst measurable_assocRight]
  have hcomp : Prod.fst ∘ (@assocRight (Hist X Y p.LTest k) (BatchObs X Y p.LTest) (PairObs X Y)) =
      Prod.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
  have h1 : (((trajMeasure p I k (Nat.le_of_lt hk)).compProd (freezeKernel p I k hk)).compProd
      (updKernel p I k hk)).map Prod.fst =
      (trajMeasure p I k (Nat.le_of_lt hk)).compProd (freezeKernel p I k hk) :=
    Measure.fst_compProd _ _
  rw [h1]
  exact Measure.fst_compProd _ _

lemma map_projStep_trajMeasure {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) :
    ∀ (k : ℕ) (hk : k ≤ p.numBlocks) (n : ℕ) (hnk : n ≤ k),
      (trajMeasure p I k hk).map (projStep hnk) = trajMeasure p I n (hnk.trans hk)
  | 0, hk, 0, _ => by simp [projStep]
  | k + 1, hk, n, hnk => by
    by_cases h : n = k + 1
    · subst h; simp [projStep]
    · have hle : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hnk h)
      have heq : (projStep hnk : Hist X Y p.LTest (k + 1) → Hist X Y p.LTest n) =
          projStep hle ∘ Prod.fst := by
        funext q; exact projStep_succ_left hle q
      rw [heq, ← Measure.map_map (measurable_projStep hle) measurable_fst,
        map_fst_trajMeasure_succ p I k hk]
      exact map_projStep_trajMeasure p I k (Nat.le_of_lt hk) n hle

lemma map_projHist_trajProb {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n ≤ p.numBlocks) :
    (trajProb p I).map (projHist p n hn) = trajMeasure p I n hn :=
  map_projStep_trajMeasure p I p.numBlocks le_rfl n hn

lemma map_projTest_trajProb {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    (trajProb p I).map (projTest p n hn) =
      (trajMeasure p I n (Nat.le_of_lt hn)).compProd (freezeKernel p I n hn) := by
  have heq : projTest (X := X) (Y := Y) p n hn =
      (fun q : Hist X Y p.LTest (n + 1) => (q.1, q.2.1)) ∘ projHist p (n + 1) hn := rfl
  have hf : Measurable (fun q : Hist X Y p.LTest (n + 1) => (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [heq, ← Measure.map_map hf (measurable_projHist p (n + 1) hn),
    map_projHist_trajProb p I (n + 1) hn]
  dsimp only [trajMeasure]
  rw [Measure.map_map hf measurable_assocRight]
  have hcomp : ((fun q : Hist X Y p.LTest (n + 1) => (q.1, q.2.1)) ∘ assocRight) = Prod.fst := rfl
  rw [hcomp]
  exact Measure.fst_compProd _ _

-- Section 11: Lemma 5 — Freeze-Test Concentration & Supermartingale Stage Termination

def finalState {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (ω : TrajSpace X Y p) : SPMSCAState p :=
  runHist p I p.numBlocks le_rfl ω

def Bad1 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    Set (TrajSpace X Y p) :=
  {ω | let st := runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)
       st.stageActive = true ∧
       p.τStop < EDrop p I.μ I.φ I.θ_star st.θ_target st.θ ∧
       empiricalDrop p I.φ st.θ_target st.θ (attachRewBatch I (blockBatch p n hn ω)) ≤ p.τStop / 2}

def Bad2 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    Set (TrajSpace X Y p) :=
  {ω | let st := runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)
       st.stageActive = true ∧
       EDrop p I.μ I.φ I.θ_star st.θ_target st.θ < p.τStop / 4 ∧
       p.τStop / 2 < empiricalDrop p I.φ st.θ_target st.θ (attachRewBatch I (blockBatch p n hn ω))}

def Bad3 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (n : ℕ) (hn : n < p.numBlocks) :
    Set (TrajSpace X Y p) :=
  {ω | let st := runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)
       st.stageActive = true ∧
       p.γVer < probOutsideSpan I.μ I.φ st.θ st.subspace_stage ∧
       ∀ i : Fin p.LTest, st.subspace_stage.notInSpan (I.φ (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val) = false}

def Timeout {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages) :
    Set (TrajSpace X Y p) :=
  {ω | let st := finalState p I ω
       st.stageReached j = true ∧ st.stageInterruptedFlag j = false ∧ st.stageAcceptedFlag j = false}

def GoodEvent {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) : Set (TrajSpace X Y p) :=
  (⋃ j : Fin p.numStages, Timeout p I j)ᶜ ∩
    (⋃ n : Fin p.numBlocks, Bad1 p I n.1 n.2 ∪ Bad2 p I n.1 n.2 ∪ Bad3 p I n.1 n.2)ᶜ

-- Helper: single-sample expectation of real-valued function under pairKernel
lemma lintegral_pairMeasure_ofReal {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {d : ℕ} (I : BanditInstance X Y d) (θ : Vec d) {f : X × Disc Y → ℝ}
    (hf : Measurable f) (hnn : ∀ z, 0 ≤ f z)
    (hint : Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ θ x y * f (x, ⟨y⟩)) I.μ) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂(pairMeasure I θ) =
      ENNReal.ofReal (∫ x, ∑ y : Y, softmaxPolicy I.φ θ x y * f (x, ⟨y⟩) ∂I.μ) := by
  rw [lintegral_pairMeasure I θ (f := fun z => ENNReal.ofReal (f z)) (ENNReal.measurable_ofReal.comp hf)]
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun x =>
      Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg I.φ θ x y) (hnn _))))]
  refine lintegral_congr (fun x => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg I.φ θ x y) (hnn _))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [ENNReal.ofReal_mul (softmaxPolicy_nonneg I.φ θ x y)]

-- Helper: bound for Bad1 at block n
lemma prob_Bad1_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (n : ℕ) (hn : n < p.numBlocks) :
    trajProb p I (Bad1 p I n hn) ≤ ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
  let S_loc : Set (Hist X Y p.LTest n × BatchObs X Y p.LTest) :=
    {hb | let st := runPre p I n hn hb.1
          st.stageActive = true ∧
          p.τStop < EDrop p I.μ I.φ I.θ_star st.θ_target st.θ ∧
          empiricalDrop p I.φ st.θ_target st.θ (attachRewBatch I hb.2) ≤ p.τStop / 2}
  have hpre : Bad1 p I n hn = projTest p n hn ⁻¹' S_loc := by
    ext ω
    have h1 : (projTest p n hn ω).1 = projHist p n (Nat.le_of_lt hn) ω :=
      projHist_succ_fst p n hn ω
    simp [Bad1, S_loc, blockBatch, h1]
  have hS_meas : MeasurableSet S_loc := by
    have hfst : Measurable (Prod.fst : Hist X Y p.LTest n × BatchObs X Y p.LTest → Hist X Y p.LTest n) :=
      measurable_fst
    have hst := (measurable_runPre p I n hn).comp hfst
    have h1 : MeasurableSet {hb : Hist X Y p.LTest n × BatchObs X Y p.LTest |
        (runPre p I n hn hb.1).stageActive = true} :=
      ((measurable_st_stageActive p).comp hst) (measurableSet_singleton true)
    have h2 : MeasurableSet {hb : Hist X Y p.LTest n × BatchObs X Y p.LTest |
        p.τStop < EDrop p I.μ I.φ I.θ_star (runPre p I n hn hb.1).θ_target (runPre p I n hn hb.1).θ} :=
      measurableSet_lt measurable_const
        (measurable_comp₂ (measurable_EDrop p I) ((measurable_st_θ_target p).comp hst)
          ((measurable_st_θ p).comp hst))
    have hEhat : Measurable (fun hb : Hist X Y p.LTest n × BatchObs X Y p.LTest =>
        empiricalDrop p I.φ (runPre p I n hn hb.1).θ_target (runPre p I n hn hb.1).θ
          (attachRewBatch I hb.2)) :=
      measurable_empiricalDrop p I ((measurable_st_θ_target p).comp hst)
        ((measurable_st_θ p).comp hst) measurable_snd
    exact h1.inter (h2.inter (measurableSet_le hEhat measurable_const))
  rw [hpre, ← Measure.map_apply (measurable_projTest p n hn) hS_meas,
    map_projTest_trajProb p I n hn, Measure.compProd_apply hS_meas]
  have hinner : ∀ h : Hist X Y p.LTest n,
      freezeKernel p I n hn h (Prod.mk h ⁻¹' S_loc) ≤
        ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
    intro h
    set st := runPre p I n hn h
    by_cases hcond : st.stageActive = true ∧ p.τStop < EDrop p I.μ I.φ I.θ_star st.θ_target st.θ
    · have hker : freezeKernel p I n hn h = iidKernel (pairKernel I) p.LTest st.θ := by
        simp [freezeKernel, Kernel.comap_apply, st, hcond.1]
      rw [hker]
      have hstart := runPre_pot_le hm hn h hcond.1
      have hpot_le : potential st.θ_target st.θ ≤ p.R₀ ^ 2 := by
        have h2b : (st.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
          rw [hstart.2.1]
          exact_mod_cast (by have := (blockIdx p n).2; dsimp [blockIdx] at this; omega : 2 * (n % p.BMax) ≤ 2 * p.BMax)
        have hmul := mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
        linarith [hstart.1, hmul, p.two_BMax_εTiny_le]
      have hdist : ‖st.θ - st.θ_target‖ ≤ Real.sqrt 2 * p.R₀ :=
        norm_sub_le_sqrt_two_mul_R₀_of_potential_le p.pos_R₀.le hpot_le
      let g : PairObs X Y → ℝ := fun z =>
        Real.exp (-hDrop p I.φ I.θ_star st.θ_target st.θ z.1 z.2.val / p.R₀ ^ 2)
      have hg_meas : Measurable g := by
        refine Real.continuous_exp.measurable.comp (Measurable.div_const (Measurable.neg ?_) _)
        unfold hDrop hDropVal sTilde
        refine Measurable.ite (measurableSet_le measurable_const (measurable_reward_pair I)) ?_ measurable_const
        have hmean := measurable_comp₂ (measurable_meanFeature_joint I)
          (measurable_const : Measurable (fun _ : PairObs X Y => st.θ))
          (measurable_fst : Measurable (Prod.fst : PairObs X Y → X))
        have hs := measurable_comp₂
          (continuous_inner : Continuous (fun q : Vec p.d × Vec p.d => inner ℝ q.1 q.2)).measurable
          ((measurable_φ_pair I).sub hmean)
          (measurable_const : Measurable (fun _ : PairObs X Y => st.θ_target - st.θ))
        exact ((measurable_const.max hs).pow_const 2).div_const _
      have hgm : Measurable (fun z => ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hg_meas
      have hprod_m : Measurable (fun b : Fin p.LTest → PairObs X Y => ∏ i : Fin p.LTest, ENNReal.ofReal (g (b i))) :=
        Finset.measurable_prod Finset.univ (fun i _ => hgm.comp (measurable_pi_apply i))
      have hmarkov : (iidKernel (pairKernel I) p.LTest st.θ) (Prod.mk h ⁻¹' S_loc) ≤
          ENNReal.ofReal (Real.exp ((p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2))) *
            ∫⁻ b, ∏ i : Fin p.LTest, ENNReal.ofReal (g (b i)) ∂(iidKernel (pairKernel I) p.LTest st.θ) := by
        rw [← lintegral_const_mul _ hprod_m,
          ← lintegral_indicator_one (hS_meas.preimage measurable_prodMk_left)]
        refine lintegral_mono (fun b => ?_)
        by_cases hb : b ∈ Prod.mk h ⁻¹' S_loc
        · rw [Set.indicator_of_mem hb, Pi.one_apply]
          have hE_le : empiricalDrop p I.φ st.θ_target st.θ (attachRewBatch I b) ≤ p.τStop / 2 := hb.2.2
          have hsum_le : ∑ i : Fin p.LTest, hDrop p I.φ I.θ_star st.θ_target st.θ (b i).1 (b i).2.val ≤
              (p.LTest : ℝ) * (p.τStop / 2) := by
            unfold empiricalDrop attachRewBatch attachRewPair at hE_le
            have hmul := mul_le_mul_of_nonneg_left hE_le p.pos_LTest.le
            rw [mul_inv_cancel_left₀ p.pos_LTest.ne'] at hmul
            exact hmul
          have hexp_ge : 1 ≤ Real.exp ((p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2)) *
              ∏ i : Fin p.LTest, g (b i) := by
            simp only [g, ← Real.exp_sum, ← Real.exp_add]
            rw [Real.one_le_exp_iff]
            rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
            have hdiv : (∑ i : Fin p.LTest, hDrop p I.φ I.θ_star st.θ_target st.θ (b i).1 (b i).2.val) / p.R₀ ^ 2 ≤
                (p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2) := by
              have h1 := div_le_div_of_nonneg_right hsum_le (sq_nonneg p.R₀)
              have h2 : (p.LTest : ℝ) * (p.τStop / 2) / p.R₀ ^ 2 =
                  (p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2) := by ring
              linarith
            linarith
          have hprod_ofReal : ∏ i : Fin p.LTest, ENNReal.ofReal (g (b i)) =
              ENNReal.ofReal (∏ i : Fin p.LTest, g (b i)) :=
            (ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)).symm
          rw [hprod_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hexp_ge
        · rw [Set.indicator_of_notMem hb]; exact zero_le _
      rw [lintegral_iidKernel_prod (pairKernel I) p.LTest st.θ hgm] at hmarkov
      have hsingle : ∫⁻ z, ENNReal.ofReal (g z) ∂(pairKernel I st.θ) ≤
          ENNReal.ofReal (Real.exp (-5 * p.τStop / (8 * p.R₀ ^ 2))) := by
        change ∫⁻ z, ENNReal.ofReal (g z) ∂(pairMeasure I st.θ) ≤ _
        have hpt : ∀ z : PairObs X Y, g z ≤ 1 - (5 / 8 : ℝ) * (hDrop p I.φ I.θ_star st.θ_target st.θ z.1 z.2.val / p.R₀ ^ 2) := by
          intro z
          have hu0 : 0 ≤ hDrop p I.φ I.θ_star st.θ_target st.θ z.1 z.2.val / p.R₀ ^ 2 :=
            div_nonneg (hDrop_nonneg _ _ _ _ _ _ _) (sq_nonneg _)
          have hu1 : hDrop p I.φ I.θ_star st.θ_target st.θ z.1 z.2.val / p.R₀ ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos p.pos_R₀)]
            exact hDrop_le_R₀_sq p hm.norm_φ_le I.θ_star hdist z.1 z.2.val
          have h := exp_neg_le_one_sub_five_eighths hu0 hu1
          simpa [g, neg_div] using h
        have hint_g : Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩)) I.μ := by
          have hmeas : Measurable (fun x => ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩)) :=
            Finset.measurable_sum Finset.univ (fun y _ =>
              (I.measurable_softmaxPolicy st.θ y).mul (hg_meas.comp (measurable_id.prodMk measurable_const)))
          refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x => ?_))
          have hnn : 0 ≤ ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩) :=
            Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (Real.exp_pos _).le)
          rw [Real.norm_of_nonneg hnn]
          calc ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩)
              ≤ ∑ y : Y, softmaxPolicy I.φ st.θ x y * 1 :=
                Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                  ((Real.exp_le_one_iff).mpr (div_nonpos_of_nonpos_of_nonneg
                    (neg_nonpos.mpr (hDrop_nonneg _ _ _ _ _ _ _)) (sq_nonneg _)))
                  (softmaxPolicy_nonneg _ _ _ _))
            _ = 1 := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
        rw [lintegral_pairMeasure_ofReal I st.θ hg_meas (fun z => (Real.exp_pos _).le) hint_g]
        refine ENNReal.ofReal_le_ofReal ?_
        have hint_h := integrable_sum_hDrop p I hm.hB_φ st.θ_target st.θ hdist
        have hlin : ∫ x, ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩) ∂I.μ ≤
            1 - (5 / 8 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2) := by
          have hpt_x : ∀ x : X, ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩) ≤
              1 - (5 / 8 : ℝ) / p.R₀ ^ 2 *
                (∑ y : Y, softmaxPolicy I.φ st.θ x y * hDrop p I.φ I.θ_star st.θ_target st.θ x y) := by
            intro x
            calc ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩)
                ≤ ∑ y : Y, softmaxPolicy I.φ st.θ x y *
                    (1 - (5 / 8 : ℝ) * (hDrop p I.φ I.θ_star st.θ_target st.θ x y / p.R₀ ^ 2)) :=
                  Finset.sum_le_sum (fun y _ =>
                    mul_le_mul_of_nonneg_left (hpt (x, ⟨y⟩)) (softmaxPolicy_nonneg _ _ _ _))
              _ = (∑ y : Y, softmaxPolicy I.φ st.θ x y) -
                    (5 / 8 : ℝ) / p.R₀ ^ 2 *
                      (∑ y : Y, softmaxPolicy I.φ st.θ x y * hDrop p I.φ I.θ_star st.θ_target st.θ x y) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl (fun y _ => by ring)
              _ = 1 - (5 / 8 : ℝ) / p.R₀ ^ 2 *
                    (∑ y : Y, softmaxPolicy I.φ st.θ x y * hDrop p I.φ I.θ_star st.θ_target st.θ x y) := by
                  rw [softmaxPolicy_sum_eq_one]
          have hle := integral_mono hint_g ((integrable_const (1 : ℝ)).sub (hint_h.const_mul _)) hpt_x
          simp only [Pi.sub_apply] at hle
          rw [integral_sub (integrable_const (1 : ℝ)) (hint_h.const_mul _), integral_const,
            integral_const_mul] at hle
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
          unfold EDrop
          rw [div_mul_eq_mul_div] at hle
          rw [← mul_div_assoc]
          exact hle
        have hE_gt : p.τStop < EDrop p I.μ I.φ I.θ_star st.θ_target st.θ := hcond.2
        have hE_le := EDrop_le_R₀_sq p I hm.hB_φ st.θ_target st.θ hdist
        have hexp1 : 1 - (5 / 8 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2) ≤
            Real.exp (-(5 / 8 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2)) := by
          have := Real.add_one_le_exp (-(5 / 8 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2))
          linarith
        have hexp2 : Real.exp (-(5 / 8 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2)) ≤
            Real.exp (-5 * p.τStop / (8 * p.R₀ ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := div_le_div_of_nonneg_right hE_gt.le (sq_nonneg p.R₀)
          have heq1 : -(5 / 8 : ℝ) * (p.τStop / p.R₀ ^ 2) = -5 * p.τStop / (8 * p.R₀ ^ 2) := by ring
          linarith
        exact (hlin.trans hexp1).trans hexp2
      calc (iidKernel (pairKernel I) p.LTest st.θ) (Prod.mk h ⁻¹' S_loc)
          ≤ ENNReal.ofReal (Real.exp ((p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2))) *
              (ENNReal.ofReal (Real.exp (-5 * p.τStop / (8 * p.R₀ ^ 2)))) ^ p.LTest :=
            hmarkov.trans (mul_le_mul_left' (pow_le_pow_left' hsingle _) _)
        _ = ENNReal.ofReal (Real.exp (-((p.LTest : ℝ) * p.τStop / (8 * p.R₀ ^ 2)))) := by
            rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
        _ ≤ ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hlog := p.LTest_τStop_div_8_ge
            have hden : 0 < 12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ := by
              have := p.pos_numStages; have := p.pos_BMax; have := p.hδ0; positivity
            calc Real.exp (-((p.LTest : ℝ) * p.τStop / (8 * p.R₀ ^ 2)))
                ≤ Real.exp (-Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ)) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ)⁻¹ := by
                  rw [Real.exp_neg, Real.exp_log hden]
              _ = p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ)) := by rw [inv_div]
    · have hemp : Prod.mk h ⁻¹' S_loc = ∅ := by
        ext b; simp only [Set.mem_preimage, S_loc, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hb; exact hcond ⟨hb.1, hb.2.1⟩
      rw [hemp, measure_empty]; exact zero_le _
  calc ∫⁻ h, freezeKernel p I n hn h (Prod.mk h ⁻¹' S_loc) ∂(trajMeasure p I n (Nat.le_of_lt hn))
      ≤ ∫⁻ _h, ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ)))
          ∂(trajMeasure p I n (Nat.le_of_lt hn)) := lintegral_mono hinner
    _ = ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
        rw [lintegral_const, measure_univ, mul_one]

-- Helper: bound for Bad2 at block n
lemma prob_Bad2_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (n : ℕ) (hn : n < p.numBlocks) :
    trajProb p I (Bad2 p I n hn) ≤ ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
  let S_loc : Set (Hist X Y p.LTest n × BatchObs X Y p.LTest) :=
    {hb | let st := runPre p I n hn hb.1
          st.stageActive = true ∧
          EDrop p I.μ I.φ I.θ_star st.θ_target st.θ < p.τStop / 4 ∧
          p.τStop / 2 < empiricalDrop p I.φ st.θ_target st.θ (attachRewBatch I hb.2)}
  have hpre : Bad2 p I n hn = projTest p n hn ⁻¹' S_loc := by
    ext ω
    have h1 : (projTest p n hn ω).1 = projHist p n (Nat.le_of_lt hn) ω :=
      projHist_succ_fst p n hn ω
    simp [Bad2, S_loc, blockBatch, h1]
  have hS_meas : MeasurableSet S_loc := by
    have hfst : Measurable (Prod.fst : Hist X Y p.LTest n × BatchObs X Y p.LTest → Hist X Y p.LTest n) :=
      measurable_fst
    have hst := (measurable_runPre p I n hn).comp hfst
    have h1 : MeasurableSet {hb : Hist X Y p.LTest n × BatchObs X Y p.LTest |
        (runPre p I n hn hb.1).stageActive = true} :=
      ((measurable_st_stageActive p).comp hst) (measurableSet_singleton true)
    have h2 : MeasurableSet {hb : Hist X Y p.LTest n × BatchObs X Y p.LTest |
        EDrop p I.μ I.φ I.θ_star (runPre p I n hn hb.1).θ_target (runPre p I n hn hb.1).θ < p.τStop / 4} :=
      measurableSet_lt
        (measurable_comp₂ (measurable_EDrop p I) ((measurable_st_θ_target p).comp hst)
          ((measurable_st_θ p).comp hst)) measurable_const
    have hEhat : Measurable (fun hb : Hist X Y p.LTest n × BatchObs X Y p.LTest =>
        empiricalDrop p I.φ (runPre p I n hn hb.1).θ_target (runPre p I n hn hb.1).θ
          (attachRewBatch I hb.2)) :=
      measurable_empiricalDrop p I ((measurable_st_θ_target p).comp hst)
        ((measurable_st_θ p).comp hst) measurable_snd
    exact h1.inter (h2.inter (measurableSet_lt measurable_const hEhat))
  rw [hpre, ← Measure.map_apply (measurable_projTest p n hn) hS_meas,
    map_projTest_trajProb p I n hn, Measure.compProd_apply hS_meas]
  have hinner : ∀ h : Hist X Y p.LTest n,
      freezeKernel p I n hn h (Prod.mk h ⁻¹' S_loc) ≤
        ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
    intro h
    set st := runPre p I n hn h
    by_cases hcond : st.stageActive = true ∧ EDrop p I.μ I.φ I.θ_star st.θ_target st.θ < p.τStop / 4
    · have hker : freezeKernel p I n hn h = iidKernel (pairKernel I) p.LTest st.θ := by
        simp [freezeKernel, Kernel.comap_apply, st, hcond.1]
      rw [hker]
      have hstart := runPre_pot_le hm hn h hcond.1
      have hpot_le : potential st.θ_target st.θ ≤ p.R₀ ^ 2 := by
        have h2b : (st.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
          rw [hstart.2.1]
          exact_mod_cast (by have := (blockIdx p n).2; dsimp [blockIdx] at this; omega : 2 * (n % p.BMax) ≤ 2 * p.BMax)
        have hmul := mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
        linarith [hstart.1, hmul, p.two_BMax_εTiny_le]
      have hdist : ‖st.θ - st.θ_target‖ ≤ Real.sqrt 2 * p.R₀ :=
        norm_sub_le_sqrt_two_mul_R₀_of_potential_le p.pos_R₀.le hpot_le
      let g : PairObs X Y → ℝ := fun z =>
        Real.exp (hDrop p I.φ I.θ_star st.θ_target st.θ z.1 z.2.val / p.R₀ ^ 2)
      have hg_meas : Measurable g := by
        refine Real.continuous_exp.measurable.comp (Measurable.div_const ?_ _)
        unfold hDrop hDropVal sTilde
        refine Measurable.ite (measurableSet_le measurable_const (measurable_reward_pair I)) ?_ measurable_const
        have hmean := measurable_comp₂ (measurable_meanFeature_joint I)
          (measurable_const : Measurable (fun _ : PairObs X Y => st.θ))
          (measurable_fst : Measurable (Prod.fst : PairObs X Y → X))
        have hs := measurable_comp₂
          (continuous_inner : Continuous (fun q : Vec p.d × Vec p.d => inner ℝ q.1 q.2)).measurable
          ((measurable_φ_pair I).sub hmean)
          (measurable_const : Measurable (fun _ : PairObs X Y => st.θ_target - st.θ))
        exact ((measurable_const.max hs).pow_const 2).div_const _
      have hgm : Measurable (fun z => ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hg_meas
      have hprod_m : Measurable (fun b : Fin p.LTest → PairObs X Y => ∏ i : Fin p.LTest, ENNReal.ofReal (g (b i))) :=
        Finset.measurable_prod Finset.univ (fun i _ => hgm.comp (measurable_pi_apply i))
      have hmarkov : (iidKernel (pairKernel I) p.LTest st.θ) (Prod.mk h ⁻¹' S_loc) ≤
          ENNReal.ofReal (Real.exp (-((p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2)))) *
            ∫⁻ b, ∏ i : Fin p.LTest, ENNReal.ofReal (g (b i)) ∂(iidKernel (pairKernel I) p.LTest st.θ) := by
        rw [← lintegral_const_mul _ hprod_m,
          ← lintegral_indicator_one (hS_meas.preimage measurable_prodMk_left)]
        refine lintegral_mono (fun b => ?_)
        by_cases hb : b ∈ Prod.mk h ⁻¹' S_loc
        · rw [Set.indicator_of_mem hb, Pi.one_apply]
          have hE_gt : p.τStop / 2 < empiricalDrop p I.φ st.θ_target st.θ (attachRewBatch I b) := hb.2.2
          have hsum_ge : (p.LTest : ℝ) * (p.τStop / 2) ≤
              ∑ i : Fin p.LTest, hDrop p I.φ I.θ_star st.θ_target st.θ (b i).1 (b i).2.val := by
            unfold empiricalDrop attachRewBatch attachRewPair at hE_gt
            have hmul := mul_le_mul_of_nonneg_left hE_gt.le p.pos_LTest.le
            rw [mul_inv_cancel_left₀ p.pos_LTest.ne'] at hmul
            exact hmul
          have hexp_ge : 1 ≤ Real.exp (-((p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2))) *
              ∏ i : Fin p.LTest, g (b i) := by
            simp only [g, ← Real.exp_sum, ← Real.exp_add]
            rw [Real.one_le_exp_iff, ← Finset.sum_div]
            have hdiv : (p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2) ≤
                (∑ i : Fin p.LTest, hDrop p I.φ I.θ_star st.θ_target st.θ (b i).1 (b i).2.val) / p.R₀ ^ 2 := by
              have h1 := div_le_div_of_nonneg_right hsum_ge (sq_nonneg p.R₀)
              have h2 : (p.LTest : ℝ) * (p.τStop / 2) / p.R₀ ^ 2 =
                  (p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2) := by ring
              linarith
            linarith
          have hprod_ofReal : ∏ i : Fin p.LTest, ENNReal.ofReal (g (b i)) =
              ENNReal.ofReal (∏ i : Fin p.LTest, g (b i)) :=
            (ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)).symm
          rw [hprod_ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hexp_ge
        · rw [Set.indicator_of_notMem hb]; exact zero_le _
      rw [lintegral_iidKernel_prod (pairKernel I) p.LTest st.θ hgm] at hmarkov
      have hsingle : ∫⁻ z, ENNReal.ofReal (g z) ∂(pairKernel I st.θ) ≤
          ENNReal.ofReal (Real.exp (7 * p.τStop / (16 * p.R₀ ^ 2))) := by
        change ∫⁻ z, ENNReal.ofReal (g z) ∂(pairMeasure I st.θ) ≤ _
        have hpt : ∀ z : PairObs X Y,
            g z ≤ 1 + (7 / 4 : ℝ) * (hDrop p I.φ I.θ_star st.θ_target st.θ z.1 z.2.val / p.R₀ ^ 2) := by
          intro z
          have hu0 : 0 ≤ hDrop p I.φ I.θ_star st.θ_target st.θ z.1 z.2.val / p.R₀ ^ 2 :=
            div_nonneg (hDrop_nonneg _ _ _ _ _ _ _) (sq_nonneg _)
          have hu1 : hDrop p I.φ I.θ_star st.θ_target st.θ z.1 z.2.val / p.R₀ ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos p.pos_R₀)]
            exact hDrop_le_R₀_sq p hm.norm_φ_le I.θ_star hdist z.1 z.2.val
          exact exp_le_one_add_seven_fourths hu0 hu1
        have hint_g : Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩)) I.μ := by
          have hmeas : Measurable (fun x => ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩)) :=
            Finset.measurable_sum Finset.univ (fun y _ =>
              (I.measurable_softmaxPolicy st.θ y).mul (hg_meas.comp (measurable_id.prodMk measurable_const)))
          refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp 1)
            (Filter.Eventually.of_forall (fun x => ?_))
          have hnn : 0 ≤ ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩) :=
            Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (Real.exp_pos _).le)
          rw [Real.norm_of_nonneg hnn]
          calc ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩)
              ≤ ∑ y : Y, softmaxPolicy I.φ st.θ x y * Real.exp 1 :=
                Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ((div_le_one (sq_pos_of_pos p.pos_R₀)).mpr
                    (hDrop_le_R₀_sq p hm.norm_φ_le I.θ_star hdist x y)))
                  (softmaxPolicy_nonneg _ _ _ _))
            _ = Real.exp 1 := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
        rw [lintegral_pairMeasure_ofReal I st.θ hg_meas (fun z => (Real.exp_pos _).le) hint_g]
        refine ENNReal.ofReal_le_ofReal ?_
        have hint_h := integrable_sum_hDrop p I hm.hB_φ st.θ_target st.θ hdist
        have hlin : ∫ x, ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩) ∂I.μ ≤
            1 + (7 / 4 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2) := by
          have hpt_x : ∀ x : X, ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩) ≤
              1 + (7 / 4 : ℝ) / p.R₀ ^ 2 *
                (∑ y : Y, softmaxPolicy I.φ st.θ x y * hDrop p I.φ I.θ_star st.θ_target st.θ x y) := by
            intro x
            calc ∑ y : Y, softmaxPolicy I.φ st.θ x y * g (x, ⟨y⟩)
                ≤ ∑ y : Y, softmaxPolicy I.φ st.θ x y *
                    (1 + (7 / 4 : ℝ) * (hDrop p I.φ I.θ_star st.θ_target st.θ x y / p.R₀ ^ 2)) :=
                  Finset.sum_le_sum (fun y _ =>
                    mul_le_mul_of_nonneg_left (hpt (x, ⟨y⟩)) (softmaxPolicy_nonneg _ _ _ _))
              _ = (∑ y : Y, softmaxPolicy I.φ st.θ x y) +
                    (7 / 4 : ℝ) / p.R₀ ^ 2 *
                      (∑ y : Y, softmaxPolicy I.φ st.θ x y * hDrop p I.φ I.θ_star st.θ_target st.θ x y) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl (fun y _ => by ring)
              _ = 1 + (7 / 4 : ℝ) / p.R₀ ^ 2 *
                    (∑ y : Y, softmaxPolicy I.φ st.θ x y * hDrop p I.φ I.θ_star st.θ_target st.θ x y) := by
                  rw [softmaxPolicy_sum_eq_one]
          have hle := integral_mono hint_g ((integrable_const (1 : ℝ)).add (hint_h.const_mul _)) hpt_x
          simp only [Pi.add_apply] at hle
          rw [integral_add (integrable_const (1 : ℝ)) (hint_h.const_mul _), integral_const,
            integral_const_mul] at hle
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
          unfold EDrop
          rw [div_mul_eq_mul_div] at hle
          rw [← mul_div_assoc]
          exact hle
        have hexp1 : 1 + (7 / 4 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2) ≤
            Real.exp ((7 / 4 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2)) := by
          have := Real.add_one_le_exp ((7 / 4 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2))
          linarith
        have hexp2 : Real.exp ((7 / 4 : ℝ) * (EDrop p I.μ I.φ I.θ_star st.θ_target st.θ / p.R₀ ^ 2)) ≤
            Real.exp (7 * p.τStop / (16 * p.R₀ ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := div_le_div_of_nonneg_right hcond.2.le (sq_nonneg p.R₀)
          have heq1 : (7 / 4 : ℝ) * (p.τStop / 4 / p.R₀ ^ 2) = 7 * p.τStop / (16 * p.R₀ ^ 2) := by ring
          linarith
        exact (hlin.trans hexp1).trans hexp2
      calc (iidKernel (pairKernel I) p.LTest st.θ) (Prod.mk h ⁻¹' S_loc)
          ≤ ENNReal.ofReal (Real.exp (-((p.LTest : ℝ) * p.τStop / (2 * p.R₀ ^ 2)))) *
              (ENNReal.ofReal (Real.exp (7 * p.τStop / (16 * p.R₀ ^ 2)))) ^ p.LTest :=
            hmarkov.trans (mul_le_mul_left' (pow_le_pow_left' hsingle _) _)
        _ = ENNReal.ofReal (Real.exp (-((p.LTest : ℝ) * p.τStop / (16 * p.R₀ ^ 2)))) := by
            rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
        _ ≤ ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hlog := p.LTest_τStop_div_16_ge
            have hden : 0 < 12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ := by
              have := p.pos_numStages; have := p.pos_BMax; have := p.hδ0; positivity
            calc Real.exp (-((p.LTest : ℝ) * p.τStop / (16 * p.R₀ ^ 2)))
                ≤ Real.exp (-Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ)) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ)⁻¹ := by
                  rw [Real.exp_neg, Real.exp_log hden]
              _ = p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ)) := by rw [inv_div]
    · have hemp : Prod.mk h ⁻¹' S_loc = ∅ := by
        ext b; simp only [Set.mem_preimage, S_loc, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hb; exact hcond ⟨hb.1, hb.2.1⟩
      rw [hemp, measure_empty]; exact zero_le _
  calc ∫⁻ h, freezeKernel p I n hn h (Prod.mk h ⁻¹' S_loc) ∂(trajMeasure p I n (Nat.le_of_lt hn))
      ≤ ∫⁻ _h, ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ)))
          ∂(trajMeasure p I n (Nat.le_of_lt hn)) := lintegral_mono hinner
    _ = ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
        rw [lintegral_const, measure_univ, mul_one]

-- Helper: bound for Bad3 at block n
lemma prob_Bad3_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d}
    (n : ℕ) (hn : n < p.numBlocks) :
    trajProb p I (Bad3 p I n hn) ≤ ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
  let S_loc : Set (Hist X Y p.LTest n × BatchObs X Y p.LTest) :=
    {hb | let st := runPre p I n hn hb.1
          st.stageActive = true ∧
          p.γVer < probOutsideSpan I.μ I.φ st.θ st.subspace_stage ∧
          ∀ i : Fin p.LTest, st.subspace_stage.notInSpan (I.φ (hb.2 i).1 (hb.2 i).2.val) = false}
  have hpre : Bad3 p I n hn = projTest p n hn ⁻¹' S_loc := by
    ext ω
    have h1 : (projTest p n hn ω).1 = projHist p n (Nat.le_of_lt hn) ω :=
      projHist_succ_fst p n hn ω
    simp [Bad3, S_loc, blockBatch, h1]
  have hS_meas : MeasurableSet S_loc := by
    have hfst : Measurable (Prod.fst : Hist X Y p.LTest n × BatchObs X Y p.LTest → Hist X Y p.LTest n) :=
      measurable_fst
    have hst := (measurable_runPre p I n hn).comp hfst
    have h1 : MeasurableSet {hb : Hist X Y p.LTest n × BatchObs X Y p.LTest |
        (runPre p I n hn hb.1).stageActive = true} :=
      ((measurable_st_stageActive p).comp hst) (measurableSet_singleton true)
    have h2 : MeasurableSet {hb : Hist X Y p.LTest n × BatchObs X Y p.LTest |
        p.γVer < probOutsideSpan I.μ I.φ (runPre p I n hn hb.1).θ (runPre p I n hn hb.1).subspace_stage} :=
      measurableSet_lt measurable_const
        (measurable_comp₂ (measurable_probOutsideSpan I) ((measurable_st_θ p).comp hst)
          ((measurable_st_subspace_stage p).comp hst))
    have h3 : MeasurableSet {hb : Hist X Y p.LTest n × BatchObs X Y p.LTest |
        ∀ i : Fin p.LTest, (runPre p I n hn hb.1).subspace_stage.notInSpan
          (I.φ (hb.2 i).1 (hb.2 i).2.val) = false} := by
      have heq : {hb : Hist X Y p.LTest n × BatchObs X Y p.LTest |
          ∀ i : Fin p.LTest, (runPre p I n hn hb.1).subspace_stage.notInSpan
            (I.φ (hb.2 i).1 (hb.2 i).2.val) = false} =
          ⋂ i : Fin p.LTest, {hb | (runPre p I n hn hb.1).subspace_stage.notInSpan
            (I.φ (hb.2 i).1 (hb.2 i).2.val) = false} := by ext hb; simp
      rw [heq]
      refine MeasurableSet.iInter (fun i => ?_)
      have hm := (measurable_notInSpan p.d).comp
        (((measurable_st_subspace_stage p).comp hst).prodMk
          ((measurable_φ_pair I).comp ((measurable_pi_apply i).comp measurable_snd)))
      exact hm (measurableSet_singleton false)
    exact h1.inter (h2.inter h3)
  rw [hpre, ← Measure.map_apply (measurable_projTest p n hn) hS_meas,
    map_projTest_trajProb p I n hn, Measure.compProd_apply hS_meas]
  have hinner : ∀ h : Hist X Y p.LTest n,
      freezeKernel p I n hn h (Prod.mk h ⁻¹' S_loc) ≤
        ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
    intro h
    set st := runPre p I n hn h
    by_cases hcond : st.stageActive = true ∧ p.γVer < probOutsideSpan I.μ I.φ st.θ st.subspace_stage
    · have hker : freezeKernel p I n hn h = iidKernel (pairKernel I) p.LTest st.θ := by
        simp [freezeKernel, Kernel.comap_apply, st, hcond.1]
      rw [hker]
      let ind : PairObs X Y → ℝ := fun z =>
        if st.subspace_stage.notInSpan (I.φ z.1 z.2.val) = false then 1 else 0
      have hind_meas : Measurable ind := by
        have hm := measurable_comp₂ (measurable_notInSpan p.d)
          (measurable_const : Measurable (fun _ : PairObs X Y => st.subspace_stage)) (measurable_φ_pair I)
        exact Measurable.ite (hm (measurableSet_singleton false)) measurable_const measurable_const
      have hprob_eq : (iidKernel (pairKernel I) p.LTest st.θ) (Prod.mk h ⁻¹' S_loc) =
          ∫⁻ b, ∏ i : Fin p.LTest, ENNReal.ofReal (ind (b i)) ∂(iidKernel (pairKernel I) p.LTest st.θ) := by
        rw [← lintegral_indicator_one (hS_meas.preimage measurable_prodMk_left)]
        refine lintegral_congr (fun b => ?_)
        by_cases hb : ∀ i : Fin p.LTest, st.subspace_stage.notInSpan (I.φ (b i).1 (b i).2.val) = false
        · have hmem : b ∈ Prod.mk h ⁻¹' S_loc := ⟨hcond.1, hcond.2, hb⟩
          rw [Set.indicator_of_mem hmem, Pi.one_apply]
          exact (Finset.prod_eq_one (fun i _ => by simp [ind, hb i])).symm
        · have hnmem : b ∉ Prod.mk h ⁻¹' S_loc := fun hm => hb hm.2.2
          rw [Set.indicator_of_notMem hnmem]
          push_neg at hb
          rcases hb with ⟨i₀, hi₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ind, hi₀])
      have hind_ofR : Measurable (fun z => ENNReal.ofReal (ind z)) := ENNReal.measurable_ofReal.comp hind_meas
      rw [hprob_eq, lintegral_iidKernel_prod (pairKernel I) p.LTest st.θ hind_ofR]
      have hsingle : ∫⁻ z, ENNReal.ofReal (ind z) ∂(pairKernel I st.θ) ≤
          ENNReal.ofReal (1 - p.γVer) := by
        change ∫⁻ z, ENNReal.ofReal (ind z) ∂(pairMeasure I st.θ) ≤ _
        have hint_ind : Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ st.θ x y * ind (x, ⟨y⟩)) I.μ := by
          have hmeas : Measurable (fun x => ∑ y : Y, softmaxPolicy I.φ st.θ x y * ind (x, ⟨y⟩)) :=
            Finset.measurable_sum Finset.univ (fun y _ =>
              (I.measurable_softmaxPolicy st.θ y).mul (hind_meas.comp (measurable_id.prodMk measurable_const)))
          refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x => ?_))
          have hnn : 0 ≤ ∑ y : Y, softmaxPolicy I.φ st.θ x y * ind (x, ⟨y⟩) :=
            Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (by dsimp [ind]; split_ifs <;> norm_num))
          rw [Real.norm_of_nonneg hnn]
          calc ∑ y : Y, softmaxPolicy I.φ st.θ x y * ind (x, ⟨y⟩)
              ≤ ∑ y : Y, softmaxPolicy I.φ st.θ x y * 1 :=
                Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                  (by dsimp [ind]; split_ifs <;> norm_num) (softmaxPolicy_nonneg _ _ _ _))
            _ = 1 := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
        rw [lintegral_pairMeasure_ofReal I st.θ hind_meas
          (fun z => by dsimp [ind]; split_ifs <;> norm_num) hint_ind]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcomp : ∀ x : X,
            ∑ y : Y, softmaxPolicy I.φ st.θ x y * ind (x, ⟨y⟩) =
              1 - ∑ y : Y, softmaxPolicy I.φ st.θ x y *
                (if st.subspace_stage.notInSpan (I.φ x y) = true then (1 : ℝ) else 0) := by
          intro x
          have hsum1 : ∑ y : Y, softmaxPolicy I.φ st.θ x y *
                (ind (x, ⟨y⟩) + if st.subspace_stage.notInSpan (I.φ x y) = true then (1 : ℝ) else 0) = 1 := by
            calc ∑ y : Y, softmaxPolicy I.φ st.θ x y *
                    (ind (x, ⟨y⟩) + if st.subspace_stage.notInSpan (I.φ x y) = true then (1 : ℝ) else 0)
                = ∑ y : Y, softmaxPolicy I.φ st.θ x y := by
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  dsimp only [ind]
                  cases st.subspace_stage.notInSpan (I.φ x y) <;> simp
              _ = 1 := softmaxPolicy_sum_eq_one _ _ _
          have hadd : ∑ y : Y, softmaxPolicy I.φ st.θ x y * ind (x, ⟨y⟩) +
              ∑ y : Y, softmaxPolicy I.φ st.θ x y *
                (if st.subspace_stage.notInSpan (I.φ x y) = true then (1 : ℝ) else 0) = 1 := by
            rw [← Finset.sum_add_distrib]
            simpa [mul_add] using hsum1
          linarith
        have hint_out : Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ st.θ x y *
            (if st.subspace_stage.notInSpan (I.φ x y) = true then (1 : ℝ) else 0)) I.μ := by
          have heq : (fun x => ∑ y : Y, softmaxPolicy I.φ st.θ x y *
              (if st.subspace_stage.notInSpan (I.φ x y) = true then (1 : ℝ) else 0)) =
              fun x => 1 - ∑ y : Y, softmaxPolicy I.φ st.θ x y * ind (x, ⟨y⟩) := by
            ext x; linarith [hcomp x]
          rw [heq]
          exact (integrable_const 1).sub hint_ind
        have hint_eq : ∫ x, ∑ y : Y, softmaxPolicy I.φ st.θ x y * ind (x, ⟨y⟩) ∂I.μ =
            1 - probOutsideSpan I.μ I.φ st.θ st.subspace_stage := by
          simp_rw [hcomp]
          rw [integral_sub (integrable_const 1) hint_out, integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          rfl
        rw [hint_eq]; linarith [hcond.2]
      calc (∫⁻ z, ENNReal.ofReal (ind z) ∂(pairKernel I st.θ)) ^ p.LTest
          ≤ (ENNReal.ofReal (1 - p.γVer)) ^ p.LTest := pow_le_pow_left' hsingle _
        _ = ENNReal.ofReal ((1 - p.γVer) ^ p.LTest) :=
            (ENNReal.ofReal_pow (p := 1 - p.γVer) (by linarith [p.γVer_lt_one]) p.LTest).symm
        _ ≤ ENNReal.ofReal (Real.exp (-((p.LTest : ℝ) * p.γVer))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : 1 - p.γVer ≤ Real.exp (-p.γVer) := by
              have := Real.add_one_le_exp (-p.γVer); linarith
            calc (1 - p.γVer) ^ p.LTest
                ≤ (Real.exp (-p.γVer)) ^ p.LTest :=
                  pow_le_pow_left₀ (by linarith [p.γVer_lt_one]) h1 _
              _ = Real.exp (-((p.LTest : ℝ) * p.γVer)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hlog := p.LTest_γVer_ge
            have hden : 0 < 12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ := by
              have := p.pos_numStages; have := p.pos_BMax; have := p.hδ0; positivity
            calc Real.exp (-((p.LTest : ℝ) * p.γVer))
                ≤ Real.exp (-Real.log (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ)) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = (12 * (p.numStages : ℝ) * (p.BMax : ℝ) / p.δ)⁻¹ := by
                  rw [Real.exp_neg, Real.exp_log hden]
              _ = p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ)) := by rw [inv_div]
    · have hemp : Prod.mk h ⁻¹' S_loc = ∅ := by
        ext b; simp only [Set.mem_preimage, S_loc, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hb; exact hcond ⟨hb.1, hb.2.1⟩
      rw [hemp, measure_empty]; exact zero_le _
  calc ∫⁻ h, freezeKernel p I n hn h (Prod.mk h ⁻¹' S_loc) ∂(trajMeasure p I n (Nat.le_of_lt hn))
      ≤ ∫⁻ _h, ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ)))
          ∂(trajMeasure p I n (Nat.le_of_lt hn)) := lintegral_mono hinner
    _ = ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) := by
        rw [lintegral_const, measure_univ, mul_one]

-- Exponential supermartingale W_{j, b} on Hist (j * BMax + b)
def stageBlockIdx (p : SPMSCAInput) (j : Fin p.numStages) (b : ℕ) : ℕ :=
  j.1 * p.BMax + b

lemma stageBlockIdx_lt {p : SPMSCAInput} (j : Fin p.numStages) {b : ℕ} (hb : b < p.BMax) :
    stageBlockIdx p j b < p.numBlocks := by
  unfold stageBlockIdx SPMSCAInput.numBlocks
  have hj : j.1 + 1 ≤ p.numStages := j.2
  calc j.1 * p.BMax + b < j.1 * p.BMax + p.BMax := Nat.add_lt_add_left hb _
    _ = (j.1 + 1) * p.BMax := by ring
    _ ≤ p.numStages * p.BMax := Nat.mul_le_mul_right _ hj

lemma stageBlockIdx_le {p : SPMSCAInput} (j : Fin p.numStages) {b : ℕ} (hb : b ≤ p.BMax) :
    stageBlockIdx p j b ≤ p.numBlocks := by
  unfold stageBlockIdx SPMSCAInput.numBlocks
  have hj : j.1 + 1 ≤ p.numStages := j.2
  calc j.1 * p.BMax + b ≤ j.1 * p.BMax + p.BMax := Nat.add_le_add_left hb _
    _ = (j.1 + 1) * p.BMax := by ring
    _ ≤ p.numStages * p.BMax := Nat.mul_le_mul_right _ hj

def supermartFactor {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages)
    (b : ℕ) (hb : b < p.BMax)
    (hb_obs : Hist X Y p.LTest (stageBlockIdx p j b) × BatchObs X Y p.LTest)
    (z : PairObs X Y) : ℝ≥0∞ :=
  let st_mid := runMid p I (stageBlockIdx p j b) (stageBlockIdx_lt j hb) hb_obs
  if st_mid.stageActive = true ∧ p.μSm ≤ EDrop p I.μ I.φ I.θ_star st_mid.θ_target st_mid.θ then
    ENNReal.ofReal (Real.exp (p.μSm / (2 * p.R₀ ^ 2) -
      hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ z.1 z.2.val / p.R₀ ^ 2))
  else
    1

def supermartW {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages) :
    ∀ (b : ℕ), b ≤ p.BMax → Hist X Y p.LTest (stageBlockIdx p j b) → ℝ≥0∞
  | 0, _, _ => 1
  | b + 1, hb, q =>
    supermartW p I j b (Nat.le_of_succ_le hb) q.1 *
      supermartFactor p I j b hb (q.1, q.2.1) q.2.2

lemma measurable_supermartFactor {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages)
    (b : ℕ) (hb : b < p.BMax) :
    Measurable (fun q : (Hist X Y p.LTest (stageBlockIdx p j b) × BatchObs X Y p.LTest) × PairObs X Y =>
      supermartFactor p I j b hb q.1 q.2) := by
  unfold supermartFactor
  have hfst : Measurable (Prod.fst :
      (Hist X Y p.LTest (stageBlockIdx p j b) × BatchObs X Y p.LTest) × PairObs X Y →
        Hist X Y p.LTest (stageBlockIdx p j b) × BatchObs X Y p.LTest) := measurable_fst
  have hmid := (measurable_runMid p I (stageBlockIdx p j b) (stageBlockIdx_lt j hb)).comp hfst
  have hθ := (measurable_st_θ p).comp hmid
  have htgt := (measurable_st_θ_target p).comp hmid
  have hact := ((measurable_st_stageActive p).comp hmid) (measurableSet_singleton true)
  have hE : MeasurableSet {q : (Hist X Y p.LTest (stageBlockIdx p j b) × BatchObs X Y p.LTest) × PairObs X Y |
      p.μSm ≤ EDrop p I.μ I.φ I.θ_star
        (runMid p I (stageBlockIdx p j b) (stageBlockIdx_lt j hb) q.1).θ_target
        (runMid p I (stageBlockIdx p j b) (stageBlockIdx_lt j hb) q.1).θ} :=
    measurableSet_le measurable_const (measurable_comp₂ (measurable_EDrop p I) htgt hθ)
  refine Measurable.ite (hact.inter hE) ?_ measurable_const
  refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.sub ?_))
  refine Measurable.div_const ?_ _
  unfold hDrop hDropVal sTilde
  refine Measurable.ite (measurableSet_le measurable_const ((measurable_reward_pair I).comp measurable_snd)) ?_ measurable_const
  have hmean := measurable_comp₂ (measurable_meanFeature_joint I) hθ (measurable_fst.comp measurable_snd)
  have hs := measurable_comp₂
    (continuous_inner : Continuous (fun q : Vec p.d × Vec p.d => inner ℝ q.1 q.2)).measurable
    (((measurable_φ_pair I).comp measurable_snd).sub hmean) (htgt.sub hθ)
  exact ((measurable_const.max hs).pow_const 2).div_const _

lemma measurable_supermartW {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (j : Fin p.numStages) :
    ∀ (b : ℕ) (hb : b ≤ p.BMax), Measurable (supermartW p I j b hb)
  | 0, _ => measurable_const
  | b + 1, hb => by
    have hfst : Measurable (Prod.fst :
        Hist X Y p.LTest (stageBlockIdx p j (b + 1)) → Hist X Y p.LTest (stageBlockIdx p j b)) :=
      measurable_fst
    have hsnd : Measurable (Prod.snd :
        Hist X Y p.LTest (stageBlockIdx p j (b + 1)) → BatchObs X Y p.LTest × PairObs X Y) :=
      measurable_snd
    have hprev := (measurable_supermartW p I j b (Nat.le_of_succ_le hb)).comp hfst
    have hfac := measurable_comp₂ (measurable_supermartFactor p I j b hb)
      (hfst.prodMk ((measurable_fst : Measurable (Prod.fst : BatchObs X Y p.LTest × PairObs X Y → BatchObs X Y p.LTest)).comp hsnd))
      ((measurable_snd : Measurable (Prod.snd : BatchObs X Y p.LTest × PairObs X Y → PairObs X Y)).comp hsnd)
    exact hprev.mul hfac

lemma lintegral_supermartW_le_one {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (j : Fin p.numStages) :
    ∀ (b : ℕ) (hb : b ≤ p.BMax),
      ∫⁻ h, supermartW p I j b hb h ∂(trajMeasure p I (stageBlockIdx p j b) (stageBlockIdx_le j hb)) ≤ 1
  | 0, _ => by
    simp [supermartW]
  | b + 1, hb => by
    set n := stageBlockIdx p j b
    have hn : n < p.numBlocks := stageBlockIdx_lt j hb
    have hprev := lintegral_supermartW_le_one hm j b (Nat.le_of_succ_le hb)
    have hmeas_succ : Measurable (fun q : Hist X Y p.LTest (n + 1) => supermartW p I j (b + 1) hb q) :=
      measurable_supermartW p I j (b + 1) hb
    change ∫⁻ q, supermartW p I j (b + 1) hb q ∂(trajMeasure p I (n + 1) hn) ≤ 1
    dsimp only [trajMeasure]
    rw [lintegral_map hmeas_succ measurable_assocRight]
    have hcomp_meas : Measurable (fun q : (Hist X Y p.LTest n × BatchObs X Y p.LTest) × PairObs X Y =>
        supermartW p I j (b + 1) hb (assocRight q)) :=
      hmeas_succ.comp measurable_assocRight
    rw [Measure.lintegral_compProd hcomp_meas]
    have hinner : ∀ hb_obs : Hist X Y p.LTest n × BatchObs X Y p.LTest,
        ∫⁻ z, supermartW p I j (b + 1) hb (assocRight (hb_obs, z)) ∂(updKernel p I n hn hb_obs) ≤
          supermartW p I j b (Nat.le_of_succ_le hb) hb_obs.1 := by
      intro hb_obs
      have hfac_eq : ∀ z, supermartW p I j (b + 1) hb (assocRight (hb_obs, z)) =
          supermartW p I j b (Nat.le_of_succ_le hb) hb_obs.1 * supermartFactor p I j b hb hb_obs z :=
        fun _ => rfl
      simp_rw [hfac_eq]
      have hfm : Measurable (fun z => supermartFactor p I j b hb hb_obs z) :=
        (measurable_supermartFactor p I j b hb).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hfm]
      suffices hle1 : ∫⁻ z, supermartFactor p I j b hb hb_obs z ∂(updKernel p I n hn hb_obs) ≤ 1 by
        calc supermartW p I j b (Nat.le_of_succ_le hb) hb_obs.1 *
              ∫⁻ z, supermartFactor p I j b hb hb_obs z ∂(updKernel p I n hn hb_obs)
            ≤ supermartW p I j b (Nat.le_of_succ_le hb) hb_obs.1 * 1 := mul_le_mul_left' hle1 _
          _ = supermartW p I j b (Nat.le_of_succ_le hb) hb_obs.1 := mul_one _
      set st_mid := runMid p I n hn hb_obs
      by_cases hcond : st_mid.stageActive = true ∧ p.μSm ≤ EDrop p I.μ I.φ I.θ_star st_mid.θ_target st_mid.θ
      · have hker : updKernel p I n hn hb_obs = pairMeasure I st_mid.θ := by
          simp [updKernel, Kernel.comap_apply, pairKernel, st_mid, hcond.1]
        rw [hker]
        have hinv := stateInvariant_runHist hm n (Nat.le_of_lt hn) hb_obs.1
        have hmid : MidInvariant p I n hn st_mid :=
          stateInvariant_to_midInvariant hm hn hinv (attachRewBatch I hb_obs.2) (fun _ => rfl)
        have hpot_le : potential st_mid.θ_target st_mid.θ ≤ p.R₀ ^ 2 := by
          have hrnd := hmid.hactive_rounds hcond.1
          have h2b : (st_mid.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
            rw [hrnd]
            exact_mod_cast (by have := (blockIdx p n).2; dsimp [blockIdx] at this; omega : 2 * (n % p.BMax) + 1 ≤ 2 * p.BMax)
          have hmul := mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
          linarith [hmid.hactive_pot hcond.1, hmul, p.two_BMax_εTiny_le]
        have hdist : ‖st_mid.θ - st_mid.θ_target‖ ≤ Real.sqrt 2 * p.R₀ :=
          norm_sub_le_sqrt_two_mul_R₀_of_potential_le p.pos_R₀.le hpot_le
        let g : PairObs X Y → ℝ := fun z =>
          Real.exp (-hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ z.1 z.2.val / p.R₀ ^ 2)
        have hg_meas : Measurable g := by
          refine Real.continuous_exp.measurable.comp (Measurable.div_const (Measurable.neg ?_) _)
          unfold hDrop hDropVal sTilde
          refine Measurable.ite (measurableSet_le measurable_const (measurable_reward_pair I)) ?_ measurable_const
          have hmean := measurable_comp₂ (measurable_meanFeature_joint I)
            (measurable_const : Measurable (fun _ : PairObs X Y => st_mid.θ))
            (measurable_fst : Measurable (Prod.fst : PairObs X Y → X))
          have hs := measurable_comp₂
            (continuous_inner : Continuous (fun q : Vec p.d × Vec p.d => inner ℝ q.1 q.2)).measurable
            ((measurable_φ_pair I).sub hmean)
            (measurable_const : Measurable (fun _ : PairObs X Y => st_mid.θ_target - st_mid.θ))
          exact ((measurable_const.max hs).pow_const 2).div_const _
        have hgm : Measurable (fun z => ENNReal.ofReal (g z)) := ENNReal.measurable_ofReal.comp hg_meas
        have hsf_eq : ∀ z, supermartFactor p I j b hb hb_obs z =
            ENNReal.ofReal (Real.exp (p.μSm / (2 * p.R₀ ^ 2))) * ENNReal.ofReal (g z) := fun z => by
          unfold supermartFactor
          rw [if_pos hcond]
          dsimp only [g]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        simp_rw [hsf_eq]
        rw [lintegral_const_mul _ hgm]
        have hint_g : Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * g (x, ⟨y⟩)) I.μ := by
          have hmeas : Measurable (fun x => ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * g (x, ⟨y⟩)) :=
            Finset.measurable_sum Finset.univ (fun y _ =>
              (I.measurable_softmaxPolicy st_mid.θ y).mul (hg_meas.comp (measurable_id.prodMk measurable_const)))
          refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x => ?_))
          have hnn : 0 ≤ ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * g (x, ⟨y⟩) :=
            Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (Real.exp_pos _).le)
          rw [Real.norm_of_nonneg hnn]
          calc ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * g (x, ⟨y⟩)
              ≤ ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * 1 :=
                Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
                  ((Real.exp_le_one_iff).mpr (div_nonpos_of_nonpos_of_nonneg
                    (neg_nonpos.mpr (hDrop_nonneg _ _ _ _ _ _ _)) (sq_nonneg _)))
                  (softmaxPolicy_nonneg _ _ _ _))
            _ = 1 := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
        rw [lintegral_pairMeasure_ofReal I st_mid.θ hg_meas (fun z => (Real.exp_pos _).le) hint_g,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpt : ∀ z : PairObs X Y,
            g z ≤ 1 - (1 / 2 : ℝ) * (hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ z.1 z.2.val / p.R₀ ^ 2) := by
          intro z
          have hu0 : 0 ≤ hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ z.1 z.2.val / p.R₀ ^ 2 :=
            div_nonneg (hDrop_nonneg _ _ _ _ _ _ _) (sq_nonneg _)
          have hu1 : hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ z.1 z.2.val / p.R₀ ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos p.pos_R₀)]
            exact hDrop_le_R₀_sq p hm.norm_φ_le I.θ_star hdist z.1 z.2.val
          simpa [g, neg_div] using exp_neg_le_one_sub_half hu0 hu1
        have hint_h := integrable_sum_hDrop p I hm.hB_φ st_mid.θ_target st_mid.θ hdist
        have hlin : ∫ x, ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * g (x, ⟨y⟩) ∂I.μ ≤
            1 - (1 / 2 : ℝ) * (EDrop p I.μ I.φ I.θ_star st_mid.θ_target st_mid.θ / p.R₀ ^ 2) := by
          have hpt_x : ∀ x : X, ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * g (x, ⟨y⟩) ≤
              1 - (1 / 2 : ℝ) / p.R₀ ^ 2 *
                (∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ x y) := by
            intro x
            calc ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * g (x, ⟨y⟩)
                ≤ ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y *
                    (1 - (1 / 2 : ℝ) * (hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ x y / p.R₀ ^ 2)) :=
                  Finset.sum_le_sum (fun y _ =>
                    mul_le_mul_of_nonneg_left (hpt (x, ⟨y⟩)) (softmaxPolicy_nonneg _ _ _ _))
              _ = (∑ y : Y, softmaxPolicy I.φ st_mid.θ x y) -
                    (1 / 2 : ℝ) / p.R₀ ^ 2 *
                      (∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ x y) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl (fun y _ => by ring)
              _ = 1 - (1 / 2 : ℝ) / p.R₀ ^ 2 *
                    (∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ x y) := by
                  rw [softmaxPolicy_sum_eq_one]
          have hle := integral_mono hint_g ((integrable_const (1 : ℝ)).sub (hint_h.const_mul _)) hpt_x
          simp only [Pi.sub_apply] at hle
          rw [integral_sub (integrable_const (1 : ℝ)) (hint_h.const_mul _), integral_const,
            integral_const_mul] at hle
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
          unfold EDrop
          rw [div_mul_eq_mul_div] at hle
          rw [← mul_div_assoc]
          exact hle
        have hexp_le : 1 - (1 / 2 : ℝ) * (EDrop p I.μ I.φ I.θ_star st_mid.θ_target st_mid.θ / p.R₀ ^ 2) ≤
            Real.exp (-(p.μSm / (2 * p.R₀ ^ 2))) := by
          have h1 : p.μSm / (2 * p.R₀ ^ 2) ≤
              (1 / 2 : ℝ) * (EDrop p I.μ I.φ I.θ_star st_mid.θ_target st_mid.θ / p.R₀ ^ 2) := by
            have := div_le_div_of_nonneg_right hcond.2 (sq_nonneg p.R₀)
            have heq : p.μSm / (2 * p.R₀ ^ 2) = (1 / 2 : ℝ) * (p.μSm / p.R₀ ^ 2) := by ring
            linarith
          have h2 := Real.add_one_le_exp (-(p.μSm / (2 * p.R₀ ^ 2)))
          linarith
        calc Real.exp (p.μSm / (2 * p.R₀ ^ 2)) *
              ∫ x, ∑ y : Y, softmaxPolicy I.φ st_mid.θ x y * g (x, ⟨y⟩) ∂I.μ
            ≤ Real.exp (p.μSm / (2 * p.R₀ ^ 2)) * Real.exp (-(p.μSm / (2 * p.R₀ ^ 2))) :=
              mul_le_mul_of_nonneg_left (hlin.trans hexp_le) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      · have hsf1 : ∀ z, supermartFactor p I j b hb hb_obs z = 1 := fun z => by
          unfold supermartFactor; exact if_neg hcond
        simp_rw [hsf1]
        rw [lintegral_one, measure_univ]
    calc ∫⁻ hb_obs, ∫⁻ z, supermartW p I j (b + 1) hb (assocRight (hb_obs, z))
            ∂(updKernel p I n hn hb_obs)
            ∂((trajMeasure p I n (Nat.le_of_lt hn)).compProd (freezeKernel p I n hn))
        ≤ ∫⁻ hb_obs, supermartW p I j b (Nat.le_of_succ_le hb) hb_obs.1
            ∂((trajMeasure p I n (Nat.le_of_lt hn)).compProd (freezeKernel p I n hn)) :=
          lintegral_mono hinner
      _ = ∫⁻ h, supermartW p I j b (Nat.le_of_succ_le hb) h ∂(trajMeasure p I n (Nat.le_of_lt hn)) := by
          have hwm : Measurable (fun hb_obs : Hist X Y p.LTest n × BatchObs X Y p.LTest =>
              supermartW p I j b (Nat.le_of_succ_le hb) hb_obs.1) :=
            (measurable_supermartW p I j b (Nat.le_of_succ_le hb)).comp measurable_fst
          rw [Measure.lintegral_compProd hwm]
          refine lintegral_congr (fun h => ?_)
          dsimp only
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ 1 := hprev

-- Stage persistence helpers: once a stage j is completed, its recorded snapshot fields never change
lemma stageSnapshot_persist_step {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {n : ℕ} (hn : n < p.numBlocks) (h : Hist X Y p.LTest (n + 1))
    (j : Fin p.numStages) (hj : j.1 < (runHist p I n (Nat.le_of_lt hn) h.1).stagesDone) :
    let st₀ := runHist p I n (Nat.le_of_lt hn) h.1
    let st₁ := runHist p I (n + 1) hn h
    j.1 < st₁.stagesDone ∧
    st₁.stageStartTheta j = st₀.stageStartTheta j ∧
    st₁.stageEndTheta j = st₀.stageEndTheta j ∧
    st₁.stageAcceptPreTheta j = st₀.stageAcceptPreTheta j ∧
    st₁.stageSubspace j = st₀.stageSubspace j ∧
    st₁.stageReached j = st₀.stageReached j ∧
    st₁.stageUninterrupted j = st₀.stageUninterrupted j ∧
    st₁.stageInterruptedFlag j = st₀.stageInterruptedFlag j ∧
    st₁.stageAcceptedFlag j = st₀.stageAcceptedFlag j := by
  rcases h with ⟨h1, batch, sample⟩
  dsimp only at hj
  intro st₀ st₁
  have hinv0 := stateInvariant_runHist hm n (Nat.le_of_lt hn) h1
  set jn := blockStage p n hn
  set bn := blockIdx p n
  by_cases hjeq : j = jn
  · subst hjeq
    have hmod : n % p.BMax ≠ 0 := by
      intro h0
      have hle := hinv0.hdone_le
      simp [h0] at hle
      have : jn.1 = n / p.BMax := rfl
      omega
    have hact_f : st₀.stageActive = false := by
      by_contra ha
      have hat : (runHist p I n (Nat.le_of_lt hn) h1).stageActive = true := by
        cases h' : (runHist p I n (Nat.le_of_lt hn) h1).stageActive <;> simp_all [st₀]
      have hcur := hinv0.hdone_eq_cur (hinv0.hactive_iff_u hat)
      rw [hat] at hcur; simp only [or_true, ↓reduceIte, add_zero] at hcur
      have : jn.1 = n / p.BMax := rfl
      omega
    have hst1_eq : st₁ = st₀ := by
      have hbn : (blockIdx p n).1 ≠ 0 := hmod
      have hpre : SPMSCAState.startStageIfNeeded p jn bn st₀ = st₀ := by
        simp [SPMSCAState.startStageIfNeeded, bn, hbn]
      have hmid : SPMSCAState.freezeStep p I.φ jn bn st₀ (attachRewBatch I batch) = st₀ := by
        dsimp only [SPMSCAState.freezeStep]
        rw [hpre]; simp [hact_f]
      dsimp only [st₁, runHist, SPMSCAState.updateStep]
      change (if !(SPMSCAState.freezeStep p I.φ jn bn st₀ (attachRewBatch I batch)).stageActive then _ else _) = st₀
      rw [hmid]; simp [hact_f]
    rw [hst1_eq]
    exact ⟨hj, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hlt_jn : j.1 < jn.1 := by
      have hle := hinv0.hdone_le
      have hjv : jn.1 = n / p.BMax := rfl
      have hne : j.1 ≠ jn.1 := fun h => hjeq (Fin.ext h)
      split_ifs at hle <;> omega
    set st_pre := SPMSCAState.startStageIfNeeded p jn bn st₀
    have hpre_eq :
        j.1 < st_pre.stagesDone ∧
        st_pre.stageStartTheta j = st₀.stageStartTheta j ∧
        st_pre.stageEndTheta j = st₀.stageEndTheta j ∧
        st_pre.stageAcceptPreTheta j = st₀.stageAcceptPreTheta j ∧
        st_pre.stageSubspace j = st₀.stageSubspace j ∧
        st_pre.stageReached j = st₀.stageReached j ∧
        st_pre.stageUninterrupted j = st₀.stageUninterrupted j ∧
        st_pre.stageInterruptedFlag j = st₀.stageInterruptedFlag j ∧
        st_pre.stageAcceptedFlag j = st₀.stageAcceptedFlag j := by
      dsimp only [st_pre, SPMSCAState.startStageIfNeeded]
      split_ifs
      · refine ⟨hj, Function.update_of_ne hjeq _ _, rfl, rfl,
          Function.update_of_ne hjeq _ _, Function.update_of_ne hjeq _ _, rfl, rfl, rfl⟩
      · exact ⟨hj, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨hj, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases hpre_eq with ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩
    set st_mid := SPMSCAState.freezeStep p I.φ jn bn st₀ (attachRewBatch I batch)
    have hmid_eq :
        j.1 < st_mid.stagesDone ∧
        st_mid.stageStartTheta j = st_pre.stageStartTheta j ∧
        st_mid.stageEndTheta j = st_pre.stageEndTheta j ∧
        st_mid.stageAcceptPreTheta j = st_pre.stageAcceptPreTheta j ∧
        st_mid.stageSubspace j = st_pre.stageSubspace j ∧
        st_mid.stageReached j = st_pre.stageReached j ∧
        st_mid.stageUninterrupted j = st_pre.stageUninterrupted j ∧
        st_mid.stageInterruptedFlag j = st_pre.stageInterruptedFlag j ∧
        st_mid.stageAcceptedFlag j = st_pre.stageAcceptedFlag j := by
      dsimp only [st_mid, SPMSCAState.freezeStep]
      split_ifs
      · exact ⟨hp0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine ⟨by dsimp only; omega, rfl, Function.update_of_ne hjeq _ _, rfl, rfl, rfl, rfl,
          Function.update_of_ne hjeq _ _, rfl⟩
      · refine ⟨by dsimp only; omega, rfl, Function.update_of_ne hjeq _ _, Function.update_of_ne hjeq _ _,
          rfl, rfl, Function.update_of_ne hjeq _ _, rfl, Function.update_of_ne hjeq _ _⟩
      · exact ⟨hp0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases hmid_eq with ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8⟩
    have hupd_eq :
        j.1 < st₁.stagesDone ∧
        st₁.stageStartTheta j = st_mid.stageStartTheta j ∧
        st₁.stageEndTheta j = st_mid.stageEndTheta j ∧
        st₁.stageAcceptPreTheta j = st_mid.stageAcceptPreTheta j ∧
        st₁.stageSubspace j = st_mid.stageSubspace j ∧
        st₁.stageReached j = st_mid.stageReached j ∧
        st₁.stageUninterrupted j = st_mid.stageUninterrupted j ∧
        st₁.stageInterruptedFlag j = st_mid.stageInterruptedFlag j ∧
        st₁.stageAcceptedFlag j = st_mid.stageAcceptedFlag j := by
      dsimp only [st₁, runHist]
      unfold SPMSCAState.updateStep
      split_ifs
      · exact ⟨hm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · refine ⟨by dsimp only; omega, rfl, Function.update_of_ne hjeq _ _, rfl, rfl, rfl, rfl,
          Function.update_of_ne hjeq _ _, rfl⟩
      · refine ⟨by dsimp only; omega, rfl, Function.update_of_ne hjeq _ _, rfl, rfl, rfl,
          Function.update_of_ne hjeq _ _, rfl, rfl⟩
      · exact ⟨hm0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases hupd_eq with ⟨hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8⟩
    exact ⟨hu0, hu1.trans (hm1.trans hp1), hu2.trans (hm2.trans hp2), hu3.trans (hm3.trans hp3),
      hu4.trans (hm4.trans hp4), hu5.trans (hm5.trans hp5), hu6.trans (hm6.trans hp6),
      hu7.trans (hm7.trans hp7), hu8.trans (hm8.trans hp8)⟩

lemma stageSnapshot_persist {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) :
    ∀ {k : ℕ} (hk : k ≤ p.numBlocks) (j : Fin p.numStages),
      j.1 < (runHist p I k hk (projHist p k hk ω)).stagesDone →
      let stk := runHist p I k hk (projHist p k hk ω)
      let stf := finalState p I ω
      j.1 < stf.stagesDone ∧
      stf.stageStartTheta j = stk.stageStartTheta j ∧
      stf.stageEndTheta j = stk.stageEndTheta j ∧
      stf.stageAcceptPreTheta j = stk.stageAcceptPreTheta j ∧
      stf.stageSubspace j = stk.stageSubspace j ∧
      stf.stageReached j = stk.stageReached j ∧
      stf.stageUninterrupted j = stk.stageUninterrupted j ∧
      stf.stageInterruptedFlag j = stk.stageInterruptedFlag j ∧
      stf.stageAcceptedFlag j = stk.stageAcceptedFlag j := by
  intro k hk j hj
  induction hdiff : p.numBlocks - k generalizing k with
  | zero =>
    have hkeq : k = p.numBlocks := by omega
    subst hkeq
    have hproj : projHist p p.numBlocks le_rfl ω = ω := projStep_self p.numBlocks ω
    rw [hproj] at hj
    dsimp only [finalState]
    rw [hproj]
    exact ⟨hj, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    have hlt : k < p.numBlocks := by omega
    have hfst : (projHist p (k + 1) hlt ω).1 = projHist p k hk ω :=
      projHist_succ_fst p k hlt ω
    have hstep := stageSnapshot_persist_step hm hlt (projHist p (k + 1) hlt ω) j
      (by rwa [hfst])
    dsimp only at hstep
    rw [hfst] at hstep
    have hnext := ih (k := k + 1) hlt hstep.1 (by omega)
    dsimp only at hnext
    rcases hstep with ⟨_, s1, s2, s3, s4, s5, s6, s7, s8⟩
    rcases hnext with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩
    exact ⟨f0, f1.trans s1, f2.trans s2, f3.trans s3, f4.trans s4,
      f5.trans s5, f6.trans s6, f7.trans s7, f8.trans s8⟩

-- Characterization of blocks inside a Timeout stage
lemma timeout_block_step {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (j : Fin p.numStages) (ω : TrajSpace X Y p) (hto : ω ∈ Timeout p I j)
    {n : ℕ} (hn : n < p.numBlocks) (hj_eq : blockStage p n hn = j)
    (hact_pre : (runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)).stageActive = true) :
    let st_pre := runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)
    let st_mid := runMid p I n hn (projTest p n hn ω)
    st_pre.stageActive = true ∧
    st_mid.stageActive = true ∧
    p.τStop / 2 < empiricalDrop p I.φ st_pre.θ_target st_pre.θ (attachRewBatch I (blockBatch p n hn ω)) ∧
    st_mid.subspace_stage.notInSpan (I.φ (blockSample p n hn ω).1 (blockSample p n hn ω).2.val) = false := by
  intro st_pre st_mid
  have hmid_def : st_mid =
      SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n)
        (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))
        (attachRewBatch I (blockBatch p n hn ω)) :=
    runMid_projTest_eq p I n hn ω
  have hact_pre' : (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
      (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))).stageActive = true :=
    hact_pre
  set ext := st_pre.subspace.extendBatch
    (fun i => (I.φ (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val,
      reward I.φ I.θ_star (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val))
  have hnot_new : ext.2 = false := by
    by_contra hnew
    have hnewt : ext.2 = true := by cases h' : ext.2 <;> simp_all
    have hmid_int : st_mid.stageInterruptedFlag j = true ∧ st_mid.stageActive = false ∧
        st_mid.stagesDone = j.1 + 1 := by
      rw [hmid_def]; unfold SPMSCAState.freezeStep
      simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hext_eq : ((SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
          (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))).subspace.extendBatch fun i =>
          (I.φ (attachRewBatch I (blockBatch p n hn ω) i).1 (attachRewBatch I (blockBatch p n hn ω) i).2.1,
            (attachRewBatch I (blockBatch p n hn ω) i).2.2)).2 = true := hnewt
      rw [if_pos hext_eq]
      dsimp only
      rw [hj_eq]; simp
    have hst1_eq : runHist p I (n + 1) hn (projHist p (n + 1) hn ω) = st_mid := by
      rw [runHist_succ_projHist_eq]; unfold SPMSCAState.updateStep
      have hf : (runMid p I n hn (projTest p n hn ω)).stageActive = false := hmid_int.2.1
      rw [if_pos (by simp [hf])]
    have hpers := stageSnapshot_persist hm ω (k := n + 1) hn j (by rw [hst1_eq, hmid_int.2.2]; omega)
    dsimp only at hpers
    rw [hst1_eq, hmid_int.1] at hpers
    have := hto.2.1; rw [hpers.2.2.2.2.2.2.2.1] at this; exact (by simp : (true : Bool) ≠ false) this
  have hE_gt : p.τStop / 2 < empiricalDrop p I.φ st_pre.θ_target st_pre.θ (attachRewBatch I (blockBatch p n hn ω)) := by
    by_contra hacc
    push_neg at hacc
    have hacc' : empiricalDrop p I.φ
        (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
          (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))).θ_target
        (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
          (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))).θ
        (attachRewBatch I (blockBatch p n hn ω)) ≤ p.τStop / 2 := hacc
    have hmid_acc : st_mid.stageAcceptedFlag j = true ∧ st_mid.stageActive = false ∧
        st_mid.stagesDone = j.1 + 1 := by
      rw [hmid_def]; unfold SPMSCAState.freezeStep
      simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hext_eq : ((SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
          (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))).subspace.extendBatch fun i =>
          (I.φ (attachRewBatch I (blockBatch p n hn ω) i).1 (attachRewBatch I (blockBatch p n hn ω) i).2.1,
            (attachRewBatch I (blockBatch p n hn ω) i).2.2)).2 = false := hnot_new
      rw [if_neg (by rw [hext_eq]; decide), if_pos hacc']
      dsimp only
      rw [hj_eq]; simp
    have hst1_eq : runHist p I (n + 1) hn (projHist p (n + 1) hn ω) = st_mid := by
      rw [runHist_succ_projHist_eq]; unfold SPMSCAState.updateStep
      have hf : (runMid p I n hn (projTest p n hn ω)).stageActive = false := hmid_acc.2.1
      rw [if_pos (by simp [hf])]
    have hpers := stageSnapshot_persist hm ω (k := n + 1) hn j (by rw [hst1_eq, hmid_acc.2.2]; omega)
    dsimp only at hpers
    rw [hst1_eq, hmid_acc.1] at hpers
    have := hto.2.2; rw [hpers.2.2.2.2.2.2.2.2] at this; exact (by simp : (true : Bool) ≠ false) this
  have hact_mid : st_mid.stageActive = true := by
    rw [hmid_def]; unfold SPMSCAState.freezeStep
    simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hext_eq : ((SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
        (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))).subspace.extendBatch fun i =>
        (I.φ (attachRewBatch I (blockBatch p n hn ω) i).1 (attachRewBatch I (blockBatch p n hn ω) i).2.1,
          (attachRewBatch I (blockBatch p n hn ω) i).2.2)).2 = false := hnot_new
    have hnot_le : ¬ empiricalDrop p I.φ
        (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
          (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))).θ_target
        (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n)
          (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))).θ
        (attachRewBatch I (blockBatch p n hn ω)) ≤ p.τStop / 2 := not_le.mpr hE_gt
    rw [if_neg (by rw [hext_eq]; decide), if_neg hnot_le]
  have hnot_upd : st_mid.subspace_stage.notInSpan (I.φ (blockSample p n hn ω).1 (blockSample p n hn ω).2.val) = false := by
    by_contra hns
    have hnst : (runMid p I n hn (projTest p n hn ω)).subspace_stage.notInSpan
        (I.φ (blockSample p n hn ω).1 (blockSample p n hn ω).2.val) = true := by
      cases h' : st_mid.subspace_stage.notInSpan (I.φ (blockSample p n hn ω).1 (blockSample p n hn ω).2.val) <;> simp_all [st_mid]
    have hact_m : (runMid p I n hn (projTest p n hn ω)).stageActive = true := hact_mid
    have hst1_int : (runHist p I (n + 1) hn (projHist p (n + 1) hn ω)).stageInterruptedFlag j = true ∧
        (runHist p I (n + 1) hn (projHist p (n + 1) hn ω)).stagesDone = j.1 + 1 := by
      rw [runHist_succ_projHist_eq]; unfold SPMSCAState.updateStep
      rw [if_neg (by simp [hact_m]), if_pos (by simpa [attachRewPair] using hnst)]
      dsimp only
      rw [hj_eq]; simp
    have hpers := stageSnapshot_persist hm ω (k := n + 1) hn j (by rw [hst1_int.2]; omega)
    dsimp only at hpers
    rw [hst1_int.1] at hpers
    have := hto.2.1; rw [hpers.2.2.2.2.2.2.2.1] at this; exact (by simp : (true : Bool) ≠ false) this
  exact ⟨hact_pre, hact_mid, hE_gt, hnot_upd⟩

lemma timeout_block_active {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (j : Fin p.numStages) (ω : TrajSpace X Y p) (hto : ω ∈ Timeout p I j) :
    ∀ (b : ℕ) (hb : b < p.BMax),
      let n := stageBlockIdx p j b
      let hn := stageBlockIdx_lt j hb
      let st_pre := runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)
      let st_mid := runMid p I n hn (projTest p n hn ω)
      st_pre.stageActive = true ∧
      st_mid.stageActive = true ∧
      p.τStop / 2 < empiricalDrop p I.φ st_pre.θ_target st_pre.θ (attachRewBatch I (blockBatch p n hn ω)) ∧
      st_mid.subspace_stage.notInSpan (I.φ (blockSample p n hn ω).1 (blockSample p n hn ω).2.val) = false := by
  intro b hb
  induction b with
  | zero =>
    set n := stageBlockIdx p j 0
    have hn : n < p.numBlocks := stageBlockIdx_lt j hb
    have hinv0 := stateInvariant_runHist hm n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω)
    have hj_eq : blockStage p n hn = j := by
      ext; dsimp [blockStage, n, stageBlockIdx]; exact Nat.mul_div_cancel _ p.pos_BMax_nat
    have hb_eq : (blockIdx p n).1 = 0 := by
      dsimp [blockIdx, n, stageBlockIdx]; exact Nat.mul_mod_left _ _
    have hu_lt : (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω)).u < p.M := by
      by_contra hu
      have huM : (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω)).u = p.M := by
        have := hinv0.hu_le; omega
      have hnever : ∀ k (hk : k ≤ p.numBlocks), n ≤ k →
          (runHist p I k hk (projHist p k hk ω)).u = p.M ∧
          (runHist p I k hk (projHist p k hk ω)).stageActive = false ∧
          (runHist p I k hk (projHist p k hk ω)).stageReached j = false := by
        intro k hk hnk
        induction hdiff : k - n generalizing k with
        | zero =>
          have hkeq : k = n := by omega
          subst hkeq
          have hfa : (runHist p I n hk (projHist p n hk ω)).stageActive = false :=
            hinv0.hactive_zero hb_eq
          have hnr : (runHist p I n hk (projHist p n hk ω)).stageReached j = false := by
            by_contra hr
            have hrt : (runHist p I n hk (projHist p n hk ω)).stageReached j = true := by
              cases h' : (runHist p I n hk (projHist p n hk ω)).stageReached j <;> simp_all
            have hlt := (hinv0.hreached_lt j).mp hrt
            rw [hfa] at hlt; simp only [Bool.false_eq_true, false_and, or_false] at hlt
            have hle := hinv0.hdone_le
            have hdiv : n / p.BMax = j.1 := congrArg Fin.val hj_eq
            have hmod0 : n % p.BMax = 0 := hb_eq
            rw [hdiv] at hle
            simp only [hmod0, ↓reduceIte] at hle
            omega
          exact ⟨huM, hfa, hnr⟩
        | succ m ih =>
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hkm : n ≤ k' := by omega
          have hk1 : k' < p.numBlocks := by omega
          have hprev := ih (k := k') (Nat.le_of_lt hk1) hkm (by omega)
          set stp := runHist p I k' (Nat.le_of_lt hk1) (projHist p k' (Nat.le_of_lt hk1) ω)
          have hpre_eq : SPMSCAState.startStageIfNeeded p (blockStage p k' hk1) (blockIdx p k') stp =
              if (blockIdx p k').1 = 0 then
                { stp with stageActive := false, stageInterrupted := false, stageAccepted := false }
              else stp := by
            unfold SPMSCAState.startStageIfNeeded
            split_ifs with h0 hu'
            · omega
            · rfl
            · rfl
          have hpre_act : (SPMSCAState.startStageIfNeeded p (blockStage p k' hk1) (blockIdx p k') stp).stageActive = false := by
            rw [hpre_eq]; split_ifs <;> [rfl; exact hprev.2.1]
          have hmid_eq : runMid p I k' hk1 (projTest p k' hk1 ω) =
              SPMSCAState.startStageIfNeeded p (blockStage p k' hk1) (blockIdx p k') stp := by
            rw [runMid_projTest_eq]; unfold SPMSCAState.freezeStep
            have hf : (SPMSCAState.startStageIfNeeded p (blockStage p k' hk1) (blockIdx p k')
                (runHist p I k' (Nat.le_of_lt hk1) (projHist p k' (Nat.le_of_lt hk1) ω))).stageActive = false := hpre_act
            rw [if_pos (by simp [hf])]
          have hupd_eq : runHist p I (k' + 1) hk (projHist p (k' + 1) hk ω) =
              SPMSCAState.startStageIfNeeded p (blockStage p k' hk1) (blockIdx p k') stp := by
            rw [runHist_succ_projHist_eq, hmid_eq]; unfold SPMSCAState.updateStep
            rw [if_pos (by simp [hpre_act])]
          rw [hupd_eq, hpre_eq]
          split_ifs
          · exact ⟨hprev.1, rfl, hprev.2.2⟩
          · exact hprev
      have hfin := hnever p.numBlocks le_rfl (Nat.le_of_lt hn)
      have hproj : projHist p p.numBlocks le_rfl ω = ω := projStep_self p.numBlocks ω
      rw [hproj] at hfin
      have hreach : (finalState p I ω).stageReached j = true := hto.1
      rw [finalState, hfin.2.2] at hreach
      exact Bool.false_ne_true hreach
    have hact_pre : (runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)).stageActive = true := by
      simp [runPre, SPMSCAState.startStageIfNeeded, hb_eq, hu_lt]
    exact timeout_block_step hm j ω hto hn hj_eq hact_pre
  | succ b ih =>
    have hb_prev : b < p.BMax := by omega
    rcases ih hb_prev with ⟨_, hmid_prev, _, hns_prev⟩
    set n_prev := stageBlockIdx p j b
    have hn_prev : n_prev < p.numBlocks := stageBlockIdx_lt j hb_prev
    set n := stageBlockIdx p j (b + 1)
    have hn : n < p.numBlocks := stageBlockIdx_lt j hb
    have hj_eq : blockStage p n hn = j := by
      ext; dsimp [blockStage, n, stageBlockIdx]
      rw [mul_comm, Nat.mul_add_div p.pos_BMax_nat, Nat.div_eq_of_lt hb, add_zero]
    have hb_eq : (blockIdx p n).1 = b + 1 := by
      dsimp [blockIdx, n, stageBlockIdx]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have hprev_b : (blockIdx p n_prev).1 = b := by
      dsimp [blockIdx, n_prev, stageBlockIdx]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_prev]
    have hact_cur : (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω)).stageActive = true := by
      change (runHist p I (n_prev + 1) hn_prev (projHist p (n_prev + 1) hn_prev ω)).stageActive = true
      rw [runHist_succ_projHist_eq]; unfold SPMSCAState.updateStep
      have hne_last : (blockIdx p n_prev).1 + 1 ≠ p.BMax := by omega
      have hact_m : (runMid p I n_prev hn_prev (projTest p n_prev hn_prev ω)).stageActive = true := hmid_prev
      have hns_m : (runMid p I n_prev hn_prev (projTest p n_prev hn_prev ω)).subspace_stage.notInSpan
          (I.φ (attachRewPair I (blockSample p n_prev hn_prev ω)).1
            (attachRewPair I (blockSample p n_prev hn_prev ω)).2.1) = false := hns_prev
      rw [if_neg (by simp [hact_m]), if_neg (by rw [hns_m]; decide), if_neg hne_last]
      exact hact_m
    have hact_pre : (runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)).stageActive = true := by
      simp [runPre, SPMSCAState.startStageIfNeeded, hb_eq, hact_cur]
    exact timeout_block_step hm j ω hto hn hj_eq hact_pre

-- On Timeout j, the sum of all BMax update drops is ≤ R₀^2 (Lemma 4(3) summed)
lemma timeout_sum_hDrop_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (j : Fin p.numStages) (ω : TrajSpace X Y p) (hto : ω ∈ Timeout p I j) :
    ∑ b : Fin p.BMax,
      (let n := stageBlockIdx p j b.1
       let hn := stageBlockIdx_lt j b.2
       let st_mid := runMid p I n hn (projTest p n hn ω)
       hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ
         (blockSample p n hn ω).1 (blockSample p n hn ω).2.val) ≤ p.R₀ ^ 2 := by
  set n0 := stageBlockIdx p j 0
  have hn0 : n0 < p.numBlocks := stageBlockIdx_lt j p.pos_BMax_nat
  set θ_tgt := (runPre p I n0 hn0 (projHist p n0 (Nat.le_of_lt hn0) ω)).θ_target
  have hact0 := (timeout_block_active hm j ω hto 0 p.pos_BMax_nat).1
  have hstart0 := runPre_pot_le hm hn0 (projHist p n0 (Nat.le_of_lt hn0) ω) hact0
  have hpot0 : potential θ_tgt (runPre p I n0 hn0 (projHist p n0 (Nat.le_of_lt hn0) ω)).θ ≤ p.R₀ ^ 2 / 2 := by
    have hmod0 : n0 % p.BMax = 0 := by dsimp [n0, stageBlockIdx]; exact Nat.mul_mod_left _ _
    have h0 : (runPre p I n0 hn0 (projHist p n0 (Nat.le_of_lt hn0) ω)).stageRounds = 0 := by
      rw [hstart0.2.1, hmod0]
    have h1 := hstart0.1
    rw [h0] at h1
    simpa [θ_tgt] using h1
  -- Inductive bound for prefix b ≤ BMax
  have hprefix : ∀ (b : ℕ) (hb : b ≤ p.BMax),
      (∀ hb' : b < p.BMax, (runPre p I (stageBlockIdx p j b) (stageBlockIdx_lt j hb')
          (projHist p (stageBlockIdx p j b) (Nat.le_of_lt (stageBlockIdx_lt j hb')) ω)).θ_target = θ_tgt) ∧
      potential θ_tgt
        (if hb' : b < p.BMax then
          (runPre p I (stageBlockIdx p j b) (stageBlockIdx_lt j hb')
            (projHist p (stageBlockIdx p j b) (Nat.le_of_lt (stageBlockIdx_lt j hb')) ω)).θ
        else
          (runHist p I (stageBlockIdx p j b) (stageBlockIdx_le j hb)
            (projHist p (stageBlockIdx p j b) (stageBlockIdx_le j hb) ω)).θ) +
      ∑ i : Fin b,
        (let ni := stageBlockIdx p j i.1
         let hni := stageBlockIdx_lt j (lt_of_lt_of_le i.2 hb)
         let st_mid := runMid p I ni hni (projTest p ni hni ω)
         hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ
           (blockSample p ni hni ω).1 (blockSample p ni hni ω).2.val) ≤
      p.R₀ ^ 2 / 2 + 2 * (b : ℝ) * p.εTiny := by
    intro b hb
    induction b with
    | zero =>
      refine ⟨fun _ => rfl, ?_⟩
      simp only [p.pos_BMax_nat, ↓reduceDIte, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Nat.cast_zero, mul_zero, zero_mul]
      exact hpot0
    | succ b ih =>
      have hblt : b < p.BMax := by omega
      rcases ih (Nat.le_of_lt hblt) with ⟨htgt_b, hsum_b⟩
      set nb := stageBlockIdx p j b
      have hnb : nb < p.numBlocks := stageBlockIdx_lt j hblt
      have hactb := timeout_block_active hm j ω hto b hblt
      have hinvb := stateInvariant_runHist hm nb (Nat.le_of_lt hnb) (projHist p nb (Nat.le_of_lt hnb) ω)
      have hfst_test : (projTest p nb hnb ω).1 = projHist p nb (Nat.le_of_lt hnb) ω :=
        projHist_succ_fst p nb hnb ω
      have hdesc := block_potential_descent hm hnb hinvb
        (attachRewBatch I (blockBatch p nb hnb ω)) (fun _ => rfl)
        (attachRewPair I (blockSample p nb hnb ω)) rfl
        (by rw [← runMid_projTest_eq]; exact hactb.2.1)
        (by rw [← runMid_projTest_eq]; exact hactb.2.2.2)
      have hpre_tgt : (runPre p I nb hnb (projHist p nb (Nat.le_of_lt hnb) ω)).θ_target = θ_tgt :=
        htgt_b hblt
      have hpost_eq : runHist p I (nb + 1) hnb (projHist p (nb + 1) hnb ω) =
          SPMSCAState.updateStep p I.φ (blockStage p nb hnb) (blockIdx p nb)
            (SPMSCAState.freezeStep p I.φ (blockStage p nb hnb) (blockIdx p nb)
              (runHist p I nb (Nat.le_of_lt hnb) (projHist p nb (Nat.le_of_lt hnb) ω))
              (attachRewBatch I (blockBatch p nb hnb ω)))
            (attachRewPair I (blockSample p nb hnb ω)) := by
        rw [runHist_succ_projHist_eq, runMid_projTest_eq]
      have hmid_tgt : (runMid p I nb hnb (projTest p nb hnb ω)).θ_target = θ_tgt := by
        have h1 : (runMid p I nb hnb (projTest p nb hnb ω)).θ_target =
            (runPre p I nb hnb (projHist p nb (Nat.le_of_lt hnb) ω)).θ_target := by
          rw [runMid_projTest_eq]; exact hdesc.1
        exact h1.trans hpre_tgt
      have hpost_tgt : (runHist p I (nb + 1) hnb (projHist p (nb + 1) hnb ω)).θ_target = θ_tgt := by
        rw [hpost_eq]
        exact hdesc.2.1.trans hpre_tgt
      have hpre_succ_eq : ∀ hb' : b + 1 < p.BMax,
          runPre p I (stageBlockIdx p j (b + 1)) (stageBlockIdx_lt j hb')
            (projHist p (stageBlockIdx p j (b + 1)) (Nat.le_of_lt (stageBlockIdx_lt j hb')) ω) =
          runHist p I (nb + 1) hnb (projHist p (nb + 1) hnb ω) := by
        intro hb'
        have hmod : (blockIdx p (stageBlockIdx p j (b + 1))).1 ≠ 0 := by
          dsimp [blockIdx, stageBlockIdx]
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb']
          omega
        dsimp only [runPre, SPMSCAState.startStageIfNeeded]
        rw [if_neg hmod]; rfl
      have hstep_drop :
          potential θ_tgt (runHist p I (nb + 1) hnb (projHist p (nb + 1) hnb ω)).θ +
            hDrop p I.φ I.θ_star (runMid p I nb hnb (projTest p nb hnb ω)).θ_target
              (runMid p I nb hnb (projTest p nb hnb ω)).θ
              (blockSample p nb hnb ω).1 (blockSample p nb hnb ω).2.val ≤
          potential θ_tgt (runPre p I nb hnb (projHist p nb (Nat.le_of_lt hnb) ω)).θ + 2 * p.εTiny := by
        have hd4 := hdesc.2.2.2
        rw [← hpost_eq] at hd4
        have heq_pre : SPMSCAState.startStageIfNeeded p (blockStage p nb hnb) (blockIdx p nb)
            (runHist p I nb (Nat.le_of_lt hnb) (projHist p nb (Nat.le_of_lt hnb) ω)) =
            runPre p I nb hnb (projHist p nb (Nat.le_of_lt hnb) ω) := rfl
        have heq_mid : SPMSCAState.freezeStep p I.φ (blockStage p nb hnb) (blockIdx p nb)
            (runHist p I nb (Nat.le_of_lt hnb) (projHist p nb (Nat.le_of_lt hnb) ω))
            (attachRewBatch I (blockBatch p nb hnb ω)) =
            runMid p I nb hnb (projTest p nb hnb ω) := (runMid_projTest_eq p I nb hnb ω).symm
        rw [heq_pre, heq_mid, hpre_tgt] at hd4
        dsimp only [attachRewPair] at hd4
        rw [hmid_tgt]
        linarith
      refine ⟨fun hb' => by rw [hpre_succ_eq hb']; exact hpost_tgt, ?_⟩
      have hθ_cur : (if hb' : b + 1 < p.BMax then
          (runPre p I (stageBlockIdx p j (b + 1)) (stageBlockIdx_lt j hb')
            (projHist p (stageBlockIdx p j (b + 1)) (Nat.le_of_lt (stageBlockIdx_lt j hb')) ω)).θ
        else
          (runHist p I (stageBlockIdx p j (b + 1)) (stageBlockIdx_le j hb)
            (projHist p (stageBlockIdx p j (b + 1)) (stageBlockIdx_le j hb) ω)).θ) =
          (runHist p I (nb + 1) hnb (projHist p (nb + 1) hnb ω)).θ := by
        split_ifs with hb'
        · rw [hpre_succ_eq hb']
        · rfl
      rw [hθ_cur, Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      simp only [hblt, ↓reduceDIte] at hsum_b
      push_cast
      linarith
  have hfull := (hprefix p.BMax le_rfl).2
  have hnn : 0 ≤ potential θ_tgt (if hb' : p.BMax < p.BMax then
      (runPre p I (stageBlockIdx p j p.BMax) (stageBlockIdx_lt j hb')
        (projHist p (stageBlockIdx p j p.BMax) (Nat.le_of_lt (stageBlockIdx_lt j hb')) ω)).θ
    else
      (runHist p I (stageBlockIdx p j p.BMax) (stageBlockIdx_le j le_rfl)
        (projHist p (stageBlockIdx p j p.BMax) (stageBlockIdx_le j le_rfl) ω)).θ) :=
    potential_nonneg _ _
  linarith [p.two_BMax_εTiny_le]

-- Supermartingale bound on Timeout j ∩ (⋃ b, Bad2 (j, b))ᶜ
lemma prob_Timeout_inter_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (j : Fin p.numStages) :
    trajProb p I (Timeout p I j ∩
      (⋃ b : Fin p.BMax, Bad2 p I (stageBlockIdx p j b.1) (stageBlockIdx_lt j b.2))ᶜ) ≤
      ENNReal.ofReal (p.δ / (4 * (p.numStages : ℝ))) := by
  set nEnd := stageBlockIdx p j p.BMax
  have hnEnd : nEnd ≤ p.numBlocks := stageBlockIdx_le j le_rfl
  let W : TrajSpace X Y p → ℝ≥0∞ := fun ω =>
    supermartW p I j p.BMax le_rfl (projHist p nEnd hnEnd ω)
  have hW_meas : Measurable W :=
    (measurable_supermartW p I j p.BMax le_rfl).comp (measurable_projHist p nEnd hnEnd)
  have hW_int : ∫⁻ ω, W ω ∂(trajProb p I) ≤ 1 := by
    have hmap : ∫⁻ ω, W ω ∂(trajProb p I) =
        ∫⁻ h, supermartW p I j p.BMax le_rfl h ∂(trajMeasure p I nEnd hnEnd) := by
      rw [← map_projHist_trajProb p I nEnd hnEnd,
        lintegral_map (measurable_supermartW p I j p.BMax le_rfl) (measurable_projHist p nEnd hnEnd)]
    rw [hmap]
    exact lintegral_supermartW_le_one hm j p.BMax le_rfl
  set c := Real.exp ((p.BMax : ℝ) * p.μSm / (2 * p.R₀ ^ 2) - 1)
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub : Timeout p I j ∩
      (⋃ b : Fin p.BMax, Bad2 p I (stageBlockIdx p j b.1) (stageBlockIdx_lt j b.2))ᶜ ⊆
      {ω | ENNReal.ofReal c ≤ W ω} := by
    intro ω ⟨hto, hnoBad2⟩
    simp only [Set.mem_setOf_eq]
    have hA_all : ∀ (b : ℕ) (hb : b < p.BMax),
        let nb := stageBlockIdx p j b
        let hnb := stageBlockIdx_lt j hb
        let st_mid := runMid p I nb hnb (projTest p nb hnb ω)
        st_mid.stageActive = true ∧ p.μSm ≤ EDrop p I.μ I.φ I.θ_star st_mid.θ_target st_mid.θ := by
      intro b hb
      set nb := stageBlockIdx p j b
      have hnb : nb < p.numBlocks := stageBlockIdx_lt j hb
      have hactb := timeout_block_active hm j ω hto b hb
      refine ⟨hactb.2.1, ?_⟩
      set st_pre := runPre p I nb hnb (projHist p nb (Nat.le_of_lt hnb) ω)
      set st_mid := runMid p I nb hnb (projTest p nb hnb ω)
      have hnot_b2 : ω ∉ Bad2 p I nb hnb := by
        intro hb2
        exact hnoBad2 (Set.mem_iUnion.mpr ⟨⟨b, hb⟩, hb2⟩)
      have hE_pre_ge : p.τStop / 4 ≤ EDrop p I.μ I.φ I.θ_star st_pre.θ_target st_pre.θ := by
        by_contra hlt
        push_neg at hlt
        exact hnot_b2 ⟨hactb.1, hlt, hactb.2.2.1⟩
      have hinvb := stateInvariant_runHist hm nb (Nat.le_of_lt hnb) (projHist p nb (Nat.le_of_lt hnb) ω)
      have hfst_test : (projTest p nb hnb ω).1 = projHist p nb (Nat.le_of_lt hnb) ω :=
        projHist_succ_fst p nb hnb ω
      have hstartb := runPre_pot_le hm hnb (projHist p nb (Nat.le_of_lt hnb) ω) hactb.1
      have hpot_pre : potential st_pre.θ_target st_pre.θ ≤ p.R₀ ^ 2 := by
        have h2b : (st_pre.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
          rw [hstartb.2.1]
          exact_mod_cast (by have := (blockIdx p nb).2; dsimp [blockIdx] at this; omega : 2 * (nb % p.BMax) ≤ 2 * p.BMax)
        have hmul := mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
        linarith [hstartb.1, hmul, p.two_BMax_εTiny_le]
      have hmidb := stateInvariant_to_midInvariant hm hnb hinvb
        (attachRewBatch I (blockBatch p nb hnb ω)) (fun _ => rfl)
      have hpot_mid : potential st_mid.θ_target st_mid.θ ≤ p.R₀ ^ 2 := by
        have hmid_eq : SPMSCAState.freezeStep p I.φ (blockStage p nb hnb) (blockIdx p nb)
            (runHist p I nb (Nat.le_of_lt hnb) (projHist p nb (Nat.le_of_lt hnb) ω))
            (attachRewBatch I (blockBatch p nb hnb ω)) = st_mid :=
          (runMid_projTest_eq p I nb hnb ω).symm
        rw [hmid_eq] at hmidb
        have hrnd := hmidb.hactive_rounds hactb.2.1
        have h2b : (st_mid.stageRounds : ℝ) ≤ 2 * (p.BMax : ℝ) := by
          rw [hrnd]
          exact_mod_cast (by have := (blockIdx p nb).2; dsimp [blockIdx] at this; omega : 2 * (nb % p.BMax) + 1 ≤ 2 * p.BMax)
        have hmul := mul_le_mul_of_nonneg_right h2b p.pos_εTiny.le
        linarith [hmidb.hactive_pot hactb.2.1, hmul, p.two_BMax_εTiny_le]
      have hact_pre' : (SPMSCAState.startStageIfNeeded p (blockStage p nb hnb) (blockIdx p nb)
          (runHist p I nb (Nat.le_of_lt hnb) (projHist p nb (Nat.le_of_lt hnb) ω))).stageActive = true :=
        hactb.1
      have htgt_eq : st_mid.θ_target = st_pre.θ_target := by
        rw [show st_mid = _ from runMid_projTest_eq p I nb hnb ω]
        unfold SPMSCAState.freezeStep
        simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      have hstep_norm : ‖st_mid.θ - st_pre.θ‖ ≤ 2 * p.Bφ' * p.ηTiny := by
        have hθ_mid : st_mid.θ = st_pre.θ + p.ηTiny • unclippedBatchGrad I.φ st_pre.θ (attachRewBatch I (blockBatch p nb hnb ω)) := by
          rw [show st_mid = _ from runMid_projTest_eq p I nb hnb ω]
          unfold SPMSCAState.freezeStep
          simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> rfl
        rw [hθ_mid, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.pos_ηTiny.le]
        have hg := norm_unclippedBatchGrad_le p.pos_Bφ'.le hm.norm_φ_le st_pre.θ
          (attachRewBatch I (blockBatch p nb hnb ω)) (fun _ => I.hr_mem _ _)
        nlinarith [p.pos_ηTiny]
      rw [htgt_eq] at hpot_mid ⊢
      have hlip := abs_EDrop_tiny_shift_le p I hm.hB_φ st_pre.θ_target st_pre.θ st_mid.θ
        (norm_sub_le_sqrt_two_mul_R₀_of_potential_le p.pos_R₀.le hpot_pre)
        (norm_sub_le_sqrt_two_mul_R₀_of_potential_le p.pos_R₀.le hpot_mid) hstep_norm
      have h1 := (abs_le.mp hlip).1
      unfold SPMSCAInput.μSm
      linarith
    -- Compute W ω explicitly as exp(BMax * μSm / (2 R₀^2) - (∑ Y_b) / R₀^2)
    have hW_eq : ∀ (b : ℕ) (hb : b ≤ p.BMax),
        supermartW p I j b hb (projHist p (stageBlockIdx p j b) (stageBlockIdx_le j hb) ω) =
          ENNReal.ofReal (Real.exp ((b : ℝ) * p.μSm / (2 * p.R₀ ^ 2) -
            (∑ i : Fin b,
              (let ni := stageBlockIdx p j i.1
               let hni := stageBlockIdx_lt j (lt_of_lt_of_le i.2 hb)
               let st_mid := runMid p I ni hni (projTest p ni hni ω)
               hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ
                 (blockSample p ni hni ω).1 (blockSample p ni hni ω).2.val)) / p.R₀ ^ 2)) := by
      intro b hb
      induction b with
      | zero => simp [supermartW]
      | succ b ih =>
        have hblt : b < p.BMax := by omega
        set nb := stageBlockIdx p j b
        have hnb : nb < p.numBlocks := stageBlockIdx_lt j hblt
        have hfst : (projHist p (nb + 1) hnb ω).1 = projHist p nb (Nat.le_of_lt hnb) ω :=
          projHist_succ_fst p nb hnb ω
        change supermartW p I j (b + 1) hb (projHist p (nb + 1) hnb ω) = _
        dsimp only [supermartW]
        rw [hfst, ih (Nat.le_of_lt hblt)]
        have hA := hA_all b hblt
        have hfac : supermartFactor p I j b hblt
            (projHist p nb (Nat.le_of_lt hnb) ω, (projHist p (nb + 1) hnb ω).2.1)
            (projHist p (nb + 1) hnb ω).2.2 =
            ENNReal.ofReal (Real.exp (p.μSm / (2 * p.R₀ ^ 2) -
              hDrop p I.φ I.θ_star (runMid p I nb hnb (projTest p nb hnb ω)).θ_target
                (runMid p I nb hnb (projTest p nb hnb ω)).θ
                (blockSample p nb hnb ω).1 (blockSample p nb hnb ω).2.val / p.R₀ ^ 2)) := by
          unfold supermartFactor
          have hpair_eq : (projHist p nb (Nat.le_of_lt hnb) ω, (projHist p (nb + 1) hnb ω).2.1) =
              projTest p nb hnb ω := by
            dsimp [projTest]; rw [hfst]
          rw [hpair_eq, if_pos hA]; rfl
        rw [hfac, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        rw [Fin.sum_univ_castSucc, add_div]
        simp only [Fin.coe_castSucc, Fin.val_last]
        change _ = (↑(b + 1) : ℝ) * p.μSm / (2 * p.R₀ ^ 2) - (_ + hDrop p I.φ I.θ_star
          (runMid p I nb hnb (projTest p nb hnb ω)).θ_target
          (runMid p I nb hnb (projTest p nb hnb ω)).θ
          (blockSample p nb hnb ω).1 (blockSample p nb hnb ω).2.val / p.R₀ ^ 2)
        push_cast; ring
    change ENNReal.ofReal c ≤ supermartW p I j p.BMax le_rfl (projHist p nEnd hnEnd ω)
    rw [hW_eq p.BMax le_rfl]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsum_le := timeout_sum_hDrop_le hm j ω hto
    have hdiv_le : (∑ i : Fin p.BMax,
        (let ni := stageBlockIdx p j i.1
         let hni := stageBlockIdx_lt j i.2
         let st_mid := runMid p I ni hni (projTest p ni hni ω)
         hDrop p I.φ I.θ_star st_mid.θ_target st_mid.θ
           (blockSample p ni hni ω).1 (blockSample p ni hni ω).2.val)) / p.R₀ ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos p.pos_R₀)]; exact hsum_le
    linarith
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := trajProb p I) hW_meas.aemeasurable (ENNReal.ofReal c)
  have h1 : ENNReal.ofReal c * trajProb p I {ω | ENNReal.ofReal c ≤ W ω} ≤ 1 :=
    hmarkov.trans hW_int
  have hprob_le : trajProb p I {ω | ENNReal.ofReal c ≤ W ω} ≤ ENNReal.ofReal c⁻¹ := by
    have hne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have htop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    calc trajProb p I {ω | ENNReal.ofReal c ≤ W ω}
        = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * trajProb p I {ω | ENNReal.ofReal c ≤ W ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul]
      _ ≤ (ENNReal.ofReal c)⁻¹ * 1 := mul_le_mul_left' h1 _
      _ = ENNReal.ofReal c⁻¹ := by rw [mul_one, ENNReal.ofReal_inv_of_pos hc_pos]
  have hc_inv : c⁻¹ ≤ p.δ / (4 * (p.numStages : ℝ)) := by
    dsimp only [c]
    rw [← Real.exp_neg]
    have hlog := p.BMax_τStop_div_16_ge
    have hμ : (p.BMax : ℝ) * p.μSm / (2 * p.R₀ ^ 2) = (p.BMax : ℝ) * p.τStop / (16 * p.R₀ ^ 2) := by
      unfold SPMSCAInput.μSm; ring
    have hden : 0 < 4 * (p.numStages : ℝ) / p.δ := by
      have := p.pos_numStages; have := p.hδ0; positivity
    calc Real.exp (-((p.BMax : ℝ) * p.μSm / (2 * p.R₀ ^ 2) - 1))
        ≤ Real.exp (-Real.log (4 * (p.numStages : ℝ) / p.δ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (4 * (p.numStages : ℝ) / p.δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hden]
      _ = p.δ / (4 * (p.numStages : ℝ)) := by rw [inv_div]
  exact ((measure_mono hsub).trans hprob_le).trans (ENNReal.ofReal_le_ofReal hc_inv)

-- Lemma 5(1): High-probability good event P(E_good) ≥ 1 - δ/2 > 1 - δ
lemma prob_GoodEvent_ge {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I) :
    ENNReal.ofReal (1 - p.δ / 2) ≤ trajProb p I (GoodEvent p I) := by
  let BadAll : Set (TrajSpace X Y p) :=
    ⋃ n : Fin p.numBlocks, Bad1 p I n.1 n.2 ∪ Bad2 p I n.1 n.2 ∪ Bad3 p I n.1 n.2
  let TOAll : Set (TrajSpace X Y p) :=
    ⋃ j : Fin p.numStages,
      Timeout p I j ∩ (⋃ b : Fin p.BMax, Bad2 p I (stageBlockIdx p j b.1) (stageBlockIdx_lt j b.2))ᶜ
  have hcompl_sub : (GoodEvent p I)ᶜ ⊆ TOAll ∪ BadAll := by
    intro ω hω
    unfold GoodEvent at hω
    rw [Set.compl_inter, compl_compl, compl_compl] at hω
    rcases hω with hto_u | hbad
    · by_cases hba : ω ∈ BadAll
      · exact Or.inr hba
      · left
        rcases Set.mem_iUnion.mp hto_u with ⟨j, hj⟩
        refine Set.mem_iUnion.mpr ⟨j, hj, ?_⟩
        intro hb2
        rcases Set.mem_iUnion.mp hb2 with ⟨b, hb⟩
        exact hba (Set.mem_iUnion.mpr ⟨⟨stageBlockIdx p j b.1, stageBlockIdx_lt j b.2⟩,
          Or.inl (Or.inr hb)⟩)
    · exact Or.inr hbad
  have hbad_bound : trajProb p I BadAll ≤ ENNReal.ofReal (p.δ / 4) := by
    calc trajProb p I BadAll
        ≤ ∑ n : Fin p.numBlocks, trajProb p I (Bad1 p I n.1 n.2 ∪ Bad2 p I n.1 n.2 ∪ Bad3 p I n.1 n.2) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _n : Fin p.numBlocks,
            (ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) +
             ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ))) +
             ENNReal.ofReal (p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ)))) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          exact ((measure_union_le _ _).trans
            (add_le_add_right (measure_union_le _ _) _)).trans
            (add_le_add (add_le_add (prob_Bad1_le hm n.1 n.2) (prob_Bad2_le hm n.1 n.2))
              (prob_Bad3_le n.1 n.2))
      _ = ENNReal.ofReal (p.δ / 4) := by
          have hnn : 0 ≤ p.δ / (12 * (p.numStages : ℝ) * (p.BMax : ℝ)) := by
            have := p.hδ0; have := p.pos_numStages; have := p.pos_BMax; positivity
          rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (add_nonneg hnn hnn) hnn,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          unfold SPMSCAInput.numBlocks
          push_cast
          have hs : (p.numStages : ℝ) ≠ 0 := p.pos_numStages.ne'
          have hb : (p.BMax : ℝ) ≠ 0 := p.pos_BMax.ne'
          field_simp [hs, hb]; ring
  have hto_bound : trajProb p I TOAll ≤ ENNReal.ofReal (p.δ / 4) := by
    calc trajProb p I TOAll
        ≤ ∑ j : Fin p.numStages,
            trajProb p I (Timeout p I j ∩
              (⋃ b : Fin p.BMax, Bad2 p I (stageBlockIdx p j b.1) (stageBlockIdx_lt j b.2))ᶜ) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin p.numStages, ENNReal.ofReal (p.δ / (4 * (p.numStages : ℝ))) :=
          Finset.sum_le_sum (fun j _ => prob_Timeout_inter_le hm j)
      _ = ENNReal.ofReal (p.δ / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          have hs : (p.numStages : ℝ) ≠ 0 := p.pos_numStages.ne'
          field_simp [hs]
  have hcompl_le : trajProb p I (GoodEvent p I)ᶜ ≤ ENNReal.ofReal (p.δ / 2) := by
    calc trajProb p I (GoodEvent p I)ᶜ
        ≤ trajProb p I (TOAll ∪ BadAll) := measure_mono hcompl_sub
      _ ≤ trajProb p I TOAll + trajProb p I BadAll := measure_union_le _ _
      _ ≤ ENNReal.ofReal (p.δ / 4) + ENNReal.ofReal (p.δ / 4) := add_le_add hto_bound hbad_bound
      _ = ENNReal.ofReal (p.δ / 2) := by
          rw [← ENNReal.ofReal_add (by linarith [p.hδ0]) (by linarith [p.hδ0])]
          congr 1; ring
  have hgood_meas : MeasurableSet (GoodEvent p I) := by
    have hfin := measurable_runHist p I p.numBlocks le_rfl
    have hto_m : ∀ j : Fin p.numStages, MeasurableSet (Timeout p I j) := fun j => by
      have h1 := ((measurable_pi_apply j).comp ((measurable_st_stageReached p).comp hfin))
        (measurableSet_singleton true)
      have h2 := ((measurable_pi_apply j).comp ((measurable_st_stageInterruptedFlag p).comp hfin))
        (measurableSet_singleton false)
      have h3 := ((measurable_pi_apply j).comp ((measurable_st_stageAcceptedFlag p).comp hfin))
        (measurableSet_singleton false)
      exact h1.inter (h2.inter h3)
    have hbad_m : ∀ n : Fin p.numBlocks, MeasurableSet (Bad1 p I n.1 n.2 ∪ Bad2 p I n.1 n.2 ∪ Bad3 p I n.1 n.2) := by
      intro n
      have hst := (measurable_runPre p I n.1 n.2).comp (measurable_projHist (X := X) (Y := Y) p n.1 (Nat.le_of_lt n.2))
      have hbb : Measurable (blockBatch (X := X) (Y := Y) p n.1 n.2) :=
        measurable_snd.comp (measurable_projTest (X := X) (Y := Y) p n.1 n.2)
      have hact := ((measurable_st_stageActive p).comp hst) (measurableSet_singleton true)
      have hED := measurable_comp₂ (measurable_EDrop p I) ((measurable_st_θ_target p).comp hst) ((measurable_st_θ p).comp hst)
      have hEhat : Measurable (fun ω : TrajSpace X Y p =>
          empiricalDrop p I.φ (runPre p I n.1 n.2 (projHist p n.1 (Nat.le_of_lt n.2) ω)).θ_target
            (runPre p I n.1 n.2 (projHist p n.1 (Nat.le_of_lt n.2) ω)).θ
            (attachRewBatch I (blockBatch p n.1 n.2 ω))) :=
        measurable_empiricalDrop p I ((measurable_st_θ_target p).comp hst) ((measurable_st_θ p).comp hst) hbb
      have h1 : MeasurableSet (Bad1 p I n.1 n.2) :=
        hact.inter ((measurableSet_lt measurable_const hED).inter (measurableSet_le hEhat measurable_const))
      have h2 : MeasurableSet (Bad2 p I n.1 n.2) :=
        hact.inter ((measurableSet_lt hED measurable_const).inter (measurableSet_lt measurable_const hEhat))
      have h3 : MeasurableSet (Bad3 p I n.1 n.2) := by
        have hpo := measurable_comp₂ (measurable_probOutsideSpan I) ((measurable_st_θ p).comp hst)
          ((measurable_st_subspace_stage p).comp hst)
        have hall : MeasurableSet {ω : TrajSpace X Y p | ∀ i : Fin p.LTest,
            (runPre p I n.1 n.2 (projHist p n.1 (Nat.le_of_lt n.2) ω)).subspace_stage.notInSpan
              (I.φ (blockBatch p n.1 n.2 ω i).1 (blockBatch p n.1 n.2 ω i).2.val) = false} := by
          have heq : {ω : TrajSpace X Y p | ∀ i : Fin p.LTest,
              (runPre p I n.1 n.2 (projHist p n.1 (Nat.le_of_lt n.2) ω)).subspace_stage.notInSpan
                (I.φ (blockBatch p n.1 n.2 ω i).1 (blockBatch p n.1 n.2 ω i).2.val) = false} =
              ⋂ i : Fin p.LTest, {ω |
                (runPre p I n.1 n.2 (projHist p n.1 (Nat.le_of_lt n.2) ω)).subspace_stage.notInSpan
                  (I.φ (blockBatch p n.1 n.2 ω i).1 (blockBatch p n.1 n.2 ω i).2.val) = false} := by ext ω; simp
          rw [heq]
          exact MeasurableSet.iInter (fun i =>
            ((measurable_notInSpan p.d).comp (((measurable_st_subspace_stage p).comp hst).prodMk
              ((measurable_φ_pair I).comp ((measurable_pi_apply i).comp hbb))))
              (measurableSet_singleton false))
        exact hact.inter ((measurableSet_lt measurable_const hpo).inter hall)
      exact (h1.union h2).union h3
    exact (MeasurableSet.iUnion hto_m).compl.inter (MeasurableSet.iUnion hbad_m).compl
  have hsum1 : trajProb p I (GoodEvent p I) + trajProb p I (GoodEvent p I)ᶜ = 1 := by
    rw [measure_add_measure_compl hgood_meas, measure_univ]
  have h1 : ENNReal.ofReal (1 - p.δ / 2) + ENNReal.ofReal (p.δ / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith [p.hδ1]) (by linarith [p.hδ0])]
    norm_num
  have h2 : ENNReal.ofReal (1 - p.δ / 2) + trajProb p I (GoodEvent p I)ᶜ ≤
      trajProb p I (GoodEvent p I) + trajProb p I (GoodEvent p I)ᶜ := by
    rw [hsum1, ← h1]
    exact add_le_add_left hcompl_le _
  exact (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).mp h2

-- Lemma 5(2): On GoodEvent, every uninterrupted stage accepts with E_j ≤ τStop and P(φ ∉ S_j) ≤ γVer
lemma goodEvent_accept_guarantees {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I)
    (j : Fin p.numStages) (hu : (finalState p I ω).stageUninterrupted j = true) :
    let stf := finalState p I ω
    let θ_tgt := stf.stageStartTheta j + p.ΔΛ • (stf.stageSubspace j).thetaHat
    let θ_acc := stf.stageAcceptPreTheta j
    stf.stageAcceptedFlag j = true ∧
    EDrop p I.μ I.φ I.θ_star θ_tgt θ_acc ≤ p.τStop ∧
    probOutsideSpan I.μ I.φ θ_acc (stf.stageSubspace j) ≤ p.γVer ∧
    ‖stf.stageEndTheta j - θ_acc‖ ≤ 2 * p.Bφ' * p.ηTiny := by
  intro stf θ_tgt θ_acc
  have hinvf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  have hterm := stateInvariant_terminal hinvf
  have hj_lt : j.1 < stf.stagesDone := by
    by_contra hge; push_neg at hge
    have hfl := (hinvf.hflags_not_done j hge).1
    change stf.stageUninterrupted j = false at hfl
    rw [hu] at hfl; exact (by simp : (true : Bool) ≠ false) hfl
  have hflags := hinvf.hflags_done j hj_lt
  have hreach : stf.stageReached j = true := (hinvf.hreached_lt j).mpr (Or.inl hj_lt)
  have hnot_int : stf.stageInterruptedFlag j = false := hflags.1.mp hu
  have hacc : stf.stageAcceptedFlag j = true := by
    by_contra hnf
    have hacc_f : stf.stageAcceptedFlag j = false := Bool.eq_false_iff.mpr hnf
    exact hgood.1 (Set.mem_iUnion.mpr ⟨j, hreach, hnot_int, hacc_f⟩)
  -- Find the accepting block n < numBlocks where stageAcceptedFlag j flips from false to true
  have hex_flip : ∃ (n : ℕ) (hn : n < p.numBlocks),
      (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω)).stageAcceptedFlag j = false ∧
      (runHist p I (n + 1) hn (projHist p (n + 1) hn ω)).stageAcceptedFlag j = true := by
    have haux : ∀ (k : ℕ) (hk : k ≤ p.numBlocks),
        (runHist p I k hk (projHist p k hk ω)).stageAcceptedFlag j = true →
        ∃ (n : ℕ) (hn : n < k),
          (runHist p I n (Nat.le_of_lt (hn.trans_le hk)) (projHist p n (Nat.le_of_lt (hn.trans_le hk)) ω)).stageAcceptedFlag j = false ∧
          (runHist p I (n + 1) (hn.trans_le hk) (projHist p (n + 1) (hn.trans_le hk) ω)).stageAcceptedFlag j = true := by
      intro k
      induction k with
      | zero => intro _ h; simp [runHist, SPMSCAState.init] at h
      | succ k ih =>
        intro hk hkt
        by_cases hprev : (runHist p I k (Nat.le_of_succ_le hk) (projHist p k (Nat.le_of_succ_le hk) ω)).stageAcceptedFlag j = true
        · rcases ih (Nat.le_of_succ_le hk) hprev with ⟨n, hnk, h0, h1⟩
          exact ⟨n, Nat.lt_succ_of_lt hnk, h0, h1⟩
        · exact ⟨k, Nat.lt_succ_self k, Bool.eq_false_iff.mpr hprev, hkt⟩
    rcases haux p.numBlocks le_rfl (by simpa [finalState, projHist, projStep_self] using hacc) with ⟨n, hn, h0, h1⟩
    exact ⟨n, hn, h0, h1⟩
  rcases hex_flip with ⟨n, hn, hfl0, hfl1⟩
  set st₀ := runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω)
  set st_pre := runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)
  set st_mid := runMid p I n hn (projTest p n hn ω)
  have hmid_def : st_mid =
      SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀
        (attachRewBatch I (blockBatch p n hn ω)) :=
    runMid_projTest_eq p I n hn ω
  -- Note updateStep NEVER modifies stageAcceptedFlag, so st_mid.stageAcceptedFlag j = true
  have hmid_acc : st_mid.stageAcceptedFlag j = true := by
    have hupd_eq : (runHist p I (n + 1) hn (projHist p (n + 1) hn ω)).stageAcceptedFlag =
        st_mid.stageAcceptedFlag := by
      rw [runHist_succ_projHist_eq]; unfold SPMSCAState.updateStep
      split_ifs <;> rfl
    rw [← hupd_eq]; exact hfl1
  have hpre_acc_f : st_pre.stageAcceptedFlag j = false := by
    have hstart_eq : st_pre.stageAcceptedFlag = st₀.stageAcceptedFlag := by
      dsimp only [st_pre, runPre, SPMSCAState.startStageIfNeeded]
      split_ifs <;> rfl
    rw [hstart_eq]; exact hfl0
  -- Hence freezeStep at block n took the accept branch with blockStage p n hn = j!
  have hact_pre : st_pre.stageActive = true := by
    by_contra h
    have hf : st_pre.stageActive = false := Bool.eq_false_iff.mpr h
    have hmeq : st_mid = st_pre := by
      rw [hmid_def]; unfold SPMSCAState.freezeStep
      change (if !st_pre.stageActive then st_pre else _) = st_pre; simp [hf]
    rw [hmeq, hpre_acc_f] at hmid_acc; exact Bool.false_ne_true hmid_acc
  have hact_pre' : (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).stageActive = true :=
    hact_pre
  set ext := st_pre.subspace.extendBatch
    (fun i => (I.φ (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val,
      reward I.φ I.θ_star (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val))
  have hnot_new : ext.2 = false := by
    by_contra hnew
    have hnewt : ext.2 = true := by cases h' : ext.2 <;> simp_all
    have hmeq : st_mid.stageAcceptedFlag = st_pre.stageAcceptedFlag := by
      rw [hmid_def]; unfold SPMSCAState.freezeStep
      simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hext_eq : ((SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).subspace.extendBatch fun i =>
          (I.φ (attachRewBatch I (blockBatch p n hn ω) i).1 (attachRewBatch I (blockBatch p n hn ω) i).2.1,
            (attachRewBatch I (blockBatch p n hn ω) i).2.2)).2 = true := hnewt
      rw [if_pos hext_eq]; rfl
    rw [hmeq, hpre_acc_f] at hmid_acc; exact Bool.false_ne_true hmid_acc
  have hEhat_le : empiricalDrop p I.φ st_pre.θ_target st_pre.θ (attachRewBatch I (blockBatch p n hn ω)) ≤ p.τStop / 2 := by
    by_contra hgt
    have hgt' : ¬ empiricalDrop p I.φ
        (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).θ_target
        (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).θ
        (attachRewBatch I (blockBatch p n hn ω)) ≤ p.τStop / 2 := hgt
    have hmeq : st_mid.stageAcceptedFlag = st_pre.stageAcceptedFlag := by
      rw [hmid_def]; unfold SPMSCAState.freezeStep
      simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hext_eq : ((SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).subspace.extendBatch fun i =>
          (I.φ (attachRewBatch I (blockBatch p n hn ω) i).1 (attachRewBatch I (blockBatch p n hn ω) i).2.1,
            (attachRewBatch I (blockBatch p n hn ω) i).2.2)).2 = false := hnot_new
      rw [if_neg (by rw [hext_eq]; decide), if_neg hgt']; rfl
    rw [hmeq, hpre_acc_f] at hmid_acc; exact Bool.false_ne_true hmid_acc
  have hEhat_le' : empiricalDrop p I.φ
      (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).θ_target
      (SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).θ
      (attachRewBatch I (blockBatch p n hn ω)) ≤ p.τStop / 2 := hEhat_le
  have hjeq : blockStage p n hn = j := by
    by_contra hne
    have hmeq : st_mid.stageAcceptedFlag j = st_pre.stageAcceptedFlag j := by
      rw [hmid_def]; unfold SPMSCAState.freezeStep
      simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hext_eq : ((SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).subspace.extendBatch fun i =>
          (I.φ (attachRewBatch I (blockBatch p n hn ω) i).1 (attachRewBatch I (blockBatch p n hn ω) i).2.1,
            (attachRewBatch I (blockBatch p n hn ω) i).2.2)).2 = false := hnot_new
      rw [if_neg (by rw [hext_eq]; decide), if_pos hEhat_le']
      exact Function.update_of_ne (Ne.symm hne) _ _
    rw [hmeq, hpre_acc_f] at hmid_acc; exact Bool.false_ne_true hmid_acc
  -- Persist snapshot from n + 1 to finalState
  have hmid_snap : st_mid.stageActive = false ∧ st_mid.stagesDone = j.1 + 1 ∧
      st_mid.stageAcceptPreTheta j = st_pre.θ ∧
      st_mid.stageStartTheta j = st_pre.stageStartTheta j ∧
      st_mid.stageSubspace j = st_pre.stageSubspace j := by
    rw [hmid_def]; unfold SPMSCAState.freezeStep
    simp only [hact_pre', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hext_eq : ((SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀).subspace.extendBatch fun i =>
        (I.φ (attachRewBatch I (blockBatch p n hn ω) i).1 (attachRewBatch I (blockBatch p n hn ω) i).2.1,
          (attachRewBatch I (blockBatch p n hn ω) i).2.2)).2 = false := hnot_new
    rw [if_neg (by rw [hext_eq]; decide), if_pos hEhat_le']
    dsimp only
    refine ⟨rfl, ?_, ?_, rfl, rfl⟩
    · rw [hjeq]
    · rw [← hjeq]; exact Function.update_self (blockStage p n hn) _ _
  have hst1_eq : runHist p I (n + 1) hn (projHist p (n + 1) hn ω) = st_mid := by
    rw [runHist_succ_projHist_eq]; unfold SPMSCAState.updateStep
    have hf : (runMid p I n hn (projTest p n hn ω)).stageActive = false := hmid_snap.1
    rw [if_pos (by simp [hf])]
  have hpers := stageSnapshot_persist hm ω (k := n + 1) hn j (by rw [hst1_eq, hmid_snap.2.1]; omega)
  dsimp only at hpers
  rw [hst1_eq] at hpers
  have hinv0 := stateInvariant_runHist hm n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω)
  have hstart_pre := runPre_pot_le hm hn (projHist p n (Nat.le_of_lt hn) ω) hact_pre
  have hpre_j_info : st_pre.stageStartTheta j = st_pre.θ_stage_start ∧
      st_pre.stageSubspace j = st_pre.subspace_stage := by
    rw [← hjeq]
    by_cases hb0 : (blockIdx p n).1 = 0
    · have hu_lt : st₀.u < p.M := by
        by_contra hu
        have hf : st_pre.stageActive = false := by
          dsimp only [st_pre, runPre, SPMSCAState.startStageIfNeeded]
          rw [if_pos hb0, if_neg hu]
        rw [hf] at hact_pre; exact Bool.false_ne_true hact_pre
      dsimp only [st_pre, runPre, SPMSCAState.startStageIfNeeded]
      rw [if_pos hb0, if_pos hu_lt]
      simp
    · have hpre_eq : st_pre = st₀ := by
        dsimp only [st_pre, runPre, SPMSCAState.startStageIfNeeded]
        rw [if_neg hb0]
      have hact0 : st₀.stageActive = true := by rwa [← hpre_eq]
      rw [hpre_eq]
      exact ⟨(hinv0.hactive_j hn hact0).1, (hinv0.hactive_j hn hact0).2.1⟩
  have hθ_acc_eq : θ_acc = st_pre.θ := hpers.2.2.2.1.trans hmid_snap.2.2.1
  have hsub_eq : stf.stageSubspace j = st_pre.subspace_stage :=
    (hpers.2.2.2.2.1.trans hmid_snap.2.2.2.2).trans hpre_j_info.2
  have hθ_tgt_eq : θ_tgt = st_pre.θ_target := by
    dsimp only [θ_tgt]
    rw [hpers.2.1, hmid_snap.2.2.2.1, hpre_j_info.1, hsub_eq, hstart_pre.2.2.1]
  -- Now use ¬ Bad1 n and ¬ Bad3 n from hgood.2
  have hnot_b1 : ω ∉ Bad1 p I n hn := fun hb1 =>
    hgood.2 (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, Or.inl (Or.inl hb1)⟩)
  have hnot_b3 : ω ∉ Bad3 p I n hn := fun hb3 =>
    hgood.2 (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, Or.inr hb3⟩)
  have hED_le : EDrop p I.μ I.φ I.θ_star θ_tgt θ_acc ≤ p.τStop := by
    rw [hθ_tgt_eq, hθ_acc_eq]
    by_contra hgt; push_neg at hgt
    exact hnot_b1 ⟨hact_pre, hgt, hEhat_le⟩
  have hall_in_span : ∀ i : Fin p.LTest,
      st_pre.subspace_stage.notInSpan (I.φ (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val) = false := by
    intro i
    have hspec := SubspaceState.extendBatch_spec hstart_pre.2.2.2.2.1
      (fun k => (I.φ (blockBatch p n hn ω k).1 (blockBatch p n hn ω k).2.val,
        reward I.φ I.θ_star (blockBatch p n hn ω k).1 (blockBatch p n hn ω k).2.val))
      (fun _ => rfl)
    have hmem : I.φ (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val ∈ st_pre.subspace.span := by
      by_contra hnot
      have htr : ext.2 = true := hspec.2.2.2.1.mpr ⟨i, hnot⟩
      rw [hnot_new] at htr; exact Bool.false_ne_true htr
    have hsub_eq_pre : st_pre.subspace = st_pre.subspace_stage := hstart_pre.2.2.2.1
    rw [← hsub_eq_pre]
    by_contra hne
    have htr : st_pre.subspace.notInSpan (I.φ (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val) = true := by
      cases h' : st_pre.subspace.notInSpan (I.φ (blockBatch p n hn ω i).1 (blockBatch p n hn ω i).2.val) <;> simp_all
    exact ((SubspaceState.notInSpan_eq_true_iff hstart_pre.2.2.2.2.1 _).mp htr) hmem
  have hpo_le : probOutsideSpan I.μ I.φ θ_acc (stf.stageSubspace j) ≤ p.γVer := by
    rw [hθ_acc_eq, hsub_eq]
    by_contra hgt; push_neg at hgt
    exact hnot_b3 ⟨hact_pre, hgt, hall_in_span⟩
  exact ⟨hacc, hED_le, hpo_le, (hflags.2.2.2.2 hacc).2⟩

-- Section 12: Lemma 6 — Coverage Preservation & |Y|-Free Average Regret on GoodEvent

def stageTheta {p : SPMSCAInput} (stf : SPMSCAState p) (θ₀ : Vec p.d) (m : ℕ) : Vec p.d :=
  if m = 0 then θ₀
  else if h : m ≤ stf.stagesDone ∧ m - 1 < p.numStages then
    stf.stageEndTheta ⟨m - 1, h.2⟩
  else stf.θ

def valHat {X Y : Type*} [Fintype Y] {d : ℕ}
    (φ : X → Y → Vec d) (sub : SubspaceState d) (θ : Vec d) (x : X) : ℝ :=
  inner ℝ (meanFeature φ θ x) sub.thetaHat

open Classical in
def P0Term {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (S : X → Y → Prop) (x : X) (y : Y) : ℝ :=
  if isOptimal I.φ I.θ_star x y ∧ S x y then
    softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x
  else 0

lemma P0Term_nonneg {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (S : X → Y → Prop) (x : X) (y : Y) :
    0 ≤ P0Term I S x y := by
  unfold P0Term
  split_ifs
  · exact div_nonneg (softmaxPolicy_nonneg _ _ _ _) (piOpt_pos _ _ _ _).le
  · exact le_rfl

lemma P0Term_of_pos {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) {S : X → Y → Prop} {x : X} {y : Y}
    (h1 : isOptimal I.φ I.θ_star x y) (h2 : S x y) :
    P0Term I S x y = softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x := by
  unfold P0Term; exact if_pos ⟨h1, h2⟩

lemma P0Term_of_neg {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) {S : X → Y → Prop} {x : X} {y : Y}
    (h : ¬ (isOptimal I.φ I.θ_star x y ∧ S x y)) :
    P0Term I S x y = 0 := by
  unfold P0Term; exact if_neg h

def P0Integrand {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (S : X → Y → Prop) (x : X) : ℝ :=
  ∑ y : Y, P0Term I S x y

def P0Prob {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (S : X → Y → Prop) : ℝ :=
  ∫ x, P0Integrand I S x ∂I.μ

lemma abs_sTilde_le_two_Bφ' {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (u v : Vec p.d) (x : X) (y : Y) :
    |sTilde I.φ u v x y| ≤ 2 * p.Bφ' * ‖u - v‖ := by
  unfold sTilde
  calc |inner ℝ (I.φ x y - meanFeature I.φ v x) (u - v)|
      ≤ ‖I.φ x y - meanFeature I.φ v x‖ * ‖u - v‖ := abs_real_inner_le_norm _ _
    _ ≤ (2 * p.Bφ') * ‖u - v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h2 : ‖meanFeature I.φ v x‖ ≤ p.Bφ' := by
          rw [← hm.Bφ'_eq]; exact I.norm_meanFeature_le v x
        calc ‖I.φ x y - meanFeature I.φ v x‖
            ≤ ‖I.φ x y‖ + ‖meanFeature I.φ v x‖ := norm_sub_le _ _
          _ ≤ p.Bφ' + p.Bφ' := add_le_add (hm.norm_φ_le x y) h2
          _ = 2 * p.Bφ' := by ring

lemma stageTheta_zero {p : SPMSCAInput} (stf : SPMSCAState p) (θ₀ : Vec p.d) :
    stageTheta stf θ₀ 0 = θ₀ := rfl

lemma stageTheta_done {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} {stf : SPMSCAState p}
    (hinv : StateInvariant p I p.numBlocks stf) :
    stageTheta stf I.θ₀ stf.stagesDone = stf.θ := by
  have hterm := stateInvariant_terminal hinv
  have hJpos : 0 < stf.stagesDone := lt_of_lt_of_le p.pos_M_nat hterm.2.2.1
  have hJle : stf.stagesDone ≤ p.numStages := hterm.2.2.2.1
  have hne0 : stf.stagesDone ≠ 0 := hJpos.ne'
  have hlt : stf.stagesDone - 1 < p.numStages := by omega
  unfold stageTheta
  rw [if_neg hne0, dif_pos ⟨le_rfl, hlt⟩]
  exact (hinv.htheta_eq_done hterm.2.1 ⟨stf.stagesDone - 1, hlt⟩ (by dsimp; omega)).symm

lemma stageTheta_start {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} {stf : SPMSCAState p}
    (hinv : StateInvariant p I p.numBlocks stf)
    {j : Fin p.numStages} (hj : j.1 < stf.stagesDone) :
    stageTheta stf I.θ₀ j.1 = stf.stageStartTheta j := by
  have hreach : stf.stageReached j = true := (hinv.hreached_lt j).mpr (Or.inl hj)
  by_cases h0 : j.1 = 0
  · have hj0 : j = ⟨0, p.pos_numStages_nat⟩ := Fin.ext h0
    subst hj0
    rw [stageTheta_zero]
    exact (hinv.hchain_zero p.pos_numStages_nat hreach).symm
  · have hle : j.1 ≤ stf.stagesDone := Nat.le_of_lt hj
    have hprev_lt : j.1 - 1 < p.numStages := by omega
    have hsucc : (⟨j.1 - 1, hprev_lt⟩ : Fin p.numStages).1 + 1 < p.numStages := by
      change j.1 - 1 + 1 < p.numStages; omega
    have hjeq : j = ⟨(⟨j.1 - 1, hprev_lt⟩ : Fin p.numStages).1 + 1, hsucc⟩ := by
      ext; change j.1 = j.1 - 1 + 1; omega
    unfold stageTheta
    rw [if_neg h0, dif_pos ⟨hle, hprev_lt⟩]
    have hchain := hinv.hchain_succ ⟨j.1 - 1, hprev_lt⟩ hsucc (hjeq ▸ hreach)
    rw [← hjeq] at hchain
    exact hchain.symm

lemma stageTheta_end {p : SPMSCAInput} {stf : SPMSCAState p} {θ₀ : Vec p.d}
    {j : Fin p.numStages} (hj : j.1 < stf.stagesDone) :
    stageTheta stf θ₀ (j.1 + 1) = stf.stageEndTheta j := by
  unfold stageTheta
  rw [if_neg (Nat.succ_ne_zero _), dif_pos ⟨hj, j.2⟩]
  rfl

lemma telescope_stageTheta {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} {stf : SPMSCAState p}
    (hinv : StateInvariant p I p.numBlocks stf)
    (f : Vec p.d → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ stf.stagesDone) :
    f (stageTheta stf I.θ₀ b) - f (stageTheta stf I.θ₀ a) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p.numStages => a ≤ j.1 ∧ j.1 < b),
        (f (stf.stageEndTheta j) - f (stf.stageStartTheta j)) := by
  have hJle : stf.stagesDone ≤ p.numStages := (stateInvariant_terminal hinv).2.2.2.1
  induction hdiff : b - a generalizing b with
  | zero =>
    have hba : b = a := by omega
    rw [hba]
    have hemp : Finset.univ.filter (fun j : Fin p.numStages => a ≤ j.1 ∧ j.1 < a) = ∅ := by
      ext j; simp
    rw [hemp, Finset.sum_empty, sub_self]
  | succ m ih =>
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hab' : a ≤ b' := by omega
    have hb' : b' ≤ stf.stagesDone := by omega
    have hb'_lt_S : b' < p.numStages := by omega
    let jb : Fin p.numStages := ⟨b', hb'_lt_S⟩
    have hjb_lt : jb.1 < stf.stagesDone := by dsimp [jb]; omega
    have hsplit : Finset.univ.filter (fun j : Fin p.numStages => a ≤ j.1 ∧ j.1 < b' + 1) =
        insert jb (Finset.univ.filter (fun j : Fin p.numStages => a ≤ j.1 ∧ j.1 < b')) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jb]
      omega
    have hnotmem : jb ∉ Finset.univ.filter (fun j : Fin p.numStages => a ≤ j.1 ∧ j.1 < b') := by
      simp [jb]
    rw [hsplit, Finset.sum_insert hnotmem, ← ih hab' hb' (by omega),
      stageTheta_end hjb_lt, stageTheta_start hinv hjb_lt]
    ring

lemma abs_valHat_sub_val_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {sub : SubspaceState p.d} (hvalid : sub.Valid I.θ_star) (θ : Vec p.d) (x : X) :
    |valHat I.φ sub θ x - val I.φ I.θ_star θ x| ≤
      p.Bφ' * p.Bstar' *
        ∑ y : Y, softmaxPolicy I.φ θ x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0) := by
  have hdiff : valHat I.φ sub θ x - val I.φ I.θ_star θ x =
      ∑ y : Y, softmaxPolicy I.φ θ x y * inner ℝ (I.φ x y) (sub.thetaHat - I.θ_star) := by
    unfold valHat val meanFeature reward
    rw [sum_inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, mul_sub]
  rw [hdiff]
  calc |∑ y : Y, softmaxPolicy I.φ θ x y * inner ℝ (I.φ x y) (sub.thetaHat - I.θ_star)|
      ≤ ∑ y : Y, |softmaxPolicy I.φ θ x y * inner ℝ (I.φ x y) (sub.thetaHat - I.θ_star)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Y, softmaxPolicy I.φ θ x y *
          (p.Bφ' * p.Bstar' * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (softmaxPolicy_nonneg I.φ θ x y)]
        refine mul_le_mul_of_nonneg_left ?_ (softmaxPolicy_nonneg I.φ θ x y)
        cases hns : sub.notInSpan (I.φ x y)
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
          have hmem : I.φ x y ∈ sub.span := by
            by_contra hnot
            have htr := (SubspaceState.notInSpan_eq_true_iff hvalid (I.φ x y)).mpr hnot
            rw [hns] at htr; exact Bool.false_ne_true htr
          rw [inner_sub_right, SubspaceState.inner_thetaHat_eq_inner_star hvalid hmem, sub_self, abs_zero]
        · simp only [↓reduceIte, mul_one]
          exact SubspaceState.abs_inner_thetaHat_sub_le hvalid hm.norm_θ_star_le (hm.norm_φ_le x y)
    _ = p.Bφ' * p.Bstar' *
          ∑ y : Y, softmaxPolicy I.φ θ x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => by ring)

lemma measurable_valHat {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (sub : SubspaceState d) (θ : Vec d) :
    Measurable (fun x => valHat I.φ sub θ x) := by
  unfold valHat
  have hmean : Measurable (fun x => meanFeature I.φ θ x) :=
    measurable_comp₂ (measurable_meanFeature_joint I)
      (measurable_const : Measurable (fun _ : X => θ)) measurable_id
  exact measurable_comp₂
    (continuous_inner : Continuous (fun q : Vec d × Vec d => inner ℝ q.1 q.2)).measurable
    hmean (measurable_const : Measurable (fun _ : X => sub.thetaHat))

lemma integrable_abs_valHat_sub_val {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {sub : SubspaceState p.d} (hvalid : sub.Valid I.θ_star) (θ : Vec p.d) :
    Integrable (fun x => |valHat I.φ sub θ x - val I.φ I.θ_star θ x|) I.μ := by
  have hmeas : Measurable (fun x => |valHat I.φ sub θ x - val I.φ I.θ_star θ x|) :=
    continuous_abs.measurable.comp ((measurable_valHat I sub θ).sub (I.measurable_val θ))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (p.Bφ' * p.Bstar')
    (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  calc |valHat I.φ sub θ x - val I.φ I.θ_star θ x|
      ≤ p.Bφ' * p.Bstar' *
          ∑ y : Y, softmaxPolicy I.φ θ x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0) :=
        abs_valHat_sub_val_le hm hvalid θ x
    _ ≤ p.Bφ' * p.Bstar' * ∑ y : Y, softmaxPolicy I.φ θ x y := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => ?_))
          (mul_nonneg p.pos_Bφ'.le p.pos_Bstar'.le)
        split_ifs <;> linarith [softmaxPolicy_nonneg I.φ θ x y]
    _ = p.Bφ' * p.Bstar' := by rw [softmaxPolicy_sum_eq_one, mul_one]

lemma integrable_sum_notInSpan {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) (sub : SubspaceState d) (θ : Vec d) :
    Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ θ x y *
      (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0)) I.μ := by
  have hmeas : Measurable (fun x => ∑ y : Y, softmaxPolicy I.φ θ x y *
      (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0)) := by
    refine Finset.measurable_sum Finset.univ (fun y _ => (I.measurable_softmaxPolicy θ y).mul ?_)
    have hns := measurable_comp₂ (measurable_notInSpan d)
      (measurable_const : Measurable (fun _ : X => sub)) (I.hφ_meas y)
    exact Measurable.ite (hns (measurableSet_singleton true)) measurable_const measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x => ?_))
  have hnn : 0 ≤ ∑ y : Y, softmaxPolicy I.φ θ x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (by split_ifs <;> norm_num))
  rw [Real.norm_of_nonneg hnn]
  calc ∑ y : Y, softmaxPolicy I.φ θ x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0)
      ≤ ∑ y : Y, softmaxPolicy I.φ θ x y :=
        Finset.sum_le_sum (fun y _ => by split_ifs <;> linarith [softmaxPolicy_nonneg I.φ θ x y])
    _ = 1 := softmaxPolicy_sum_eq_one _ _ _

lemma integral_abs_valHat_sub_val_le {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {sub : SubspaceState p.d} (hvalid : sub.Valid I.θ_star) (θ : Vec p.d) :
    ∫ x, |valHat I.φ sub θ x - val I.φ I.θ_star θ x| ∂I.μ ≤
      p.Bφ' * p.Bstar' * probOutsideSpan I.μ I.φ θ sub := by
  have hle := integral_mono (integrable_abs_valHat_sub_val hm hvalid θ)
    ((integrable_sum_notInSpan I sub θ).const_mul (p.Bφ' * p.Bstar'))
    (fun x => abs_valHat_sub_val_le hm hvalid θ x)
  rw [integral_const_mul] at hle
  exact hle

-- Helper: integrability of bounded [0, 1] P0Prob integrand
open Classical in
lemma integrable_P0_integrand {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y] {d : ℕ}
    (I : BanditInstance X Y d) {S : X → Y → Prop}
    (hS : ∀ y : Y, MeasurableSet {x : X | S x y}) :
    Integrable (P0Integrand I S) I.μ := by
  have hmeas : Measurable (P0Integrand I S) := by
    unfold P0Integrand P0Term
    exact Finset.measurable_sum Finset.univ (fun y _ =>
      Measurable.ite ((I.measurableSet_isOptimal y).inter (hS y))
        ((I.measurable_softmaxPolicy I.θ₀ y).div (I.measurable_piOpt I.θ₀)) measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x => ?_))
  unfold P0Integrand P0Term
  have hnn : 0 ≤ ∑ y : Y,
      if isOptimal I.φ I.θ_star x y ∧ S x y then
        softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x
      else 0 :=
    Finset.sum_nonneg (fun y _ => by
      split_ifs
      · exact div_nonneg (softmaxPolicy_nonneg _ _ _ _) (piOpt_pos _ _ _ _).le
      · exact le_rfl)
  rw [Real.norm_of_nonneg hnn]
  calc ∑ y : Y,
        (if isOptimal I.φ I.θ_star x y ∧ S x y then
          softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x
        else 0)
      ≤ ∑ y : Y,
        (if isOptimal I.φ I.θ_star x y then
          softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x
        else 0) := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · exact (h2 h1.1).elim
        · exact div_nonneg (softmaxPolicy_nonneg _ _ _ _) (piOpt_pos _ _ _ _).le
        · exact le_rfl
    _ = (∑ y : Y, if isOptimal I.φ I.θ_star x y then softmaxPolicy I.φ I.θ₀ x y else 0) /
          piOpt I.φ I.θ_star I.θ₀ x := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
    _ = 1 := div_self (piOpt_pos I.φ I.θ_star I.θ₀ x).ne'

-- Helper: Cauchy-Schwarz step for P0Prob Terms 1 & 2
open Classical in
lemma P0Prob_cauchy_schwarz {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {S : X → Y → Prop} (hS : ∀ y : Y, MeasurableSet {x : X | S x y})
    {g : X → Y → ℝ} (hg_meas : ∀ y : Y, Measurable (fun x => g x y))
    (hg_nn : ∀ x y, 0 ≤ g x y) {M_g : ℝ}
    (hg_bd : ∀ x, ∑ y : Y, g x y ≤ M_g)
    (hdom : ∀ x y, isOptimal I.φ I.θ_star x y → S x y → softmaxPolicy I.φ I.θ₀ x y ≤ g x y) :
    P0Prob I S ≤ Real.sqrt p.C₀ * Real.sqrt (∫ x, ∑ y : Y, g x y ∂I.μ) := by
  have hint_S := integrable_P0_integrand I hS
  have hsum_g_meas : Measurable (fun x => ∑ y : Y, g x y) :=
    Finset.measurable_sum Finset.univ (fun y _ => hg_meas y)
  have hint_g : Integrable (fun x => ∑ y : Y, g x y) I.μ :=
    Integrable.of_bound hsum_g_meas.aestronglyMeasurable M_g (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun y _ => hg_nn x y))]
      exact hg_bd x))
  let f1 : X → ℝ := fun x => Real.sqrt ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹)
  let f2 : X → ℝ := fun x => Real.sqrt (∑ y : Y, g x y)
  have hf1_sq : Integrable (fun x => (f1 x) ^ 2) I.μ := by
    have heq : (fun x => (f1 x) ^ 2) = fun x => (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ := by
      ext x; exact Real.sq_sqrt (inv_nonneg.mpr (piOpt_pos I.φ I.θ_star I.θ₀ x).le)
    rw [heq]; exact I.integrable_inv_piOpt I.θ₀
  have hf2_sq : Integrable (fun x => (f2 x) ^ 2) I.μ := by
    have heq : (fun x => (f2 x) ^ 2) = fun x => ∑ y : Y, g x y := by
      ext x; exact Real.sq_sqrt (Finset.sum_nonneg (fun y _ => hg_nn x y))
    rw [heq]; exact hint_g
  have hf12 : Integrable (fun x => f1 x * f2 x) I.μ := by
    have hmeas : Measurable (fun x => f1 x * f2 x) :=
      ((I.measurable_piOpt I.θ₀).inv.sqrt).mul hsum_g_meas.sqrt
    have hdom_int : Integrable (fun x => Real.sqrt M_g * ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹ + 1)) I.μ :=
      ((I.integrable_inv_piOpt I.θ₀).add (integrable_const 1)).const_mul _
    refine Integrable.mono' hdom_int hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have h1 : f1 x ≤ (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ + 1 := by
      have hu : 0 ≤ (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ := inv_nonneg.mpr (piOpt_pos _ _ _ _).le
      nlinarith [sq_nonneg (Real.sqrt ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹) - 1), Real.sq_sqrt hu]
    have h2 : f2 x ≤ Real.sqrt M_g := Real.sqrt_le_sqrt (hg_bd x)
    calc f1 x * f2 x ≤ ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹ + 1) * Real.sqrt M_g :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by linarith [inv_nonneg.mpr (piOpt_pos I.φ I.θ_star I.θ₀ x).le])
      _ = Real.sqrt M_g * ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹ + 1) := mul_comm _ _
  have hpt : ∀ x : X, P0Integrand I S x ≤ f1 x * f2 x := by
    intro x
    unfold P0Integrand P0Term
    have hpi_pos : 0 < piOpt I.φ I.θ_star I.θ₀ x := piOpt_pos I.φ I.θ_star I.θ₀ x
    let a : Y → ℝ := fun y =>
      if isOptimal I.φ I.θ_star x y then
        Real.sqrt (softmaxPolicy I.φ I.θ₀ x y) / piOpt I.φ I.θ_star I.θ₀ x
      else 0
    let b : Y → ℝ := fun y =>
      if isOptimal I.φ I.θ_star x y ∧ S x y then
        Real.sqrt (softmaxPolicy I.φ I.θ₀ x y)
      else 0
    have hlhs : (∑ y : Y, if isOptimal I.φ I.θ_star x y ∧ S x y then
        softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x else 0) =
        ∑ y : Y, a y * b y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      dsimp only [a, b]
      by_cases h1 : isOptimal I.φ I.θ_star x y ∧ S x y
      · rw [if_pos h1, if_pos h1.1, if_pos h1, div_mul_eq_mul_div,
          Real.mul_self_sqrt (softmaxPolicy_nonneg _ _ _ _)]
      · rw [if_neg h1, if_neg h1, mul_zero]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have ha_sq : ∑ y : Y, (a y) ^ 2 = (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ := by
      calc ∑ y : Y, (a y) ^ 2
          = ∑ y : Y, (if isOptimal I.φ I.θ_star x y then
              softmaxPolicy I.φ I.θ₀ x y else 0) / (piOpt I.φ I.θ_star I.θ₀ x) ^ 2 := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            dsimp only [a]
            split_ifs
            · rw [div_pow, Real.sq_sqrt (softmaxPolicy_nonneg _ _ _ _)]
            · simp
        _ = (piOpt I.φ I.θ_star I.θ₀ x) / (piOpt I.φ I.θ_star I.θ₀ x) ^ 2 := by
            rw [← Finset.sum_div]; rfl
        _ = (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ := by
            field_simp [hpi_pos.ne']
    have hb_sq : ∑ y : Y, (b y) ^ 2 ≤ ∑ y : Y, g x y := by
      refine Finset.sum_le_sum (fun y _ => ?_)
      dsimp only [b]
      split_ifs with h1
      · rw [Real.sq_sqrt (softmaxPolicy_nonneg _ _ _ _)]
        exact hdom x y h1.1 h1.2
      · rw [zero_pow (by norm_num)]; exact hg_nn x y
    have hsq : (∑ y : Y, a y * b y) ^ 2 ≤ (f1 x * f2 x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hpi_pos.le),
        Real.sq_sqrt (Finset.sum_nonneg (fun y _ => hg_nn x y))]
      calc (∑ y : Y, a y * b y) ^ 2
          ≤ (∑ y : Y, (a y) ^ 2) * (∑ y : Y, (b y) ^ 2) := hcs
        _ = (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ * (∑ y : Y, (b y) ^ 2) := by rw [ha_sq]
        _ ≤ (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ * (∑ y : Y, g x y) :=
            mul_le_mul_of_nonneg_left hb_sq (inv_nonneg.mpr hpi_pos.le)
    rw [hlhs]
    have hf_nn : 0 ≤ f1 x * f2 x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg ((∑ y : Y, a y * b y) - f1 x * f2 x),
      sq_nonneg ((∑ y : Y, a y * b y) + f1 x * f2 x)]
  have h1 := (integral_mono hint_S hf12 hpt).trans (integral_mul_le_sqrt_mul_sqrt hf12 hf1_sq hf2_sq)
  have hf1_int : ∫ x, (f1 x) ^ 2 ∂I.μ ≤ p.C₀ := by
    have heq : (fun x => (f1 x) ^ 2) = fun x => (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ := by
      ext x; exact Real.sq_sqrt (inv_nonneg.mpr (piOpt_pos _ _ _ _).le)
    rw [heq]; exact I.hcov.trans (le_of_eq hm.hC₀)
  have hf2_int : ∫ x, (f2 x) ^ 2 ∂I.μ = ∫ x, ∑ y : Y, g x y ∂I.μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact Real.sq_sqrt (Finset.sum_nonneg (fun y _ => hg_nn x y))
  unfold P0Prob
  calc ∫ x, P0Integrand I S x ∂I.μ
      ≤ Real.sqrt (∫ x, (f1 x) ^ 2 ∂I.μ) * Real.sqrt (∫ x, (f2 x) ^ 2 ∂I.μ) := h1
    _ ≤ Real.sqrt p.C₀ * Real.sqrt (∫ x, ∑ y : Y, g x y ∂I.μ) := by
        rw [hf2_int]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf1_int) (Real.sqrt_nonneg _)

-- Lemma 6 modular definitions and steps: Coverage preservation & |Y|-free average regret on GoodEvent

def stageTargetTheta (p : SPMSCAInput) (stf : SPMSCAState p) (j : Fin p.numStages) : Vec p.d :=
  stf.stageStartTheta j + p.ΔΛ • (stf.stageSubspace j).thetaHat

def stageBad1 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (x : X) (y : Y) : Prop :=
  p.rMin ≤ rStar I.φ I.θ_star x ∧ isOptimal I.φ I.θ_star x y ∧
    (stf.stageSubspace j).notInSpan (I.φ x y) = true

def stageBad2 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (x : X) (y : Y) : Prop :=
  p.rMin ≤ rStar I.φ I.θ_star x ∧ isOptimal I.φ I.θ_star x y ∧
    p.ν < sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y

def stageBad3 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (x : X) (y : Y) : Prop :=
  p.rMin ≤ rStar I.φ I.θ_star x ∧ isOptimal I.φ I.θ_star x y ∧
    p.ν < p.ΔΛ * |valHat I.φ (stf.stageSubspace j) (stf.stageAcceptPreTheta j) x -
      val I.φ I.θ_star (stf.stageAcceptPreTheta j) x|

def stageBad {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (x : X) (y : Y) : Prop :=
  stageBad1 p I stf j x y ∨ stageBad2 p I stf j x y ∨ stageBad3 p I stf j x y

def stageGoodBefore {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (x : X) (y : Y) : Prop :=
  p.rMin ≤ rStar I.φ I.θ_star x ∧ isOptimal I.φ I.θ_star x y ∧
    ∀ i ∈ Finset.univ.filter (fun k : Fin p.numStages => stf.stageUninterrupted k = true),
      i.1 < j.1 → ¬ stageBad p I stf i x y

def stageGoodAll {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (x : X) (y : Y) : Prop :=
  p.rMin ≤ rStar I.φ I.θ_star x ∧ isOptimal I.φ I.θ_star x y ∧
    ∀ i ∈ Finset.univ.filter (fun k : Fin p.numStages => stf.stageUninterrupted k = true),
      ¬ stageBad p I stf i x y

lemma measurableSet_stageBad1 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (y : Y) :
    MeasurableSet {x : X | stageBad1 p I stf j x y} := by
  have hns := measurable_comp₂ (measurable_notInSpan p.d)
    (measurable_const : Measurable (fun _ : X => stf.stageSubspace j)) (I.hφ_meas y)
  exact (measurableSet_le measurable_const I.measurable_rStar).inter
    ((I.measurableSet_isOptimal y).inter (hns (measurableSet_singleton true)))

lemma measurableSet_stageBad2 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (y : Y) :
    MeasurableSet {x : X | stageBad2 p I stf j x y} := by
  have hmean := measurable_comp₂ (measurable_meanFeature_joint I)
    (measurable_const : Measurable (fun _ : X => stf.stageAcceptPreTheta j)) measurable_id
  have hs := measurable_comp₂
    (continuous_inner : Continuous (fun q : Vec p.d × Vec p.d => inner ℝ q.1 q.2)).measurable
    ((I.hφ_meas y).sub hmean)
    (measurable_const : Measurable (fun _ : X => stageTargetTheta p stf j - stf.stageAcceptPreTheta j))
  exact (measurableSet_le measurable_const I.measurable_rStar).inter
    ((I.measurableSet_isOptimal y).inter (measurableSet_lt measurable_const hs))

lemma measurableSet_stageBad3 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (y : Y) :
    MeasurableSet {x : X | stageBad3 p I stf j x y} := by
  have hvh := (continuous_abs.measurable.comp
    ((measurable_valHat I (stf.stageSubspace j) (stf.stageAcceptPreTheta j)).sub
      (I.measurable_val (stf.stageAcceptPreTheta j)))).const_mul p.ΔΛ
  exact (measurableSet_le measurable_const I.measurable_rStar).inter
    ((I.measurableSet_isOptimal y).inter (measurableSet_lt measurable_const hvh))

lemma measurableSet_stageBad {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (y : Y) :
    MeasurableSet {x : X | stageBad p I stf j x y} :=
  (measurableSet_stageBad1 p I stf j y).union
    ((measurableSet_stageBad2 p I stf j y).union (measurableSet_stageBad3 p I stf j y))

lemma measurableSet_stageGoodBefore {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p)
    (j : Fin p.numStages) (y : Y) :
    MeasurableSet {x : X | stageGoodBefore p I stf j x y} := by
  let U := Finset.univ.filter (fun k : Fin p.numStages => stf.stageUninterrupted k = true)
  have hall : MeasurableSet {x : X | ∀ i ∈ U, i.1 < j.1 → ¬ stageBad p I stf i x y} := by
    have heq : {x : X | ∀ i ∈ U, i.1 < j.1 → ¬ stageBad p I stf i x y} =
        ⋂ i ∈ U, ⋂ (_ : i.1 < j.1), {x : X | stageBad p I stf i x y}ᶜ := by ext x; simp
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet U) (fun i _ =>
      MeasurableSet.iInter (fun _ => (measurableSet_stageBad p I stf i y).compl))
  exact (measurableSet_le measurable_const I.measurable_rStar).inter
    ((I.measurableSet_isOptimal y).inter hall)

lemma measurableSet_stageGoodAll {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (stf : SPMSCAState p) (y : Y) :
    MeasurableSet {x : X | stageGoodAll p I stf x y} := by
  let U := Finset.univ.filter (fun k : Fin p.numStages => stf.stageUninterrupted k = true)
  have hall : MeasurableSet {x : X | ∀ i ∈ U, ¬ stageBad p I stf i x y} := by
    have heq : {x : X | ∀ i ∈ U, ¬ stageBad p I stf i x y} =
        ⋂ i ∈ U, {x : X | stageBad p I stf i x y}ᶜ := by ext x; simp
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet U) (fun i _ =>
      (measurableSet_stageBad p I stf i y).compl)
  exact (measurableSet_le measurable_const I.measurable_rStar).inter
    ((I.measurableSet_isOptimal y).inter hall)

lemma stagePartition_props {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} {stf : SPMSCAState p}
    (hinvf : StateInvariant p I p.numBlocks stf) :
    let U := Finset.univ.filter (fun j : Fin p.numStages => stf.stageUninterrupted j = true)
    let Iset := Finset.univ.filter (fun j : Fin p.numStages => stf.stageInterruptedFlag j = true)
    U.card = p.M ∧ Iset.card ≤ p.d ∧ stf.stagesDone ≤ p.numStages ∧
    (∀ j ∈ U, j.1 < stf.stagesDone) ∧ (∀ j ∈ Iset, j.1 < stf.stagesDone) ∧
    Disjoint U Iset ∧
    (∀ k ≤ stf.stagesDone,
      Finset.univ.filter (fun j : Fin p.numStages => 0 ≤ j.1 ∧ j.1 < k) =
        (U.filter (fun j => j.1 < k)) ∪ (Iset.filter (fun j => j.1 < k))) := by
  intro U Iset
  have hterm := stateInvariant_terminal hinvf
  have hU_lt : ∀ j ∈ U, j.1 < stf.stagesDone := by
    intro j hj
    have hju : stf.stageUninterrupted j = true := (Finset.mem_filter.mp hj).2
    by_contra hge; push_neg at hge
    have hfl := (hinvf.hflags_not_done j hge).1
    rw [hju] at hfl; exact Bool.false_ne_true hfl.symm
  have hI_lt : ∀ j ∈ Iset, j.1 < stf.stagesDone := by
    intro j hj
    have hji : stf.stageInterruptedFlag j = true := (Finset.mem_filter.mp hj).2
    by_contra hge; push_neg at hge
    have hfl := (hinvf.hflags_not_done j hge).2.1
    rw [hji] at hfl; exact Bool.false_ne_true hfl.symm
  have hdisj : Disjoint U Iset := by
    rw [Finset.disjoint_left]
    intro j hjU hjI
    have hju : stf.stageUninterrupted j = true := (Finset.mem_filter.mp hjU).2
    have hji : stf.stageInterruptedFlag j = true := (Finset.mem_filter.mp hjI).2
    have hfl := (hinvf.hflags_done j (hU_lt j hjU)).1.mp hju
    rw [hji] at hfl; exact Bool.false_ne_true hfl.symm
  have hpart : ∀ k ≤ stf.stagesDone,
      Finset.univ.filter (fun j : Fin p.numStages => 0 ≤ j.1 ∧ j.1 < k) =
        (U.filter (fun j => j.1 < k)) ∪ (Iset.filter (fun j => j.1 < k)) := by
    intro k hk
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Finset.mem_union, U, Iset]
    constructor
    · intro hjk
      have hjJ : j.1 < stf.stagesDone := lt_of_lt_of_le hjk hk
      have hfl := (hinvf.hflags_done j hjJ).1
      cases h1 : stf.stageUninterrupted j
      · right
        have hnf : stf.stageInterruptedFlag j ≠ false := fun hf => by
          have ht := hfl.mpr hf; rw [h1] at ht; exact Bool.false_ne_true ht
        exact ⟨Bool.eq_true_of_not_eq_false hnf, hjk⟩
      · left; exact ⟨rfl, hjk⟩
    · rintro (⟨_, hjk⟩ | ⟨_, hjk⟩) <;> exact hjk
  exact ⟨hterm.2.2.2.2.2.2.1, hterm.2.2.2.2.2.2.2, hterm.2.2.2.1, hU_lt, hI_lt, hdisj, hpart⟩

-- Step 1: Per-stage log-ratio bounds (Eqs. 1, 1', 2)
lemma goodEvent_log_step1 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {stf : SPMSCAState p} (hinvf : StateInvariant p I p.numBlocks stf)
    {j : Fin p.numStages} (hj : j.1 < stf.stagesDone) (x : X) (y : Y) :
    -(p.ε / (10 * (p.d : ℝ))) ≤
      Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y /
        softmaxPolicy I.φ (stf.stageStartTheta j) x y) := by
  have hnorm := (hinvf.hflags_done j hj).2.2.2.1
  have habs := abs_log_softmax_ratio_le hm.norm_φ_le
    (stf.stageStartTheta j) (stf.stageEndTheta j) x y
  have h6 : 2 * p.Bφ' * ‖stf.stageEndTheta j - stf.stageStartTheta j‖ ≤ p.ε / (10 * (p.d : ℝ)) := by
    calc 2 * p.Bφ' * ‖stf.stageEndTheta j - stf.stageStartTheta j‖
        ≤ 2 * p.Bφ' * (3 * p.R₀) := mul_le_mul_of_nonneg_left hnorm (by have := p.pos_Bφ'; positivity)
      _ = 6 * (p.Bφ' * p.R₀) := by ring
      _ = p.ε / (10 * (p.d : ℝ)) := by rw [p.Bφ'_mul_R₀]; ring
  linarith [(abs_le.mp (habs.trans h6)).1]

lemma goodEvent_log_within {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I)
    {j : Fin p.numStages} (hj : (finalState p I ω).stageUninterrupted j = true) (x : X) (y : Y) :
    let stf := finalState p I ω;
    -(p.ε / (10 * (p.d : ℝ))) ≤
      Real.log (softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y /
        softmaxPolicy I.φ (stf.stageStartTheta j) x y) := by
  intro stf
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  have hpart := stagePartition_props hinvf
  have hjlt : j.1 < stf.stagesDone := hpart.2.2.2.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hacc := (goodEvent_accept_guarantees hm ω hgood j hj).1
  have hnorm := ((hinvf.hflags_done j hjlt).2.2.2.2 hacc).1
  have habs := abs_log_softmax_ratio_le hm.norm_φ_le
    (stf.stageStartTheta j) (stf.stageAcceptPreTheta j) x y
  have h6 : 2 * p.Bφ' * ‖stf.stageAcceptPreTheta j - stf.stageStartTheta j‖ ≤ p.ε / (10 * (p.d : ℝ)) := by
    calc 2 * p.Bφ' * ‖stf.stageAcceptPreTheta j - stf.stageStartTheta j‖
        ≤ 2 * p.Bφ' * (3 * p.R₀) := mul_le_mul_of_nonneg_left hnorm (by have := p.pos_Bφ'; positivity)
      _ = 6 * (p.Bφ' * p.R₀) := by ring
      _ = p.ε / (10 * (p.d : ℝ)) := by rw [p.Bφ'_mul_R₀]; ring
  linarith [(abs_le.mp (habs.trans h6)).1]

lemma goodEvent_log_step2 {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I)
    {j : Fin p.numStages} (hj : (finalState p I ω).stageUninterrupted j = true)
    (x : X) (y : Y)
    (hrmin : p.rMin ≤ rStar I.φ I.θ_star x) (hopt : isOptimal I.φ I.θ_star x y)
    (hnotB : ¬ stageBad p I (finalState p I ω) j x y) :
    let stf := finalState p I ω
    p.ΔΛ * (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x) - 3 * p.ν ≤
      Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y /
        softmaxPolicy I.φ (stf.stageStartTheta j) x y) := by
  intro stf
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  have hpart := stagePartition_props hinvf
  have hjlt : j.1 < stf.stagesDone := hpart.2.2.2.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hguar := goodEvent_accept_guarantees hm ω hgood j hj
  have hnotB1 : ¬ stageBad1 p I stf j x y := fun h => hnotB (Or.inl h)
  have hnotB2 : ¬ stageBad2 p I stf j x y := fun h => hnotB (Or.inr (Or.inl h))
  have hnotB3 : ¬ stageBad3 p I stf j x y := fun h => hnotB (Or.inr (Or.inr h))
  have hvalid := (hinvf.hflags_done j hjlt).2.2.1
  have hmem : I.φ x y ∈ (stf.stageSubspace j).span := by
    by_contra hnm
    exact hnotB1 ⟨hrmin, hopt, (SubspaceState.notInSpan_eq_true_iff hvalid _).mpr hnm⟩
  have hs_le : sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y ≤ p.ν := by
    by_contra hgt; push_neg at hgt; exact hnotB2 ⟨hrmin, hopt, hgt⟩
  have hvh_le : p.ΔΛ * |valHat I.φ (stf.stageSubspace j) (stf.stageAcceptPreTheta j) x -
      val I.φ I.θ_star (stf.stageAcceptPreTheta j) x| ≤ p.ν := by
    by_contra hgt; push_neg at hgt; exact hnotB3 ⟨hrmin, hopt, hgt⟩
  have hmir := softmax_mirror_identity I.φ (stf.stageAcceptPreTheta j) (stf.stageStartTheta j)
    (stf.stageSubspace j).thetaHat p.ΔΛ x y
  have hkl := klDiv_nonneg I.φ (stf.stageAcceptPreTheta j) (stf.stageStartTheta j) x
  have hrew : inner ℝ (I.φ x y) (stf.stageSubspace j).thetaHat = rStar I.φ I.θ_star x := by
    rw [SubspaceState.inner_thetaHat_eq_inner_star hvalid hmem]; exact hopt
  have hmid_log : p.ΔΛ * (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageAcceptPreTheta j) x) - 2 * p.ν ≤
      Real.log (softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y /
        softmaxPolicy I.φ (stf.stageStartTheta j) x y) := by
    have hs_eq : sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y =
        inner ℝ (I.φ x y - meanFeature I.φ (stf.stageAcceptPreTheta j) x)
          (stf.stageStartTheta j + p.ΔΛ • (stf.stageSubspace j).thetaHat - stf.stageAcceptPreTheta j) := rfl
    rw [hs_eq] at hs_le
    have h1 := (abs_le.mp (by rwa [← abs_of_pos p.pos_ΔΛ, ← abs_mul] at hvh_le :
      |p.ΔΛ * (valHat I.φ (stf.stageSubspace j) (stf.stageAcceptPreTheta j) x -
        val I.φ I.θ_star (stf.stageAcceptPreTheta j) x)| ≤ p.ν)).2
    unfold valHat at h1
    rw [hrew] at hmir
    have hdist : p.ΔΛ * (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageAcceptPreTheta j) x) =
        p.ΔΛ * (rStar I.φ I.θ_star x - inner ℝ (meanFeature I.φ (stf.stageAcceptPreTheta j) x)
          (stf.stageSubspace j).thetaHat) +
        p.ΔΛ * (inner ℝ (meanFeature I.φ (stf.stageAcceptPreTheta j) x) (stf.stageSubspace j).thetaHat -
          val I.φ I.θ_star (stf.stageAcceptPreTheta j) x) := by ring
    linarith
  have hstep := hguar.2.2.2
  have hlog_shift : |Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y /
      softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y)| ≤ 4 * p.Bφ' ^ 2 * p.ηTiny := by
    calc |Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y /
            softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y)|
        ≤ 2 * p.Bφ' * ‖stf.stageEndTheta j - stf.stageAcceptPreTheta j‖ :=
          abs_log_softmax_ratio_le hm.norm_φ_le (stf.stageAcceptPreTheta j) (stf.stageEndTheta j) x y
      _ ≤ 2 * p.Bφ' * (2 * p.Bφ' * p.ηTiny) :=
          mul_le_mul_of_nonneg_left hstep (by have := p.pos_Bφ'; positivity)
      _ = 4 * p.Bφ' ^ 2 * p.ηTiny := by ring
  have hval_shift : |val I.φ I.θ_star (stf.stageEndTheta j) x -
      val I.φ I.θ_star (stf.stageAcceptPreTheta j) x| ≤ 4 * p.Bφ' ^ 2 * p.ηTiny := by
    calc |val I.φ I.θ_star (stf.stageEndTheta j) x -
            val I.φ I.θ_star (stf.stageAcceptPreTheta j) x|
        ≤ 2 * p.Bφ' * ‖stf.stageEndTheta j - stf.stageAcceptPreTheta j‖ :=
          abs_val_sub_le hm.norm_φ_le (fun _ _ => I.hr_mem _ _) (stf.stageAcceptPreTheta j) (stf.stageEndTheta j) x
      _ ≤ 2 * p.Bφ' * (2 * p.Bφ' * p.ηTiny) :=
          mul_le_mul_of_nonneg_left hstep (by have := p.pos_Bφ'; positivity)
      _ = 4 * p.Bφ' ^ 2 * p.ηTiny := by ring
  have hlog_split : Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y /
      softmaxPolicy I.φ (stf.stageStartTheta j) x y) =
      Real.log (softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y /
        softmaxPolicy I.φ (stf.stageStartTheta j) x y) +
      Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y /
        softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y) := by
    rw [← Real.log_mul
      (div_pos (softmaxPolicy_pos _ _ _ _) (softmaxPolicy_pos _ _ _ _)).ne'
      (div_pos (softmaxPolicy_pos _ _ _ _) (softmaxPolicy_pos _ _ _ _)).ne',
      mul_comm, div_mul_div_cancel₀ (softmaxPolicy_pos _ _ _ _).ne']
  have hΔ_diff : p.ΔΛ * (val I.φ I.θ_star (stf.stageAcceptPreTheta j) x -
      val I.φ I.θ_star (stf.stageEndTheta j) x) ≤ 4 * p.Bφ' ^ 2 * p.ηTiny := by
    have hneg : val I.φ I.θ_star (stf.stageAcceptPreTheta j) x -
        val I.φ I.θ_star (stf.stageEndTheta j) x ≤ 4 * p.Bφ' ^ 2 * p.ηTiny := by
      linarith [(abs_le.mp hval_shift).1]
    have hmul := mul_le_mul_of_nonneg_left hneg p.pos_ΔΛ.le
    have hbd : p.ΔΛ * (4 * p.Bφ' ^ 2 * p.ηTiny) ≤ 4 * p.Bφ' ^ 2 * p.ηTiny := by
      have hnn : 0 ≤ 4 * p.Bφ' ^ 2 * p.ηTiny := by have := p.pos_Bφ'; have := p.pos_ηTiny; positivity
      nlinarith [p.ΔΛ_lt_one]
    exact hmul.trans hbd
  have hdist_val : p.ΔΛ * (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x) =
      p.ΔΛ * (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageAcceptPreTheta j) x) +
      p.ΔΛ * (val I.φ I.θ_star (stf.stageAcceptPreTheta j) x - val I.φ I.θ_star (stf.stageEndTheta j) x) := by ring
  linarith [(abs_le.mp hlog_shift).1, p.eight_Bφ'_sq_ηTiny_le_ν]

-- Step 2: Inductive uniform coverage lower bound on stageGoodBefore j (Eq. 3)
lemma goodEvent_cov_before {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I)
    {j : Fin p.numStages} (hj : (finalState p I ω).stageUninterrupted j = true)
    (x : X) (y : Y) (hG : stageGoodBefore p I (finalState p I ω) j x y) :
    let stf := finalState p I ω
    softmaxPolicy I.φ I.θ₀ x y ≤ Real.exp (1 / 2) * softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y := by
  intro stf
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  rcases stagePartition_props hinvf with ⟨hU_card, hI_card, _, hU_lt, hI_lt, hdisj, hpartition⟩
  set U := Finset.univ.filter (fun k : Fin p.numStages => stf.stageUninterrupted k = true)
  set Iset := Finset.univ.filter (fun k : Fin p.numStages => stf.stageInterruptedFlag k = true)
  have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hjJ : j.1 < stf.stagesDone := hU_lt j hjU
  have htele := telescope_stageTheta hinvf (fun θ => Real.log (softmaxPolicy I.φ θ x y))
    (Nat.zero_le j.1) (Nat.le_of_lt hjJ)
  rw [stageTheta_zero, stageTheta_start hinvf hjJ, hpartition j.1 (Nat.le_of_lt hjJ),
    Finset.sum_union (Finset.disjoint_filter_filter hdisj)] at htele
  dsimp only at htele
  have hlog_eq : ∀ a b : Vec p.d,
      Real.log (softmaxPolicy I.φ a x y) - Real.log (softmaxPolicy I.φ b x y) =
        Real.log (softmaxPolicy I.φ a x y / softmaxPolicy I.φ b x y) := fun a b =>
    (Real.log_div (softmaxPolicy_pos _ _ _ _).ne' (softmaxPolicy_pos _ _ _ _).ne').symm
  have hsumU : -(3 * p.ε / 40) ≤ ∑ i ∈ U.filter (fun i => i.1 < j.1),
      (Real.log (softmaxPolicy I.φ (stf.stageEndTheta i) x y) -
        Real.log (softmaxPolicy I.φ (stf.stageStartTheta i) x y)) := by
    have hterm_ge : ∀ i ∈ U.filter (fun i => i.1 < j.1),
        -(3 * p.ν) ≤ Real.log (softmaxPolicy I.φ (stf.stageEndTheta i) x y) -
          Real.log (softmaxPolicy I.φ (stf.stageStartTheta i) x y) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiU, hij⟩
      rw [hlog_eq]
      have h2 := goodEvent_log_step2 hm ω hgood (Finset.mem_filter.mp hiU).2 x y
        hG.1 hG.2.1 (hG.2.2 i hiU hij)
      have hnn : 0 ≤ p.ΔΛ * (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta i) x) :=
        mul_nonneg p.pos_ΔΛ.le (sub_nonneg.mpr (val_le_rStar _ _ _ _))
      linarith
    calc -(3 * p.ε / 40)
        = (p.M : ℝ) * -(3 * p.ν) := by
          unfold SPMSCAInput.ν; field_simp [p.pos_M.ne']
      _ ≤ ((U.filter (fun i => i.1 < j.1)).card : ℝ) * -(3 * p.ν) := by
          have hle : ((U.filter (fun i => i.1 < j.1)).card : ℝ) ≤ (p.M : ℝ) := by
            exact_mod_cast (Finset.card_filter_le U _).trans hU_card.le
          nlinarith [p.pos_ν]
      _ = ∑ _i ∈ U.filter (fun i => i.1 < j.1), -(3 * p.ν) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  have hsumI : -(p.ε / 10) ≤ ∑ i ∈ Iset.filter (fun i => i.1 < j.1),
      (Real.log (softmaxPolicy I.φ (stf.stageEndTheta i) x y) -
        Real.log (softmaxPolicy I.φ (stf.stageStartTheta i) x y)) := by
    have hterm_ge : ∀ i ∈ Iset.filter (fun i => i.1 < j.1),
        -(p.ε / (10 * (p.d : ℝ))) ≤ Real.log (softmaxPolicy I.φ (stf.stageEndTheta i) x y) -
          Real.log (softmaxPolicy I.φ (stf.stageStartTheta i) x y) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiI, _⟩
      rw [hlog_eq]; exact goodEvent_log_step1 hm hinvf (hI_lt i hiI) x y
    calc -(p.ε / 10)
        = (p.d : ℝ) * -(p.ε / (10 * (p.d : ℝ))) := by field_simp [p.pos_d.ne']
      _ ≤ ((Iset.filter (fun i => i.1 < j.1)).card : ℝ) * -(p.ε / (10 * (p.d : ℝ))) := by
          have hle : ((Iset.filter (fun i => i.1 < j.1)).card : ℝ) ≤ (p.d : ℝ) := by
            exact_mod_cast (Finset.card_filter_le Iset _).trans hI_card
          have hnn : 0 ≤ p.ε / (10 * (p.d : ℝ)) := by have := p.hε0; have := p.pos_d; positivity
          nlinarith
      _ = ∑ _i ∈ Iset.filter (fun i => i.1 < j.1), -(p.ε / (10 * (p.d : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hterm_ge
  have hw := goodEvent_log_within hm ω hgood hj x y
  dsimp only at hw
  rw [← hlog_eq] at hw
  have htot : -(1 / 2 : ℝ) ≤ Real.log (softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y) -
      Real.log (softmaxPolicy I.φ I.θ₀ x y) := by
    have hεd : p.ε / (10 * (p.d : ℝ)) ≤ p.ε / 10 := by
      rw [div_le_div_iff₀ (by have := p.pos_d; positivity) (by norm_num)]
      nlinarith [p.hε0, p.one_le_d_real]
    linarith [p.hε1]
  have hdiv_ge : Real.exp (-(1 / 2 : ℝ)) ≤
      softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y / softmaxPolicy I.φ I.θ₀ x y := by
    rw [← Real.log_div (softmaxPolicy_pos _ _ _ _).ne' (softmaxPolicy_pos _ _ _ _).ne'] at htot
    have := Real.exp_le_exp.mpr htot
    rwa [Real.exp_log (div_pos (softmaxPolicy_pos _ _ _ _) (softmaxPolicy_pos _ _ _ _))] at this
  have h1 := mul_le_mul_of_nonneg_left hdiv_ge (softmaxPolicy_pos I.φ I.θ₀ x y).le
  rw [mul_div_cancel₀ _ (softmaxPolicy_pos I.φ I.θ₀ x y).ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 2 : ℝ)).le
  rw [mul_left_comm, ← Real.exp_add] at h2
  simpa using h2

-- Step 3a: Per-stage bad P0Prob bound (Terms 1, 2, 3)
open Classical in
lemma goodEvent_P0Prob_bad_j {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I)
    {j : Fin p.numStages} (hj : (finalState p I ω).stageUninterrupted j = true) :
    let stf := finalState p I ω
    P0Prob I (fun x y => stageGoodBefore p I stf j x y ∧ stageBad p I stf j x y) ≤
      2 * Real.sqrt (p.C₀ * p.γVer) +
        4 * p.Bφ' * Real.sqrt (p.C₀ * p.τStop) / p.ν +
        p.ΔΛ * p.Bφ' * p.Bstar' * p.γVer / p.ν := by
  intro stf
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  have hpart := stagePartition_props hinvf
  have hjlt : j.1 < stf.stagesDone := hpart.2.2.2.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hguar := goodEvent_accept_guarantees hm ω hgood j hj
  have hvalid := (hinvf.hflags_done j hjlt).2.2.1
  -- Term 1: stageGoodBefore j ∧ stageBad1 j
  have hT1 : P0Prob I (fun x y => stageGoodBefore p I stf j x y ∧ stageBad1 p I stf j x y) ≤
      2 * Real.sqrt (p.C₀ * p.γVer) := by
    let g1 : X → Y → ℝ := fun x y =>
      Real.exp (1 / 2) * (softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y *
        (if (stf.stageSubspace j).notInSpan (I.φ x y) then (1 : ℝ) else 0))
    have hcs := P0Prob_cauchy_schwarz hm
      (S := fun x y => stageGoodBefore p I stf j x y ∧ stageBad1 p I stf j x y)
      (fun y => (measurableSet_stageGoodBefore p I stf j y).inter (measurableSet_stageBad1 p I stf j y))
      (g := g1)
      (fun y => measurable_const.mul ((I.measurable_softmaxPolicy _ y).mul
        (Measurable.ite
          ((measurable_comp₂ (measurable_notInSpan p.d)
            (measurable_const : Measurable (fun _ : X => stf.stageSubspace j)) (I.hφ_meas y))
            (measurableSet_singleton true)) measurable_const measurable_const)))
      (fun x y => mul_nonneg (Real.exp_pos _).le (mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (by split_ifs <;> norm_num)))
      (M_g := Real.exp (1 / 2))
      (fun x => by
        rw [← Finset.mul_sum]
        calc Real.exp (1 / 2) * ∑ y : Y, softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y *
                (if (stf.stageSubspace j).notInSpan (I.φ x y) then (1 : ℝ) else 0)
            ≤ Real.exp (1 / 2) * ∑ y : Y, softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => by
                split_ifs <;> linarith [softmaxPolicy_nonneg I.φ (stf.stageAcceptPreTheta j) x y]))
                (Real.exp_pos _).le
          _ = Real.exp (1 / 2) := by rw [softmaxPolicy_sum_eq_one, mul_one])
      (fun x y _ hS => by
        dsimp only [g1]
        rw [if_pos hS.2.2.2, mul_one]
        exact goodEvent_cov_before hm ω hgood hj x y hS.1)
    have hint_g1 : ∫ x, ∑ y : Y, g1 x y ∂I.μ ≤ Real.exp (1 / 2) * p.γVer := by
      have heq : (fun x => ∑ y : Y, g1 x y) = fun x => Real.exp (1 / 2) *
          ∑ y : Y, softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y *
            (if (stf.stageSubspace j).notInSpan (I.φ x y) then (1 : ℝ) else 0) := by
        ext x; exact (Finset.mul_sum _ _ _).symm
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hguar.2.2.1 (Real.exp_pos _).le
    calc P0Prob I (fun x y => stageGoodBefore p I stf j x y ∧ stageBad1 p I stf j x y)
        ≤ Real.sqrt p.C₀ * Real.sqrt (∫ x, ∑ y : Y, g1 x y ∂I.μ) := hcs
      _ ≤ Real.sqrt p.C₀ * Real.sqrt (Real.exp (1 / 2) * p.γVer) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_g1) (Real.sqrt_nonneg _)
      _ = Real.exp (1 / 4) * Real.sqrt (p.C₀ * p.γVer) := by
          rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_mul p.pos_C₀.le,
            ← Real.exp_half (1 / 2 : ℝ)]
          ring_nf
      _ ≤ 2 * Real.sqrt (p.C₀ * p.γVer) :=
          mul_le_mul_of_nonneg_right exp_quarter_lt_two.le (Real.sqrt_nonneg _)
  -- Term 2: stageGoodBefore j ∧ stageBad2 j
  have hT2 : P0Prob I (fun x y => stageGoodBefore p I stf j x y ∧ stageBad2 p I stf j x y) ≤
      4 * p.Bφ' * Real.sqrt (p.C₀ * p.τStop) / p.ν := by
    have hdist : ‖stf.stageAcceptPreTheta j - stageTargetTheta p stf j‖ ≤ 4 * p.R₀ := by
      have h1 := ((hinvf.hflags_done j hjlt).2.2.2.2 hguar.1).1
      have h2 : ‖stageTargetTheta p stf j - stf.stageStartTheta j‖ ≤ p.R₀ := by
        unfold stageTargetTheta
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.pos_ΔΛ.le]
        exact mul_le_mul_of_nonneg_left
          ((SubspaceState.norm_thetaHat_le hvalid).trans hm.norm_θ_star_le) p.pos_ΔΛ.le
      have hsub : stf.stageAcceptPreTheta j - stageTargetTheta p stf j =
          (stf.stageAcceptPreTheta j - stf.stageStartTheta j) -
            (stageTargetTheta p stf j - stf.stageStartTheta j) := by abel
      rw [hsub]
      linarith [norm_sub_le (stf.stageAcceptPreTheta j - stf.stageStartTheta j)
        (stageTargetTheta p stf j - stf.stageStartTheta j)]
    let c2 : ℝ := Real.exp (1 / 2) * (8 * p.Bφ' ^ 2 / p.ν ^ 2)
    have hc2_nn : 0 ≤ c2 := by have := Real.exp_pos (1 / 2 : ℝ); have := p.pos_Bφ'; have := p.pos_ν; positivity
    let g2 : X → Y → ℝ := fun x y =>
      c2 * (softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y *
        hDrop p I.φ I.θ_star (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y)
    have hdrop_bd : ∀ x y,
        hDrop p I.φ I.θ_star (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y ≤ 8 * p.R₀ ^ 2 := by
      intro x y
      unfold hDrop hDropVal
      split_ifs
      · have hs_bd := abs_sTilde_le_two_Bφ' hm (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y
        have hmax_le : max 0 (sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y) ≤
            8 * p.Bφ' * p.R₀ := by
          refine max_le (by have := p.pos_Bφ'; have := p.pos_R₀; positivity) ?_
          calc sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y
              ≤ |sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y| := le_abs_self _
            _ ≤ 2 * p.Bφ' * ‖stageTargetTheta p stf j - stf.stageAcceptPreTheta j‖ := hs_bd
            _ = 2 * p.Bφ' * ‖stf.stageAcceptPreTheta j - stageTargetTheta p stf j‖ := by rw [norm_sub_rev]
            _ ≤ 2 * p.Bφ' * (4 * p.R₀) := mul_le_mul_of_nonneg_left hdist (by have := p.pos_Bφ'; positivity)
            _ = 8 * p.Bφ' * p.R₀ := by ring
        have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2
        rw [div_le_iff₀ (by have := p.pos_Bφ'; positivity)]
        nlinarith [sq_nonneg p.Bφ', sq_nonneg p.R₀]
      · have := p.pos_R₀; positivity
    have hcs := P0Prob_cauchy_schwarz hm
      (S := fun x y => stageGoodBefore p I stf j x y ∧ stageBad2 p I stf j x y)
      (fun y => (measurableSet_stageGoodBefore p I stf j y).inter (measurableSet_stageBad2 p I stf j y))
      (g := g2)
      (fun y => by
        refine measurable_const.mul ((I.measurable_softmaxPolicy _ y).mul ?_)
        unfold hDrop hDropVal sTilde
        have hmean := measurable_comp₂ (measurable_meanFeature_joint I)
          (measurable_const : Measurable (fun _ : X => stf.stageAcceptPreTheta j)) measurable_id
        have hs := measurable_comp₂
          (continuous_inner : Continuous (fun q : Vec p.d × Vec p.d => inner ℝ q.1 q.2)).measurable
          ((I.hφ_meas y).sub hmean)
          (measurable_const : Measurable (fun _ : X => stageTargetTheta p stf j - stf.stageAcceptPreTheta j))
        exact Measurable.ite (measurableSet_le measurable_const (I.measurable_reward y))
          (((measurable_const.max hs).pow_const 2).div_const _) measurable_const)
      (fun x y => mul_nonneg hc2_nn (mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (hDrop_nonneg _ _ _ _ _ _ _)))
      (M_g := c2 * (8 * p.R₀ ^ 2))
      (fun x => by
        rw [← Finset.mul_sum]
        calc c2 * ∑ y : Y, softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y *
                hDrop p I.φ I.θ_star (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y
            ≤ c2 * ∑ y : Y, softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y * (8 * p.R₀ ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ =>
                mul_le_mul_of_nonneg_left (hdrop_bd x y) (softmaxPolicy_nonneg _ _ _ _))) hc2_nn
          _ = c2 * (8 * p.R₀ ^ 2) := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul])
      (fun x y hopt hS => by
        dsimp only [g2, c2]
        have hcov := goodEvent_cov_before hm ω hgood hj x y hS.1
        have hr_ge : p.rMin ≤ reward I.φ I.θ_star x y := by rw [hopt]; exact hS.2.1
        have hs_gt : p.ν < sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y := hS.2.2.2
        have h1_le : 1 ≤ (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
            hDrop p I.φ I.θ_star (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y := by
          unfold hDrop hDropVal
          rw [if_pos hr_ge, max_eq_right (lt_trans p.pos_ν hs_gt).le]
          have hsq : p.ν ^ 2 ≤ (sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y) ^ 2 :=
            pow_le_pow_left₀ p.pos_ν.le hs_gt.le 2
          have hcalc : (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
              ((sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y) ^ 2 / (8 * p.Bφ' ^ 2)) =
              (sTilde I.φ (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y) ^ 2 / p.ν ^ 2 := by
            field_simp [p.pos_Bφ'.ne', p.pos_ν.ne']
          rw [hcalc, one_le_div (sq_pos_of_pos p.pos_ν)]
          exact hsq
        calc softmaxPolicy I.φ I.θ₀ x y
            ≤ Real.exp (1 / 2) * softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y := hcov
          _ = Real.exp (1 / 2) * softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y * 1 := (mul_one _).symm
          _ ≤ Real.exp (1 / 2) * softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y *
                ((8 * p.Bφ' ^ 2 / p.ν ^ 2) *
                  hDrop p I.φ I.θ_star (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y) :=
              mul_le_mul_of_nonneg_left h1_le (mul_nonneg (Real.exp_pos _).le (softmaxPolicy_nonneg _ _ _ _))
          _ = Real.exp (1 / 2) * (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
                (softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y *
                  hDrop p I.φ I.θ_star (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y) := by ring)
    have hint_g2 : ∫ x, ∑ y : Y, g2 x y ∂I.μ ≤ c2 * p.τStop := by
      have heq : (fun x => ∑ y : Y, g2 x y) = fun x => c2 *
          ∑ y : Y, softmaxPolicy I.φ (stf.stageAcceptPreTheta j) x y *
            hDrop p I.φ I.θ_star (stageTargetTheta p stf j) (stf.stageAcceptPreTheta j) x y := by
        ext x; exact (Finset.mul_sum _ _ _).symm
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hguar.2.1 hc2_nn
    calc P0Prob I (fun x y => stageGoodBefore p I stf j x y ∧ stageBad2 p I stf j x y)
        ≤ Real.sqrt p.C₀ * Real.sqrt (∫ x, ∑ y : Y, g2 x y ∂I.μ) := hcs
      _ ≤ Real.sqrt p.C₀ * Real.sqrt (c2 * p.τStop) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_g2) (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt 2 * Real.exp (1 / 4)) * (p.Bφ' * Real.sqrt (p.C₀ * p.τStop) / p.ν) := by
          dsimp only [c2]
          have h8 : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
            rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul hc2_nn, Real.sqrt_mul (Real.exp_pos _).le,
            Real.sqrt_div (by have := p.pos_Bφ'; positivity), Real.sqrt_mul (by norm_num),
            Real.sqrt_sq p.pos_Bφ'.le, Real.sqrt_sq p.pos_ν.le, h8,
            ← Real.exp_half (1 / 2 : ℝ), Real.sqrt_mul p.pos_C₀.le]
          ring_nf
      _ ≤ 4 * (p.Bφ' * Real.sqrt (p.C₀ * p.τStop) / p.ν) := by
          refine mul_le_mul_of_nonneg_right two_sqrt_two_exp_quarter_lt_four.le ?_
          have := p.pos_Bφ'; have := p.pos_ν; positivity
      _ = 4 * p.Bφ' * Real.sqrt (p.C₀ * p.τStop) / p.ν := by ring
  -- Term 3: stageBad3 j
  have hT3 : P0Prob I (fun x y => stageBad3 p I stf j x y) ≤ p.ΔΛ * p.Bφ' * p.Bstar' * p.γVer / p.ν := by
    have hint_B3 := integrable_P0_integrand I (measurableSet_stageBad3 p I stf j)
    have hint_rhs : Integrable (fun x => (p.ΔΛ / p.ν) *
        |valHat I.φ (stf.stageSubspace j) (stf.stageAcceptPreTheta j) x -
          val I.φ I.θ_star (stf.stageAcceptPreTheta j) x|) I.μ :=
      (integrable_abs_valHat_sub_val hm hvalid _).const_mul _
    have hpt : ∀ x : X,
        P0Integrand I (fun x y => stageBad3 p I stf j x y) x ≤
        (p.ΔΛ / p.ν) * |valHat I.φ (stf.stageSubspace j) (stf.stageAcceptPreTheta j) x -
          val I.φ I.θ_star (stf.stageAcceptPreTheta j) x| := by
      intro x
      unfold P0Integrand P0Term
      by_cases hgt : p.ν < p.ΔΛ * |valHat I.φ (stf.stageSubspace j) (stf.stageAcceptPreTheta j) x -
          val I.φ I.θ_star (stf.stageAcceptPreTheta j) x|
      · have h1 : (∑ y : Y, if isOptimal I.φ I.θ_star x y ∧ stageBad3 p I stf j x y then
            softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x else 0) ≤ 1 := by
          calc _ ≤ ∑ y : Y, if isOptimal I.φ I.θ_star x y then
                softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x else 0 := by
                refine Finset.sum_le_sum (fun y _ => ?_)
                split_ifs with h1 h2
                · exact le_rfl
                · exact (h2 h1.1).elim
                · exact div_nonneg (softmaxPolicy_nonneg _ _ _ _) (piOpt_pos _ _ _ _).le
                · exact le_rfl
            _ = (∑ y : Y, if isOptimal I.φ I.θ_star x y then softmaxPolicy I.φ I.θ₀ x y else 0) /
                  piOpt I.φ I.θ_star I.θ₀ x := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
            _ = 1 := div_self (piOpt_pos _ _ _ _).ne'
        have h2 : 1 ≤ (p.ΔΛ / p.ν) * |valHat I.φ (stf.stageSubspace j) (stf.stageAcceptPreTheta j) x -
            val I.φ I.θ_star (stf.stageAcceptPreTheta j) x| := by
          rw [div_mul_eq_mul_div, one_le_div p.pos_ν]; exact hgt.le
        linarith
      · have hzero : (∑ y : Y, if isOptimal I.φ I.θ_star x y ∧ stageBad3 p I stf j x y then
            softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x else 0) = 0 :=
          Finset.sum_eq_zero (fun y _ => if_neg (fun h => hgt h.2.2.2))
        rw [hzero]
        exact mul_nonneg (div_nonneg p.pos_ΔΛ.le p.pos_ν.le) (abs_nonneg _)
    have hle := integral_mono hint_B3 hint_rhs hpt
    rw [integral_const_mul] at hle
    have hint_vh := (integral_abs_valHat_sub_val_le hm hvalid (stf.stageAcceptPreTheta j)).trans
      (mul_le_mul_of_nonneg_left hguar.2.2.1 (mul_nonneg p.pos_Bφ'.le p.pos_Bstar'.le))
    calc P0Prob I (fun x y => stageBad3 p I stf j x y)
        ≤ (p.ΔΛ / p.ν) * (p.Bφ' * p.Bstar' * p.γVer) :=
          hle.trans (mul_le_mul_of_nonneg_left hint_vh (div_nonneg p.pos_ΔΛ.le p.pos_ν.le))
      _ = p.ΔΛ * p.Bφ' * p.Bstar' * p.γVer / p.ν := by ring
  -- Combine Terms 1, 2, 3 for stage j
  have hsplit_j : P0Prob I (fun x y => stageGoodBefore p I stf j x y ∧ stageBad p I stf j x y) ≤
      P0Prob I (fun x y => stageGoodBefore p I stf j x y ∧ stageBad1 p I stf j x y) +
      P0Prob I (fun x y => stageGoodBefore p I stf j x y ∧ stageBad2 p I stf j x y) +
      P0Prob I (fun x y => stageBad3 p I stf j x y) := by
    let S1 : X → Y → Prop := fun x y => stageGoodBefore p I stf j x y ∧ stageBad1 p I stf j x y
    let S2 : X → Y → Prop := fun x y => stageGoodBefore p I stf j x y ∧ stageBad2 p I stf j x y
    let S3 : X → Y → Prop := fun x y => stageBad3 p I stf j x y
    let Sall : X → Y → Prop := fun x y => stageGoodBefore p I stf j x y ∧ stageBad p I stf j x y
    have hi1 : Integrable (P0Integrand I S1) I.μ := integrable_P0_integrand I
      (fun y => (measurableSet_stageGoodBefore p I stf j y).inter (measurableSet_stageBad1 p I stf j y))
    have hi2 : Integrable (P0Integrand I S2) I.μ := integrable_P0_integrand I
      (fun y => (measurableSet_stageGoodBefore p I stf j y).inter (measurableSet_stageBad2 p I stf j y))
    have hi3 : Integrable (P0Integrand I S3) I.μ := integrable_P0_integrand I
      (measurableSet_stageBad3 p I stf j)
    have hiall : Integrable (P0Integrand I Sall) I.μ := integrable_P0_integrand I
      (fun y => (measurableSet_stageGoodBefore p I stf j y).inter (measurableSet_stageBad p I stf j y))
    have hpt : ∀ x : X,
        P0Integrand I Sall x ≤ P0Integrand I S1 x + P0Integrand I S2 x + P0Integrand I S3 x := by
      intro x
      unfold P0Integrand
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have hn1 := P0Term_nonneg I S1 x y
      have hn2 := P0Term_nonneg I S2 x y
      have hn3 := P0Term_nonneg I S3 x y
      by_cases h1 : isOptimal I.φ I.θ_star x y ∧ Sall x y
      · rw [P0Term_of_pos I h1.1 h1.2]
        rcases h1.2.2 with hb1 | hb2 | hb3
        · rw [P0Term_of_pos I (S := S1) h1.1 ⟨h1.2.1, hb1⟩]; linarith
        · rw [P0Term_of_pos I (S := S2) h1.1 ⟨h1.2.1, hb2⟩]; linarith
        · rw [P0Term_of_pos I (S := S3) h1.1 hb3]; linarith
      · rw [P0Term_of_neg I h1]; linarith
    have hi12 : Integrable (fun x => P0Integrand I S1 x + P0Integrand I S2 x) I.μ := hi1.add hi2
    have hi123 : Integrable (fun x => (P0Integrand I S1 x + P0Integrand I S2 x) + P0Integrand I S3 x) I.μ :=
      hi12.add hi3
    unfold P0Prob
    have hle := integral_mono hiall hi123 hpt
    rw [integral_add hi12 hi3, integral_add hi1 hi2] at hle
    exact hle
  linarith

-- Step 3b: Total bad P0Prob bound (Eq. 5)
open Classical in
lemma goodEvent_P0Prob_bad_all {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I) :
    let stf := finalState p I ω
    P0Prob I (fun x y => p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ stageGoodAll p I stf x y) ≤ p.ε / 10 := by
  intro stf
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  have hU_card : (Finset.univ.filter (fun j : Fin p.numStages => stf.stageUninterrupted j = true)).card = p.M :=
    (stagePartition_props hinvf).1
  set U := Finset.univ.filter (fun j : Fin p.numStages => stf.stageUninterrupted j = true)
  let Slhs : X → Y → Prop := fun x y => p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ stageGoodAll p I stf x y
  let Sj : Fin p.numStages → X → Y → Prop := fun j x y => stageGoodBefore p I stf j x y ∧ stageBad p I stf j x y
  have hpt_union : ∀ x : X,
      P0Integrand I Slhs x ≤ ∑ j ∈ U, P0Integrand I (Sj j) x := by
    intro x
    unfold P0Integrand
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun y _ => ?_)
    by_cases hcond : isOptimal I.φ I.θ_star x y ∧ Slhs x y
    · rw [P0Term_of_pos I hcond.1 hcond.2]
      have hex : ∃ i ∈ U, stageBad p I stf i x y := by
        by_contra hnone; push_neg at hnone
        exact hcond.2.2 ⟨hcond.2.1, hcond.1, hnone⟩
      let sBad := U.filter (fun i => stageBad p I stf i x y)
      have hsne : sBad.Nonempty := by
        rcases hex with ⟨i, hiU, hiB⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hiU, hiB⟩⟩
      let j₀ := sBad.min' hsne
      have hj₀_mem : j₀ ∈ sBad := Finset.min'_mem sBad hsne
      rcases Finset.mem_filter.mp hj₀_mem with ⟨hj₀U, hj₀B⟩
      have hj₀_G : stageGoodBefore p I stf j₀ x y := by
        refine ⟨hcond.2.1, hcond.1, fun i hiU hij hiB => ?_⟩
        have hle : j₀ ≤ i := Finset.min'_le sBad i (Finset.mem_filter.mpr ⟨hiU, hiB⟩)
        exact not_lt_of_ge hle hij
      calc softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x
          = P0Term I (Sj j₀) x y := (P0Term_of_pos I hcond.1 ⟨hj₀_G, hj₀B⟩).symm
        _ ≤ ∑ j ∈ U, P0Term I (Sj j) x y :=
            Finset.single_le_sum (f := fun j => P0Term I (Sj j) x y)
              (fun j _ => P0Term_nonneg I (Sj j) x y) hj₀U
    · rw [P0Term_of_neg I hcond]
      exact Finset.sum_nonneg (fun j _ => P0Term_nonneg I (Sj j) x y)
  have hint_lhs : Integrable (P0Integrand I Slhs) I.μ := integrable_P0_integrand I
    (fun y => (measurableSet_le measurable_const I.measurable_rStar).inter (measurableSet_stageGoodAll p I stf y).compl)
  have hint_rhs : Integrable (fun x => ∑ j ∈ U, P0Integrand I (Sj j) x) I.μ :=
    integrable_finset_sum U (fun j _ => integrable_P0_integrand I
      (fun y => (measurableSet_stageGoodBefore p I stf j y).inter (measurableSet_stageBad p I stf j y)))
  have hsum_le : P0Prob I Slhs ≤ ∑ j ∈ U, P0Prob I (Sj j) := by
    unfold P0Prob
    calc _ ≤ ∫ x, ∑ j ∈ U, P0Integrand I (Sj j) x ∂I.μ :=
          integral_mono hint_lhs hint_rhs hpt_union
      _ = ∑ j ∈ U, ∫ x, P0Integrand I (Sj j) x ∂I.μ :=
          integral_finset_sum U (fun j _ => integrable_P0_integrand I
            (fun y => (measurableSet_stageGoodBefore p I stf j y).inter (measurableSet_stageBad p I stf j y)))
  have hM_term1 : (p.M : ℝ) * (2 * Real.sqrt (p.C₀ * p.γVer)) = p.ε / 30 := by
    have heq : p.C₀ * p.γVer = (p.ε / (60 * (p.M : ℝ))) ^ 2 := by
      unfold SPMSCAInput.γVer
      field_simp [p.pos_C₀.ne', p.pos_M.ne']
      ring
    rw [heq, Real.sqrt_sq (by have := p.hε0; have := p.pos_M; positivity)]
    field_simp [p.pos_M.ne']; ring
  have hM_term2 : (p.M : ℝ) * (4 * p.Bφ' * Real.sqrt (p.C₀ * p.τStop) / p.ν) = p.ε / 30 := by
    have heq : p.C₀ * p.τStop = (p.ε * p.ν / (120 * p.Bφ' * (p.M : ℝ))) ^ 2 := by
      unfold SPMSCAInput.τStop
      field_simp [p.pos_C₀.ne', p.pos_Bφ'.ne', p.pos_M.ne']
      ring
    rw [heq, Real.sqrt_sq (by have := p.hε0; have := p.pos_ν; have := p.pos_Bφ'; have := p.pos_M; positivity)]
    field_simp [p.pos_Bφ'.ne', p.pos_M.ne', p.pos_ν.ne']; ring
  have hM_term3 : (p.M : ℝ) * (p.ΔΛ * p.Bφ' * p.Bstar' * p.γVer / p.ν) ≤ p.ε / 30 := by
    have heq : (p.M : ℝ) * (p.ΔΛ * p.Bφ' * p.Bstar' * p.γVer / p.ν) =
        p.ε ^ 2 / (5400 * p.C₀ * (p.d : ℝ)) := by
      unfold SPMSCAInput.ΔΛ SPMSCAInput.γVer SPMSCAInput.ν
      field_simp [p.pos_d.ne', p.pos_Bφ'.ne', p.pos_Bstar'.ne', p.pos_C₀.ne', p.pos_M.ne', p.hε0.ne']
      ring
    rw [heq]
    have hden : 30 ≤ 5400 * p.C₀ * (p.d : ℝ) := by nlinarith [p.hC₀, p.one_le_d_real]
    have hε2 : p.ε ^ 2 ≤ p.ε := by nlinarith [p.hε0, p.hε1]
    rw [div_le_div_iff₀ (by have := p.pos_C₀; have := p.pos_d; positivity) (by norm_num)]
    nlinarith [p.hε0]
  calc P0Prob I (fun x y => p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ stageGoodAll p I stf x y)
      ≤ ∑ _j ∈ U, (2 * Real.sqrt (p.C₀ * p.γVer) +
          4 * p.Bφ' * Real.sqrt (p.C₀ * p.τStop) / p.ν +
          p.ΔΛ * p.Bφ' * p.Bstar' * p.γVer / p.ν) :=
        hsum_le.trans (Finset.sum_le_sum (fun j hj =>
          goodEvent_P0Prob_bad_j hm ω hgood (Finset.mem_filter.mp hj).2))
    _ = (p.M : ℝ) * (2 * Real.sqrt (p.C₀ * p.γVer) +
          4 * p.Bφ' * Real.sqrt (p.C₀ * p.τStop) / p.ν +
          p.ΔΛ * p.Bφ' * p.Bstar' * p.γVer / p.ν) := by
        rw [Finset.sum_const, hU_card, nsmul_eq_mul]
    _ ≤ p.ε / 10 := by linarith

-- Lemma 6: Coverage preservation & |Y|-free average regret bound on GoodEvent
open Classical in
theorem goodEvent_avg_regret {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I) :
    let stf := finalState p I ω
    let U := Finset.univ.filter (fun j : Fin p.numStages => stf.stageUninterrupted j = true)
    (p.M : ℝ)⁻¹ * ∑ j ∈ U,
      (JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j)) ≤
      p.ε / 2 := by
  intro stf U
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  rcases stagePartition_props hinvf with ⟨hU_card, hI_card, _, hU_lt, hI_lt, hdisj, hpartition⟩
  set J := stf.stagesDone
  set Iset := Finset.univ.filter (fun j : Fin p.numStages => stf.stageInterruptedFlag j = true)
  have hP0_bad_all := goodEvent_P0Prob_bad_all hm ω hgood
  -- Step 4: |Y|-free telescoping regret via X_good
  let q0Good : X → ℝ := fun x =>
    ∑ y : Y, if stageGoodAll p I stf x y then softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x else 0
  let X_good : X → Prop := fun x => p.rMin ≤ rStar I.φ I.θ_star x ∧ (1 / 2 : ℝ) ≤ q0Good x
  have hq0_meas : Measurable q0Good :=
    Finset.measurable_sum Finset.univ (fun y _ =>
      Measurable.ite (measurableSet_stageGoodAll p I stf y)
        ((I.measurable_softmaxPolicy I.θ₀ y).div (I.measurable_piOpt I.θ₀)) measurable_const)
  have hXgood_m : MeasurableSet {x : X | X_good x} :=
    (measurableSet_le measurable_const I.measurable_rStar).inter (measurableSet_le measurable_const hq0_meas)
  -- Eq. (6): μ(X_+ \ X_good) ≤ ε / 5
  have hbad_prompts : ∫ x, (if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0) ∂I.μ ≤
      p.ε / 5 := by
    have hint_ind : Integrable (fun x => if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0) I.μ :=
      Integrable.of_bound (Measurable.ite ((measurableSet_le measurable_const I.measurable_rStar).inter hXgood_m.compl)
        measurable_const measurable_const).aestronglyMeasurable 1
        (Filter.Eventually.of_forall (fun x => by split_ifs <;> norm_num))
    let Sbad : X → Y → Prop := fun x y => p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ stageGoodAll p I stf x y
    have hint_P0 : Integrable (P0Integrand I Sbad) I.μ := integrable_P0_integrand I
      (fun y => (measurableSet_le measurable_const I.measurable_rStar).inter (measurableSet_stageGoodAll p I stf y).compl)
    have hpt : ∀ x : X,
        (if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0) ≤
        2 * P0Integrand I Sbad x := by
      intro x
      unfold P0Integrand
      by_cases hcond : p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x
      · rw [if_pos hcond]
        have hlt : q0Good x < 1 / 2 := by
          by_contra hge; push_neg at hge; exact hcond.2 ⟨hcond.1, hge⟩
        have hcomp : q0Good x + (∑ y : Y, P0Term I Sbad x y) = 1 := by
          dsimp only [q0Good]
          rw [← Finset.sum_add_distrib]
          calc ∑ y : Y, ((if stageGoodAll p I stf x y then softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x else 0) +
                  P0Term I Sbad x y)
              = ∑ y : Y, if isOptimal I.φ I.θ_star x y then
                  softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x else 0 := by
                refine Finset.sum_congr rfl (fun y _ => ?_)
                by_cases hG : stageGoodAll p I stf x y
                · rw [if_pos hG, P0Term_of_neg I (fun h => h.2.2 hG), if_pos hG.2.1, add_zero]
                · rw [if_neg hG, zero_add]
                  by_cases ho : isOptimal I.φ I.θ_star x y
                  · rw [P0Term_of_pos I ho ⟨hcond.1, hG⟩, if_pos ho]
                  · rw [P0Term_of_neg I (fun h => ho h.1), if_neg ho]
            _ = (∑ y : Y, if isOptimal I.φ I.θ_star x y then softmaxPolicy I.φ I.θ₀ x y else 0) /
                  piOpt I.φ I.θ_star I.θ₀ x := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> simp)
            _ = 1 := div_self (piOpt_pos _ _ _ _).ne'
        linarith
      · rw [if_neg hcond]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun y _ => P0Term_nonneg I Sbad x y))
    have hle := integral_mono hint_ind (hint_P0.const_mul 2) hpt
    rw [integral_const_mul] at hle
    exact hle.trans (by unfold P0Prob at hP0_bad_all; linarith)
  -- Pointwise |Y|-free telescoping bound on X_good
  have htele_good : ∀ x : X, X_good x →
      p.ΔΛ * ∑ j ∈ U, (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x) ≤
        1 + Real.log ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹) := by
    intro x hXg
    have hq_pos : 0 < q0Good x := lt_of_lt_of_le (by norm_num) hXg.2
    let s : Finset Y := Finset.univ.filter (fun y => stageGoodAll p I stf x y)
    let w : Y → ℝ := fun y => (softmaxPolicy I.φ I.θ₀ x y / piOpt I.φ I.θ_star I.θ₀ x) / q0Good x
    have hw_pos : ∀ y ∈ s, 0 < w y := fun y _ =>
      div_pos (div_pos (softmaxPolicy_pos _ _ _ _) (piOpt_pos _ _ _ _)) hq_pos
    have hw_sum : ∑ y ∈ s, w y = 1 := by
      dsimp only [w, s]
      rw [← Finset.sum_div, Finset.sum_filter]
      exact div_self hq_pos.ne'
    have hper_y : ∀ y ∈ s,
        p.ΔΛ * ∑ j ∈ U, (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x) ≤
          Real.log (softmaxPolicy I.φ stf.θ x y / softmaxPolicy I.φ I.θ₀ x y) + 7 * p.ε / 40 := by
      intro y hy
      have hGy : stageGoodAll p I stf x y := (Finset.mem_filter.mp hy).2
      have htele := telescope_stageTheta hinvf (fun θ => Real.log (softmaxPolicy I.φ θ x y))
        (Nat.zero_le stf.stagesDone) le_rfl
      rw [stageTheta_zero, stageTheta_done hinvf, hpartition stf.stagesDone le_rfl,
        Finset.sum_union (Finset.disjoint_filter_filter hdisj)] at htele
      dsimp only at htele
      have hUf : U.filter (fun j => j.1 < stf.stagesDone) = U := Finset.filter_true_of_mem hU_lt
      have hIf : Iset.filter (fun j => j.1 < stf.stagesDone) = Iset := Finset.filter_true_of_mem hI_lt
      rw [hUf, hIf] at htele
      have hlog_eq : ∀ a b : Vec p.d,
          Real.log (softmaxPolicy I.φ a x y) - Real.log (softmaxPolicy I.φ b x y) =
            Real.log (softmaxPolicy I.φ a x y / softmaxPolicy I.φ b x y) := fun a b =>
        (Real.log_div (softmaxPolicy_pos _ _ _ _).ne' (softmaxPolicy_pos _ _ _ _).ne').symm
      have hsumU : p.ΔΛ * (∑ j ∈ U, (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x)) -
          3 * p.ε / 40 ≤
          ∑ j ∈ U, (Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y) -
            Real.log (softmaxPolicy I.φ (stf.stageStartTheta j) x y)) := by
        have hle : ∑ j ∈ U, (p.ΔΛ * (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x) - 3 * p.ν) ≤
            ∑ j ∈ U, (Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y) -
              Real.log (softmaxPolicy I.φ (stf.stageStartTheta j) x y)) :=
          Finset.sum_le_sum (fun j hj => by
            rw [hlog_eq]
            exact goodEvent_log_step2 hm ω hgood (Finset.mem_filter.mp hj).2 x y hGy.1 hGy.2.1 (hGy.2.2 j hj))
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hU_card, nsmul_eq_mul] at hle
        have h3 : (p.M : ℝ) * (3 * p.ν) = 3 * p.ε / 40 := by
          unfold SPMSCAInput.ν; field_simp [p.pos_M.ne']
        linarith
      have hsumI : -(p.ε / 10) ≤
          ∑ j ∈ Iset, (Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y) -
            Real.log (softmaxPolicy I.φ (stf.stageStartTheta j) x y)) := by
        have hle : ∑ _j ∈ Iset, -(p.ε / (10 * (p.d : ℝ))) ≤
            ∑ j ∈ Iset, (Real.log (softmaxPolicy I.φ (stf.stageEndTheta j) x y) -
              Real.log (softmaxPolicy I.φ (stf.stageStartTheta j) x y)) :=
          Finset.sum_le_sum (fun j hj => by
            rw [hlog_eq]; exact goodEvent_log_step1 hm hinvf (hI_lt j hj) x y)
        rw [Finset.sum_const, nsmul_eq_mul] at hle
        have hd_le : (Iset.card : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast hI_card
        have hnn : 0 ≤ p.ε / (10 * (p.d : ℝ)) := by have := p.hε0; have := p.pos_d; positivity
        have hmul : -(p.ε / 10) ≤ (Iset.card : ℝ) * -(p.ε / (10 * (p.d : ℝ))) := by
          have : -(p.ε / 10) = (p.d : ℝ) * -(p.ε / (10 * (p.d : ℝ))) := by field_simp [p.pos_d.ne']
          nlinarith
        linarith
      rw [← hlog_eq]; linarith
    have havg : p.ΔΛ * ∑ j ∈ U, (rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x) ≤
        ∑ y ∈ s, w y * (Real.log (softmaxPolicy I.φ stf.θ x y / softmaxPolicy I.φ I.θ₀ x y) + 7 * p.ε / 40) := by
      have hsum := Finset.sum_le_sum (fun y hy =>
        mul_le_mul_of_nonneg_left (hper_y y hy) (hw_pos y hy).le)
      rw [← Finset.sum_mul, hw_sum, one_mul] at hsum
      exact hsum
    have hsplit_log : ∀ y ∈ s,
        Real.log (softmaxPolicy I.φ stf.θ x y / softmaxPolicy I.φ I.θ₀ x y) =
          Real.log (softmaxPolicy I.φ stf.θ x y / w y) +
            Real.log (q0Good x)⁻¹ + Real.log (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ := by
      intro y hy
      have h1 : 0 < softmaxPolicy I.φ stf.θ x y := softmaxPolicy_pos _ _ _ _
      have h2 : 0 < softmaxPolicy I.φ I.θ₀ x y := softmaxPolicy_pos _ _ _ _
      have h3 : 0 < piOpt I.φ I.θ_star I.θ₀ x := piOpt_pos _ _ _ _
      have h4 : 0 < w y := hw_pos y hy
      have hprod : softmaxPolicy I.φ stf.θ x y / softmaxPolicy I.φ I.θ₀ x y =
          (softmaxPolicy I.φ stf.θ x y / w y) * (q0Good x)⁻¹ * (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ := by
        dsimp only [w]
        field_simp [h2.ne', h3.ne', hq_pos.ne']
      rw [hprod, Real.log_mul (mul_pos (div_pos h1 h4) (inv_pos.mpr hq_pos)).ne' (inv_pos.mpr h3).ne',
        Real.log_mul (div_pos h1 h4).ne' (inv_pos.mpr hq_pos).ne']
    have hjensen := sum_mul_log_div_le_log_sum s w (fun y => softmaxPolicy I.φ stf.θ x y)
      hw_pos hw_sum (fun y _ => softmaxPolicy_pos _ _ _ _)
    have hsum_le1 : ∑ y ∈ s, softmaxPolicy I.φ stf.θ x y ≤ 1 := by
      calc ∑ y ∈ s, softmaxPolicy I.φ stf.θ x y
          ≤ ∑ y : Y, softmaxPolicy I.φ stf.θ x y :=
            Finset.sum_le_univ_sum_of_nonneg (fun y => softmaxPolicy_nonneg _ _ _ _)
        _ = 1 := softmaxPolicy_sum_eq_one _ _ _
    have hjensen0 : ∑ y ∈ s, w y * Real.log (softmaxPolicy I.φ stf.θ x y / w y) ≤ 0 :=
      hjensen.trans (by
        have hpos : 0 < ∑ y ∈ s, softmaxPolicy I.φ stf.θ x y :=
          Finset.sum_pos (fun y _ => softmaxPolicy_pos _ _ _ _)
            (by by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at hw_sum)
        exact Real.log_nonpos hpos.le hsum_le1)
    have hq_inv : Real.log (q0Good x)⁻¹ ≤ Real.log 2 := by
      refine Real.log_le_log (inv_pos.mpr hq_pos) ?_
      rw [inv_le_comm₀ hq_pos (by norm_num)]
      linarith [hXg.2]
    have hsum_eval : ∑ y ∈ s, w y *
        (Real.log (softmaxPolicy I.φ stf.θ x y / softmaxPolicy I.φ I.θ₀ x y) + 7 * p.ε / 40) =
        (∑ y ∈ s, w y * Real.log (softmaxPolicy I.φ stf.θ x y / w y)) +
        Real.log (q0Good x)⁻¹ + Real.log (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ + 7 * p.ε / 40 := by
      have hcongr : ∑ y ∈ s, w y *
          (Real.log (softmaxPolicy I.φ stf.θ x y / softmaxPolicy I.φ I.θ₀ x y) + 7 * p.ε / 40) =
          ∑ y ∈ s, (w y * Real.log (softmaxPolicy I.φ stf.θ x y / w y) +
            w y * (Real.log (q0Good x)⁻¹ + Real.log (piOpt I.φ I.θ_star I.θ₀ x)⁻¹ + 7 * p.ε / 40)) :=
        Finset.sum_congr rfl (fun y hy => by rw [hsplit_log y hy]; ring)
      rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      ring
    linarith [log_two_add_seven_div_forty_lt_one, p.hε1]
  -- Integrate htele_good over I.μ using Stage 1's integral_log_le_log_bound
  have hgood_part : (p.M : ℝ)⁻¹ * ∑ j ∈ U,
      ∫ x, (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ∂I.μ ≤
      p.ε / 5 := by
    have hint_j : ∀ j ∈ U, Integrable (fun x =>
        if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) I.μ :=
      fun j _ => Integrable.of_bound
        (Measurable.ite hXgood_m (I.measurable_rStar.sub (I.measurable_val _)) measurable_const).aestronglyMeasurable
        1 (Filter.Eventually.of_forall (fun x => by
          split_ifs
          · rw [Real.norm_of_nonneg (sub_nonneg.mpr (val_le_rStar _ _ _ _))]
            linarith [I.rStar_le_one x, I.val_nonneg (stf.stageEndTheta j) x]
          · norm_num))
    have hint_lhs : Integrable (fun x => p.ΔΛ * ∑ j ∈ U,
        if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) I.μ :=
      (integrable_finset_sum U hint_j).const_mul p.ΔΛ
    have hint_rhs : Integrable (fun x => 1 + Real.log ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹)) I.μ :=
      (integrable_const 1).add (I.integrable_log_inv_piOpt I.θ₀)
    have hpt : ∀ x : X,
        p.ΔΛ * (∑ j ∈ U, if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ≤
        1 + Real.log ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹) := by
      intro x
      by_cases hXg : X_good x
      · simp_rw [if_pos hXg]; exact htele_good x hXg
      · simp_rw [if_neg hXg, Finset.sum_const_zero, mul_zero]
        have hlog_nn : 0 ≤ Real.log ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹) :=
          Real.log_nonneg (one_le_inv₀ (piOpt_pos _ _ _ _) |>.mpr (piOpt_le_one _ _ _ _))
        linarith
    have hint_le := integral_mono hint_lhs hint_rhs hpt
    rw [integral_const_mul, integral_finset_sum U hint_j,
      integral_add (integrable_const 1) (I.integrable_log_inv_piOpt I.θ₀), integral_const] at hint_le
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint_le
    have hlog_C0 : ∫ x, Real.log ((piOpt I.φ I.θ_star I.θ₀ x)⁻¹) ∂I.μ ≤ Real.log p.C₀ :=
      integral_log_le_log_bound p.pos_C₀ (fun x => inv_pos.mpr (piOpt_pos _ _ _ _))
        (I.integrable_inv_piOpt I.θ₀) (I.integrable_log_inv_piOpt I.θ₀) (I.hcov.trans (le_of_eq hm.hC₀))
    have hL0 : 1 + Real.log p.C₀ = p.L₀ := by unfold SPMSCAInput.L₀; ring
    have hprod_le : (p.M : ℝ) * p.ΔΛ * ((p.M : ℝ)⁻¹ * ∑ j ∈ U,
        ∫ x, (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ∂I.μ) ≤
        p.L₀ := by
      have h1 : (p.M : ℝ) * p.ΔΛ * ((p.M : ℝ)⁻¹ * ∑ j ∈ U,
          ∫ x, (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ∂I.μ) =
          p.ΔΛ * ∑ j ∈ U,
          ∫ x, (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ∂I.μ := by
        field_simp [p.pos_M.ne']
      linarith
    have hdiv_le : (p.M : ℝ)⁻¹ * ∑ j ∈ U,
        ∫ x, (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ∂I.μ ≤
        p.L₀ / ((p.M : ℝ) * p.ΔΛ) := by
      rw [le_div_iff₀ (mul_pos p.pos_M p.pos_ΔΛ)]
      linarith
    have hL0_bound : p.L₀ / ((p.M : ℝ) * p.ΔΛ) ≤ p.ε / 5 := by
      rw [div_le_iff₀ (mul_pos p.pos_M p.pos_ΔΛ)]
      have hMΔ := p.M_mul_ΔΛ_ge
      rw [div_le_iff₀ p.hε0] at hMΔ
      linarith
    exact hdiv_le.trans hL0_bound
  -- Final prompt decomposition X = X_good ⊔ (X_+ \ X_good) ⊔ (X \ X_+)
  have hper_stage : ∀ j ∈ U,
      JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j) ≤
        (∫ x, (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ∂I.μ) +
        (∫ x, (if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0) ∂I.μ) + p.rMin := by
    intro j _
    unfold JStar expectedReward
    rw [← integral_sub I.integrable_rStar (I.integrable_val _)]
    have h1 : Integrable (fun x => if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) I.μ :=
      Integrable.of_bound
        (Measurable.ite hXgood_m (I.measurable_rStar.sub (I.measurable_val _)) measurable_const).aestronglyMeasurable
        1 (Filter.Eventually.of_forall (fun x => by
          split_ifs
          · rw [Real.norm_of_nonneg (sub_nonneg.mpr (val_le_rStar _ _ _ _))]
            linarith [I.rStar_le_one x, I.val_nonneg (stf.stageEndTheta j) x]
          · norm_num))
    have h2 : Integrable (fun x => if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0) I.μ :=
      Integrable.of_bound
        (Measurable.ite ((measurableSet_le measurable_const I.measurable_rStar).inter hXgood_m.compl)
          measurable_const measurable_const).aestronglyMeasurable
        1 (Filter.Eventually.of_forall (fun x => by split_ifs <;> norm_num))
    have hpt : ∀ x : X, rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x ≤
        (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) +
        (if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0) + p.rMin := by
      intro x
      by_cases hXg : X_good x
      · rw [if_pos hXg, if_neg (fun h => h.2 hXg)]; linarith [p.pos_rMin]
      · rw [if_neg hXg, zero_add]
        by_cases hr : p.rMin ≤ rStar I.φ I.θ_star x
        · rw [if_pos ⟨hr, hXg⟩]
          linarith [I.rStar_le_one x, I.val_nonneg (stf.stageEndTheta j) x, p.pos_rMin]
        · rw [if_neg (fun h => hr h.1), zero_add]
          push_neg at hr
          linarith [I.val_nonneg (stf.stageEndTheta j) x]
    have h12 : Integrable (fun x =>
        (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) +
        (if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0)) I.μ := h1.add h2
    have h123 : Integrable (fun x =>
        ((if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) +
        (if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0)) + p.rMin) I.μ :=
      h12.add (integrable_const p.rMin)
    have hle := integral_mono (I.integrable_rStar.sub (I.integrable_val _)) h123 hpt
    rw [integral_add h12 (integrable_const p.rMin), integral_add h1 h2, integral_const] at hle
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
    exact hle
  have hsum_all := Finset.sum_le_sum hper_stage
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    hU_card, nsmul_eq_mul, nsmul_eq_mul] at hsum_all
  have hmul := mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr p.pos_M.le)
  have hrhs : (p.M : ℝ)⁻¹ *
      ((∑ j ∈ U, ∫ x, (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ∂I.μ) +
        (p.M : ℝ) * ∫ x, (if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0) ∂I.μ +
        (p.M : ℝ) * p.rMin) =
      ((p.M : ℝ)⁻¹ * ∑ j ∈ U, ∫ x, (if X_good x then rStar I.φ I.θ_star x - val I.φ I.θ_star (stf.stageEndTheta j) x else 0) ∂I.μ) +
        (∫ x, (if p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ X_good x then (1 : ℝ) else 0) ∂I.μ) + p.rMin := by
    field_simp [p.pos_M.ne']
  have hrMin_le : p.rMin ≤ p.ε / 10 := by
    unfold SPMSCAInput.rMin
    rw [div_le_div_iff₀ (by have := p.pos_M; positivity) (by norm_num)]
    have hM1 : (1 : ℝ) ≤ (p.M : ℝ) := by exact_mod_cast p.pos_M_nat
    nlinarith [p.hε0]
  linarith

-- Section 13: Lemma 7 — Approximate Per-Stage Value Monotonicity & Last-Iterate Guarantee

-- Case 1 of Lemma 7: Interrupted stage drop ≤ ε / (10 d) (Eq. 7)
lemma goodEvent_drop_interrupted {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    {stf : SPMSCAState p} (hinvf : StateInvariant p I p.numBlocks stf)
    {k : Fin p.numStages} (hklt : k.1 < stf.stagesDone) :
    expectedReward I.μ I.φ I.θ_star (stf.stageStartTheta k) -
      expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta k) ≤ p.ε / (10 * (p.d : ℝ)) := by
  have hnorm := (hinvf.hflags_done k hklt).2.2.2.1
  have h6 : 2 * p.Bφ' * ‖stf.stageEndTheta k - stf.stageStartTheta k‖ ≤ p.ε / (10 * (p.d : ℝ)) := by
    calc 2 * p.Bφ' * ‖stf.stageEndTheta k - stf.stageStartTheta k‖
        ≤ 2 * p.Bφ' * (3 * p.R₀) := mul_le_mul_of_nonneg_left hnorm (by have := p.pos_Bφ'; positivity)
      _ = 6 * (p.Bφ' * p.R₀) := by ring
      _ = p.ε / (10 * (p.d : ℝ)) := by rw [p.Bφ'_mul_R₀]; ring
  have hpt : ∀ x : X,
      val I.φ I.θ_star (stf.stageStartTheta k) x - val I.φ I.θ_star (stf.stageEndTheta k) x ≤
        p.ε / (10 * (p.d : ℝ)) := by
    intro x
    have hval_ge : (1 - p.ε / (10 * (p.d : ℝ))) * val I.φ I.θ_star (stf.stageStartTheta k) x ≤
        val I.φ I.θ_star (stf.stageEndTheta k) x := by
      unfold val
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have habs := abs_log_softmax_ratio_le hm.norm_φ_le
        (stf.stageStartTheta k) (stf.stageEndTheta k) x y
      have hlog_ge : -(p.ε / (10 * (p.d : ℝ))) ≤
          Real.log (softmaxPolicy I.φ (stf.stageEndTheta k) x y /
            softmaxPolicy I.φ (stf.stageStartTheta k) x y) := by
        linarith [(abs_le.mp (habs.trans h6)).1]
      have hexp_ge : 1 - p.ε / (10 * (p.d : ℝ)) ≤
          softmaxPolicy I.φ (stf.stageEndTheta k) x y /
            softmaxPolicy I.φ (stf.stageStartTheta k) x y := by
        have h1 := Real.add_one_le_exp (-(p.ε / (10 * (p.d : ℝ))))
        have h2 := Real.exp_le_exp.mpr hlog_ge
        rw [Real.exp_log (div_pos (softmaxPolicy_pos _ _ _ _) (softmaxPolicy_pos _ _ _ _))] at h2
        linarith
      have hpi_ge : (1 - p.ε / (10 * (p.d : ℝ))) * softmaxPolicy I.φ (stf.stageStartTheta k) x y ≤
          softmaxPolicy I.φ (stf.stageEndTheta k) x y := by
        have := mul_le_mul_of_nonneg_right hexp_ge (softmaxPolicy_pos I.φ (stf.stageStartTheta k) x y).le
        rwa [div_mul_cancel₀ _ (softmaxPolicy_pos I.φ (stf.stageStartTheta k) x y).ne'] at this
      have hmul := mul_le_mul_of_nonneg_right hpi_ge (I.hr_mem x y).1
      linarith
    have hεd_nn : 0 ≤ p.ε / (10 * (p.d : ℝ)) := by have := p.hε0; have := p.pos_d; positivity
    nlinarith [I.val_le_one (stf.stageStartTheta k) x]
  unfold expectedReward
  rw [← integral_sub (I.integrable_val _) (I.integrable_val _)]
  have hle := integral_mono ((I.integrable_val _).sub (I.integrable_val _))
    (integrable_const (p.ε / (10 * (p.d : ℝ)))) hpt
  rw [integral_const] at hle
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
  exact hle

-- Numerical helper for Case 2 of Lemma 7 (keeps local context small)
lemma uninterrupted_drop_num_le (p : SPMSCAInput) :
    (p.rMin + 2 * p.ν) + 3 * p.γVer + 3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) * p.τStop +
      p.ΔΛ * (p.Bφ' * p.Bstar' * p.γVer) ≤ p.ε / (10 * (p.M : ℝ)) := by
  have h1 : p.rMin + 2 * p.ν = 3 * p.ε / (40 * (p.M : ℝ)) := by
    unfold SPMSCAInput.rMin SPMSCAInput.ν; ring
  have h2 : 3 * p.γVer = p.ε ^ 2 / (1200 * p.C₀ * (p.M : ℝ) ^ 2) := by
    unfold SPMSCAInput.γVer; field_simp [p.pos_C₀.ne', p.pos_M.ne']; ring
  have h3 : 3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) * p.τStop = p.ε ^ 2 / (600 * p.C₀ * (p.M : ℝ) ^ 2) := by
    unfold SPMSCAInput.τStop; field_simp [p.pos_C₀.ne', p.pos_M.ne', p.pos_Bφ'.ne', p.pos_ν.ne']; ring
  have h4 : p.ΔΛ * (p.Bφ' * p.Bstar' * p.γVer) =
      p.ε ^ 3 / (216000 * (p.d : ℝ) * p.C₀ * (p.M : ℝ) ^ 2) := by
    unfold SPMSCAInput.ΔΛ SPMSCAInput.γVer
    field_simp [p.pos_d.ne', p.pos_Bφ'.ne', p.pos_Bstar'.ne', p.pos_C₀.ne', p.pos_M.ne']; ring
  have hM300 : (300 : ℝ) ≤ (p.M : ℝ) := by exact_mod_cast p.M_ge_300
  have hε2 : p.ε ^ 2 ≤ p.ε := by nlinarith [p.hε0, p.hε1]
  have hε3 : p.ε ^ 3 ≤ p.ε := by nlinarith [p.hε0, p.hε1]
  have hb2 : p.ε ^ 2 / (1200 * p.C₀ * (p.M : ℝ) ^ 2) ≤ p.ε / (120 * (p.M : ℝ)) := by
    rw [div_le_div_iff₀ (by have := p.pos_C₀; have := p.pos_M; positivity) (by have := p.pos_M; positivity)]
    have : 120 * (p.M : ℝ) ≤ 1200 * p.C₀ * (p.M : ℝ) ^ 2 := by nlinarith [p.hC₀, hM300]
    nlinarith [p.hε0]
  have hb3 : p.ε ^ 2 / (600 * p.C₀ * (p.M : ℝ) ^ 2) ≤ p.ε / (120 * (p.M : ℝ)) := by
    rw [div_le_div_iff₀ (by have := p.pos_C₀; have := p.pos_M; positivity) (by have := p.pos_M; positivity)]
    have : 120 * (p.M : ℝ) ≤ 600 * p.C₀ * (p.M : ℝ) ^ 2 := by nlinarith [p.hC₀, hM300]
    nlinarith [p.hε0]
  have hb4 : p.ε ^ 3 / (216000 * (p.d : ℝ) * p.C₀ * (p.M : ℝ) ^ 2) ≤ p.ε / (120 * (p.M : ℝ)) := by
    rw [div_le_div_iff₀ (by have := p.pos_d; have := p.pos_C₀; have := p.pos_M; positivity)
      (by have := p.pos_M; positivity)]
    have hcd : 1 ≤ (p.d : ℝ) * p.C₀ := by nlinarith [p.one_le_d_real, p.hC₀]
    have : 120 * (p.M : ℝ) ≤ 216000 * (p.d : ℝ) * p.C₀ * (p.M : ℝ) ^ 2 := by nlinarith [hcd, hM300]
    nlinarith [p.hε0]
  have h3sum : p.ε / (120 * (p.M : ℝ)) + p.ε / (120 * (p.M : ℝ)) + p.ε / (120 * (p.M : ℝ)) =
      p.ε / (40 * (p.M : ℝ)) := by ring
  have htot_eq : 3 * p.ε / (40 * (p.M : ℝ)) + p.ε / (40 * (p.M : ℝ)) = p.ε / (10 * (p.M : ℝ)) := by ring
  linarith

-- Case 2 of Lemma 7: Uninterrupted stage drop ≤ ε / (10 M) (Eqs. 8-10)
open Classical in
lemma goodEvent_drop_uninterrupted {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I)
    {k : Fin p.numStages} (hkU : (finalState p I ω).stageUninterrupted k = true) :
    let stf := finalState p I ω
    expectedReward I.μ I.φ I.θ_star (stf.stageStartTheta k) -
      expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta k) ≤ p.ε / (10 * (p.M : ℝ)) := by
  intro stf
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  have hpart := stagePartition_props hinvf
  have hklt : k.1 < stf.stagesDone := hpart.2.2.2.1 k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkU⟩)
  have hguar := goodEvent_accept_guarantees hm ω hgood k hkU
  have hvalid := (hinvf.hflags_done k hklt).2.2.1
  set θ_start := stf.stageStartTheta k
  set θ_acc := stf.stageAcceptPreTheta k
  set θ_end := stf.stageEndTheta k
  set sub := stf.stageSubspace k
  set θ_tgt := θ_start + p.ΔΛ • sub.thetaHat
  have hnorm_acc : ‖θ_acc - θ_start‖ ≤ 3 * p.R₀ :=
    ((hinvf.hflags_done k hklt).2.2.2.2 hguar.1).1
  have hratio_le : ∀ x y, softmaxPolicy I.φ θ_start x y ≤ Real.exp 1 * softmaxPolicy I.φ θ_acc x y := by
    intro x y
    have habs := abs_log_softmax_ratio_le hm.norm_φ_le θ_acc θ_start x y
    have hlog_le : Real.log (softmaxPolicy I.φ θ_start x y / softmaxPolicy I.φ θ_acc x y) ≤ 1 := by
      calc Real.log (softmaxPolicy I.φ θ_start x y / softmaxPolicy I.φ θ_acc x y)
          ≤ |Real.log (softmaxPolicy I.φ θ_start x y / softmaxPolicy I.φ θ_acc x y)| := le_abs_self _
        _ ≤ 2 * p.Bφ' * ‖θ_start - θ_acc‖ := habs
        _ = 2 * p.Bφ' * ‖θ_acc - θ_start‖ := by rw [norm_sub_rev]
        _ ≤ 2 * p.Bφ' * (3 * p.R₀) := mul_le_mul_of_nonneg_left hnorm_acc (by have := p.pos_Bφ'; positivity)
        _ = 6 * (p.Bφ' * p.R₀) := by ring
        _ = p.ε / (10 * (p.d : ℝ)) := by rw [p.Bφ'_mul_R₀]; ring
        _ ≤ 1 := by
            rw [div_le_one (by have := p.pos_d; positivity)]
            nlinarith [p.hε1, p.one_le_d_real]
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos (softmaxPolicy_pos _ _ _ _) (softmaxPolicy_pos _ _ _ _))] at hexp
    have := mul_le_mul_of_nonneg_right hexp (softmaxPolicy_pos I.φ θ_acc x y).le
    rwa [div_mul_cancel₀ _ (softmaxPolicy_pos I.φ θ_acc x y).ne'] at this
  -- Define bad/good action predicates Ak, Gk and W, D
  let Ak : X → Y → Prop := fun x y =>
    p.rMin ≤ reward I.φ I.θ_star x y ∧
      (sub.notInSpan (I.φ x y) = true ∨ p.ν < sTilde I.φ θ_tgt θ_acc x y)
  let Gk : X → Y → Prop := fun x y =>
    p.rMin ≤ reward I.φ I.θ_star x y ∧ ¬ Ak x y
  let W : X → ℝ := fun x =>
    ∑ y : Y, if Gk x y then softmaxPolicy I.φ θ_start x y * reward I.φ I.θ_star x y else 0
  let D : X → ℝ := fun x =>
    p.ν + p.ΔΛ * |valHat I.φ sub θ_acc x - val I.φ I.θ_star θ_acc x|
  -- Eq. (8): val θ_start x - W x ≤ rMin + π_start(Ak x | x)
  have hEq8 : ∀ x : X, val I.φ I.θ_star θ_start x - W x ≤
      p.rMin + ∑ y : Y, if Ak x y then softmaxPolicy I.φ θ_start x y else 0 := by
    intro x
    have hdiff : val I.φ I.θ_star θ_start x - W x =
        ∑ y : Y, if ¬ Gk x y then softmaxPolicy I.φ θ_start x y * reward I.φ I.θ_star x y else 0 := by
      unfold val; dsimp only [W]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun y _ => by split_ifs <;> ring)
    rw [hdiff]
    calc ∑ y : Y, (if ¬ Gk x y then softmaxPolicy I.φ θ_start x y * reward I.φ I.θ_star x y else 0)
        ≤ ∑ y : Y, (softmaxPolicy I.φ θ_start x y * p.rMin +
            if Ak x y then softmaxPolicy I.φ θ_start x y else 0) := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          have hpi := softmaxPolicy_nonneg I.φ θ_start x y
          by_cases hG : Gk x y
          · rw [if_neg (not_not.mpr hG)]
            have := mul_nonneg hpi p.pos_rMin.le
            split_ifs <;> linarith
          · rw [if_pos hG]
            by_cases hr : p.rMin ≤ reward I.φ I.θ_star x y
            · have hA : Ak x y := by by_contra hna; exact hG ⟨hr, hna⟩
              rw [if_pos hA]
              nlinarith [(I.hr_mem x y).2, p.pos_rMin]
            · push_neg at hr
              have hmul := mul_le_mul_of_nonneg_left hr.le hpi
              split_ifs <;> linarith
      _ = p.rMin + ∑ y : Y, if Ak x y then softmaxPolicy I.φ θ_start x y else 0 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
  -- Eq. (9): W x - D x ≤ val θ_acc x
  have hEq9 : ∀ x : X, W x - D x ≤ val I.φ I.θ_star θ_acc x := by
    intro x
    have hD_nn : 0 ≤ D x := add_nonneg p.pos_ν.le (mul_nonneg p.pos_ΔΛ.le (abs_nonneg _))
    have hW_nn : 0 ≤ W x := Finset.sum_nonneg (fun y _ => by
      split_ifs
      · exact mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (I.hr_mem x y).1
      · exact le_rfl)
    have hW_le1 : W x ≤ 1 := by
      calc W x ≤ val I.φ I.θ_star θ_start x := by
            unfold val; dsimp only [W]
            refine Finset.sum_le_sum (fun y _ => by
              split_ifs
              · exact le_rfl
              · exact mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (I.hr_mem x y).1)
        _ ≤ 1 := I.val_le_one θ_start x
    by_cases hW0 : W x = 0
    · rw [hW0]; linarith [I.val_nonneg θ_acc x]
    have hW_pos : 0 < W x := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    let s : Finset Y := Finset.univ.filter (fun y => Gk x y)
    let w : Y → ℝ := fun y => softmaxPolicy I.φ θ_start x y * reward I.φ I.θ_star x y / W x
    have hw_nn : ∀ y ∈ s, 0 ≤ w y := fun y _ =>
      div_nonneg (mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (I.hr_mem x y).1) hW_pos.le
    have hw_sum : ∑ y ∈ s, w y = 1 := by
      dsimp only [w, s]
      rw [← Finset.sum_div, Finset.sum_filter]
      exact div_self hW_pos.ne'
    -- Per-action mirror lower bound on s
    have hact_lb : ∀ y ∈ s,
        Real.exp (-D x) * softmaxPolicy I.φ θ_start x y *
            Real.exp (p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x)) ≤
          softmaxPolicy I.φ θ_acc x y := by
      intro y hy
      have hG : Gk x y := (Finset.mem_filter.mp hy).2
      have hmem : I.φ x y ∈ sub.span := by
        by_contra hnm
        exact hG.2 ⟨hG.1, Or.inl ((SubspaceState.notInSpan_eq_true_iff hvalid _).mpr hnm)⟩
      have hs_le : sTilde I.φ θ_tgt θ_acc x y ≤ p.ν := by
        by_contra hgt; push_neg at hgt; exact hG.2 ⟨hG.1, Or.inr hgt⟩
      have hmir := softmax_mirror_identity I.φ θ_acc θ_start sub.thetaHat p.ΔΛ x y
      have hkl := klDiv_nonneg I.φ θ_acc θ_start x
      have hrew : inner ℝ (I.φ x y) sub.thetaHat = reward I.φ I.θ_star x y :=
        SubspaceState.inner_thetaHat_eq_inner_star hvalid hmem
      have hvh_le : p.ΔΛ * (valHat I.φ sub θ_acc x - val I.φ I.θ_star θ_acc x) ≤
          p.ΔΛ * |valHat I.φ sub θ_acc x - val I.φ I.θ_star θ_acc x| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) p.pos_ΔΛ.le
      have hlog_ge : p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x) - D x ≤
          Real.log (softmaxPolicy I.φ θ_acc x y / softmaxPolicy I.φ θ_start x y) := by
        have hs_eq : sTilde I.φ θ_tgt θ_acc x y =
            inner ℝ (I.φ x y - meanFeature I.φ θ_acc x) (θ_start + p.ΔΛ • sub.thetaHat - θ_acc) := rfl
        rw [hs_eq] at hs_le
        dsimp only [D]; unfold valHat; unfold valHat at hvh_le
        rw [hrew] at hmir
        have hdist : p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x) =
            p.ΔΛ * (reward I.φ I.θ_star x y - inner ℝ (meanFeature I.φ θ_acc x) sub.thetaHat) +
            p.ΔΛ * (inner ℝ (meanFeature I.φ θ_acc x) sub.thetaHat - val I.φ I.θ_star θ_acc x) := by ring
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log (div_pos (softmaxPolicy_pos _ _ _ _) (softmaxPolicy_pos _ _ _ _))] at hexp
      have hmul := mul_le_mul_of_nonneg_right hexp (softmaxPolicy_pos I.φ θ_start x y).le
      rw [div_mul_cancel₀ _ (softmaxPolicy_pos I.φ θ_start x y).ne'] at hmul
      have heq : Real.exp (-D x) * softmaxPolicy I.φ θ_start x y *
          Real.exp (p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x)) =
          Real.exp (p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x) - D x) *
            softmaxPolicy I.φ θ_start x y := by
        rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
      linarith
    -- Jensen + finite Cauchy-Schwarz
    have hcs_r : W x ≤ ∑ y ∈ s, w y * reward I.φ I.θ_star x y := by
      let a : Y → ℝ := fun y => Real.sqrt (softmaxPolicy I.φ θ_start x y)
      let b : Y → ℝ := fun y => Real.sqrt (softmaxPolicy I.φ θ_start x y) * reward I.φ I.θ_star x y
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
      have hab : ∑ y ∈ s, a y * b y = W x := by
        dsimp only [a, b, W, s]
        rw [Finset.sum_filter]
        have : ∑ y : Y, (if Gk x y then softmaxPolicy I.φ θ_start x y * reward I.φ I.θ_star x y else 0) =
            ∑ y ∈ Finset.univ.filter (fun y => Gk x y), softmaxPolicy I.φ θ_start x y * reward I.φ I.θ_star x y :=
          (Finset.sum_filter _ _).symm
        rw [← Finset.sum_filter, this]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← mul_assoc, Real.mul_self_sqrt (softmaxPolicy_nonneg _ _ _ _)]
      have ha2 : ∑ y ∈ s, (a y) ^ 2 ≤ 1 := by
        calc ∑ y ∈ s, (a y) ^ 2
            = ∑ y ∈ s, softmaxPolicy I.φ θ_start x y :=
              Finset.sum_congr rfl (fun y _ => Real.sq_sqrt (softmaxPolicy_nonneg _ _ _ _))
          _ ≤ ∑ y : Y, softmaxPolicy I.φ θ_start x y :=
              Finset.sum_le_univ_sum_of_nonneg (fun y => softmaxPolicy_nonneg _ _ _ _)
          _ = 1 := softmaxPolicy_sum_eq_one _ _ _
      have hb2 : ∑ y ∈ s, (b y) ^ 2 = ∑ y ∈ s, softmaxPolicy I.φ θ_start x y * (reward I.φ I.θ_star x y) ^ 2 :=
        Finset.sum_congr rfl (fun y _ => by
          dsimp only [b]; rw [mul_pow, Real.sq_sqrt (softmaxPolicy_nonneg _ _ _ _)])
      have hsq : (W x) ^ 2 ≤ ∑ y ∈ s, softmaxPolicy I.φ θ_start x y * (reward I.φ I.θ_star x y) ^ 2 := by
        rw [hab, hb2] at hcs
        have hnn2 : 0 ≤ ∑ y ∈ s, softmaxPolicy I.φ θ_start x y * (reward I.φ I.θ_star x y) ^ 2 :=
          Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (sq_nonneg _))
        nlinarith
      have hrew : ∑ y ∈ s, w y * reward I.φ I.θ_star x y =
          (∑ y ∈ s, softmaxPolicy I.φ θ_start x y * (reward I.φ I.θ_star x y) ^ 2) / W x := by
        dsimp only [w]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      rw [hrew, le_div_iff₀ hW_pos]
      nlinarith
    have hjens := exp_sum_le_sum_exp s w
      (fun y => p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x)) hw_nn hw_sum
    have hexp_mon : Real.exp (p.ΔΛ * (W x - val I.φ I.θ_star θ_acc x)) ≤
        Real.exp (∑ y ∈ s, w y * (p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x))) := by
      refine Real.exp_le_exp.mpr ?_
      have hsum_eq : ∑ y ∈ s, w y * (p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x)) =
          p.ΔΛ * ((∑ y ∈ s, w y * reward I.φ I.θ_star x y) - val I.φ I.θ_star θ_acc x) := by
        calc ∑ y ∈ s, w y * (p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x))
            = ∑ y ∈ s, (p.ΔΛ * (w y * reward I.φ I.θ_star x y) - p.ΔΛ * (w y * val I.φ I.θ_star θ_acc x)) :=
              Finset.sum_congr rfl (fun y _ => by ring)
          _ = p.ΔΛ * (∑ y ∈ s, w y * reward I.φ I.θ_star x y) -
                p.ΔΛ * ((∑ y ∈ s, w y) * val I.φ I.θ_star θ_acc x) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = p.ΔΛ * ((∑ y ∈ s, w y * reward I.φ I.θ_star x y) - val I.φ I.θ_star θ_acc x) := by
              rw [hw_sum, one_mul]; ring
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hcs_r _) p.pos_ΔΛ.le
    have hval_ge : Real.exp (-D x) * W x * Real.exp (p.ΔΛ * (W x - val I.φ I.θ_star θ_acc x)) ≤
        val I.φ I.θ_star θ_acc x := by
      calc Real.exp (-D x) * W x * Real.exp (p.ΔΛ * (W x - val I.φ I.θ_star θ_acc x))
          ≤ Real.exp (-D x) * W x *
              ∑ y ∈ s, w y * Real.exp (p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x)) :=
            mul_le_mul_of_nonneg_left (hexp_mon.trans hjens) (mul_nonneg (Real.exp_pos _).le hW_pos.le)
        _ = ∑ y ∈ s, Real.exp (-D x) * softmaxPolicy I.φ θ_start x y *
              Real.exp (p.ΔΛ * (reward I.φ I.θ_star x y - val I.φ I.θ_star θ_acc x)) *
              reward I.φ I.θ_star x y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            dsimp only [w]; field_simp [hW_pos.ne']
        _ ≤ ∑ y ∈ s, softmaxPolicy I.φ θ_acc x y * reward I.φ I.θ_star x y :=
            Finset.sum_le_sum (fun y hy => mul_le_mul_of_nonneg_right (hact_lb y hy) (I.hr_mem x y).1)
        _ ≤ ∑ y : Y, softmaxPolicy I.φ θ_acc x y * reward I.φ I.θ_star x y :=
            Finset.sum_le_univ_sum_of_nonneg (fun y => mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (I.hr_mem x y).1)
        _ = val I.φ I.θ_star θ_acc x := rfl
    have hval_pos : 0 < val I.φ I.θ_star θ_acc x :=
      lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _) hW_pos) (Real.exp_pos _)) hval_ge
    by_cases hcmp : W x ≤ val I.φ I.θ_star θ_acc x
    · linarith
    · push_neg at hcmp
      have hlog := Real.log_le_log (mul_pos (mul_pos (Real.exp_pos _) hW_pos) (Real.exp_pos _)) hval_ge
      rw [Real.log_mul (mul_pos (Real.exp_pos _) hW_pos).ne' (Real.exp_pos _).ne',
        Real.log_mul (Real.exp_pos _).ne' hW_pos.ne', Real.log_exp, Real.log_exp] at hlog
      have hmvt := sub_le_log_sub hval_pos hcmp.le hW_le1
      have hΔnn : 0 ≤ p.ΔΛ * (W x - val I.φ I.θ_star θ_acc x) :=
        mul_nonneg p.pos_ΔΛ.le (sub_nonneg.mpr hcmp.le)
      linarith
  -- Pass from θ_acc to θ_end
  have hval_shift : ∀ x : X, val I.φ I.θ_star θ_acc x - val I.φ I.θ_star θ_end x ≤ p.ν := fun x => by
    have habs := abs_val_sub_le hm.norm_φ_le (fun _ _ => I.hr_mem _ _) θ_acc θ_end x
    have h1 : |val I.φ I.θ_star θ_end x - val I.φ I.θ_star θ_acc x| ≤ 4 * p.Bφ' ^ 2 * p.ηTiny := by
      calc |val I.φ I.θ_star θ_end x - val I.φ I.θ_star θ_acc x|
          ≤ 2 * p.Bφ' * ‖θ_end - θ_acc‖ := habs
        _ ≤ 2 * p.Bφ' * (2 * p.Bφ' * p.ηTiny) :=
            mul_le_mul_of_nonneg_left hguar.2.2.2 (by have := p.pos_Bφ'; positivity)
        _ = 4 * p.Bφ' ^ 2 * p.ηTiny := by ring
    have hnn : 0 ≤ 4 * p.Bφ' ^ 2 * p.ηTiny := by have := p.pos_Bφ'; have := p.pos_ηTiny; positivity
    linarith [(abs_le.mp h1).1, p.eight_Bφ'_sq_ηTiny_le_ν, hnn]
  -- Bound π_start(Ak x | x) pointwise by 3 * (notInSpan + (8 Bφ'^2 / ν^2) * hDrop)
  have hAk_bd : ∀ x : X,
      (∑ y : Y, if Ak x y then softmaxPolicy I.φ θ_start x y else 0) ≤
      3 * (∑ y : Y, softmaxPolicy I.φ θ_acc x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0)) +
      3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
        (∑ y : Y, softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y) := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun y _ => ?_)
    have hnn1 : 0 ≤ 3 * (softmaxPolicy I.φ θ_acc x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0)) :=
      mul_nonneg (by norm_num) (mul_nonneg (softmaxPolicy_nonneg _ _ _ _) (by split_ifs <;> norm_num))
    have hnn2 : 0 ≤ 3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
        (softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y) := by
      have := p.pos_Bφ'; have := p.pos_ν; have := softmaxPolicy_nonneg I.φ θ_acc x y
      have := hDrop_nonneg p I.φ I.θ_star θ_tgt θ_acc x y; positivity
    by_cases hA : Ak x y
    · rw [if_pos hA]
      have hpi3 : softmaxPolicy I.φ θ_start x y ≤ 3 * softmaxPolicy I.φ θ_acc x y :=
        (hratio_le x y).trans (mul_le_mul_of_nonneg_right exp_one_lt_three.le (softmaxPolicy_nonneg _ _ _ _))
      rcases hA.2 with hns | hs_gt
      · rw [if_pos hns, mul_one]; linarith
      · have h1_le : 1 ≤ (8 * p.Bφ' ^ 2 / p.ν ^ 2) * hDrop p I.φ I.θ_star θ_tgt θ_acc x y := by
          unfold hDrop hDropVal
          rw [if_pos hA.1, max_eq_right (lt_trans p.pos_ν hs_gt).le]
          have hsq : p.ν ^ 2 ≤ (sTilde I.φ θ_tgt θ_acc x y) ^ 2 :=
            pow_le_pow_left₀ p.pos_ν.le hs_gt.le 2
          have hcalc : (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
              ((sTilde I.φ θ_tgt θ_acc x y) ^ 2 / (8 * p.Bφ' ^ 2)) =
              (sTilde I.φ θ_tgt θ_acc x y) ^ 2 / p.ν ^ 2 := by
            field_simp [p.pos_Bφ'.ne', p.pos_ν.ne']
          rw [hcalc, one_le_div (sq_pos_of_pos p.pos_ν)]; exact hsq
        have hmul : 3 * softmaxPolicy I.φ θ_acc x y ≤
            3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) * (softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y) := by
          have := mul_le_mul_of_nonneg_left h1_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (softmaxPolicy_nonneg I.φ θ_acc x y))
          linarith
        linarith
    · rw [if_neg hA]; linarith
  -- Integrate combined pointwise bound over I.μ
  have hdist_acc : ‖θ_acc - θ_tgt‖ ≤ 4 * p.R₀ := by
    have h2 : ‖θ_tgt - θ_start‖ ≤ p.R₀ := by
      dsimp only [θ_tgt]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.pos_ΔΛ.le]
      exact mul_le_mul_of_nonneg_left
        ((SubspaceState.norm_thetaHat_le hvalid).trans hm.norm_θ_star_le) p.pos_ΔΛ.le
    have hsub : θ_acc - θ_tgt = (θ_acc - θ_start) - (θ_tgt - θ_start) := by abel
    rw [hsub]; linarith [norm_sub_le (θ_acc - θ_start) (θ_tgt - θ_start)]
  have hint_hDrop : Integrable (fun x => ∑ y : Y, softmaxPolicy I.φ θ_acc x y *
      hDrop p I.φ I.θ_star θ_tgt θ_acc x y) I.μ := by
    have hmeas : Measurable (fun x => ∑ y : Y, softmaxPolicy I.φ θ_acc x y *
        hDrop p I.φ I.θ_star θ_tgt θ_acc x y) := by
      refine Finset.measurable_sum Finset.univ (fun y _ => (I.measurable_softmaxPolicy _ y).mul ?_)
      unfold hDrop hDropVal sTilde
      have hmean := measurable_comp₂ (measurable_meanFeature_joint I)
        (measurable_const : Measurable (fun _ : X => θ_acc)) measurable_id
      have hs := measurable_comp₂
        (continuous_inner : Continuous (fun q : Vec p.d × Vec p.d => inner ℝ q.1 q.2)).measurable
        ((I.hφ_meas y).sub hmean)
        (measurable_const : Measurable (fun _ : X => θ_tgt - θ_acc))
      exact Measurable.ite (measurableSet_le measurable_const (I.measurable_reward y))
        (((measurable_const.max hs).pow_const 2).div_const _) measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable (8 * p.R₀ ^ 2) (Filter.Eventually.of_forall (fun x => ?_))
    have hnn : 0 ≤ ∑ y : Y, softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (softmaxPolicy_nonneg I.φ θ_acc x y)
        (hDrop_nonneg p I.φ I.θ_star θ_tgt θ_acc x y))
    rw [Real.norm_of_nonneg hnn]
    calc ∑ y : Y, softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y
        ≤ ∑ y : Y, softmaxPolicy I.φ θ_acc x y * (8 * p.R₀ ^ 2) := by
          refine Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (softmaxPolicy_nonneg _ _ _ _))
          unfold hDrop hDropVal; split_ifs
          · have hs_bd := abs_sTilde_le_two_Bφ' hm θ_tgt θ_acc x y
            have hmax_le : max 0 (sTilde I.φ θ_tgt θ_acc x y) ≤ 8 * p.Bφ' * p.R₀ := by
              refine max_le (by have := p.pos_Bφ'; have := p.pos_R₀; positivity) ?_
              calc sTilde I.φ θ_tgt θ_acc x y ≤ |sTilde I.φ θ_tgt θ_acc x y| := le_abs_self _
                _ ≤ 2 * p.Bφ' * ‖θ_tgt - θ_acc‖ := hs_bd
                _ = 2 * p.Bφ' * ‖θ_acc - θ_tgt‖ := by rw [norm_sub_rev]
                _ ≤ 2 * p.Bφ' * (4 * p.R₀) := mul_le_mul_of_nonneg_left hdist_acc (by have := p.pos_Bφ'; positivity)
                _ = 8 * p.Bφ' * p.R₀ := by ring
            have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax_le 2
            rw [div_le_iff₀ (by have := p.pos_Bφ'; positivity)]
            nlinarith [sq_nonneg p.Bφ', sq_nonneg p.R₀]
          · have := p.pos_R₀; positivity
      _ = 8 * p.R₀ ^ 2 := by rw [← Finset.sum_mul, softmaxPolicy_sum_eq_one, one_mul]
  have hpt_comb : ∀ x : X,
      val I.φ I.θ_star θ_start x - val I.φ I.θ_star θ_end x ≤
        (p.rMin + 2 * p.ν) +
        3 * (∑ y : Y, softmaxPolicy I.φ θ_acc x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0)) +
        3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
          (∑ y : Y, softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y) +
        p.ΔΛ * |valHat I.φ sub θ_acc x - val I.φ I.θ_star θ_acc x| := by
    intro x
    have h8 := hEq8 x; have h9 := hEq9 x; have hs := hval_shift x; have hA := hAk_bd x
    dsimp only [D] at h9
    linarith
  have hint_1 : Integrable (fun _ : X => p.rMin + 2 * p.ν) I.μ := integrable_const _
  have hint_2 : Integrable (fun x => 3 * (∑ y : Y, softmaxPolicy I.φ θ_acc x y *
      (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0))) I.μ :=
    (integrable_sum_notInSpan I sub θ_acc).const_mul 3
  have hint_3 : Integrable (fun x => 3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
      (∑ y : Y, softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y)) I.μ :=
    hint_hDrop.const_mul (3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2))
  have hint_4 : Integrable (fun x => p.ΔΛ * |valHat I.φ sub θ_acc x - val I.φ I.θ_star θ_acc x|) I.μ :=
    (integrable_abs_valHat_sub_val hm hvalid θ_acc).const_mul p.ΔΛ
  have hint_12 : Integrable (fun x => (p.rMin + 2 * p.ν) +
      3 * (∑ y : Y, softmaxPolicy I.φ θ_acc x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0))) I.μ :=
    hint_1.add hint_2
  have hint_123 : Integrable (fun x => ((p.rMin + 2 * p.ν) +
      3 * (∑ y : Y, softmaxPolicy I.φ θ_acc x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0))) +
      3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
        (∑ y : Y, softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y)) I.μ :=
    hint_12.add hint_3
  have hint_1234 : Integrable (fun x => (((p.rMin + 2 * p.ν) +
      3 * (∑ y : Y, softmaxPolicy I.φ θ_acc x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0))) +
      3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) *
        (∑ y : Y, softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y)) +
      p.ΔΛ * |valHat I.φ sub θ_acc x - val I.φ I.θ_star θ_acc x|) I.μ :=
    hint_123.add hint_4
  have hint_le := integral_mono ((I.integrable_val _).sub (I.integrable_val _)) hint_1234 hpt_comb
  simp only [Pi.sub_apply] at hint_le
  rw [integral_add hint_123 hint_4, integral_add hint_12 hint_3, integral_add hint_1 hint_2,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hint_le
  have hvh_int := (integral_abs_valHat_sub_val_le hm hvalid θ_acc).trans
    (mul_le_mul_of_nonneg_left hguar.2.2.1 (mul_nonneg p.pos_Bφ'.le p.pos_Bstar'.le))
  have hnum_le := uninterrupted_drop_num_le p
  unfold expectedReward
  rw [← integral_sub (I.integrable_val _) (I.integrable_val _)]
  have hc3_nn : 0 ≤ 3 * (8 * p.Bφ' ^ 2 / p.ν ^ 2) := by have := p.pos_Bφ'; have := p.pos_ν; positivity
  have hED_le : ∫ x, ∑ y : Y, softmaxPolicy I.φ θ_acc x y * hDrop p I.φ I.θ_star θ_tgt θ_acc x y ∂I.μ ≤ p.τStop :=
    hguar.2.1
  have hpo_le : ∫ x, ∑ y : Y, softmaxPolicy I.φ θ_acc x y * (if sub.notInSpan (I.φ x y) then (1 : ℝ) else 0) ∂I.μ ≤
      p.γVer := hguar.2.2.1
  have hmul_vh := mul_le_mul_of_nonneg_left hvh_int p.pos_ΔΛ.le
  have hmul_ed := mul_le_mul_of_nonneg_left hED_le hc3_nn
  linarith

theorem goodEvent_last_iterate_monotonicity {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I)
    (m : ℕ) (hm_le : m ≤ (finalState p I ω).stagesDone) :
    expectedReward I.μ I.φ I.θ_star (stageTheta (finalState p I ω) I.θ₀ m) -
      expectedReward I.μ I.φ I.θ_star (finalState p I ω).θ ≤ p.ε / 4 := by
  set stf := finalState p I ω
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  rcases stagePartition_props hinvf with ⟨hU_card, hI_card, _, _, hI_lt, hdisj, _⟩
  set J := stf.stagesDone
  set U := Finset.univ.filter (fun j : Fin p.numStages => stf.stageUninterrupted j = true)
  set Iset := Finset.univ.filter (fun j : Fin p.numStages => stf.stageInterruptedFlag j = true)
  -- Telescope from m to J
  have htele := telescope_stageTheta hinvf (fun θ => -expectedReward I.μ I.φ I.θ_star θ) hm_le le_rfl
  dsimp only [J] at htele
  rw [stageTheta_done hinvf] at htele
  have hdiff_eq : expectedReward I.μ I.φ I.θ_star (stageTheta stf I.θ₀ m) -
      expectedReward I.μ I.φ I.θ_star stf.θ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p.numStages => m ≤ j.1 ∧ j.1 < J),
        (expectedReward I.μ I.φ I.θ_star (stf.stageStartTheta j) -
          expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j)) := by
    have h1 : (-expectedReward I.μ I.φ I.θ_star stf.θ) -
        (-expectedReward I.μ I.φ I.θ_star (stageTheta stf I.θ₀ m)) =
        expectedReward I.μ I.φ I.θ_star (stageTheta stf I.θ₀ m) -
          expectedReward I.μ I.φ I.θ_star stf.θ := by ring
    rw [← h1, htele]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have hpart : Finset.univ.filter (fun j : Fin p.numStages => m ≤ j.1 ∧ j.1 < J) =
      (U.filter (fun j => m ≤ j.1 ∧ j.1 < J)) ∪ (Iset.filter (fun j => m ≤ j.1 ∧ j.1 < J)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, U, Iset]
    constructor
    · rintro ⟨hmj, hjJ⟩
      have hfl := (hinvf.hflags_done j hjJ).1
      cases h1 : stf.stageUninterrupted j
      · right
        have hnf : stf.stageInterruptedFlag j ≠ false := fun hf => by
          have ht := hfl.mpr hf; rw [h1] at ht; exact Bool.false_ne_true ht
        exact ⟨Bool.eq_true_of_not_eq_false hnf, hmj, hjJ⟩
      · left; exact ⟨rfl, hmj, hjJ⟩
    · rintro (⟨_, hmj, hjJ⟩ | ⟨_, hmj, hjJ⟩) <;> exact ⟨hmj, hjJ⟩
  rw [hdiff_eq, hpart, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  have hsumU : ∑ j ∈ U.filter (fun j => m ≤ j.1 ∧ j.1 < J),
      (expectedReward I.μ I.φ I.θ_star (stf.stageStartTheta j) -
        expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j)) ≤ p.ε / 10 := by
    calc _ ≤ ∑ _j ∈ U.filter (fun j => m ≤ j.1 ∧ j.1 < J), (p.ε / (10 * (p.M : ℝ))) :=
          Finset.sum_le_sum (fun j hj => goodEvent_drop_uninterrupted hm ω hgood
            (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
      _ = ((U.filter (fun j => m ≤ j.1 ∧ j.1 < J)).card : ℝ) * (p.ε / (10 * (p.M : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.M : ℝ) * (p.ε / (10 * (p.M : ℝ))) := by
          have hle : ((U.filter (fun j => m ≤ j.1 ∧ j.1 < J)).card : ℝ) ≤ (p.M : ℝ) := by
            exact_mod_cast (Finset.card_filter_le U _).trans hU_card.le
          exact mul_le_mul_of_nonneg_right hle (by have := p.hε0; have := p.pos_M; positivity)
      _ = p.ε / 10 := by field_simp [p.pos_M.ne']
  have hsumI : ∑ j ∈ Iset.filter (fun j => m ≤ j.1 ∧ j.1 < J),
      (expectedReward I.μ I.φ I.θ_star (stf.stageStartTheta j) -
        expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j)) ≤ p.ε / 10 := by
    calc _ ≤ ∑ _j ∈ Iset.filter (fun j => m ≤ j.1 ∧ j.1 < J), (p.ε / (10 * (p.d : ℝ))) :=
          Finset.sum_le_sum (fun j hj => goodEvent_drop_interrupted hm hinvf
            (hI_lt j (Finset.mem_filter.mp hj).1))
      _ = ((Iset.filter (fun j => m ≤ j.1 ∧ j.1 < J)).card : ℝ) * (p.ε / (10 * (p.d : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p.d : ℝ) * (p.ε / (10 * (p.d : ℝ))) := by
          have hle : ((Iset.filter (fun j => m ≤ j.1 ∧ j.1 < J)).card : ℝ) ≤ (p.d : ℝ) := by
            exact_mod_cast (Finset.card_filter_le Iset _).trans hI_card
          exact mul_le_mul_of_nonneg_right hle (by have := p.hε0; have := p.pos_d; positivity)
      _ = p.ε / 10 := by field_simp [p.pos_d.ne']
  linarith [p.hε0]

-- Section 14: Theorem 1 — Main Theorem & d = 0 Remark

theorem goodEvent_final_suboptimality {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    {p : SPMSCAInput} {I : BanditInstance X Y p.d} (hm : MatchesInput p I)
    (ω : TrajSpace X Y p) (hgood : ω ∈ GoodEvent p I) :
    JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (finalState p I ω).θ ≤ p.ε := by
  set stf := finalState p I ω
  set U := Finset.univ.filter (fun j : Fin p.numStages => stf.stageUninterrupted j = true)
  have hinvf : StateInvariant p I p.numBlocks stf := stateInvariant_runHist hm p.numBlocks le_rfl ω
  have hterm := stateInvariant_terminal hinvf
  have hU_card : U.card = p.M := hterm.2.2.2.2.2.2.1
  have havg := goodEvent_avg_regret hm ω hgood
  have hmono : ∀ j ∈ U,
      expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j) -
        expectedReward I.μ I.φ I.θ_star stf.θ ≤ p.ε / 4 := by
    intro j hj
    have hjlt : j.1 < stf.stagesDone := by
      by_contra hge; push_neg at hge
      have hfl := (hinvf.hflags_not_done j hge).1
      rw [(Finset.mem_filter.mp hj).2] at hfl; exact Bool.false_ne_true hfl.symm
    have h := goodEvent_last_iterate_monotonicity hm ω hgood (j.1 + 1) hjlt
    rwa [stageTheta_end hjlt] at h
  have hsum_le : ∑ j ∈ U, (JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star stf.θ) ≤
      ∑ j ∈ U, ((JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j)) + p.ε / 4) :=
    Finset.sum_le_sum (fun j hj => by linarith [hmono j hj])
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, hU_card, nsmul_eq_mul, nsmul_eq_mul] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr p.pos_M.le)
  have hlhs : (p.M : ℝ)⁻¹ * ((p.M : ℝ) * (JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star stf.θ)) =
      JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star stf.θ := by
    field_simp [p.pos_M.ne']
  have hrhs : (p.M : ℝ)⁻¹ * ((∑ j ∈ U, (JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j))) +
      (p.M : ℝ) * (p.ε / 4)) =
      (p.M : ℝ)⁻¹ * (∑ j ∈ U, (JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j))) + p.ε / 4 := by
    field_simp [p.pos_M.ne']
  linarith [p.hε0]

-- Main Theorem (Theorem 1):
-- For any bandit instance matching (C₀, d ≥ 1, B_φ, B_star, ε, δ), SPMSCA:
-- (1) executes strictly valid clipped raw-reward subgradient ascent at every active round
--     of every trajectory ω (both freeze-test and update rounds, with w = 1, K = 1, τ_- = τ_+ = 1/2, η_t > 0),
-- (2) obeys deterministic worst-case step and sample budgets bounded by explicit polynomials in
--     (C₀, d, 1 + B_φ, 1 + B_star, 1/ε, log(1/δ)) with zero dependence on |Y|, |X|, or ‖θ₀‖, and
-- (3) achieves J⋆ - J(π_T) ≤ ε with probability ≥ 1 - δ on the canonical Markov trajectory space.
theorem mainTheorem_spmsca {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (p : SPMSCAInput) (I : BanditInstance X Y p.d) (hm : MatchesInput p I) :
    (∀ (ω : TrajSpace X Y p) (n : ℕ) (hn : n < p.numBlocks),
      let st_pre := runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)
      let st_mid := runMid p I n hn (projTest p n hn ω)
      let st₁ := runHist p I (n + 1) hn (projHist p (n + 1) hn ω)
      (st_pre.stageActive = true →
        ValidClippedStep I.φ st_pre.θ st_mid.θ
          (attachRewBatch I (blockBatch p n hn ω)) (1 / 2) (1 / 2) p.ηTiny) ∧
      (st_mid.stageActive = true →
        ValidClippedStep I.φ st_mid.θ st₁.θ
          (fun _ : Fin 1 => attachRewPair I (blockSample p n hn ω)) (1 / 2) (1 / 2)
          (SPMSCAState.updateStepSize p I.φ st_mid (attachRewPair I (blockSample p n hn ω))))) ∧
    (∀ ω : TrajSpace X Y p,
      ((finalState p I ω).totalSteps : ℝ) ≤
        (10 : ℝ) ^ 21 * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * (1 + p.B_φ) ^ 6 * (1 + p.B_star) ^ 6 *
          p.ε⁻¹ ^ 14 * (1 + Real.log p.δ⁻¹) ∧
      ((finalState p I ω).totalSamples : ℝ) ≤
        (10 : ℝ) ^ 39 * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * (1 + p.B_φ) ^ 11 * (1 + p.B_star) ^ 11 *
          p.ε⁻¹ ^ 26 * (1 + Real.log p.δ⁻¹) ^ 2) ∧
    ENNReal.ofReal (1 - p.δ) ≤
      trajProb p I {ω | JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (finalState p I ω).θ ≤ p.ε} := by
  refine ⟨?_, ?_, ?_⟩
  · intro ω n hn
    dsimp only
    constructor
    · intro hact_pre
      rw [runMid_projTest_eq]
      exact SPMSCAState.freezeStep_validClippedStep p I.φ (blockStage p n hn) (blockIdx p n)
        (runHist p I n (Nat.le_of_lt hn) (projHist p n (Nat.le_of_lt hn) ω))
        (attachRewBatch I (blockBatch p n hn ω)) hact_pre
    · intro hact_mid
      rw [runHist_succ_projHist_eq]
      exact SPMSCAState.updateStep_validClippedStep p I.φ (blockStage p n hn) (blockIdx p n)
        (runMid p I n hn (projTest p n hn ω))
        (attachRewPair I (blockSample p n hn ω)) hact_mid
  · intro ω
    have hterm := stateInvariant_terminal (stateInvariant_runHist hm p.numBlocks le_rfl ω)
    have hpoly := p.budget_poly_bounds
    have hsteps_nat : ((finalState p I ω).totalSteps : ℝ) ≤ ((2 * p.numStages * p.BMax : ℕ) : ℝ) := by
      exact_mod_cast hterm.2.2.2.2.1
    have hsamples_nat : ((finalState p I ω).totalSamples : ℝ) ≤
        ((p.numStages * p.BMax * (p.LTest + 1) : ℕ) : ℝ) := by
      exact_mod_cast hterm.2.2.2.2.2.1
    have h1 := hsteps_nat.trans hpoly.1
    have h2 := hsamples_nat.trans hpoly.2
    simp only [zpow_neg, zpow_ofNat, ← inv_pow, one_div] at h1 h2
    exact ⟨h1, h2⟩
  · have hgood_prob := prob_GoodEvent_ge hm
    have hsub : GoodEvent p I ⊆
        {ω | JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (finalState p I ω).θ ≤ p.ε} :=
      fun ω hgood => goodEvent_final_suboptimality hm ω hgood
    have hδ_le : ENNReal.ofReal (1 - p.δ) ≤ ENNReal.ofReal (1 - p.δ / 2) :=
      ENNReal.ofReal_le_ofReal (by linarith [p.hδ0])
    exact hδ_le.trans (hgood_prob.trans (measure_mono hsub))

-- Degenerate dimension remark (d = 0): zero steps, zero samples, exact zero suboptimality
theorem mainTheorem_d_zero {X Y : Type*} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
    (I : BanditInstance X Y 0) (ε : ℝ) (hε : 0 < ε) :
    (∀ x y, reward I.φ I.θ_star x y = 0) ∧
    JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star I.θ₀ = 0 ∧
    JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star I.θ₀ ≤ ε := by
  have hrew0 : ∀ x y, reward I.φ I.θ_star x y = 0 := fun x y => by
    unfold reward
    have hθ0 : I.θ_star = 0 := Subsingleton.elim _ _
    rw [hθ0, inner_zero_right]
  have hJ0 : JStar I.μ I.φ I.θ_star = 0 := by
    unfold JStar
    have hr0 : ∀ x, rStar I.φ I.θ_star x = 0 := fun x => by
      unfold rStar
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ (fun y _ => (hrew0 x y).le)
      · obtain ⟨y₀⟩ := ‹Nonempty Y›
        exact le_trans (hrew0 x y₀).ge (Finset.le_sup' (fun y => reward I.φ I.θ_star x y) (Finset.mem_univ y₀))
    simp_rw [hr0, integral_zero]
  have hE0 : expectedReward I.μ I.φ I.θ_star I.θ₀ = 0 := by
    unfold expectedReward val
    simp_rw [hrew0, mul_zero, Finset.sum_const_zero, integral_zero]
  exact ⟨hrew0, by rw [hJ0, hE0, sub_self], by rw [hJ0, hE0, sub_self]; exact hε.le⟩

end

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Real Topology

namespace Certificate

noncomputable section

-- Target 1: Lemma 1 — Clipped raw-reward objective Fréchet gradient at w = 1 and softmax Lipschitz bounds
def clippedGradientAndSoftmaxLipschitz.{u, v} : Prop :=
  (∀ {X : Type u} {Y : Type v} [Fintype Y] [Nonempty Y] {d : ℕ}
      (φ : X → Y → Vec d) (θ_ref : Vec d) {τ_minus τ_plus : ℝ},
      0 < τ_minus → 0 < τ_plus → ∀ {m : ℕ} (batch : Fin m → X × Y × ℝ),
      HasFDerivAt (clippedBatchObj φ θ_ref τ_minus τ_plus batch)
        (innerSL ℝ (unclippedBatchGrad φ θ_ref batch)) θ_ref) ∧
  (∀ {X : Type u} {Y : Type v} [Fintype Y] [Nonempty Y] {d : ℕ}
      {φ : X → Y → Vec d} {B : ℝ},
      0 ≤ B → (∀ x y, ‖φ x y‖ ≤ B) → ∀ (θ_ref : Vec d) {m : ℕ} (batch : Fin m → X × Y × ℝ),
      (∀ i : Fin m, 0 ≤ (batch i).2.2 ∧ (batch i).2.2 ≤ 1) →
      ‖unclippedBatchGrad φ θ_ref batch‖ ≤ 2 * B) ∧
  (∀ {X : Type u} {Y : Type v} [Fintype Y] [Nonempty Y] {d : ℕ}
      {φ : X → Y → Vec d} {B : ℝ},
      (∀ x y, ‖φ x y‖ ≤ B) → ∀ (u v : Vec d) (x : X) (y : Y),
      |Real.log (softmaxPolicy φ v x y / softmaxPolicy φ u x y)| ≤ 2 * B * ‖v - u‖) ∧
  (∀ {X : Type u} {Y : Type v} [Fintype Y] [Nonempty Y] {d : ℕ}
      {φ : X → Y → Vec d} {B : ℝ},
      (∀ x y, ‖φ x y‖ ≤ B) → ∀ (u v : Vec d) (x : X),
      ∑ y : Y, |softmaxPolicy φ v x y - softmaxPolicy φ u x y| ≤ 2 * B * ‖v - u‖) ∧
  (∀ {X : Type u} {Y : Type v} [Fintype Y] [Nonempty Y] {d : ℕ}
      {φ : X → Y → Vec d} {B : ℝ},
      0 ≤ B → (∀ x y, ‖φ x y‖ ≤ B) → ∀ (u v : Vec d) (x : X),
      ‖meanFeature φ v x - meanFeature φ u x‖ ≤ 2 * B ^ 2 * ‖v - u‖) ∧
  (∀ {X : Type u} {Y : Type v} [Fintype Y] [Nonempty Y] {d : ℕ}
      {φ : X → Y → Vec d} {θ_star : Vec d} {B : ℝ},
      (∀ x y, ‖φ x y‖ ≤ B) →
      (∀ x y, 0 ≤ reward φ θ_star x y ∧ reward φ θ_star x y ≤ 1) →
      ∀ (u v : Vec d) (x : X),
      |val φ θ_star v x - val φ θ_star u x| ≤ 2 * B * ‖v - u‖)

theorem checkedClippedGradientAndSoftmaxLipschitz.{u, v} :
    clippedGradientAndSoftmaxLipschitz.{u, v} :=
  ⟨fun φ θ_ref _ _ hτm hτp _ batch => hasFDerivAt_clippedBatchObj φ θ_ref hτm hτp batch,
   fun hB hφ θ_ref _ batch hr => norm_unclippedBatchGrad_le hB hφ θ_ref batch hr,
   fun hφ u v x y => abs_log_softmax_ratio_le hφ u v x y,
   fun hφ u v x => softmax_l1_dist_le hφ u v x,
   fun hB hφ u v x => norm_meanFeature_sub_le hB hφ u v x,
   fun hφ hr u v x => abs_val_sub_le hφ hr u v x⟩

-- Target 2: Lemmas 2 & 3 — Exact zero-oracle Gram-determinant subspace tracking and softmax mirror identity
def subspaceTrackingAndMirrorIdentity.{u, v} : Prop :=
  (∀ {d : ℕ} (θ_star : Vec d), (SubspaceState.empty d).Valid θ_star) ∧
  (∀ {d : ℕ} {θ_star : Vec d} {st : SubspaceState d},
      st.Valid θ_star →
      st.thetaHat = st.span.starProjection θ_star ∧
      ‖st.thetaHat‖ ≤ ‖θ_star‖ ∧
      ‖st.thetaHat - θ_star‖ ≤ ‖θ_star‖ ∧
      (∀ v : Vec d, st.notInSpan v = true ↔ v ∉ st.span) ∧
      (∀ v : Vec d, v ∈ st.span → inner ℝ v st.thetaHat = inner ℝ v θ_star) ∧
      (∀ {B_φ B_star : ℝ}, ‖θ_star‖ ≤ B_star → ∀ {v : Vec d}, ‖v‖ ≤ B_φ →
        |inner ℝ v (st.thetaHat - θ_star)| ≤ B_φ * B_star)) ∧
  (∀ {d : ℕ} {θ_star : Vec d} {st : SubspaceState d},
      st.Valid θ_star → ∀ (v : Vec d),
      let st' := st.extend v (inner ℝ v θ_star)
      st'.Valid θ_star ∧
      st.span ≤ st'.span ∧
      (st.notInSpan v = true → st'.k.1 = st.k.1 + 1) ∧
      (st.notInSpan v = false → st' = st)) ∧
  (∀ {d L : ℕ} {θ_star : Vec d} {st : SubspaceState d},
      st.Valid θ_star → ∀ (batch : Fin L → Vec d × ℝ),
      (∀ i : Fin L, (batch i).2 = inner ℝ (batch i).1 θ_star) →
      let res := st.extendBatch batch
      res.1.Valid θ_star ∧
      st.span ≤ res.1.span ∧
      st.k.1 ≤ res.1.k.1 ∧
      (res.2 = true ↔ ∃ i : Fin L, (batch i).1 ∉ st.span) ∧
      (res.2 = true → st.k.1 < res.1.k.1)) ∧
  (∀ {X : Type u} {Y : Type v} [Fintype Y] [Nonempty Y] {d : ℕ}
      (φ : X → Y → Vec d) (θ θ' v : Vec d) (ΔΛ : ℝ) (x : X) (y : Y),
      0 ≤ klDiv φ θ θ' x ∧
      inner ℝ (φ x y - meanFeature φ θ x) (θ' + ΔΛ • v - θ) =
        ΔΛ * (inner ℝ (φ x y) v - inner ℝ (meanFeature φ θ x) v) +
          klDiv φ θ θ' x - Real.log (softmaxPolicy φ θ x y / softmaxPolicy φ θ' x y))

theorem checkedSubspaceTrackingAndMirrorIdentity.{u, v} :
    subspaceTrackingAndMirrorIdentity.{u, v} :=
  ⟨fun θ_star => SubspaceState.valid_empty θ_star,
   fun hval =>
     ⟨SubspaceState.thetaHat_eq_starProjection hval,
      SubspaceState.norm_thetaHat_le hval,
      SubspaceState.norm_thetaHat_sub_le hval,
      fun v => SubspaceState.notInSpan_eq_true_iff hval v,
      fun _ hv => SubspaceState.inner_thetaHat_eq_inner_star hval hv,
      fun hθ _ hv => SubspaceState.abs_inner_thetaHat_sub_le hval hθ hv⟩,
   fun hval v => SubspaceState.extend_spec hval v,
   fun hval batch hr => SubspaceState.extendBatch_spec hval batch hr,
   fun φ θ θ' v ΔΛ x y => ⟨klDiv_nonneg φ θ θ' x, softmax_mirror_identity φ θ θ' v ΔΛ x y⟩⟩

-- Target 3: Lemma 4 — Potential descent, tiny-step drift stability, clipped-step legality, and deterministic budgets
def potentialDescentAndStability.{u, v} : Prop :=
  (∀ (p : SPMSCAInput) {θ_target θ g : Vec p.d},
      potential θ_target θ ≤ p.R₀ ^ 2 → ‖g‖ ≤ 2 * p.Bφ' →
      potential θ_target (θ + p.ηTiny • g) ≤ potential θ_target θ + p.εTiny) ∧
  (∀ (p : SPMSCAInput) {X : Type u} {Y : Type v} [Fintype Y] [Nonempty Y]
      {φ : X → Y → Vec p.d}, (∀ x y, ‖φ x y‖ ≤ p.Bφ') →
      ∀ {θ_target θ : Vec p.d} {x : X} {y : Y} {r : ℝ},
      p.rMin ≤ r → 0 < sTilde φ θ_target θ x y →
      let ψ := φ x y - meanFeature φ θ x
      let η := sTilde φ θ_target θ x y / (4 * p.Bφ' ^ 2 * r)
      potential θ_target (θ + η • (r • ψ)) ≤
        potential θ_target θ - hDropVal p.rMin p.Bφ' r (sTilde φ θ_target θ x y)) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ∀ {n : ℕ} (hn : n < p.numBlocks) {st₀ : SPMSCAState p},
      StateInvariant p I n st₀ →
      ∀ (batch : Fin p.LTest → X × Y × ℝ),
      (∀ i : Fin p.LTest, (batch i).2.2 = reward I.φ I.θ_star (batch i).1 (batch i).2.1) →
      ∀ (sample : X × Y × ℝ),
      sample.2.2 = reward I.φ I.θ_star sample.1 sample.2.1 →
      (SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀ batch).stageActive = true →
      (SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀ batch).subspace_stage.notInSpan
        (I.φ sample.1 sample.2.1) = false →
      let st_pre := SPMSCAState.startStageIfNeeded p (blockStage p n hn) (blockIdx p n) st₀
      let st_mid := SPMSCAState.freezeStep p I.φ (blockStage p n hn) (blockIdx p n) st₀ batch
      let st_post := SPMSCAState.updateStep p I.φ (blockStage p n hn) (blockIdx p n) st_mid sample
      let Y_b := hDrop p I.φ I.θ_star st_pre.θ_target st_mid.θ sample.1 sample.2.1
      st_mid.θ_target = st_pre.θ_target ∧
      st_post.θ_target = st_pre.θ_target ∧
      potential st_pre.θ_target st_post.θ ≤ potential st_pre.θ_target st_mid.θ - Y_b + p.εTiny ∧
      potential st_pre.θ_target st_post.θ ≤ potential st_pre.θ_target st_pre.θ - Y_b + 2 * p.εTiny) ∧
  (∀ (p : SPMSCAInput),
      ((2 * p.numStages * p.BMax : ℕ) : ℝ) ≤
        (10 : ℝ) ^ 21 * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * (1 + p.B_φ) ^ 6 * (1 + p.B_star) ^ 6 *
          p.ε ^ (-14 : ℤ) * (1 + Real.log (1 / p.δ)) ∧
      ((p.numStages * p.BMax * (p.LTest + 1) : ℕ) : ℝ) ≤
        (10 : ℝ) ^ 39 * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * (1 + p.B_φ) ^ 11 * (1 + p.B_star) ^ 11 *
          p.ε ^ (-26 : ℤ) * (1 + Real.log (1 / p.δ)) ^ 2)

theorem checkedPotentialDescentAndStability.{u, v} :
    potentialDescentAndStability.{u, v} :=
  ⟨fun p _ _ _ hΦ hg => potential_tiny_step_le p hΦ hg,
   fun p _ _ _ _ _ hφ _ _ _ _ _ hr hs => potential_active_step_le p hφ hr hs,
   fun hm _ hn _ hinv batch hbatch sample hsample hact hnot =>
     block_potential_descent hm hn hinv batch hbatch sample hsample hact hnot,
   fun p => p.budget_poly_bounds⟩

-- Target 4: Lemma 5 — Canonical Markov-kernel trajectory space, nested filtration, and high-probability GoodEvent
def markovTrajectoryAndConcentration.{u, v} : Prop :=
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ) (hn : n < p.numBlocks),
      filtG (X := X) (Y := Y) p n (Nat.le_of_lt hn) ≤ filtH p n hn ∧
      filtH (X := X) (Y := Y) p n hn ≤ filtG p (n + 1) hn) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] (p : SPMSCAInput) (n : ℕ) (hn : n ≤ p.numBlocks),
      filtG (X := X) (Y := Y) p n hn ≤ (inferInstance : MeasurableSpace (TrajSpace X Y p))) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ENNReal.ofReal (1 - p.δ / 2) ≤ trajProb p I (GoodEvent p I)) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ∀ (ω : TrajSpace X Y p), ω ∈ GoodEvent p I →
      ∀ (j : Fin p.numStages), (finalState p I ω).stageUninterrupted j = true →
      let stf := finalState p I ω
      let θ_tgt := stf.stageStartTheta j + p.ΔΛ • (stf.stageSubspace j).thetaHat
      let θ_acc := stf.stageAcceptPreTheta j
      stf.stageAcceptedFlag j = true ∧
      EDrop p I.μ I.φ I.θ_star θ_tgt θ_acc ≤ p.τStop ∧
      probOutsideSpan I.μ I.φ θ_acc (stf.stageSubspace j) ≤ p.γVer ∧
      ‖stf.stageEndTheta j - θ_acc‖ ≤ 2 * p.Bφ' * p.ηTiny)

theorem checkedMarkovTrajectoryAndConcentration.{u, v} :
    markovTrajectoryAndConcentration.{u, v} :=
  ⟨fun p n hn => ⟨filtG_le_filtH p n hn, filtH_le_filtG_succ p n hn⟩,
   fun p n hn => filtG_le_ambient p n hn,
   fun hm => prob_GoodEvent_ge hm,
   fun hm ω hgood j hu => goodEvent_accept_guarantees hm ω hgood j hu⟩

-- Target 5: Lemma 6 — Uniform coverage preservation and |Y|-free average regret on GoodEvent
def coverageAndAverageRegret.{u, v} : Prop :=
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ∀ (ω : TrajSpace X Y p), ω ∈ GoodEvent p I →
      ∀ {j : Fin p.numStages}, (finalState p I ω).stageUninterrupted j = true →
      ∀ (x : X) (y : Y), stageGoodBefore p I (finalState p I ω) j x y →
      softmaxPolicy I.φ I.θ₀ x y ≤
        Real.exp (1 / 2) * softmaxPolicy I.φ ((finalState p I ω).stageAcceptPreTheta j) x y) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ∀ (ω : TrajSpace X Y p), ω ∈ GoodEvent p I →
      P0Prob I (fun x y => p.rMin ≤ rStar I.φ I.θ_star x ∧ ¬ stageGoodAll p I (finalState p I ω) x y) ≤
        p.ε / 10) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ∀ (ω : TrajSpace X Y p), ω ∈ GoodEvent p I →
      let stf := finalState p I ω
      let U := Finset.univ.filter (fun j : Fin p.numStages => stf.stageUninterrupted j = true)
      (p.M : ℝ)⁻¹ * ∑ j ∈ U,
        (JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta j)) ≤
        p.ε / 2)

theorem checkedCoverageAndAverageRegret.{u, v} :
    coverageAndAverageRegret.{u, v} :=
  ⟨fun hm ω hgood _ hj x y hG => goodEvent_cov_before hm ω hgood hj x y hG,
   fun hm ω hgood => goodEvent_P0Prob_bad_all hm ω hgood,
   fun hm ω hgood => goodEvent_avg_regret hm ω hgood⟩

-- Target 6: Lemma 7 — Approximate per-stage value monotonicity and last-iterate guarantee
def lastIterateMonotonicity.{u, v} : Prop :=
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ∀ {stf : SPMSCAState p}, StateInvariant p I p.numBlocks stf →
      ∀ {k : Fin p.numStages}, k.1 < stf.stagesDone →
      expectedReward I.μ I.φ I.θ_star (stf.stageStartTheta k) -
        expectedReward I.μ I.φ I.θ_star (stf.stageEndTheta k) ≤ p.ε / (10 * (p.d : ℝ))) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ∀ (ω : TrajSpace X Y p), ω ∈ GoodEvent p I →
      ∀ {k : Fin p.numStages}, (finalState p I ω).stageUninterrupted k = true →
      expectedReward I.μ I.φ I.θ_star ((finalState p I ω).stageStartTheta k) -
        expectedReward I.μ I.φ I.θ_star ((finalState p I ω).stageEndTheta k) ≤ p.ε / (10 * (p.M : ℝ))) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      {p : SPMSCAInput} {I : BanditInstance X Y p.d}, MatchesInput p I →
      ∀ (ω : TrajSpace X Y p), ω ∈ GoodEvent p I →
      ∀ (m : ℕ), m ≤ (finalState p I ω).stagesDone →
      expectedReward I.μ I.φ I.θ_star (stageTheta (finalState p I ω) I.θ₀ m) -
        expectedReward I.μ I.φ I.θ_star (finalState p I ω).θ ≤ p.ε / 4)

theorem checkedLastIterateMonotonicity.{u, v} :
    lastIterateMonotonicity.{u, v} :=
  ⟨fun hm _ hinv _ hk => goodEvent_drop_interrupted hm hinv hk,
   fun hm ω hgood _ hk => goodEvent_drop_uninterrupted hm ω hgood hk,
   fun hm ω hgood m hm_le => goodEvent_last_iterate_monotonicity hm ω hgood m hm_le⟩

-- Target 7: Theorem 1 + d = 0 Remark — Complete SPMSCA efficiency certificate for FRL-145
def mainTheorem.{u, v} : Prop :=
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      (p : SPMSCAInput) (I : BanditInstance X Y p.d), MatchesInput p I →
      (∀ (ω : TrajSpace X Y p) (n : ℕ) (hn : n < p.numBlocks),
        let st_pre := runPre p I n hn (projHist p n (Nat.le_of_lt hn) ω)
        let st_mid := runMid p I n hn (projTest p n hn ω)
        let st₁ := runHist p I (n + 1) hn (projHist p (n + 1) hn ω)
        (st_pre.stageActive = true →
          ValidClippedStep I.φ st_pre.θ st_mid.θ
            (attachRewBatch I (blockBatch p n hn ω)) (1 / 2) (1 / 2) p.ηTiny) ∧
        (st_mid.stageActive = true →
          ValidClippedStep I.φ st_mid.θ st₁.θ
            (fun _ : Fin 1 => attachRewPair I (blockSample p n hn ω)) (1 / 2) (1 / 2)
            (SPMSCAState.updateStepSize p I.φ st_mid (attachRewPair I (blockSample p n hn ω))))) ∧
      (∀ ω : TrajSpace X Y p,
        ((finalState p I ω).totalSteps : ℝ) ≤
          (10 : ℝ) ^ 21 * p.C₀ ^ 7 * (p.d : ℝ) ^ 4 * (1 + p.B_φ) ^ 6 * (1 + p.B_star) ^ 6 *
            p.ε⁻¹ ^ 14 * (1 + Real.log p.δ⁻¹) ∧
        ((finalState p I ω).totalSamples : ℝ) ≤
          (10 : ℝ) ^ 39 * p.C₀ ^ 13 * (p.d : ℝ) ^ 7 * (1 + p.B_φ) ^ 11 * (1 + p.B_star) ^ 11 *
            p.ε⁻¹ ^ 26 * (1 + Real.log p.δ⁻¹) ^ 2) ∧
      ENNReal.ofReal (1 - p.δ) ≤
        trajProb p I {ω | JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star (finalState p I ω).θ ≤ p.ε}) ∧
  (∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [Fintype Y] [Nonempty Y]
      (I : BanditInstance X Y 0) (ε : ℝ), 0 < ε →
      (∀ x y, reward I.φ I.θ_star x y = 0) ∧
      JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star I.θ₀ = 0 ∧
      JStar I.μ I.φ I.θ_star - expectedReward I.μ I.φ I.θ_star I.θ₀ ≤ ε)

theorem checkedMainTheorem.{u, v} : mainTheorem.{u, v} :=
  ⟨fun p I hm => mainTheorem_spmsca p I hm,
   fun I ε hε => mainTheorem_d_zero I ε hε⟩

end

end Certificate

end FrontierRL.ClippedFineTuning145

-- Public target comparisons and axiom reports.
example : FrontierRL.ClippedFineTuning145.Certificate.clippedGradientAndSoftmaxLipschitz := FrontierRL.ClippedFineTuning145.Certificate.checkedClippedGradientAndSoftmaxLipschitz
#print axioms FrontierRL.ClippedFineTuning145.Certificate.checkedClippedGradientAndSoftmaxLipschitz
example : FrontierRL.ClippedFineTuning145.Certificate.subspaceTrackingAndMirrorIdentity := FrontierRL.ClippedFineTuning145.Certificate.checkedSubspaceTrackingAndMirrorIdentity
#print axioms FrontierRL.ClippedFineTuning145.Certificate.checkedSubspaceTrackingAndMirrorIdentity
example : FrontierRL.ClippedFineTuning145.Certificate.potentialDescentAndStability := FrontierRL.ClippedFineTuning145.Certificate.checkedPotentialDescentAndStability
#print axioms FrontierRL.ClippedFineTuning145.Certificate.checkedPotentialDescentAndStability
example : FrontierRL.ClippedFineTuning145.Certificate.markovTrajectoryAndConcentration := FrontierRL.ClippedFineTuning145.Certificate.checkedMarkovTrajectoryAndConcentration
#print axioms FrontierRL.ClippedFineTuning145.Certificate.checkedMarkovTrajectoryAndConcentration
example : FrontierRL.ClippedFineTuning145.Certificate.coverageAndAverageRegret := FrontierRL.ClippedFineTuning145.Certificate.checkedCoverageAndAverageRegret
#print axioms FrontierRL.ClippedFineTuning145.Certificate.checkedCoverageAndAverageRegret
example : FrontierRL.ClippedFineTuning145.Certificate.lastIterateMonotonicity := FrontierRL.ClippedFineTuning145.Certificate.checkedLastIterateMonotonicity
#print axioms FrontierRL.ClippedFineTuning145.Certificate.checkedLastIterateMonotonicity
example : FrontierRL.ClippedFineTuning145.Certificate.mainTheorem := FrontierRL.ClippedFineTuning145.Certificate.checkedMainTheorem
#print axioms FrontierRL.ClippedFineTuning145.Certificate.checkedMainTheorem

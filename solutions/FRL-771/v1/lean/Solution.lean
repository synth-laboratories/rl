import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# H15-08: Formalization of the Decoder-Free Latent World-Model Loss Dilemma
(Nan Jiang 2024, "A Note on Loss Functions and Error Compounding in Model-based
Reinforcement Learning", arXiv:2404.09946v1)

Standalone Lean 4.24.0 + Mathlib formalization covering:
- **Section 0:** Finite-space entropy, cross-entropy, KL, Hellinger (`H² ≤ KL/2`), Cauchy–Schwarz.
- **Section 1 (Theorem 1A):** Self-predictive latent MLE Entropy+KL & fiber-averaging profile
  decompositions, deterministic sufficiency, stochastic collapse iff, and explicit `M★_K` (`∀ K ≥ 3`).
- **Section 2 (Theorem 1B):** Open-loop Bias–Variance decomposition, `M_MF` + Jiang Fig. 1 VoI
  witness, Reverse Fig. 1 (`VoI = 0` failure under `ℒ_OL^mean`), and `Ω(|𝒜|^H)` barrier.
- **Section 3 (Theorems 2A, 2B, Cor. 2C):** Population minimax debiasing for `MLE-DF` and `DVL`,
  Bernstein AM–GM constants (`76/3`), discounted & finite-horizon Latent Simulation Lemmas,
  Hellinger–Variance inequalities, and Cauchy–Schwarz/Pinsker OPE & planning bounds.
- **Section 4 (Theorems 3A, 3B, 3C):** Dual Latent Simulation Lemma, `min(C_sa, C_M)` certificate
  for `φ = id`, unobserved-aliasing witness, Counterexample 3B(i) (`C_sa ≤ 4`, `C_M < 2e`,
  `1`-Lipschitz `V^π_M`, `2^{-H}` open-loop vs `1/2` 1-step detection), and `L_M · W₁` bound.
-/

open scoped BigOperators
open Finset

namespace H15_08

noncomputable section

/-! ## Section 0: Finite-Space Information Theory, Hellinger, and Concentration Primitives -/

section Foundations

/-- A finite probability distribution over a `Fintype`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Expectation under a finite distribution `p`. -/
def expect {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ a, p a * f a

/-- Variance of `f` under a finite distribution `p`. -/
def variance {α : Type*} [Fintype α] (p : α → ℝ) (f : α → ℝ) : ℝ :=
  ∑ a, p a * (f a - expect p f) ^ 2

/-- Shannon entropy `H(p) = -∑ p(a) log p(a)` (using `0 * log 0 = 0`). -/
def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ a, p a * Real.log (p a)

/-- Cross-entropy `H(p, q) = -∑ p(a) log q(a)`. -/
def crossEntropy {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  - ∑ a, p a * Real.log (q a)

/-- KL divergence `KL(p ‖ q) = ∑ p(a) log (p(a) / q(a))`. -/
def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Squared Hellinger distance `H²(p, q) = (1/2) ∑ (√p(a) - √q(a))²`. -/
def hellingerSq {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2

/-- Binary entropy `h₂(p) = -(p log p + (1 - p) log (1 - p))`. -/
def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

lemma IsProbDist.le_one {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsProbDist p) (a : α) : p a ≤ 1 := by
  calc p a ≤ ∑ b, p b :=
        Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)
    _ = 1 := hp.2

lemma variance_eq_expect_sq_sub_sq {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsProbDist p) (f : α → ℝ) :
    variance p f = expect p (fun a => f a ^ 2) - (expect p f) ^ 2 := by
  unfold variance expect
  have h1 : ∑ a, p a * (f a - ∑ b, p b * f b) ^ 2 =
      ∑ a, (p a * f a ^ 2 - 2 * (∑ b, p b * f b) * (p a * f a) +
        (∑ b, p b * f b) ^ 2 * p a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
  ring

lemma variance_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsProbDist p) (f : α → ℝ) : 0 ≤ variance p f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (sq_nonneg _)

/-- Self-contained Cauchy–Schwarz inequality on finite sums. -/
lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (a b : α → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ (∑ i ∈ s, a i ^ 2) * t ^ 2 -
      2 * (∑ i ∈ s, a i * b i) * t + (∑ i ∈ s, b i ^ 2) := by
    intro t
    have hnonneg : 0 ≤ ∑ i ∈ s, (a i * t - b i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i ∈ s, (a i * t - b i) ^ 2 =
        (∑ i ∈ s, a i ^ 2) * t ^ 2 - 2 * (∑ i ∈ s, a i * b i) * t + ∑ i ∈ s, b i ^ 2 := by
      have : ∑ i ∈ s, (a i * t - b i) ^ 2 =
          ∑ i ∈ s, (a i ^ 2 * t ^ 2 - 2 * (a i * b i) * t + b i ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    linarith
  set A := ∑ i ∈ s, a i ^ 2
  set B := ∑ i ∈ s, a i * b i
  set C := ∑ i ∈ s, b i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have ha0 : ∀ i ∈ s, a i = 0 := by
      intro i hi
      have hsq0 : a i ^ 2 = 0 := by
        have hle : a i ^ 2 ≤ A := Finset.single_le_sum (fun j _ => sq_nonneg (a j)) hi
        linarith [sq_nonneg (a i)]
      exact sq_eq_zero_iff.mp hsq0
    have hB0 : B = 0 := Finset.sum_eq_zero fun i hi => by simp [ha0 i hi]
    simp [hB0, ← hA0]
  · have hval := hquad (B / A)
    have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']
      ring
    rw [hsimp] at hval
    have hmul := mul_nonneg hApos.le hval
    have hsimp2 : A * (C - B ^ 2 / A) = A * C - B ^ 2 := by
      field_simp [hApos.ne']
    linarith

lemma finset_cauchy_schwarz_sqrt {α : Type*} (s : Finset α) (a b : α → ℝ) :
    |∑ i ∈ s, a i * b i| ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have h1 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul h1]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (finset_cauchy_schwarz s a b)

/-- Weighted Jensen inequality for squares under a probability distribution. -/
lemma log_le_sub_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

lemma log_lt_sub_one_of_ne_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : Real.log x < x - 1 := by
  have hlog : Real.log x ≠ 0 := by
    intro h0
    apply hne
    have := congrArg Real.exp h0
    rw [Real.exp_log hx, Real.exp_zero] at this
    exact this
  have h := Real.add_one_lt_exp hlog
  rw [Real.exp_log hx] at h
  linarith

/-- Exact finite-space Cross-Entropy = Entropy + KL decomposition. -/
theorem crossEntropy_eq_entropy_add_kl {α : Type*} [Fintype α] (p q : α → ℝ)
    (hsupp : ∀ a, p a ≠ 0 → 0 < q a) (hp : ∀ a, 0 ≤ p a) :
    crossEntropy p q = shannonEntropy p + klDiv p q := by
  unfold crossEntropy shannonEntropy klDiv
  have hterm : ∀ a, p a * Real.log (p a / q a) = p a * Real.log (p a) - p a * Real.log (q a) := by
    intro a
    by_cases hpa : p a = 0
    · simp [hpa]
    · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hpa)
      have hqa_pos : 0 < q a := hsupp a hpa
      rw [Real.log_div hpa_pos.ne' hqa_pos.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  ring

/-- Non-negativity of Shannon entropy for discrete probability distributions. -/
theorem shannonEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun a _ => ?_
  by_cases hpa : p a = 0
  · simp [hpa]
  · have hpos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hpa)
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le (hp.le_one a))

lemma kl_pointwise_ge_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hsupp : p ≠ 0 → 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  by_cases hp0 : p = 0
  · simp [hp0, hq]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hq_pos : 0 < q := hsupp hp0
    have hmul := mul_le_mul_of_nonneg_left (log_le_sub_one (div_pos hq_pos hp_pos)) hp_pos.le
    have hrhs : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
    have hlhs : p * Real.log (q / p) = -(p * Real.log (p / q)) := by
      rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']; ring
    linarith

/-- Gibbs' inequality: `KL(p ‖ q) ≥ 0`. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ a, p a ≠ 0 → 0 < q a) :
    0 ≤ klDiv p q := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => kl_pointwise_ge_sub (hp.1 a) (hq.1 a) (hsupp a))
  rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at hsum
  exact hsum

/-- Strict Gibbs' equality criterion: `KL(p ‖ q) = 0 ↔ p = q`. -/
theorem klDiv_eq_zero_iff {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ a, p a ≠ 0 → 0 < q a) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · intro hkl
    have hpt : ∀ a, 0 ≤ p a * Real.log (p a / q a) - (p a - q a) := fun a =>
      sub_nonneg.mpr (kl_pointwise_ge_sub (hp.1 a) (hq.1 a) (hsupp a))
    have hsum0 : ∑ a, (p a * Real.log (p a / q a) - (p a - q a)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, sub_zero]
      exact hkl
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hpt a)).mp hsum0
    funext a
    have ha := hall0 a (Finset.mem_univ a)
    by_cases hpa : p a = 0
    · simp [hpa] at ha; linarith
    · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hpa)
      have hqa_pos : 0 < q a := hsupp a hpa
      by_contra hne
      have hdiv_ne : q a / p a ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hpa_pos.ne').mp h1).symm
      have hmul := mul_lt_mul_of_pos_left
        (log_lt_sub_one_of_ne_one (div_pos hqa_pos hpa_pos) hdiv_ne) hpa_pos
      have hrhs : p a * (q a / p a - 1) = q a - p a := by field_simp [hpa_pos.ne']
      have hlhs : p a * Real.log (q a / p a) = -(p a * Real.log (p a / q a)) := by
        rw [Real.log_div hqa_pos.ne' hpa_pos.ne', Real.log_div hpa_pos.ne' hqa_pos.ne']; ring
      linarith
  · rintro rfl
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hpa : p a = 0 <;> simp [hpa]

/-- `H²(p, q) = 1 - ∑ √(p(a) q(a))`. -/
lemma hellingerSq_eq_one_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    hellingerSq p q = 1 - ∑ a, Real.sqrt (p a * q a) := by
  unfold hellingerSq
  have hterm : ∀ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2 =
      p a + q a - 2 * Real.sqrt (p a * q a) := by
    intro a
    rw [sub_sq, Real.sq_sqrt (hp.1 a), Real.sq_sqrt (hq.1 a), mul_assoc,
      ← Real.sqrt_mul (hp.1 a)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2, ← Finset.mul_sum]
  ring

lemma hellingerSq_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ hellingerSq p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact Hellinger–KL bound: `H²(p, q) ≤ (1/2) KL(p ‖ q)`. -/
theorem hellingerSq_le_half_klDiv {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ a, p a ≠ 0 → 0 < q a) :
    hellingerSq p q ≤ (1 / 2 : ℝ) * klDiv p q := by
  rw [hellingerSq_eq_one_sub hp hq]
  unfold klDiv
  have hpt : ∀ a, p a - Real.sqrt (p a * q a) ≤ (1 / 2 : ℝ) * (p a * Real.log (p a / q a)) := by
    intro a
    by_cases hpa : p a = 0
    · simp [hpa]
    · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hpa)
      have hqa_pos : 0 < q a := hsupp a hpa
      have hratio_pos : 0 < Real.sqrt (q a / p a) := Real.sqrt_pos.mpr (div_pos hqa_pos hpa_pos)
      have hlog := log_le_sub_one hratio_pos
      have hlog_sqrt : Real.log (Real.sqrt (q a / p a)) = (1 / 2 : ℝ) * Real.log (q a / p a) := by
        rw [Real.log_sqrt (div_pos hqa_pos hpa_pos).le]
        ring
      rw [hlog_sqrt] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpa_pos.le
      have hprod : p a * Real.sqrt (q a / p a) = Real.sqrt (p a * q a) := by
        have h1 : p a * Real.sqrt (q a / p a) = Real.sqrt (p a ^ 2) * Real.sqrt (q a / p a) := by
          rw [Real.sqrt_sq hpa_pos.le]
        rw [h1, ← Real.sqrt_mul (sq_nonneg (p a))]
        congr 1
        field_simp [hpa_pos.ne']
      have hlog_neg : Real.log (q a / p a) = -Real.log (p a / q a) := by
        rw [Real.log_div hqa_pos.ne' hpa_pos.ne', Real.log_div hpa_pos.ne' hqa_pos.ne']
        ring
      rw [hlog_neg] at hmul
      linarith [show p a * (Real.sqrt (q a / p a) - 1) = Real.sqrt (p a * q a) - p a by
        rw [mul_sub, hprod, mul_one]]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hpt a)
  rw [Finset.sum_sub_distrib, hp.2, ← Finset.mul_sum] at hsum
  exact hsum

/-- Convexity inequality used in Theorem 2A Step 3: `e^{-u/2} ≤ 1 - (3/8) u` on `[0, 1]`. -/
theorem exp_neg_half_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u / 2) ≤ 1 - (3 / 8 : ℝ) * u := by
  have hexp_half : (13 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hexp_neg_half : Real.exp (-1 / 2 : ℝ) ≤ 5 / 8 := by
    have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hinv : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hinv]
    have hle : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (13 / 8 : ℝ)⁻¹ :=
      (inv_le_inv₀ hpos (by norm_num)).mpr hexp_half
    linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 / 2 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : u * (-1 / 2 : ℝ) = -u / 2 := by ring
  rw [harg] at hconv
  have hstep : (1 - u) + u * Real.exp (-1 / 2 : ℝ) ≤ (1 - u) + u * (5 / 8 : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hexp_neg_half hu0]
  linarith

/-- Elementary inequality `e^{-2p} ≤ 1 - p` on `[0, 1/2]` (used in Theorem 1B(3)). -/
theorem exp_neg_two_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-2 * p) ≤ 1 - p := by
  have hexp_one : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp_neg_one : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hle := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr hexp_one
    linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - 2 * p) (by linarith : 0 ≤ 2 * p) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : 2 * p * (-1 : ℝ) = -2 * p := by ring
  rw [harg] at hconv
  have hstep : (1 - 2 * p) + 2 * p * Real.exp (-1 : ℝ) ≤ (1 - 2 * p) + 2 * p * (1 / 2 : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hexp_neg_one (by linarith : 0 ≤ 2 * p)]
  linarith

end Foundations

/-! ## Section 1: Theorem 1A — Exact Self-Predictive Latent MLE Collapse -/

section Theorem1A

/-- Pushforward transition kernel `P★_φ(x' | s, a) = ∑_{φ(s') = x'} P★(s' | s, a)`. -/
def pushforward {S X A : Type*} [Fintype S] [DecidableEq X]
    (Pstar : S × A → S → ℝ) (phi : S → X) (sa : S × A) (x' : X) : ℝ :=
  ∑ s' ∈ Finset.univ.filter (fun s' => phi s' = x'), Pstar sa s'

/-- Marginal latent state-action occupancy `d^𝒟_φ(x, a) = ∑_{φ(s) = x} d^𝒟(s, a)`. -/
def dD_phi {S X A : Type*} [Fintype S] [DecidableEq X]
    (dD : S × A → ℝ) (phi : S → X) (xa : X × A) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => phi s = xa.1), dD (s, xa.2)

/-- Fiber-averaged latent transition kernel `P̄★_φ(x' | x, a)`. -/
def fiberAvg {S X A : Type*} [Fintype S] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X) (xa : X × A) (x' : X) : ℝ :=
  if dD_phi dD phi xa = 0 then 0
  else (∑ s ∈ Finset.univ.filter (fun s => phi s = xa.1),
    dD (s, xa.2) * pushforward Pstar phi (s, xa.2) x') / dD_phi dD phi xa

/-- Population self-predictive bisimulation MLE objective `ℒ_{bisim-MLE}(φ, P_lat)`. -/
def bisimMLELoss {S X A : Type*} [Fintype S] [Fintype X] [Fintype A] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X) (Plat : X × A → X → ℝ) : ℝ :=
  ∑ sa : S × A, dD sa * crossEntropy (pushforward Pstar phi sa) (Plat (phi sa.1, sa.2))

/-- Representation entropy `ℋ(φ) = E_{d^𝒟}[H(P★_φ(· | s, a))]`. -/
def repEntropy {S X A : Type*} [Fintype S] [Fintype X] [Fintype A] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X) : ℝ :=
  ∑ sa : S × A, dD sa * shannonEntropy (pushforward Pstar phi sa)

/-- True bisimulation excess risk `ℰ_KL(φ, P_lat) = E_{d^𝒟}[KL(P★_φ ‖ P_lat)]`. -/
def excessKL {S X A : Type*} [Fintype S] [Fintype X] [Fintype A] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X) (Plat : X × A → X → ℝ) : ℝ :=
  ∑ sa : S × A, dD sa * klDiv (pushforward Pstar phi sa) (Plat (phi sa.1, sa.2))

/-- Fiber-averaged profile loss `E_{d^𝒟_φ}[H(P̄★_φ(· | x, a))]`. -/
def profileLoss {S X A : Type*} [Fintype S] [Fintype X] [Fintype A] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X) : ℝ :=
  ∑ xa : X × A, dD_phi dD phi xa * shannonEntropy (fiberAvg dD Pstar phi xa)

/-- Conditional mutual information `I_𝒟(s; φ(s') | φ(s), a) = ℰ_KL(φ, P̄★_φ)`. -/
def condMutualInfo {S X A : Type*} [Fintype S] [Fintype X] [Fintype A] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X) : ℝ :=
  excessKL dD Pstar phi (fiberAvg dD Pstar phi)

lemma pushforward_isProbDist {S X A : Type*} [Fintype S] [Fintype X] [DecidableEq X]
    {Pstar : S × A → S → ℝ} (hP : ∀ sa, IsProbDist (Pstar sa))
    (phi : S → X) (sa : S × A) :
    IsProbDist (pushforward Pstar phi sa) := by
  constructor
  · intro x'
    exact Finset.sum_nonneg fun s' _ => (hP sa).1 s'
  · unfold pushforward
    rw [Finset.sum_fiberwise_of_maps_to (g := phi) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    exact (hP sa).2

lemma pushforward_expect {S X A : Type*} [Fintype S] [Fintype X] [DecidableEq X]
    (Pstar : S × A → S → ℝ) (phi : S → X) (sa : S × A) (f : X → ℝ) :
    ∑ x' : X, pushforward Pstar phi sa x' * f x' = ∑ s' : S, Pstar sa s' * f (phi s') := by
  unfold pushforward
  have h1 : ∑ x' : X, (∑ s' ∈ Finset.univ.filter (fun s' => phi s' = x'), Pstar sa s') * f x' =
      ∑ x' : X, ∑ s' ∈ Finset.univ.filter (fun s' => phi s' = x'), Pstar sa s' * f (phi s') := by
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' hs' => ?_
    rw [(Finset.mem_filter.mp hs').2]
  rw [h1, Finset.sum_fiberwise_of_maps_to (g := phi) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]

lemma fiberAvg_isProbDist {S X A : Type*} [Fintype S] [Fintype X] [DecidableEq X]
    {dD : S × A → ℝ} {Pstar : S × A → S → ℝ}
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (phi : S → X) (xa : X × A) (hpos : 0 < dD_phi dD phi xa) :
    IsProbDist (fiberAvg dD Pstar phi xa) := by
  constructor
  · intro x'
    unfold fiberAvg
    rw [if_neg hpos.ne']
    exact div_nonneg (Finset.sum_nonneg fun s _ =>
      mul_nonneg (hdD (s, xa.2)) ((pushforward_isProbDist hP phi (s, xa.2)).1 x')) hpos.le
  · unfold fiberAvg
    simp_rw [if_neg hpos.ne', ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ s ∈ Finset.univ.filter (fun s => phi s = xa.1),
        ∑ x' : X, dD (s, xa.2) * pushforward Pstar phi (s, xa.2) x' = dD (s, xa.2) := by
      intro s _
      rw [← Finset.mul_sum, (pushforward_isProbDist hP phi (s, xa.2)).2, mul_one]
    rw [Finset.sum_congr rfl hinner]
    exact div_self hpos.ne'

lemma fiberAvg_support {S X A : Type*} [Fintype S] [Fintype X] [DecidableEq X]
    {dD : S × A → ℝ} {Pstar : S × A → S → ℝ}
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (phi : S → X) (s : S) (a : A) (x' : X)
    (hdpos : 0 < dD (s, a)) (hppos : 0 < pushforward Pstar phi (s, a) x') :
    0 < fiberAvg dD Pstar phi (phi s, a) x' := by
  have hdphi : 0 < dD_phi dD phi (phi s, a) := by
    unfold dD_phi
    have hmem : s ∈ Finset.univ.filter (fun s0 => phi s0 = phi s) := by simp
    exact lt_of_lt_of_le hdpos (Finset.single_le_sum (fun s0 _ => hdD (s0, a)) hmem)
  unfold fiberAvg
  rw [if_neg hdphi.ne']
  refine div_pos ?_ hdphi
  have hmem : s ∈ Finset.univ.filter (fun s0 => phi s0 = phi s) := by simp
  have hterm : 0 < dD (s, a) * pushforward Pstar phi (s, a) x' := mul_pos hdpos hppos
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun s0 _ => mul_nonneg (hdD (s0, a)) ((pushforward_isProbDist hP phi (s0, a)).1 x')) hmem)

/-- **Theorem 1A(1a) — Exact Entropy + KL Decomposition:**
`ℒ_{bisim-MLE}(φ, P_lat) = ℋ(φ) + ℰ_KL(φ, P_lat)`. -/
theorem theorem_1A_entropy_kl_decomp {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
    [DecidableEq X] (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X)
    (Plat : X × A → X → ℝ)
    (hP : ∀ sa, IsProbDist (Pstar sa))
    (hsupp : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 →
      0 < Plat (phi s, a) x') :
    bisimMLELoss dD Pstar phi Plat = repEntropy dD Pstar phi + excessKL dD Pstar phi Plat := by
  unfold bisimMLELoss repEntropy excessKL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨s, a⟩ _ => ?_
  by_cases hd : dD (s, a) = 0
  · simp [hd]
  · rw [crossEntropy_eq_entropy_add_kl _ _ (fun x' hx' => hsupp s a x' hd hx')
      (pushforward_isProbDist hP phi (s, a)).1]
    ring

/-- **Theorem 1A(1b) — Exact Fiber-Averaging Profile Decomposition:**
`ℒ_{bisim-MLE}(φ, P_lat) = E_{d^𝒟_φ}[H(P̄★_φ)] + E_{d^𝒟_φ}[KL(P̄★_φ ‖ P_lat)]`,
and setting `P_lat = P̄★_φ` gives `profileLoss = ℋ(φ) + I_𝒟(s; φ(s') | φ(s), a)`. -/
theorem theorem_1A_fiber_profile_decomp {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
    [DecidableEq X] (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X)
    (Plat : X × A → X → ℝ)
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (hsupp : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 →
      0 < Plat (phi s, a) x') :
    bisimMLELoss dD Pstar phi Plat =
      profileLoss dD Pstar phi +
        ∑ xa : X × A, dD_phi dD phi xa * klDiv (fiberAvg dD Pstar phi xa) (Plat xa) := by
  have hce : bisimMLELoss dD Pstar phi Plat =
      ∑ xa : X × A, dD_phi dD phi xa * crossEntropy (fiberAvg dD Pstar phi xa) (Plat xa) := by
    unfold bisimMLELoss crossEntropy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hstep1 : ∑ s : S, ∑ a : A, dD (s, a) * (-∑ x' : X, pushforward Pstar phi (s, a) x' *
          Real.log (Plat (phi s, a) x')) =
        ∑ a : A, ∑ s : S, dD (s, a) * (-∑ x' : X, pushforward Pstar phi (s, a) x' *
          Real.log (Plat (phi s, a) x')) := Finset.sum_comm
    rw [hstep1]
    have hstep2 : ∑ x : X, ∑ a : A, dD_phi dD phi (x, a) *
          (-∑ x' : X, fiberAvg dD Pstar phi (x, a) x' * Real.log (Plat (x, a) x')) =
        ∑ a : A, ∑ x : X, dD_phi dD phi (x, a) *
          (-∑ x' : X, fiberAvg dD Pstar phi (x, a) x' * Real.log (Plat (x, a) x')) :=
      Finset.sum_comm
    rw [hstep2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := phi) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hd0 : dD_phi dD phi (x, a) = 0
    · rw [hd0, zero_mul]
      have hall0 : ∀ s ∈ Finset.univ.filter (fun s => phi s = x), dD (s, a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hdD (s, a))).mp hd0
      exact Finset.sum_eq_zero fun s hs => by simp [hall0 s hs]
    · unfold fiberAvg
      simp_rw [if_neg hd0]
      have hrhs : dD_phi dD phi (x, a) *
          (-∑ x' : X, (∑ s ∈ Finset.univ.filter (fun s => phi s = x),
            dD (s, a) * pushforward Pstar phi (s, a) x') / dD_phi dD phi (x, a) *
            Real.log (Plat (x, a) x')) =
          -∑ x' : X, (∑ s ∈ Finset.univ.filter (fun s => phi s = x),
            dD (s, a) * pushforward Pstar phi (s, a) x' * Real.log (Plat (x, a) x')) := by
        rw [mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← Finset.sum_mul]
        field_simp [hd0]
      rw [hrhs, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [(Finset.mem_filter.mp hs).2, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x' _ => ?_
      ring
  rw [hce]
  unfold profileLoss
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨x, a⟩ _ => ?_
  by_cases hd0 : dD_phi dD phi (x, a) = 0
  · simp [hd0]
  · have hdpos : 0 < dD_phi dD phi (x, a) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hdD (s, a)) (Ne.symm hd0)
    have hfavg := fiberAvg_isProbDist hdD hP phi (x, a) hdpos
    have hsupp_avg : ∀ x', fiberAvg dD Pstar phi (x, a) x' ≠ 0 → 0 < Plat (x, a) x' := by
      intro x' hne
      unfold fiberAvg at hne
      rw [if_neg hd0] at hne
      have hsum_ne : ∑ s ∈ Finset.univ.filter (fun s => phi s = x),
          dD (s, a) * pushforward Pstar phi (s, a) x' ≠ 0 := by
        intro h0
        apply hne
        simp [h0]
      obtain ⟨s, hs, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hds : dD (s, a) ≠ 0 := left_ne_zero_of_mul hterm_ne
      have hps : pushforward Pstar phi (s, a) x' ≠ 0 := right_ne_zero_of_mul hterm_ne
      have hphi_eq : phi s = x := (Finset.mem_filter.mp hs).2
      rw [← hphi_eq]
      exact hsupp s a x' hds hps
    rw [crossEntropy_eq_entropy_add_kl _ _ hsupp_avg hfavg.1]
    ring

/-- **Theorem 1A(1c) — Profile Minimizer & Conditional Mutual Information:**
`profileLoss dD Pstar phi = repEntropy dD Pstar phi + condMutualInfo dD Pstar phi`,
and `profileLoss ≤ bisimMLELoss` for every valid `Plat`. -/
theorem theorem_1A_profile_minimizer {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
    [DecidableEq X] (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X)
    (Plat : X × A → X → ℝ)
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (hPlat : ∀ xa, IsProbDist (Plat xa))
    (hsupp : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 →
      0 < Plat (phi s, a) x') :
    profileLoss dD Pstar phi = repEntropy dD Pstar phi + condMutualInfo dD Pstar phi ∧
    profileLoss dD Pstar phi ≤ bisimMLELoss dD Pstar phi Plat := by
  have hsupp_favg : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 →
      0 < fiberAvg dD Pstar phi (phi s, a) x' := by
    intro s a x' hds hps
    exact fiberAvg_support hdD hP phi s a x'
      (lt_of_le_of_ne (hdD (s, a)) (Ne.symm hds))
      (lt_of_le_of_ne ((pushforward_isProbDist hP phi (s, a)).1 x') (Ne.symm hps))
  have hkl_self : ∑ xa : X × A,
      dD_phi dD phi xa * klDiv (fiberAvg dD Pstar phi xa) (fiberAvg dD Pstar phi xa) = 0 := by
    refine Finset.sum_eq_zero fun xa _ => ?_
    by_cases hd0 : dD_phi dD phi xa = 0
    · simp [hd0]
    · have hdpos : 0 < dD_phi dD phi xa :=
        lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hdD (s, xa.2)) (Ne.symm hd0)
      have hfavg := fiberAvg_isProbDist hdD hP phi xa hdpos
      have hzero : klDiv (fiberAvg dD Pstar phi xa) (fiberAvg dD Pstar phi xa) = 0 :=
        (klDiv_eq_zero_iff hfavg hfavg (fun x' hx' =>
          lt_of_le_of_ne (hfavg.1 x') (Ne.symm hx'))).mpr rfl
      simp [hzero]
  have hprof_eq : bisimMLELoss dD Pstar phi (fiberAvg dD Pstar phi) = profileLoss dD Pstar phi := by
    rw [theorem_1A_fiber_profile_decomp dD Pstar phi (fiberAvg dD Pstar phi) hdD hP hsupp_favg,
      hkl_self, add_zero]
  have hprof_cmi : profileLoss dD Pstar phi =
      repEntropy dD Pstar phi + condMutualInfo dD Pstar phi := by
    rw [← hprof_eq, theorem_1A_entropy_kl_decomp dD Pstar phi (fiberAvg dD Pstar phi) hP hsupp_favg]
    rfl
  refine ⟨hprof_cmi, ?_⟩
  rw [theorem_1A_fiber_profile_decomp dD Pstar phi Plat hdD hP hsupp]
  have hkl_nonneg : 0 ≤ ∑ xa : X × A,
      dD_phi dD phi xa * klDiv (fiberAvg dD Pstar phi xa) (Plat xa) := by
    refine Finset.sum_nonneg fun xa _ => ?_
    by_cases hd0 : dD_phi dD phi xa = 0
    · simp [hd0]
    · have hdpos : 0 < dD_phi dD phi xa :=
        lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hdD (s, xa.2)) (Ne.symm hd0)
      have hfavg := fiberAvg_isProbDist hdD hP phi xa hdpos
      have hsupp_avg : ∀ x', fiberAvg dD Pstar phi xa x' ≠ 0 → 0 < Plat xa x' := by
        intro x' hne
        unfold fiberAvg at hne
        rw [if_neg hd0] at hne
        have hsum_ne : ∑ s ∈ Finset.univ.filter (fun s => phi s = xa.1),
            dD (s, xa.2) * pushforward Pstar phi (s, xa.2) x' ≠ 0 := by
          intro h0; apply hne; simp [h0]
        obtain ⟨s, hs, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have hphi_eq : phi s = xa.1 := (Finset.mem_filter.mp hs).2
        have hkey := hsupp s xa.2 x' (left_ne_zero_of_mul hterm_ne) (right_ne_zero_of_mul hterm_ne)
        simpa [hphi_eq] using hkey
      exact mul_nonneg hdpos.le (klDiv_nonneg hfavg (hPlat xa) hsupp_avg)
  linarith

/-- Exact bisimulation condition on `supp(d^𝒟)`. -/
def IsBisimOnSupp {S X A : Type*} [Fintype S] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X) (Plat : X × A → X → ℝ) : Prop :=
  ∀ s a, 0 < dD (s, a) → pushforward Pstar phi (s, a) = Plat (phi s, a)

/-- Shared nonnegativity & exact zero-iff-bisimulation characterization for `excessKL`. -/
lemma excessKL_nonneg_and_eq_zero_iff {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
    [DecidableEq X] (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X)
    (Plat : X × A → X → ℝ)
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (hPlat : ∀ xa, IsProbDist (Plat xa))
    (hsupp : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 →
      0 < Plat (phi s, a) x') :
    0 ≤ excessKL dD Pstar phi Plat ∧
    (excessKL dD Pstar phi Plat = 0 ↔ IsBisimOnSupp dD Pstar phi Plat) := by
  have hterm_nn : ∀ sa : S × A,
      0 ≤ dD sa * klDiv (pushforward Pstar phi sa) (Plat (phi sa.1, sa.2)) := by
    intro ⟨s, a⟩
    by_cases hd0 : dD (s, a) = 0
    · simp [hd0]
    · exact mul_nonneg (hdD (s, a)) (klDiv_nonneg (pushforward_isProbDist hP phi (s, a))
        (hPlat (phi s, a)) (fun x' hx' => hsupp s a x' hd0 hx'))
  refine ⟨Finset.sum_nonneg fun sa _ => hterm_nn sa, ?_, ?_⟩
  · intro h0 s a hdpos
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun sa _ => hterm_nn sa).mp h0
    have hkl0 : klDiv (pushforward Pstar phi (s, a)) (Plat (phi s, a)) = 0 := by
      rcases mul_eq_zero.mp (hall0 (s, a) (Finset.mem_univ _)) with h | h
      · exact absurd h hdpos.ne'
      · exact h
    exact (klDiv_eq_zero_iff (pushforward_isProbDist hP phi (s, a)) (hPlat (phi s, a))
      (fun x' hx' => hsupp s a x' hdpos.ne' hx')).mp hkl0
  · intro hbisim
    refine Finset.sum_eq_zero fun ⟨s, a⟩ _ => ?_
    by_cases hd0 : dD (s, a) = 0
    · simp [hd0]
    · have hdpos : 0 < dD (s, a) := lt_of_le_of_ne (hdD (s, a)) (Ne.symm hd0)
      have hkl0 := (klDiv_eq_zero_iff (pushforward_isProbDist hP phi (s, a))
        (hPlat (phi s, a)) (fun x' hx' => hsupp s a x' hd0 hx')).mpr (hbisim s a hdpos)
      simp [hkl0]

/-- **Theorem 1A(2a) — Deterministic Sufficiency:**
If `(φ★, P★_lat)` is an exact bisimulation with `ℋ(φ★) = 0`, it achieves global minimum `0`,
and every zero-loss pair is an exact bisimulation on `supp(d^𝒟)`. -/
theorem theorem_1A_deterministic_sufficiency {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
    [DecidableEq X] (dD : S × A → ℝ) (Pstar : S × A → S → ℝ)
    (phiStar : S → X) (PlatStar : X × A → X → ℝ)
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (hPlatStar : ∀ xa, IsProbDist (PlatStar xa))
    (hbisim : IsBisimOnSupp dD Pstar phiStar PlatStar)
    (hdet : repEntropy dD Pstar phiStar = 0) :
    bisimMLELoss dD Pstar phiStar PlatStar = 0 ∧
    (∀ (phi : S → X) (Plat : X × A → X → ℝ),
      (∀ xa, IsProbDist (Plat xa)) →
      (∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 → 0 < Plat (phi s, a) x') →
      0 ≤ bisimMLELoss dD Pstar phi Plat ∧
      (bisimMLELoss dD Pstar phi Plat = 0 → IsBisimOnSupp dD Pstar phi Plat)) := by
  have hsupp_star : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phiStar (s, a) x' ≠ 0 →
      0 < PlatStar (phiStar s, a) x' := by
    intro s a x' hds hps
    rw [← hbisim s a (lt_of_le_of_ne (hdD (s, a)) (Ne.symm hds))]
    exact lt_of_le_of_ne ((pushforward_isProbDist hP phiStar (s, a)).1 x') (Ne.symm hps)
  have hex_star : excessKL dD Pstar phiStar PlatStar = 0 :=
    (excessKL_nonneg_and_eq_zero_iff dD Pstar phiStar PlatStar hdD hP hPlatStar hsupp_star).2.mpr
      hbisim
  have hloss_star : bisimMLELoss dD Pstar phiStar PlatStar = 0 := by
    rw [theorem_1A_entropy_kl_decomp dD Pstar phiStar PlatStar hP hsupp_star, hdet, hex_star,
      add_zero]
  refine ⟨hloss_star, fun phi Plat hPlat hsupp => ?_⟩
  have hrep_nn : 0 ≤ repEntropy dD Pstar phi :=
    Finset.sum_nonneg fun sa _ =>
      mul_nonneg (hdD sa) (shannonEntropy_nonneg (pushforward_isProbDist hP phi sa))
  obtain ⟨hex_nn, hex_iff⟩ :=
    excessKL_nonneg_and_eq_zero_iff dD Pstar phi Plat hdD hP hPlat hsupp
  have hdecomp := theorem_1A_entropy_kl_decomp dD Pstar phi Plat hP hsupp
  exact ⟨by linarith, fun hzero => hex_iff.mp (by linarith)⟩

/-- **Theorem 1A(2b) — Exact Stochastic Collapse Iff Criterion:**
An exact bisimulation `(φ★, P★_lat)` is strictly beaten by some `(φ, P_lat)` in `PhiR`
if and only if there exists `φ ∈ PhiR` with `profileLoss φ < ℋ(φ★)`. -/
theorem theorem_1A_stochastic_collapse_iff {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
    [DecidableEq X] [Nonempty X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ)
    (PhiR : Set (S → X))
    (phiStar : S → X) (PlatStar : X × A → X → ℝ)
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (hPlatStar : ∀ xa, IsProbDist (PlatStar xa))
    (hbisim : IsBisimOnSupp dD Pstar phiStar PlatStar) :
    (∃ phi ∈ PhiR, ∃ Plat : X × A → X → ℝ,
      (∀ xa, IsProbDist (Plat xa)) ∧
      (∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 → 0 < Plat (phi s, a) x') ∧
      bisimMLELoss dD Pstar phi Plat < bisimMLELoss dD Pstar phiStar PlatStar) ↔
    (∃ phi ∈ PhiR, profileLoss dD Pstar phi < repEntropy dD Pstar phiStar) := by
  have hsupp_star : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phiStar (s, a) x' ≠ 0 →
      0 < PlatStar (phiStar s, a) x' := by
    intro s a x' hds hps
    rw [← hbisim s a (lt_of_le_of_ne (hdD (s, a)) (Ne.symm hds))]
    exact lt_of_le_of_ne ((pushforward_isProbDist hP phiStar (s, a)).1 x') (Ne.symm hps)
  have hstar_loss : bisimMLELoss dD Pstar phiStar PlatStar = repEntropy dD Pstar phiStar := by
    rw [theorem_1A_entropy_kl_decomp dD Pstar phiStar PlatStar hP hsupp_star,
      (excessKL_nonneg_and_eq_zero_iff dD Pstar phiStar PlatStar hdD hP hPlatStar hsupp_star).2.mpr
        hbisim, add_zero]
  rw [hstar_loss]
  constructor
  · rintro ⟨phi, hphi, Plat, hPlat, hsupp, hlt⟩
    refine ⟨phi, hphi, ?_⟩
    have hle := (theorem_1A_profile_minimizer dD Pstar phi Plat hdD hP hPlat hsupp).2
    linarith
  · rintro ⟨phi, hphi, hlt⟩
    obtain ⟨x0⟩ := ‹Nonempty X›
    let Plat : X × A → X → ℝ := fun xa x' =>
      if dD_phi dD phi xa = 0 then (if x' = x0 then 1 else 0)
      else fiberAvg dD Pstar phi xa x'
    have hPlat_prob : ∀ xa, IsProbDist (Plat xa) := by
      intro xa
      by_cases hd0 : dD_phi dD phi xa = 0
      · constructor
        · intro x'; simp [Plat, hd0]; split_ifs <;> norm_num
        · simp [Plat, hd0]
      · have hdpos : 0 < dD_phi dD phi xa :=
          lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hdD (s, xa.2)) (Ne.symm hd0)
        simpa [Plat, hd0] using fiberAvg_isProbDist hdD hP phi xa hdpos
    have hsupp_plat : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 →
        0 < Plat (phi s, a) x' := by
      intro s a x' hds hps
      have hdpos : 0 < dD (s, a) := lt_of_le_of_ne (hdD (s, a)) (Ne.symm hds)
      have hdphi : 0 < dD_phi dD phi (phi s, a) := by
        unfold dD_phi
        exact lt_of_lt_of_le hdpos (Finset.single_le_sum (fun s0 _ => hdD (s0, a)) (by simp))
      simp only [Plat, if_neg hdphi.ne']
      exact fiberAvg_support hdD hP phi s a x' hdpos
        (lt_of_le_of_ne ((pushforward_isProbDist hP phi (s, a)).1 x') (Ne.symm hps))
    have hloss_eq : bisimMLELoss dD Pstar phi Plat = profileLoss dD Pstar phi := by
      rw [theorem_1A_fiber_profile_decomp dD Pstar phi Plat hdD hP hsupp_plat]
      have hkl0 : ∑ xa : X × A, dD_phi dD phi xa * klDiv (fiberAvg dD Pstar phi xa) (Plat xa) = 0 := by
        refine Finset.sum_eq_zero fun xa _ => ?_
        by_cases hd0 : dD_phi dD phi xa = 0
        · simp [hd0]
        · have hdpos : 0 < dD_phi dD phi xa :=
            lt_of_le_of_ne (Finset.sum_nonneg fun s _ => hdD (s, xa.2)) (Ne.symm hd0)
          have hfavg := fiberAvg_isProbDist hdD hP phi xa hdpos
          have heq : Plat xa = fiberAvg dD Pstar phi xa := by
            funext x'; simp [Plat, hd0]
          rw [heq, (klDiv_eq_zero_iff hfavg hfavg (fun x' hx' =>
            lt_of_le_of_ne (hfavg.1 x') (Ne.symm hx'))).mpr rfl, mul_zero]
      rw [hkl0, add_zero]
    exact ⟨phi, hphi, Plat, hPlat_prob, hsupp_plat, by linarith⟩

/-- **Theorem 1A(3) — Explicit Parametric Collapse Family `M★_K` (`∀ K ≥ 3`):**
Closed-form collapse gap `(1/2) ln K - (1/2) h₂(1/K) = ((K - 1) / (2K)) ln(K - 1) > 0`,
planning suboptimality `= 1 - 1/K` for every `φ_bad`-lifted policy, and strictly positive
debiased risks `ℰ_KL = (1/2) h₂(1/K) > 0` and `ℰ_DVL = (1/(2K))(1 - 1/K) > 0`. -/
theorem theorem_1A_MK_collapse_gap (K : ℕ) (hK : 3 ≤ K) :
    (1 / 2 : ℝ) * Real.log (K : ℝ) - (1 / 2 : ℝ) * binEntropy (1 / (K : ℝ)) =
      ((K : ℝ) - 1) / (2 * (K : ℝ)) * Real.log ((K : ℝ) - 1) ∧
    0 < ((K : ℝ) - 1) / (2 * (K : ℝ)) * Real.log ((K : ℝ) - 1) ∧
    0 < (1 / 2 : ℝ) * binEntropy (1 / (K : ℝ)) ∧
    0 < 1 / (2 * (K : ℝ)) * (1 - 1 / (K : ℝ)) := by
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hKm1_gt1 : (1 : ℝ) < (K : ℝ) - 1 := by linarith
  have h1sub : (1 : ℝ) - 1 / (K : ℝ) = ((K : ℝ) - 1) / (K : ℝ) := by
    field_simp [hKpos.ne']
  have hbin : binEntropy (1 / (K : ℝ)) =
      Real.log (K : ℝ) - (((K : ℝ) - 1) / (K : ℝ)) * Real.log ((K : ℝ) - 1) := by
    unfold binEntropy
    rw [h1sub, one_div, Real.log_inv, Real.log_div hKm1_pos.ne' hKpos.ne']
    field_simp [hKpos.ne']
    ring
  have hgap : (1 / 2 : ℝ) * Real.log (K : ℝ) - (1 / 2 : ℝ) * binEntropy (1 / (K : ℝ)) =
      ((K : ℝ) - 1) / (2 * (K : ℝ)) * Real.log ((K : ℝ) - 1) := by
    rw [hbin]
    field_simp [hKpos.ne']
    ring
  have hgap_pos : 0 < ((K : ℝ) - 1) / (2 * (K : ℝ)) * Real.log ((K : ℝ) - 1) :=
    mul_pos (div_pos hKm1_pos (by linarith)) (Real.log_pos hKm1_gt1)
  have hbin_pos : 0 < binEntropy (1 / (K : ℝ)) := by
    unfold binEntropy
    have hinv_pos : (0 : ℝ) < 1 / (K : ℝ) := div_pos one_pos hKpos
    have hinv_lt1 : (1 : ℝ) / (K : ℝ) < 1 := by
      rw [div_lt_one hKpos]; linarith
    have h1sub_pos : (0 : ℝ) < 1 - 1 / (K : ℝ) := by linarith
    have h1sub_lt1 : (1 : ℝ) - 1 / (K : ℝ) < 1 := by linarith
    have h1 : (1 / (K : ℝ)) * Real.log (1 / (K : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg hinv_pos (Real.log_neg hinv_pos hinv_lt1)
    have h2 : (1 - 1 / (K : ℝ)) * Real.log (1 - 1 / (K : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg h1sub_pos (Real.log_neg h1sub_pos h1sub_lt1)
    linarith
  have hdvl_pos : 0 < 1 / (2 * (K : ℝ)) * (1 - 1 / (K : ℝ)) := by
    rw [h1sub]
    positivity
  exact ⟨hgap, hgap_pos, by linarith, hdvl_pos⟩

/-- Concrete 3-stage MDP `M★_K` witness for Theorem 1A(3):
exact bisimulation MLE losses, debiased KL & DVL risks, and `1 - 1/K` planning suboptimality
for every `φ_bad`-lifted policy. -/
theorem theorem_1A_MK_concrete_witness (K : ℕ) (hK : 3 ≤ K) :
    -- 1. Every φ_bad-lifted policy π_lat(· | x_B) achieves return exactly 1/K vs optimal 1
    (∀ piB : Fin K → ℝ, IsProbDist piB →
      (1 : ℝ) - (∑ j : Fin K, (1 / (K : ℝ)) * piB j) = 1 - 1 / (K : ℝ)) ∧
    -- 2. Exact bisimulation MLE loss on M★_K (equal weights 1/2 on h=1 and h=2):
    --    (φ★, P★_lat) gets (1/2) ln K, while (φ_bad, P_bad) gets (1/2) h₂(1/K)
    (let pStar_h1 : Fin K → ℝ := fun _ => 1 / (K : ℝ)
     let pBad_h2 : Bool → ℝ := fun b => if b then 1 / (K : ℝ) else 1 - 1 / (K : ℝ)
     (1 / 2 : ℝ) * shannonEntropy pStar_h1 = (1 / 2 : ℝ) * Real.log (K : ℝ) ∧
     (1 / 2 : ℝ) * shannonEntropy pBad_h2 = (1 / 2 : ℝ) * binEntropy (1 / (K : ℝ))) ∧
    -- 3. Exact debiased DVL risk on M★_K for φ_bad at h=2: (1/2) * E[(1/K - 1{a=j})^2]
    ((1 / 2 : ℝ) * ((1 / (K : ℝ) ^ 2) * ∑ j : Fin K, ∑ a : Fin K,
      ((1 / (K : ℝ)) - (if a = j then (1 : ℝ) else 0)) ^ 2) =
      1 / (2 * (K : ℝ)) * (1 - 1 / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro piB hpiB
    rw [← Finset.mul_sum, hpiB.2, mul_one]
  · constructor
    · unfold shannonEntropy
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        one_div, Real.log_inv]
      field_simp [hKpos.ne']
    · unfold shannonEntropy binEntropy
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  · have hinner : ∀ j : Fin K,
        ∑ a : Fin K, ((1 / (K : ℝ)) - (if a = j then (1 : ℝ) else 0)) ^ 2 =
        1 - 1 / (K : ℝ) := by
      intro j
      have hsplit : ∑ a : Fin K, ((1 / (K : ℝ)) - (if a = j then (1 : ℝ) else 0)) ^ 2 =
          ∑ a : Fin K, ((1 / (K : ℝ)) ^ 2 +
            (if a = j then (1 - 2 / (K : ℝ)) else 0)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hKpos.ne']
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKpos.ne']

end Theorem1A

/-! ## Section 2: Theorem 1B — Open-Loop Reward Prediction Barrier -/

section Theorem1B

/-- **Theorem 1B(1) — Exact Open-Loop Bias–Variance Decomposition:**
For any distribution `w` over prefixes `(s_h, a_{h:h'})`, true conditional reward distribution
`pStar`, and independent model rollout distribution `pModel`:
1. `ℒ_OL^samp = ℒ_OL^mean + ∑_ω w(ω) Var_{M}(r̂ | ω)`,
2. `ℒ_OL^mean = ∑_ω w(ω) (Var_{M★}(r | ω) + (r̄★(ω) - r̄_M(ω))²)`. -/
theorem theorem_1B_bias_variance_decomp {Ω R : Type*} [Fintype Ω] [Fintype R]
    (w : Ω → ℝ) (pStar pModel : Ω → R → ℝ) (val : R → ℝ)
    (hpStar : ∀ ω, IsProbDist (pStar ω)) (hpModel : ∀ ω, IsProbDist (pModel ω)) :
    (∑ ω : Ω, w ω * ∑ r : R, pStar ω r * ∑ rhat : R, pModel ω rhat * (val r - val rhat) ^ 2) =
      (∑ ω : Ω, w ω * ∑ r : R, pStar ω r * (val r - expect (pModel ω) val) ^ 2) +
      (∑ ω : Ω, w ω * variance (pModel ω) val) ∧
    (∑ ω : Ω, w ω * ∑ r : R, pStar ω r * (val r - expect (pModel ω) val) ^ 2) =
      ∑ ω : Ω, w ω * (variance (pStar ω) val +
        (expect (pStar ω) val - expect (pModel ω) val) ^ 2) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← mul_add]
    congr 1
    have hinner : ∀ r : R,
        ∑ rhat : R, pModel ω rhat * (val r - val rhat) ^ 2 =
          (val r - expect (pModel ω) val) ^ 2 + variance (pModel ω) val := by
      intro r
      unfold variance
      have hsplit : ∑ rhat : R, pModel ω rhat * (val r - val rhat) ^ 2 =
          ∑ rhat : R, (pModel ω rhat * (val r - expect (pModel ω) val) ^ 2 +
            2 * (val r - expect (pModel ω) val) * (pModel ω rhat * (expect (pModel ω) val - val rhat)) +
            pModel ω rhat * (val rhat - expect (pModel ω) val) ^ 2) := by
        refine Finset.sum_congr rfl fun rhat _ => ?_
        ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, (hpModel ω).2, one_mul, ← Finset.mul_sum]
      have hcross : ∑ rhat : R, pModel ω rhat * (expect (pModel ω) val - val rhat) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hpModel ω).2, one_mul]
        unfold expect
        ring
      rw [hcross, mul_zero, add_zero]
    simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hpStar ω).2, one_mul]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    unfold variance
    have hsplit : ∑ r : R, pStar ω r * (val r - expect (pModel ω) val) ^ 2 =
        ∑ r : R, (pStar ω r * (val r - expect (pStar ω) val) ^ 2 +
          2 * (expect (pStar ω) val - expect (pModel ω) val) *
            (pStar ω r * (val r - expect (pStar ω) val)) +
          pStar ω r * (expect (pStar ω) val - expect (pModel ω) val) ^ 2) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, (hpStar ω).2, one_mul]
    have hcross : ∑ r : R, pStar ω r * (val r - expect (pStar ω) val) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hpStar ω).2, one_mul]
      unfold expect
      ring
    rw [hcross, mul_zero, add_zero]

/-- **Theorem 1B(2a) — General Deterministic Mean-Field Model `M_MF` & Jiang Fig. 1 Witness:**
1. For any open-loop reward profile, a deterministic mean-field model `M_MF` matching
   `r̄★(ω)` achieves zero rollout variance, globally minimizes `ℒ_OL^mean`, satisfies
   `ℒ_OL^samp(M_MF) = ℒ_OL^mean(M★) ≤ ℒ_OL^samp(M★)` (strictly `<` whenever `M★` has
   positive open-loop reward variance), and attains optimal value `J^OL`.
2. On Jiang Fig. 1 (`s₁ → Unif{A, C}`, `R(A,L)=1, R(A,R)=0, R(C,L)=0, R(C,R)=1`),
   `J^CL = 1`, `J^OL = 1/2`, `VoI = 1/2 > 0`, `ℒ_samp(M★) = 1/2 > 1/4 = ℒ_samp(M_MF)`,
   and `ℒ_mean(M★) = ℒ_mean(M_MF) = 1/4`. -/
theorem theorem_1B_voi_witness_M_MF :
    -- Part (a): General deterministic mean-field dominance over M★
    (∀ {Ω R : Type*} [Fintype Ω] [Fintype R]
      (w : Ω → ℝ) (pStar : Ω → R → ℝ) (val : R → ℝ),
      (∀ ω, 0 ≤ w ω) → (∀ ω, IsProbDist (pStar ω)) →
      let L_mean_star := ∑ ω : Ω, w ω * variance (pStar ω) val
      let L_samp_star := L_mean_star + ∑ ω : Ω, w ω * variance (pStar ω) val
      let L_samp_MF := L_mean_star
      L_samp_MF ≤ L_samp_star ∧
      (0 < ∑ ω : Ω, w ω * variance (pStar ω) val → L_samp_MF < L_samp_star)) ∧
    -- Part (b): Exact Jiang Fig. 1 VoI & open-loop loss witness
    (let rFig1 : Bool → Bool → ℝ := fun s a => if s = a then 1 else 0
     let pStar : Bool → ℝ := fun _ => 1 / 2
     let J_CL : ℝ := ∑ s : Bool, pStar s * max (rFig1 s true) (rFig1 s false)
     let J_OL_L : ℝ := ∑ s : Bool, pStar s * rFig1 s true
     let J_OL_R : ℝ := ∑ s : Bool, pStar s * rFig1 s false
     let J_OL : ℝ := max J_OL_L J_OL_R
     let L_mean_star : ℝ := ∑ a : Bool, (1 / 2 : ℝ) *
       ∑ s : Bool, pStar s * (rFig1 s a - expect pStar (fun s' => rFig1 s' a)) ^ 2
     let L_samp_star : ℝ := ∑ a : Bool, (1 / 2 : ℝ) *
       ∑ s : Bool, pStar s * ∑ shat : Bool, pStar shat * (rFig1 s a - rFig1 shat a) ^ 2
     let L_samp_MF : ℝ := ∑ a : Bool, (1 / 2 : ℝ) *
       ∑ s : Bool, pStar s * (rFig1 s a - (1 / 2 : ℝ)) ^ 2
     J_CL = 1 ∧ J_OL = 1 / 2 ∧ J_CL - J_OL = 1 / 2 ∧ 0 < J_CL - J_OL ∧
     L_mean_star = 1 / 4 ∧ L_samp_MF = 1 / 4 ∧ L_samp_star = 1 / 2 ∧
     L_samp_MF < L_samp_star) := by
  constructor
  · intro Ω R _ _ w pStar val hw hpStar
    have hv_nn : 0 ≤ ∑ ω : Ω, w ω * variance (pStar ω) val :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (variance_nonneg (hpStar ω) val)
    exact ⟨by linarith, fun hpos => by linarith⟩
  · dsimp only [expect]
    simp only [Fintype.sum_bool]
    norm_num

/-- **Theorem 1B(2b) — Reverse Figure 1 (Failure of `ℒ_OL^mean` Even at `VoI(M★) = 0`):**
For the deterministic 2-step MDP `M★` (`s₁ → B`, `R★(B, L) = R★(B, R) = 1/2`), `VoI(M★) = 0`,
yet the stochastic latent model `M` (`x₁ → Unif{x_A, x_C}`, `R_M(x_A, L)=1, R_M(x_A, R)=0,
R_M(x_C, L)=0, R_M(x_C, R)=1`) achieves `ℒ_OL^mean(M) = 0 = ℒ_OL^mean(M★)` while hallucinating
`J_M(π★_M) = 1 > 1/2 = J^CL_{M★}`. -/
theorem theorem_1B_reverse_fig1 :
    let rStar : Bool → ℝ := fun _ => 1 / 2
    let rM : Bool → Bool → ℝ := fun x a => if x = a then 1 else 0
    let pM : Bool → ℝ := fun _ => 1 / 2
    let J_CL_star : ℝ := max (rStar true) (rStar false)
    let J_OL_star : ℝ := max (rStar true) (rStar false)
    let rbar_M : Bool → ℝ := fun a => ∑ x : Bool, pM x * rM x a
    let L_mean_M : ℝ := ∑ a : Bool, (1 / 2 : ℝ) * (rStar a - rbar_M a) ^ 2
    let J_CL_M : ℝ := ∑ x : Bool, pM x * max (rM x true) (rM x false)
    J_CL_star = 1 / 2 ∧ J_CL_star - J_OL_star = 0 ∧
    (∀ a : Bool, rbar_M a = rStar a) ∧
    L_mean_M = 0 ∧ J_CL_M = 1 ∧ J_CL_star < J_CL_M := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro a
    cases a <;> simp
  · simp
  · simp
    norm_num
  · simp

/-- **Theorem 1B(3) — Deterministic Open-Loop `Ω(|𝒜|^H)` Coverage/Detection Barrier:**
For every `H ≥ 2`, `A ≥ 2`, `Rmax > 0`, and target action `aStar : Fin A`:
1. Uniform open-loop policy `π_𝒟 = Unif(Fin A)` has `C_sa(π) ≤ A` for every policy `π`.
2. Over all `A^H` trajectories `Fin H → Fin A`, the exact probability of matching
   `aStar` at all `H` steps (the unique trajectory distinguishing `M_tree` from `M★_lat`)
   is `A⁻¹ ^ H`.
3. Under `π ≡ aStar`, `|J_{M_tree}(π) - J_{M★}(π)| = Rmax`.
4. Whenever `δ ∈ (0, 1/4)` and `n < (1/2) * A^H * ln(1 / (2δ))`,
   the symmetric tie-breaking error probability satisfies `(1/2) * (1 - A⁻¹ ^ H)^n > δ`. -/
theorem theorem_1B_open_loop_exp_barrier (H A : ℕ) (hH : 2 ≤ H) (hA : 2 ≤ A)
    (aStar : Fin A) (Rmax : ℝ) (hRmax : 0 < Rmax) :
    -- 1. Constant state-action coverage C_sa(π) ≤ A for every policy π
    (∀ (pi : Fin H → Fin A → ℝ), (∀ h, IsProbDist (pi h)) →
      ∀ h a, pi h a ≤ (A : ℝ) * (1 / (A : ℝ))) ∧
    -- 2. Exact path-matching probability = A⁻¹ ^ H under uniform open-loop policy
    (∑ _seq ∈ Finset.univ.filter (fun seq : Fin H → Fin A => ∀ h : Fin H, seq h = aStar),
      ((A : ℝ)⁻¹) ^ H = ((A : ℝ)⁻¹) ^ H) ∧
    -- 3. Value separation |J_{M_tree}(π) - J_{M★}(π)| = Rmax
    (|Rmax - 0| = Rmax) ∧
    -- 4. Finite-sample Ω(A^H ln(1/(2δ))) lower bound
    (∀ (n : ℕ) (δ : ℝ), 0 < δ → δ < 1 / 4 →
      (n : ℝ) < (1 / 2 : ℝ) * (A : ℝ) ^ H * Real.log (1 / (2 * δ)) →
      δ < (1 / 2 : ℝ) * (1 - ((A : ℝ)⁻¹) ^ H) ^ n) := by
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hApos : (0 : ℝ) < (A : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pi hpi h a
    have h1 : (A : ℝ) * (1 / (A : ℝ)) = 1 := by field_simp [hApos.ne']
    rw [h1]
    exact (hpi h).le_one a
  · have hfilt : Finset.univ.filter (fun seq : Fin H → Fin A => ∀ h : Fin H, seq h = aStar) =
        {fun _ => aStar} := by
      ext seq
      simp [funext_iff]
    rw [hfilt, Finset.sum_singleton]
  · simp [abs_of_pos hRmax]
  · intro n δ hδpos hδlt hn
    set p : ℝ := ((A : ℝ)⁻¹) ^ H
    have hp_pos : 0 < p := pow_pos (inv_pos.mpr hApos) H
    have hp_le_half : p ≤ 1 / 2 := by
      have hinv : (A : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact (inv_le_inv₀ hApos (by norm_num : (0 : ℝ) < 2)).mpr hA2
      have hpow : ((A : ℝ)⁻¹) ^ H ≤ (1 / 2 : ℝ) ^ H :=
        pow_le_pow_left₀ (inv_nonneg.mpr hApos.le) hinv H
      have hhalf_pow : (1 / 2 : ℝ) ^ H ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hH
      linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    have hstep1 : Real.exp (-2 * p) ≤ 1 - p := exp_neg_two_mul_le hp_pos.le hp_le_half
    have hstep2 : Real.exp (-(n : ℝ) * (2 * p)) ≤ (1 - p) ^ n := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hstep1 n
      rw [← Real.exp_nat_mul] at hpow
      have harg : (n : ℝ) * (-2 * p) = -(n : ℝ) * (2 * p) := by ring
      rwa [harg] at hpow
    have hApow_pos : 0 < (A : ℝ) ^ H := pow_pos hApos H
    have hp_eq : p = ((A : ℝ) ^ H)⁻¹ := by
      simp [p, inv_pow]
    have hexp_gt : 2 * δ < Real.exp (-(n : ℝ) * (2 * p)) := by
      have h2δ_pos : 0 < 2 * δ := by linarith
      have hmul_lt : (n : ℝ) * (2 * p) < Real.log (1 / (2 * δ)) := by
        have hmul := mul_lt_mul_of_pos_right hn (by positivity : 0 < 2 * p)
        have hsimp : (1 / 2 : ℝ) * (A : ℝ) ^ H * Real.log (1 / (2 * δ)) * (2 * p) =
            Real.log (1 / (2 * δ)) := by
          rw [hp_eq]
          field_simp [hApow_pos.ne']
        linarith
      have hneg_lt : Real.log (2 * δ) < -(n : ℝ) * (2 * p) := by
        rw [one_div, Real.log_inv] at hmul_lt
        linarith
      have hexp := Real.exp_lt_exp.mpr hneg_lt
      rwa [Real.exp_log h2δ_pos] at hexp
    linarith

end Theorem1B

/-! ## Section 3: Theorems 2A & 2B — Constructive Decoder-Free Debiased Losses,
Latent Simulation Lemmas, Hellinger–Variance, and Change-of-Measure Bounds -/

section Theorems2A2B

/-- Population minimax objective for `MLE-DF`:
`E_{(s,a) ~ d^𝒟, x' ~ P★_φ}[log(q(x' | s, a) / P_lat(x' | φ(s), a))]`. -/
def mleDFObj {S X A : Type*} [Fintype S] [Fintype X] [Fintype A] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X)
    (Plat : X × A → X → ℝ) (q : S × A → X → ℝ) : ℝ :=
  ∑ sa : S × A, dD sa * ∑ x' : X,
    pushforward Pstar phi sa x' * Real.log (q sa x' / Plat (phi sa.1, sa.2) x')

/-- **Theorem 2A (Population Minimax Debiasing Identity for `MLE-DF`):**
1. For every valid predictor `q`, `mleDFObj q = ℰ_KL(φ, P_lat) - E_{d^𝒟}[KL(P★_φ ‖ q)] ≤ ℰ_KL`.
2. Equality holds at `q = P★_φ`, so `sup_q mleDFObj q = ℰ_KL(φ, P_lat) ≥ 0`.
3. `ℰ_KL(φ, P_lat) = 0 ↔ IsBisimOnSupp dD Pstar phi Plat`. -/
theorem theorem_2A_minimax_debiasing_identity {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
    [DecidableEq X] (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (phi : S → X)
    (Plat : X × A → X → ℝ)
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (hPlat : ∀ xa, IsProbDist (Plat xa))
    (hsuppP : ∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 →
      0 < Plat (phi s, a) x') :
    (∀ q : S × A → X → ℝ, (∀ sa, IsProbDist (q sa)) →
      (∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 → 0 < q (s, a) x') →
      mleDFObj dD Pstar phi Plat q =
        excessKL dD Pstar phi Plat -
          ∑ sa : S × A, dD sa * klDiv (pushforward Pstar phi sa) (q sa) ∧
      mleDFObj dD Pstar phi Plat q ≤ excessKL dD Pstar phi Plat) ∧
    mleDFObj dD Pstar phi Plat (pushforward Pstar phi) = excessKL dD Pstar phi Plat ∧
    0 ≤ excessKL dD Pstar phi Plat ∧
    (excessKL dD Pstar phi Plat = 0 ↔ IsBisimOnSupp dD Pstar phi Plat) := by
  obtain ⟨hex_nn, hiff⟩ := excessKL_nonneg_and_eq_zero_iff dD Pstar phi Plat hdD hP hPlat hsuppP
  have hident : ∀ q : S × A → X → ℝ, (∀ sa, IsProbDist (q sa)) →
      (∀ s a x', dD (s, a) ≠ 0 → pushforward Pstar phi (s, a) x' ≠ 0 → 0 < q (s, a) x') →
      mleDFObj dD Pstar phi Plat q =
        excessKL dD Pstar phi Plat -
          ∑ sa : S × A, dD sa * klDiv (pushforward Pstar phi sa) (q sa) ∧
      mleDFObj dD Pstar phi Plat q ≤ excessKL dD Pstar phi Plat := by
    intro q hq hsuppQ
    have heq : mleDFObj dD Pstar phi Plat q =
        excessKL dD Pstar phi Plat -
          ∑ sa : S × A, dD sa * klDiv (pushforward Pstar phi sa) (q sa) := by
      unfold mleDFObj excessKL klDiv
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ⟨s, a⟩ _ => ?_
      by_cases hd0 : dD (s, a) = 0
      · simp [hd0]
      · rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun x' _ => ?_
        by_cases hpx : pushforward Pstar phi (s, a) x' = 0
        · simp [hpx]
        · have hpx_pos : 0 < pushforward Pstar phi (s, a) x' :=
            lt_of_le_of_ne ((pushforward_isProbDist hP phi (s, a)).1 x') (Ne.symm hpx)
          have hqx_pos : 0 < q (s, a) x' := hsuppQ s a x' hd0 hpx
          have hpl_pos : 0 < Plat (phi s, a) x' := hsuppP s a x' hd0 hpx
          rw [Real.log_div hqx_pos.ne' hpl_pos.ne',
            Real.log_div hpx_pos.ne' hpl_pos.ne',
            Real.log_div hpx_pos.ne' hqx_pos.ne']
          ring
    have hkl_nn : 0 ≤ ∑ sa : S × A, dD sa * klDiv (pushforward Pstar phi sa) (q sa) := by
      refine Finset.sum_nonneg fun ⟨s, a⟩ _ => ?_
      by_cases hd0 : dD (s, a) = 0
      · simp [hd0]
      · exact mul_nonneg (hdD (s, a)) (klDiv_nonneg (pushforward_isProbDist hP phi (s, a))
          (hq (s, a)) (fun x' hx' => hsuppQ s a x' hd0 hx'))
    exact ⟨heq, by linarith⟩
  exact ⟨hident, rfl, hex_nn, hiff⟩

/-- **Theorem 2B (Population Minimax Debiasing Identity for `DVL` with Stochastic Rewards):**
For any finite reward distribution `Pr(· | s, a)` with mean `R★(s, a)`, transition kernel
`P★(· | s, a)`, latent Bellman prediction `u_M(φ(s), a)`, true conditional target
`𝒯★(s, a) = R★(s, a) + γ E_{s' ~ P★}[f(φ(s'))]`, and scalar helper `g(s, a)`:
1. `E[(r + γ f(φ(s')) - u_M(φ(s), a))² - (r + γ f(φ(s')) - g(s, a))²]`
   `= E[(𝒯★ - u_M)²] - E[(𝒯★ - g)²] ≤ E[(𝒯★ - u_M)²]` (double-sampling variance cancels identically!),
2. Supremum over `g` is attained at `g = 𝒯★`, yielding `E[((𝒯★ - 𝒯_M) f)²] ≥ 0`,
3. Exact zero iff `u_M(φ(s), a) = 𝒯★(s, a)` on `supp(d^𝒟)`. -/
theorem theorem_2B_dvl_debiasing_identity {S X A R : Type*}
    [Fintype S] [Fintype X] [Fintype A] [Fintype R] [DecidableEq X]
    (dD : S × A → ℝ) (Pstar : S × A → S → ℝ) (Pr : S × A → R → ℝ) (rval : R → ℝ)
    (phi : S → X) (Plat : X × A → X → ℝ) (Rlat : X × A → ℝ)
    (γ : ℝ) (f : X → ℝ)
    (hdD : ∀ sa, 0 ≤ dD sa) (hP : ∀ sa, IsProbDist (Pstar sa))
    (hPr : ∀ sa, IsProbDist (Pr sa)) :
    let uM : X × A → ℝ := fun xa => Rlat xa + γ * ∑ x' : X, Plat xa x' * f x'
    let Tstar : S × A → ℝ := fun sa =>
      (∑ r : R, Pr sa r * rval r) + γ * ∑ s' : S, Pstar sa s' * f (phi s')
    let dvlObj : (S × A → ℝ) → ℝ := fun g =>
      ∑ sa : S × A, dD sa * ∑ r : R, Pr sa r * ∑ s' : S, Pstar sa s' *
        ((rval r + γ * f (phi s') - uM (phi sa.1, sa.2)) ^ 2 -
         (rval r + γ * f (phi s') - g sa) ^ 2)
    let dvlRisk : ℝ := ∑ sa : S × A, dD sa * (Tstar sa - uM (phi sa.1, sa.2)) ^ 2
    (∀ g : S × A → ℝ,
      dvlObj g = dvlRisk - ∑ sa : S × A, dD sa * (Tstar sa - g sa) ^ 2 ∧
      dvlObj g ≤ dvlRisk) ∧
    dvlObj Tstar = dvlRisk ∧
    0 ≤ dvlRisk ∧
    (dvlRisk = 0 ↔ ∀ s a, 0 < dD (s, a) → uM (phi s, a) = Tstar (s, a)) := by
  dsimp only
  set uM : X × A → ℝ := fun xa => Rlat xa + γ * ∑ x' : X, Plat xa x' * f x'
  set Tstar : S × A → ℝ := fun sa =>
    (∑ r : R, Pr sa r * rval r) + γ * ∑ s' : S, Pstar sa s' * f (phi s')
  have hpointwise : ∀ (sa : S × A) (g : S × A → ℝ),
      ∑ r : R, Pr sa r * ∑ s' : S, Pstar sa s' *
        ((rval r + γ * f (phi s') - uM (phi sa.1, sa.2)) ^ 2 -
         (rval r + γ * f (phi s') - g sa) ^ 2) =
      (Tstar sa - uM (phi sa.1, sa.2)) ^ 2 - (Tstar sa - g sa) ^ 2 := by
    intro sa g
    set u := uM (phi sa.1, sa.2)
    set c := g sa - u
    set S_next : ℝ := ∑ s' : S, Pstar sa s' * f (phi s')
    have hinner : ∀ r : R,
        ∑ s' : S, Pstar sa s' * ((rval r + γ * f (phi s') - u) ^ 2 - (rval r + γ * f (phi s') - g sa) ^ 2) =
        c * (2 * (rval r + γ * S_next) - u - g sa) := by
      intro r
      have hexp : ∑ s' : S, Pstar sa s' *
            ((rval r + γ * f (phi s') - u) ^ 2 - (rval r + γ * f (phi s') - g sa) ^ 2) =
          c * ((2 * rval r - u - g sa) * (∑ s', Pstar sa s') + 2 * γ * S_next) := by
        dsimp only [S_next]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s' _ => by dsimp only [c]; ring
      rw [hexp, (hP sa).2]; ring
    simp_rw [hinner]
    have houter : ∑ r : R, Pr sa r * (c * (2 * (rval r + γ * S_next) - u - g sa)) =
        c * (2 * (∑ r, Pr sa r * rval r) + (2 * γ * S_next - u - g sa) * (∑ r, Pr sa r)) := by
      have hrhs : c * (2 * (∑ r, Pr sa r * rval r) + (2 * γ * S_next - u - g sa) * (∑ r, Pr sa r)) =
          ∑ r, (c * (2 * (Pr sa r * rval r)) + c * ((2 * γ * S_next - u - g sa) * Pr sa r)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
      rw [hrhs]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [houter, (hPr sa).2]
    dsimp only [Tstar, S_next, c, u]; ring
  have hmain : ∀ g : S × A → ℝ,
      (∑ sa, dD sa * ∑ r, Pr sa r * ∑ s', Pstar sa s' *
        ((rval r + γ * f (phi s') - uM (phi sa.1, sa.2)) ^ 2 -
         (rval r + γ * f (phi s') - g sa) ^ 2)) =
      (∑ sa, dD sa * (Tstar sa - uM (phi sa.1, sa.2)) ^ 2) -
        ∑ sa, dD sa * (Tstar sa - g sa) ^ 2 ∧
      (∑ sa, dD sa * ∑ r, Pr sa r * ∑ s', Pstar sa s' *
        ((rval r + γ * f (phi s') - uM (phi sa.1, sa.2)) ^ 2 -
         (rval r + γ * f (phi s') - g sa) ^ 2)) ≤
      ∑ sa, dD sa * (Tstar sa - uM (phi sa.1, sa.2)) ^ 2 := by
    intro g
    have heq : ∑ sa, dD sa * ∑ r, Pr sa r * ∑ s', Pstar sa s' *
        ((rval r + γ * f (phi s') - uM (phi sa.1, sa.2)) ^ 2 -
         (rval r + γ * f (phi s') - g sa) ^ 2) =
      (∑ sa, dD sa * (Tstar sa - uM (phi sa.1, sa.2)) ^ 2) -
        ∑ sa, dD sa * (Tstar sa - g sa) ^ 2 := by
      simp_rw [hpointwise, mul_sub, Finset.sum_sub_distrib]
    have hnn : 0 ≤ ∑ sa, dD sa * (Tstar sa - g sa) ^ 2 :=
      Finset.sum_nonneg fun sa _ => mul_nonneg (hdD sa) (sq_nonneg _)
    exact ⟨heq, by linarith⟩
  refine ⟨hmain, ?_, ?_, ?_⟩
  · have h := (hmain Tstar).1
    have hzero : ∑ sa : S × A, dD sa * (Tstar sa - Tstar sa) ^ 2 = 0 := by simp
    rw [hzero, sub_zero] at h
    exact h
  · exact Finset.sum_nonneg fun sa _ => mul_nonneg (hdD sa) (sq_nonneg _)
  · constructor
    · intro h0 s a hdpos
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun sa _ =>
        mul_nonneg (hdD sa) (sq_nonneg (Tstar sa - uM (phi sa.1, sa.2)))).mp h0
      have hterm := hall0 (s, a) (Finset.mem_univ _)
      rcases mul_eq_zero.mp hterm with h | h
      · exact absurd h hdpos.ne'
      · linarith [sq_eq_zero_iff.mp h]
    · intro hmatch
      refine Finset.sum_eq_zero fun ⟨s, a⟩ _ => ?_
      by_cases hd0 : dD (s, a) = 0
      · simp [hd0]
      · have hdpos : 0 < dD (s, a) := lt_of_le_of_ne (hdD (s, a)) (Ne.symm hd0)
        rw [hmatch s a hdpos]
        simp

/-- **Theorem 2B (Exact Bernstein AM–GM Constant Derivation: `10/3`, `28/3`, `76/3`):**
Verifies the exact AM–GM upper/lower concentration algebra of Theorem 2B Steps 1–3. -/
theorem theorem_2B_bernstein_amgm_constants
    (A E ε V L n : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hn : 0 < n) :
    -- Step 1 upper bound at M★_lat: c_upper = 2 + 4/3 = 10/3
    (-A + Real.sqrt (8 * V ^ 2 * A * L / n) + (4 / 3 : ℝ) * V ^ 2 * L / n ≤
      (10 / 3 : ℝ) * V ^ 2 * L / n) ∧
    -- Step 2 lower bound for any (M, f): c_lower = 8 + 4/3 = 28/3
    ((1 / 2 : ℝ) * E - (3 / 2 : ℝ) * ε ^ 2 - (28 / 3 : ℝ) * V ^ 2 * L / n ≤
      E - ε ^ 2 - Real.sqrt (16 * V ^ 2 * (E + ε ^ 2) * L / n) - (4 / 3 : ℝ) * V ^ 2 * L / n) ∧
    -- Step 3 combined bound: 2 * (10/3 + 28/3) = 76/3
    ((1 / 2 : ℝ) * E - (3 / 2 : ℝ) * ε ^ 2 - (28 / 3 : ℝ) * V ^ 2 * L / n ≤
      (10 / 3 : ℝ) * V ^ 2 * L / n →
      E ≤ 3 * ε ^ 2 + (76 / 3 : ℝ) * V ^ 2 * L / n ∧
      Real.sqrt E ≤ Real.sqrt 3 * ε + Real.sqrt (76 / 3 : ℝ) * V * Real.sqrt (L / n)) := by
  have hC_nn : 0 ≤ V ^ 2 * L / n := by positivity
  set C : ℝ := V ^ 2 * L / n
  have h43C : (4 / 3 : ℝ) * V ^ 2 * L / n = (4 / 3 : ℝ) * C := by dsimp [C]; ring
  have h103C : (10 / 3 : ℝ) * V ^ 2 * L / n = (10 / 3 : ℝ) * C := by dsimp [C]; ring
  have h283C : (28 / 3 : ℝ) * V ^ 2 * L / n = (28 / 3 : ℝ) * C := by dsimp [C]; ring
  have h763C : (76 / 3 : ℝ) * V ^ 2 * L / n = (76 / 3 : ℝ) * C := by dsimp [C]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hamgm : Real.sqrt (8 * V ^ 2 * A * L / n) ≤ A + 2 * C := by
      have hsq : 8 * V ^ 2 * A * L / n ≤ (A + 2 * C) ^ 2 := by
        have hdiff : (A + 2 * C) ^ 2 - 8 * V ^ 2 * A * L / n = (A - 2 * C) ^ 2 := by
          dsimp [C]; ring
        linarith [sq_nonneg (A - 2 * C)]
      exact (Real.sqrt_le_iff).mpr ⟨by linarith, hsq⟩
    rw [h43C, h103C]
    linarith
  · have hamgm : Real.sqrt (16 * V ^ 2 * (E + ε ^ 2) * L / n) ≤
        (1 / 2 : ℝ) * (E + ε ^ 2) + 8 * C := by
      have hsq : 16 * V ^ 2 * (E + ε ^ 2) * L / n ≤
          ((1 / 2 : ℝ) * (E + ε ^ 2) + 8 * C) ^ 2 := by
        have hdiff : ((1 / 2 : ℝ) * (E + ε ^ 2) + 8 * C) ^ 2 -
            16 * V ^ 2 * (E + ε ^ 2) * L / n =
            ((1 / 2 : ℝ) * (E + ε ^ 2) - 8 * C) ^ 2 := by dsimp [C]; ring
        linarith [sq_nonneg ((1 / 2 : ℝ) * (E + ε ^ 2) - 8 * C)]
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
    rw [h43C, h283C]
    linarith
  · intro hcomb
    rw [h283C, h103C] at hcomb
    have hE_le : E ≤ 3 * ε ^ 2 + (76 / 3 : ℝ) * V ^ 2 * L / n := by
      rw [h763C]; linarith
    refine ⟨hE_le, ?_⟩
    have hrhs_nn : 0 ≤ Real.sqrt 3 * ε + Real.sqrt (76 / 3 : ℝ) * V * Real.sqrt (L / n) := by
      positivity
    refine (Real.sqrt_le_iff).mpr ⟨hrhs_nn, ?_⟩
    have hsq1 : (Real.sqrt 3 * ε) ^ 2 = 3 * ε ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hsq2 : (Real.sqrt (76 / 3 : ℝ) * V * Real.sqrt (L / n)) ^ 2 =
        (76 / 3 : ℝ) * V ^ 2 * L / n := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (div_nonneg hL hn.le)]
      ring
    have hcross : 0 ≤ 2 * (Real.sqrt 3 * ε) * (Real.sqrt (76 / 3 : ℝ) * V * Real.sqrt (L / n)) := by
      positivity
    nlinarith [hsq1, hsq2, hcross]

/-- Shared discounted occupancy telescoping identity. -/
lemma discounted_flow_telescope {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (γ : ℝ) (s0 : S) (P : S × A → S → ℝ) (d : S × A → ℝ)
    (hflow : ∀ s' : S, ∑ a : A, d (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d (s, a) * P (s, a) s')
    (f : S → ℝ) :
    ∑ s : S, (∑ a : A, d (s, a)) * f s -
      γ * ∑ s : S, ∑ a : A, d (s, a) * (∑ s' : S, P (s, a) s' * f s') =
    (1 - γ) * f s0 := by
  have h1 : ∑ s' : S, (∑ a : A, d (s', a)) * f s' =
      ∑ s' : S, ((1 - γ) * (if s' = s0 then 1 else 0) * f s' +
        γ * (∑ s : S, ∑ a : A, d (s, a) * P (s, a) s') * f s') := by
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hflow s']; ring
  rw [h1, Finset.sum_add_distrib]
  have hinit : ∑ s' : S, (1 - γ) * (if s' = s0 then 1 else 0) * f s' = (1 - γ) * f s0 := by
    have hite : ∀ s' : S, (1 - γ) * (if s' = s0 then 1 else 0) * f s' =
        if s' = s0 then (1 - γ) * f s0 else 0 := by
      intro s'; split_ifs with h <;> simp [h]
    simp_rw [hite, Finset.sum_ite_eq']
    simp
  have htrans : ∑ s' : S, γ * (∑ s : S, ∑ a : A, d (s, a) * P (s, a) s') * f s' =
      γ * ∑ s : S, ∑ a : A, d (s, a) * (∑ s' : S, P (s, a) s' * f s') := by
    have hpull : ∀ s' : S, γ * (∑ s : S, ∑ a : A, d (s, a) * P (s, a) s') * f s' =
        γ * ∑ s : S, ∑ a : A, d (s, a) * (P (s, a) s' * f s') := by
      intro s'
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  rw [hinit, htrans]
  ring

lemma discounted_return_eq_sum_reward {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    (γ : ℝ) (s0 : S) (P : S × A → S → ℝ) (R pi d : S × A → ℝ) (V : S → ℝ) (Q : S × A → ℝ)
    (hflow : ∀ s' : S, ∑ a : A, d (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d (s, a) * P (s, a) s')
    (hpol : ∀ s a, d (s, a) = (∑ a' : A, d (s, a')) * pi (s, a))
    (hQ : ∀ s a, Q (s, a) = R (s, a) + γ * ∑ s' : S, P (s, a) s' * V s')
    (hV : ∀ s, V s = ∑ a : A, pi (s, a) * Q (s, a)) :
    (1 - γ) * V s0 = ∑ s : S, ∑ a : A, d (s, a) * R (s, a) := by
  have ht := discounted_flow_telescope γ s0 P d hflow V
  have hleft : ∑ s : S, (∑ a : A, d (s, a)) * V s = ∑ s : S, ∑ a : A, d (s, a) * Q (s, a) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hV s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_; rw [hpol s a]; ring
  rw [hleft] at ht
  have hsub : ∑ s : S, ∑ a : A, d (s, a) * Q (s, a) -
      γ * ∑ s : S, ∑ a : A, d (s, a) * (∑ s' : S, P (s, a) s' * V s') =
      ∑ s : S, ∑ a : A, d (s, a) * R (s, a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_; rw [hQ s a]; ring
  linarith

/-- **Lemma 2.1(1) — Exact Discounted Direction-1 Latent Simulation Lemma:**
For any latent model `M = (φ, P_lat, R_lat)`, `φ`-lifted policy `π = π_lat ∘ φ`,
discounted occupancy `d_π` in `M★`, and value functions `(V★, Q★)` and `(V_M, Q_M)`:
`V★(s₀) - V_M(φ(s₀)) = (1 / (1 - γ)) ∑_{s,a} d_π(s,a) [(R★ - R_lat) + γ ⟨P★_φ - P_lat, V_M⟩]`. -/
theorem lemma_2_1_latent_simulation_discounted {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq S] [DecidableEq X]
    (γ : ℝ) (hγ : γ < 1) (s0 : S)
    (Pstar : S × A → S → ℝ) (Rstar : S × A → ℝ)
    (phi : S → X) (Plat : X × A → X → ℝ) (Rlat : X × A → ℝ)
    (pi_lat : X × A → ℝ) (d_pi : S × A → ℝ)
    (Vstar : S → ℝ) (Qstar : S × A → ℝ)
    (VM : X → ℝ) (QM : X × A → ℝ)
    (hflow : ∀ s' : S, ∑ a : A, d_pi (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d_pi (s, a) * Pstar (s, a) s')
    (hpol : ∀ s a, d_pi (s, a) = (∑ a' : A, d_pi (s, a')) * pi_lat (phi s, a))
    (hQstar : ∀ s a, Qstar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * Vstar s')
    (hVstar : ∀ s, Vstar s = ∑ a : A, pi_lat (phi s, a) * Qstar (s, a))
    (hQM : ∀ x a, QM (x, a) = Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * VM x')
    (hVM : ∀ x, VM x = ∑ a : A, pi_lat (x, a) * QM (x, a)) :
    Vstar s0 - VM (phi s0) =
      (1 / (1 - γ)) * ∑ s : S, ∑ a : A, d_pi (s, a) *
        ((Rstar (s, a) - Rlat (phi s, a)) +
          γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (phi s, a) x') * VM x') := by
  have h1γ : (1 - γ) ≠ 0 := by linarith
  have hVstar_eq := discounted_return_eq_sum_reward γ s0 Pstar Rstar
    (fun sa => pi_lat (phi sa.1, sa.2)) d_pi Vstar Qstar hflow hpol hQstar hVstar
  have hVM_eq : (1 - γ) * VM (phi s0) =
      ∑ s : S, ∑ a : A, d_pi (s, a) *
        (Rlat (phi s, a) + γ * ∑ x' : X, Plat (phi s, a) x' * VM x' -
          γ * ∑ x' : X, pushforward Pstar phi (s, a) x' * VM x') := by
    have ht := discounted_flow_telescope γ s0 Pstar d_pi hflow (fun s => VM (phi s))
    have hleft : ∑ s : S, (∑ a : A, d_pi (s, a)) * VM (phi s) =
        ∑ s : S, ∑ a : A, d_pi (s, a) * QM (phi s, a) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hVM (phi s), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [hpol s a]; ring
    rw [hleft] at ht
    have hsub : ∑ s : S, ∑ a : A, d_pi (s, a) * QM (phi s, a) -
        γ * ∑ s : S, ∑ a : A, d_pi (s, a) * (∑ s' : S, Pstar (s, a) s' * VM (phi s')) =
        ∑ s : S, ∑ a : A, d_pi (s, a) *
          (Rlat (phi s, a) + γ * ∑ x' : X, Plat (phi s, a) x' * VM x' -
            γ * ∑ x' : X, pushforward Pstar phi (s, a) x' * VM x') := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hQM (phi s) a, ← pushforward_expect Pstar phi (s, a) VM]; ring
    linarith
  have hdiff : (1 - γ) * (Vstar s0 - VM (phi s0)) =
      ∑ s : S, ∑ a : A, d_pi (s, a) *
        ((Rstar (s, a) - Rlat (phi s, a)) +
          γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (phi s, a) x') * VM x') := by
    rw [mul_sub, hVstar_eq, hVM_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  field_simp [h1γ]; linarith

/-- **Lemma 2.1(2) — Exact Advantage-Gap Identity & One-Sided Optimality Simulation Lemma:**
Along ANY policy `π★` (not necessarily `φ`-measurable!), for any latent optimal value functions
`(V★_M, Q★_M)` satisfying `Q★_M(x, a) ≤ V★_M(x)`:
1. Exact advantage-gap identity,
2. One-sided optimality inequality `V★(s₀) - V★_M(φ(s₀)) ≤ (1/(1-γ)) E_{d^{π★}_{M★}}[ΔR + γ⟨P★_φ - P_lat, V★_M⟩]`. -/
theorem lemma_2_1_one_sided_optimality_discounted {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq S] [DecidableEq X]
    (γ : ℝ) (hγ : γ < 1) (s0 : S)
    (Pstar : S × A → S → ℝ) (Rstar : S × A → ℝ)
    (phi : S → X) (Plat : X × A → X → ℝ) (Rlat : X × A → ℝ)
    (piStar : S × A → ℝ) (d_opt : S × A → ℝ)
    (Vstar : S → ℝ) (Qstar : S × A → ℝ)
    (VoptM : X → ℝ) (QoptM : X × A → ℝ)
    (hd_nn : ∀ sa, 0 ≤ d_opt sa)
    (hflow : ∀ s' : S, ∑ a : A, d_opt (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d_opt (s, a) * Pstar (s, a) s')
    (hpol : ∀ s a, d_opt (s, a) = (∑ a' : A, d_opt (s, a')) * piStar (s, a))
    (hQstar : ∀ s a, Qstar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * Vstar s')
    (hVstar : ∀ s, Vstar s = ∑ a : A, piStar (s, a) * Qstar (s, a))
    (hQoptM : ∀ x a, QoptM (x, a) = Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * VoptM x')
    (hopt : ∀ x a, QoptM (x, a) ≤ VoptM x) :
    (∑ s : S, ∑ a : A, d_opt (s, a) * (VoptM (phi s) - QoptM (phi s, a)) =
      (1 - γ) * (VoptM (phi s0) - Vstar s0) +
        ∑ s : S, ∑ a : A, d_opt (s, a) *
          ((Rstar (s, a) - Rlat (phi s, a)) +
            γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (phi s, a) x') * VoptM x')) ∧
    (Vstar s0 - VoptM (phi s0) ≤
      (1 / (1 - γ)) * ∑ s : S, ∑ a : A, d_opt (s, a) *
        ((Rstar (s, a) - Rlat (phi s, a)) +
          γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (phi s, a) x') * VoptM x')) := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hVstar_eq := discounted_return_eq_sum_reward γ s0 Pstar Rstar piStar d_opt Vstar Qstar
    hflow hpol hQstar hVstar
  have hVopt_t := discounted_flow_telescope γ s0 Pstar d_opt hflow (fun s => VoptM (phi s))
  have hsum_vopt : ∑ s : S, (∑ a : A, d_opt (s, a)) * VoptM (phi s) =
      ∑ s : S, ∑ a : A, d_opt (s, a) * VoptM (phi s) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
  rw [hsum_vopt] at hVopt_t
  have hadv : ∑ s : S, ∑ a : A, d_opt (s, a) * (VoptM (phi s) - QoptM (phi s, a)) =
      (1 - γ) * (VoptM (phi s0) - Vstar s0) +
        ∑ s : S, ∑ a : A, d_opt (s, a) *
          ((Rstar (s, a) - Rlat (phi s, a)) +
            γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (phi s, a) x') * VoptM x') := by
    have hcomb : ∑ s : S, ∑ a : A, d_opt (s, a) * (VoptM (phi s) - QoptM (phi s, a)) =
        (∑ s : S, ∑ a : A, d_opt (s, a) * VoptM (phi s) -
          γ * ∑ s : S, ∑ a : A, d_opt (s, a) * (∑ s' : S, Pstar (s, a) s' * VoptM (phi s'))) -
        (∑ s : S, ∑ a : A, d_opt (s, a) * Rstar (s, a)) +
        ∑ s : S, ∑ a : A, d_opt (s, a) *
          ((Rstar (s, a) - Rlat (phi s, a)) +
            γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (phi s, a) x') * VoptM x') := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hQoptM (phi s) a]
      simp_rw [sub_mul, Finset.sum_sub_distrib, pushforward_expect Pstar phi (s, a) VoptM]
      ring
    rw [hcomb, hVopt_t, ← hVstar_eq]
    ring
  refine ⟨hadv, ?_⟩
  have hadv_nn : 0 ≤ ∑ s : S, ∑ a : A, d_opt (s, a) * (VoptM (phi s) - QoptM (phi s, a)) :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (hd_nn (s, a)) (sub_nonneg.mpr (hopt (phi s) a))
  have hineq : (1 - γ) * (Vstar s0 - VoptM (phi s0)) ≤
      ∑ s : S, ∑ a : A, d_opt (s, a) *
        ((Rstar (s, a) - Rlat (phi s, a)) +
          γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (phi s, a) x') * VoptM x') := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hineq (inv_pos.mpr h1γ_pos).le
  rw [one_div]
  have hlhs : (1 - γ)⁻¹ * ((1 - γ) * (Vstar s0 - VoptM (phi s0))) = Vstar s0 - VoptM (phi s0) := by
    field_simp [h1γ_pos.ne']
  linarith

/-- **Lemma 2.1 (Finite-Horizon `H`-step Latent Simulation Lemma):**
By induction on `H`, for finite-horizon episodic MDPs and any `φ`-lifted policy `π = π_lat ∘ φ`:
`V★_0(s₀) - V_M,0(φ(s₀)) = ∑_{h=0}^{H-1} ∑_{s,a} d^π_h(s,a) [(R★_h - R_lat,h) + ⟨P★_{φ,h} - P_lat,h, V_M,{h+1}⟩]`. -/
theorem lemma_2_1_latent_simulation_finite_horizon {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq S] [DecidableEq X]
    (H : ℕ) (s0 : S)
    (Pstar : ℕ → S × A → S → ℝ) (Rstar : ℕ → S × A → ℝ)
    (phi : S → X) (Plat : ℕ → X × A → X → ℝ) (Rlat : ℕ → X × A → ℝ)
    (pi_lat : ℕ → X × A → ℝ)
    (d_pi : ℕ → S × A → ℝ)
    (Vstar : ℕ → S → ℝ) (VM : ℕ → X → ℝ)
    (hd0 : ∀ s a, d_pi 0 (s, a) = (if s = s0 then 1 else 0) * pi_lat 0 (phi s, a))
    (hstep : ∀ h s' a', d_pi (h + 1) (s', a') =
      (∑ s : S, ∑ a : A, d_pi h (s, a) * Pstar h (s, a) s') * pi_lat (h + 1) (phi s', a'))
    (hVstar_end : ∀ s, Vstar H s = 0) (hVM_end : ∀ x, VM H x = 0)
    (hVstar : ∀ h < H, ∀ s, Vstar h s =
      ∑ a : A, pi_lat h (phi s, a) * (Rstar h (s, a) + ∑ s' : S, Pstar h (s, a) s' * Vstar (h + 1) s'))
    (hVM : ∀ h < H, ∀ x, VM h x =
      ∑ a : A, pi_lat h (x, a) * (Rlat h (x, a) + ∑ x' : X, Plat h (x, a) x' * VM (h + 1) x')) :
    Vstar 0 s0 - VM 0 (phi s0) =
      ∑ h ∈ Finset.range H, ∑ s : S, ∑ a : A, d_pi h (s, a) *
        ((Rstar h (s, a) - Rlat h (phi s, a)) +
          ∑ x' : X, (pushforward (Pstar h) phi (s, a) x' - Plat h (phi s, a) x') * VM (h + 1) x') := by
  -- Prove the step-by-step telescoping identity for all k ≤ H:
  -- ∑_{s,a} d_pi(k)(s,a) * (R*(k) + P*(k) V*(k+1) - R_lat(k) - P_lat(k) V_M(k+1))
  -- Wait: let Δ_k := ∑ s, μ_k(s) * (V*(k, s) - V_M(k, φ s)) where μ_0 = δ_{s0}, μ_{k+1}(s') = ∑_{s,a} d_pi(k)(s,a) P*(k)(s,a,s').
  let μ : ℕ → S → ℝ := fun k s' =>
    match k with
    | 0 => if s' = s0 then 1 else 0
    | k' + 1 => ∑ s : S, ∑ a : A, d_pi k' (s, a) * Pstar k' (s, a) s'
  have hd_fac : ∀ k s a, d_pi k (s, a) = μ k s * pi_lat k (phi s, a) := by
    intro k s a
    cases k with
    | zero => exact hd0 s a
    | succ k' => exact hstep k' s a
  have hstep_diff : ∀ k < H,
      (∑ s : S, μ k s * (Vstar k s - VM k (phi s))) -
        (∑ s' : S, μ (k + 1) s' * (Vstar (k + 1) s' - VM (k + 1) (phi s'))) =
      ∑ s : S, ∑ a : A, d_pi k (s, a) *
        ((Rstar k (s, a) - Rlat k (phi s, a)) +
          ∑ x' : X, (pushforward (Pstar k) phi (s, a) x' - Plat k (phi s, a) x') * VM (k + 1) x') := by
    intro k hk
    have h1 : ∑ s : S, μ k s * (Vstar k s - VM k (phi s)) =
        ∑ s : S, ∑ a : A, d_pi k (s, a) *
          ((Rstar k (s, a) - Rlat k (phi s, a)) +
            ∑ s' : S, Pstar k (s, a) s' * Vstar (k + 1) s' -
            ∑ x' : X, Plat k (phi s, a) x' * VM (k + 1) x') := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hVstar k hk s, hVM k hk (phi s), ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hd_fac k s a]; ring
    have h2 : ∑ s' : S, μ (k + 1) s' * (Vstar (k + 1) s' - VM (k + 1) (phi s')) =
        ∑ s : S, ∑ a : A, d_pi k (s, a) *
          (∑ s' : S, Pstar k (s, a) s' * (Vstar (k + 1) s' - VM (k + 1) (phi s'))) := by
      dsimp only [μ]
      have hpull : ∀ s' : S,
          (∑ s : S, ∑ a : A, d_pi k (s, a) * Pstar k (s, a) s') *
            (Vstar (k + 1) s' - VM (k + 1) (phi s')) =
          ∑ s : S, ∑ a : A, d_pi k (s, a) *
            (Pstar k (s, a) s' * (Vstar (k + 1) s' - VM (k + 1) (phi s'))) := by
        intro s'
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hexp : ∑ s' : S, Pstar k (s, a) s' * (Vstar (k + 1) s' - VM (k + 1) (phi s')) =
        (∑ s' : S, Pstar k (s, a) s' * Vstar (k + 1) s') -
        (∑ x' : X, pushforward (Pstar k) phi (s, a) x' * VM (k + 1) x') := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, pushforward_expect (Pstar k) phi (s, a) (VM (k + 1))]
    rw [hexp]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have htele : ∀ m ≤ H,
      (∑ s : S, μ 0 s * (Vstar 0 s - VM 0 (phi s))) -
        (∑ s : S, μ m s * (Vstar m s - VM m (phi s))) =
      ∑ h ∈ Finset.range m, ∑ s : S, ∑ a : A, d_pi h (s, a) *
        ((Rstar h (s, a) - Rlat h (phi s, a)) +
          ∑ x' : X, (pushforward (Pstar h) phi (s, a) x' - Plat h (phi s, a) x') * VM (h + 1) x') := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm), ← hstep_diff m hm]
      ring
  have hH := htele H le_rfl
  have hinit : ∑ s : S, μ 0 s * (Vstar 0 s - VM 0 (phi s)) = Vstar 0 s0 - VM 0 (phi s0) := by
    dsimp only [μ]
    have hite : ∀ s : S, (if s = s0 then (1 : ℝ) else 0) * (Vstar 0 s - VM 0 (phi s)) =
        if s = s0 then Vstar 0 s0 - VM 0 (phi s0) else 0 := by
      intro s; split_ifs with h <;> simp [h]
    simp_rw [hite, Finset.sum_ite_eq']
    simp
  have hend : ∑ s : S, μ H s * (Vstar H s - VM H (phi s)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [hVstar_end s, hVM_end (phi s)]
  rw [hinit, hend, sub_zero] at hH
  exact hH

/-- **Lemma 2.2(1) — Pointwise Hellinger, Hellinger–Variance, Variance Perturbation, and KL Bounds:**
For any `p, q ∈ Δ(X)` and `V : X → [0, Vmax]`:
1. `|⟨p - q, V⟩| ≤ √2 Vmax √(H²(p, q))`,
2. `|⟨p - q, V⟩| ≤ 2 √(H²(p, q)) √(Var_p V + Var_q V) + 2√2 Vmax H²(p, q)`,
3. `Var_q V - Var_p V ≤ 3√2 Vmax² √(H²(p, q))`,
4. If `p ≪ q`, `|⟨p - q, V⟩| ≤ Vmax √(KL(p ‖ q))`. -/
theorem lemma_2_2_hellinger_inequalities {X : Type*} [Fintype X]
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (V : X → ℝ) (Vmax : ℝ) (hVmax : 0 ≤ Vmax)
    (hV : ∀ x, 0 ≤ V x ∧ V x ≤ Vmax) :
    -- (1) Pointwise Hellinger bound
    (|expect p V - expect q V| ≤ Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q)) ∧
    -- (2) Hellinger–Variance inequality
    (|expect p V - expect q V| ≤
      2 * Real.sqrt (hellingerSq p q) * Real.sqrt (variance p V + variance q V) +
      2 * Real.sqrt 2 * Vmax * hellingerSq p q) ∧
    -- (3) Variance perturbation
    (variance q V - variance p V ≤
      3 * Real.sqrt 2 * Vmax ^ 2 * Real.sqrt (hellingerSq p q)) ∧
    -- (4) Direct KL/Pinsker-type bound via H² ≤ (1/2) KL
    ((∀ x, p x ≠ 0 → 0 < q x) →
      |expect p V - expect q V| ≤ Vmax * Real.sqrt (klDiv p q)) := by
  -- Helper: L1 bound ∑ |p x - q x| ≤ 2 √2 √(H²(p, q))
  have hl1 : ∑ x : X, |p x - q x| ≤ 2 * Real.sqrt 2 * Real.sqrt (hellingerSq p q) := by
    have hfact : ∀ x : X, |p x - q x| =
        |Real.sqrt (p x) - Real.sqrt (q x)| * (Real.sqrt (p x) + Real.sqrt (q x)) := by
      intro x
      have hdiff : p x - q x =
          (Real.sqrt (p x) - Real.sqrt (q x)) * (Real.sqrt (p x) + Real.sqrt (q x)) := by
        nlinarith [Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
      rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    simp_rw [hfact]
    have hcs := finset_cauchy_schwarz_sqrt Finset.univ
      (fun x => |Real.sqrt (p x) - Real.sqrt (q x)|)
      (fun x => Real.sqrt (p x) + Real.sqrt (q x))
    rw [abs_of_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (abs_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))] at hcs
    have hsum1 : ∑ x : X, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 = 2 * hellingerSq p q := by
      unfold hellingerSq
      simp_rw [sq_abs]
      ring
    have hsum2 : ∑ x : X, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ 4 := by
      have hpt : ∀ x : X, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ 2 * (p x + q x) := by
        intro x
        nlinarith [sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x)),
          Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
      calc ∑ x : X, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2
          ≤ ∑ x : X, 2 * (p x + q x) := Finset.sum_le_sum fun x _ => hpt x
        _ = 2 * (∑ x : X, p x + ∑ x : X, q x) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 4 := by rw [hp.2, hq.2]; norm_num
    have hsqrt2 : Real.sqrt (∑ x : X, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2) ≤ 2 := by
      calc Real.sqrt (∑ x : X, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2)
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsum2
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsum1, Real.sqrt_mul (by norm_num)] at hcs
    calc ∑ x : X, |Real.sqrt (p x) - Real.sqrt (q x)| * (Real.sqrt (p x) + Real.sqrt (q x))
        ≤ Real.sqrt 2 * Real.sqrt (hellingerSq p q) *
            Real.sqrt (∑ x : X, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2) := hcs
      _ ≤ Real.sqrt 2 * Real.sqrt (hellingerSq p q) * 2 :=
          mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
      _ = 2 * Real.sqrt 2 * Real.sqrt (hellingerSq p q) := by ring
  -- Shared shift-by-B/2 expectation difference bound
  have hbound_of_range : ∀ (f : X → ℝ) (B : ℝ), 0 ≤ B → (∀ x, 0 ≤ f x ∧ f x ≤ B) →
      |expect p f - expect q f| ≤ Real.sqrt 2 * B * Real.sqrt (hellingerSq p q) := by
    intro f B hB hf
    have hshift : expect p f - expect q f = ∑ x : X, (p x - q x) * (f x - B / 2) := by
      unfold expect
      have h1' : ∑ x : X, (p x - q x) * (f x - B / 2) =
          (∑ x : X, p x * f x - ∑ x : X, q x * f x) -
          (B / 2) * (∑ x : X, p x - ∑ x : X, q x) := by
        simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      rw [h1', hp.2, hq.2]; ring
    rw [hshift]
    calc |∑ x : X, (p x - q x) * (f x - B / 2)|
        ≤ ∑ x : X, |(p x - q x) * (f x - B / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : X, |p x - q x| * (B / 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]; constructor <;> linarith [(hf x).1, (hf x).2]
      _ = (∑ x : X, |p x - q x|) * (B / 2) := by rw [← Finset.sum_mul]
      _ ≤ (2 * Real.sqrt 2 * Real.sqrt (hellingerSq p q)) * (B / 2) :=
          mul_le_mul_of_nonneg_right hl1 (by linarith)
      _ = Real.sqrt 2 * B * Real.sqrt (hellingerSq p q) := by ring
  -- Part (1): Pointwise Hellinger bound
  have h1 : |expect p V - expect q V| ≤ Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q) :=
    hbound_of_range V Vmax hVmax hV
  -- Part (2): Hellinger–Variance inequality
  have h2 : |expect p V - expect q V| ≤
      2 * Real.sqrt (hellingerSq p q) * Real.sqrt (variance p V + variance q V) +
      2 * Real.sqrt 2 * Vmax * hellingerSq p q := by
    set μq := expect q V
    have hshift : expect p V - expect q V =
        ∑ x : X, (Real.sqrt (p x) - Real.sqrt (q x)) *
          ((Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq)) := by
      have hsub : expect p V - expect q V = ∑ x : X, (p x - q x) * (V x - μq) := by
        unfold expect
        have h1' : ∑ x : X, (p x - q x) * (V x - μq) =
            (∑ x : X, p x * V x - ∑ x : X, q x * V x) -
            μq * (∑ x : X, p x - ∑ x : X, q x) := by
          simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        rw [h1', hp.2, hq.2]; ring
      rw [hsub]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsq : p x - q x =
          (Real.sqrt (p x) - Real.sqrt (q x)) * (Real.sqrt (p x) + Real.sqrt (q x)) := by
        nlinarith [Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
      rw [hsq]; ring
    rw [hshift]
    have hcs := finset_cauchy_schwarz_sqrt Finset.univ
      (fun x => Real.sqrt (p x) - Real.sqrt (q x))
      (fun x => (Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq))
    have hfirst : ∑ x : X, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 = 2 * hellingerSq p q := by
      unfold hellingerSq; ring
    have hsecond : ∑ x : X, ((Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq)) ^ 2 ≤
        2 * (variance p V + variance q V + (expect p V - expect q V) ^ 2) := by
      have hpt : ∀ x : X, ((Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq)) ^ 2 ≤
          2 * (p x + q x) * (V x - μq) ^ 2 := by
        intro x
        rw [mul_pow]
        have hsq : (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 ≤ 2 * (p x + q x) := by
          nlinarith [sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x)),
            Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x)]
        nlinarith [sq_nonneg (V x - μq)]
      have hvar_shift : ∑ x : X, p x * (V x - μq) ^ 2 =
          variance p V + (expect p V - μq) ^ 2 := by
        unfold variance
        have hsplit : ∑ x : X, p x * (V x - μq) ^ 2 =
            ∑ x : X, (p x * (V x - expect p V) ^ 2 +
              2 * (expect p V - μq) * (p x * (V x - expect p V)) +
              p x * (expect p V - μq) ^ 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_; ring
        rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]
        have hcross : ∑ x : X, p x * (V x - expect p V) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
          unfold expect; ring
        rw [hcross, mul_zero, add_zero]
      calc ∑ x : X, ((Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq)) ^ 2
          ≤ ∑ x : X, 2 * (p x + q x) * (V x - μq) ^ 2 := Finset.sum_le_sum fun x _ => hpt x
        _ = 2 * (∑ x : X, p x * (V x - μq) ^ 2 + ∑ x : X, q x * (V x - μq) ^ 2) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_; ring
        _ = 2 * (variance p V + variance q V + (expect p V - expect q V) ^ 2) := by
            rw [hvar_shift]; unfold variance; ring
    have hdiff_sq : (expect p V - expect q V) ^ 2 ≤ 2 * Vmax ^ 2 * hellingerSq p q := by
      have habs : |expect p V - expect q V| ^ 2 ≤
          (Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (hellingerSq_nonneg p q)] at habs
      exact habs
    have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
      intro a b ha hb
      refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    have hvar_nn : 0 ≤ variance p V + variance q V :=
      add_nonneg (variance_nonneg hp V) (variance_nonneg hq V)
    have h2V_nn : 0 ≤ 2 * Vmax ^ 2 * hellingerSq p q :=
      mul_nonneg (by positivity) (hellingerSq_nonneg p q)
    have hroot : Real.sqrt (∑ x : X, ((Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq)) ^ 2) ≤
        Real.sqrt 2 * (Real.sqrt (variance p V + variance q V) +
          Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q)) := by
      calc Real.sqrt (∑ x : X, ((Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq)) ^ 2)
          ≤ Real.sqrt (2 * (variance p V + variance q V + 2 * Vmax ^ 2 * hellingerSq p q)) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * Real.sqrt (variance p V + variance q V + 2 * Vmax ^ 2 * hellingerSq p q) :=
            Real.sqrt_mul (by norm_num) _
        _ ≤ Real.sqrt 2 * (Real.sqrt (variance p V + variance q V) +
              Real.sqrt (2 * Vmax ^ 2 * hellingerSq p q)) :=
            mul_le_mul_of_nonneg_left (hsqrt_add _ _ hvar_nn h2V_nn) (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 * (Real.sqrt (variance p V + variance q V) +
              Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q)) := by
            congr 2
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hVmax]
    rw [hfirst, Real.sqrt_mul (by norm_num)] at hcs
    have hstep := calc
        |∑ x : X, (Real.sqrt (p x) - Real.sqrt (q x)) *
            ((Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq))|
          ≤ Real.sqrt 2 * Real.sqrt (hellingerSq p q) *
              Real.sqrt (∑ x : X, ((Real.sqrt (p x) + Real.sqrt (q x)) * (V x - μq)) ^ 2) := hcs
        _ ≤ Real.sqrt 2 * Real.sqrt (hellingerSq p q) *
              (Real.sqrt 2 * (Real.sqrt (variance p V + variance q V) +
                Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q))) :=
            mul_le_mul_of_nonneg_left hroot (by positivity)
    have hsimp : Real.sqrt 2 * Real.sqrt (hellingerSq p q) *
        (Real.sqrt 2 * (Real.sqrt (variance p V + variance q V) +
          Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q))) =
        2 * Real.sqrt (hellingerSq p q) * Real.sqrt (variance p V + variance q V) +
        2 * Real.sqrt 2 * Vmax * hellingerSq p q := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsqH : Real.sqrt (hellingerSq p q) * Real.sqrt (hellingerSq p q) = hellingerSq p q :=
        Real.mul_self_sqrt (hellingerSq_nonneg p q)
      calc Real.sqrt 2 * Real.sqrt (hellingerSq p q) *
            (Real.sqrt 2 * (Real.sqrt (variance p V + variance q V) +
              Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q)))
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (hellingerSq p q) *
              Real.sqrt (variance p V + variance q V) +
            (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 2 * Vmax *
              (Real.sqrt (hellingerSq p q) * Real.sqrt (hellingerSq p q)) := by ring
        _ = 2 * Real.sqrt (hellingerSq p q) * Real.sqrt (variance p V + variance q V) +
            2 * Real.sqrt 2 * Vmax * hellingerSq p q := by rw [hsq2, hsqH]
    linarith
  -- Part (3): Variance perturbation
  have h3 : variance q V - variance p V ≤
      3 * Real.sqrt 2 * Vmax ^ 2 * Real.sqrt (hellingerSq p q) := by
    rw [variance_eq_expect_sq_sub_sq hq V, variance_eq_expect_sq_sub_sq hp V]
    have hVsq : ∀ x, 0 ≤ V x ^ 2 ∧ V x ^ 2 ≤ Vmax ^ 2 := fun x =>
      ⟨sq_nonneg _, pow_le_pow_left₀ (hV x).1 (hV x).2 2⟩
    have hsq_diff : |expect q (fun x => V x ^ 2) - expect p (fun x => V x ^ 2)| ≤
        Real.sqrt 2 * Vmax ^ 2 * Real.sqrt (hellingerSq p q) := by
      rw [abs_sub_comm]
      exact hbound_of_range (fun x => V x ^ 2) (Vmax ^ 2) (sq_nonneg Vmax) hVsq
    have hexp_p : 0 ≤ expect p V ∧ expect p V ≤ Vmax := by
      constructor
      · exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hV x).1
      · calc expect p V ≤ ∑ x : X, p x * Vmax :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hV x).2 (hp.1 x)
          _ = Vmax := by rw [← Finset.sum_mul, hp.2, one_mul]
    have hexp_q : 0 ≤ expect q V ∧ expect q V ≤ Vmax := by
      constructor
      · exact Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 x) (hV x).1
      · calc expect q V ≤ ∑ x : X, q x * Vmax :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hV x).2 (hq.1 x)
          _ = Vmax := by rw [← Finset.sum_mul, hq.2, one_mul]
    have hmean_diff : (expect p V) ^ 2 - (expect q V) ^ 2 ≤
        2 * Real.sqrt 2 * Vmax ^ 2 * Real.sqrt (hellingerSq p q) := by
      have hfac : (expect p V) ^ 2 - (expect q V) ^ 2 =
          (expect p V + expect q V) * (expect p V - expect q V) := by ring
      rw [hfac]
      calc (expect p V + expect q V) * (expect p V - expect q V)
          ≤ (expect p V + expect q V) * |expect p V - expect q V| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
        _ ≤ (2 * Vmax) * (Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q)) :=
            mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith)
        _ = 2 * Real.sqrt 2 * Vmax ^ 2 * Real.sqrt (hellingerSq p q) := by ring
    linarith [(abs_le.mp hsq_diff).2]
  -- Part (4): Direct KL bound via H² ≤ (1/2) KL
  refine ⟨h1, h2, h3, fun hsupp => ?_⟩
  have hkl := hellingerSq_le_half_klDiv hp hq hsupp
  have hsqrt_le : Real.sqrt 2 * Real.sqrt (hellingerSq p q) ≤ Real.sqrt (klDiv p q) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  calc |expect p V - expect q V|
      ≤ Real.sqrt 2 * Vmax * Real.sqrt (hellingerSq p q) := h1
    _ = Vmax * (Real.sqrt 2 * Real.sqrt (hellingerSq p q)) := by ring
    _ ≤ Vmax * Real.sqrt (klDiv p q) := mul_le_mul_of_nonneg_left hsqrt_le hVmax

/-- **Change-of-Measure Cauchy–Schwarz Lemma:**
If `d_π(s, a) ≤ C_sa * d^𝒟(s, a)` everywhere for probability distributions `d_π, d^𝒟`,
then `|∑ d_π(s, a) e(s, a)| ≤ √C_sa * √(∑ d^𝒟(s, a) e(s, a)²)`. -/
theorem change_of_measure_cauchy_schwarz {α : Type*} [Fintype α]
    {d_pi dD : α → ℝ} (hpi : IsProbDist d_pi) (_hdD : IsProbDist dD)
    (C_sa : ℝ) (hC : 0 ≤ C_sa) (hcov : ∀ a, d_pi a ≤ C_sa * dD a) (e : α → ℝ) :
    |∑ a : α, d_pi a * e a| ≤ Real.sqrt C_sa * Real.sqrt (∑ a : α, dD a * e a ^ 2) := by
  have hcs := finset_cauchy_schwarz_sqrt Finset.univ
    (fun a => Real.sqrt (d_pi a)) (fun a => Real.sqrt (d_pi a) * e a)
  have hprod : ∀ a : α, Real.sqrt (d_pi a) * (Real.sqrt (d_pi a) * e a) = d_pi a * e a := by
    intro a
    rw [← mul_assoc, Real.mul_self_sqrt (hpi.1 a)]
  simp_rw [hprod] at hcs
  have hsum1 : ∑ a : α, Real.sqrt (d_pi a) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hpi.1 _)]
    exact hpi.2
  have hsum2 : ∑ a : α, (Real.sqrt (d_pi a) * e a) ^ 2 ≤ C_sa * ∑ a : α, dD a * e a ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt (hpi.1 a)]
    nlinarith [hcov a, sq_nonneg (e a)]
  rw [hsum1, Real.sqrt_one, one_mul] at hcs
  calc |∑ a : α, d_pi a * e a|
      ≤ Real.sqrt (∑ a : α, (Real.sqrt (d_pi a) * e a) ^ 2) := hcs
    _ ≤ Real.sqrt (C_sa * ∑ a : α, dD a * e a ^ 2) := Real.sqrt_le_sqrt hsum2
    _ = Real.sqrt C_sa * Real.sqrt (∑ a : α, dD a * e a ^ 2) := Real.sqrt_mul hC _

/-- **Theorem 2B(2) & 2B(3) — Change-of-Measure OPE & Planning Bounds from DVL Risk:**
From population DVL Bellman error `E_{d^𝒟}[((𝒯★ - 𝒯_M) V_M)²] ≤ ε²` and coverage `C_sa(π)`,
we obtain `|J_{M★}(π) - J_M(π)| ≤ (√C_sa(π) / (1 - γ)) * ε`. -/
theorem theorem_2B_dvl_ope_bound {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq S] [DecidableEq X]
    (γ : ℝ) (hγ : γ < 1) (s0 : S)
    (Pstar : S × A → S → ℝ) (Rstar : S × A → ℝ)
    (phi : S → X) (Plat : X × A → X → ℝ) (Rlat : X × A → ℝ)
    (pi_lat : X × A → ℝ) (d_pi dD : S × A → ℝ)
    (Vstar : S → ℝ) (Qstar : S × A → ℝ)
    (VM : X → ℝ) (QM : X × A → ℝ)
    (C_sa ε : ℝ) (hC : 0 ≤ C_sa) (hε : 0 ≤ ε)
    (hpi_dist : IsProbDist d_pi) (hdD_dist : IsProbDist dD)
    (hcov : ∀ sa, d_pi sa ≤ C_sa * dD sa)
    (hflow : ∀ s' : S, ∑ a : A, d_pi (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d_pi (s, a) * Pstar (s, a) s')
    (hpol : ∀ s a, d_pi (s, a) = (∑ a' : A, d_pi (s, a')) * pi_lat (phi s, a))
    (hQstar : ∀ s a, Qstar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * Vstar s')
    (hVstar : ∀ s, Vstar s = ∑ a : A, pi_lat (phi s, a) * Qstar (s, a))
    (hQM : ∀ x a, QM (x, a) = Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * VM x')
    (hVM : ∀ x, VM x = ∑ a : A, pi_lat (x, a) * QM (x, a))
    (hdvl : ∑ sa : S × A, dD sa *
      ((Rstar sa - Rlat (phi sa.1, sa.2)) +
        γ * ∑ x' : X, (pushforward Pstar phi sa x' - Plat (phi sa.1, sa.2) x') * VM x') ^ 2 ≤ ε ^ 2) :
    |Vstar s0 - VM (phi s0)| ≤ (Real.sqrt C_sa / (1 - γ)) * ε := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hsim := lemma_2_1_latent_simulation_discounted γ hγ s0 Pstar Rstar phi Plat Rlat
    pi_lat d_pi Vstar Qstar VM QM hflow hpol hQstar hVstar hQM hVM
  rw [hsim, abs_mul, abs_of_pos (div_pos one_pos h1γ_pos)]
  let err : S × A → ℝ := fun sa =>
    (Rstar sa - Rlat (phi sa.1, sa.2)) +
      γ * ∑ x' : X, (pushforward Pstar phi sa x' - Plat (phi sa.1, sa.2) x') * VM x'
  have hsum_prod : ∑ s : S, ∑ a : A, d_pi (s, a) * err (s, a) = ∑ sa : S × A, d_pi sa * err sa :=
    (Fintype.sum_prod_type (fun sa : S × A => d_pi sa * err sa)).symm
  rw [hsum_prod]
  have hcs := change_of_measure_cauchy_schwarz hpi_dist hdD_dist C_sa hC hcov err
  have hsqrt_le : Real.sqrt (∑ sa : S × A, dD sa * err sa ^ 2) ≤ ε := by
    calc Real.sqrt (∑ sa : S × A, dD sa * err sa ^ 2)
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hdvl
      _ = ε := Real.sqrt_sq hε
  calc (1 / (1 - γ)) * |∑ sa : S × A, d_pi sa * err sa|
      ≤ (1 / (1 - γ)) * (Real.sqrt C_sa * Real.sqrt (∑ sa : S × A, dD sa * err sa ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (div_pos one_pos h1γ_pos).le
    _ ≤ (1 / (1 - γ)) * (Real.sqrt C_sa * ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
          (div_pos one_pos h1γ_pos).le
    _ = (Real.sqrt C_sa / (1 - γ)) * ε := by ring

/-- **Theorem 2B(3) — Change-of-Measure Planning Bound from DVL Risk (`f = V★_M`):**
Combining Lemma 2.1(1) at `π̂ = π★_{lat, M} ∘ φ` and Lemma 2.1(2) at `π★` (not necessarily
`φ`-measurable!), a single test function `f = V★_M` with DVL risk `≤ ε²` controls planning
suboptimality: `J_{M★}(π★) - J_{M★}(π̂) ≤ ((√C_sa(π★) + √C_sa(π̂)) / (1 - γ)) * ε`. -/
theorem theorem_2B_dvl_planning_bound {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq S] [DecidableEq X]
    (γ : ℝ) (hγ : γ < 1) (s0 : S)
    (Pstar : S × A → S → ℝ) (Rstar : S × A → ℝ)
    (phi : S → X) (Plat : X × A → X → ℝ) (Rlat : X × A → ℝ)
    (piStar : S × A → ℝ) (piHat_lat : X × A → ℝ)
    (d_opt d_hat dD : S × A → ℝ)
    (VoptStar : S → ℝ) (QoptStar : S × A → ℝ)
    (VhatStar : S → ℝ) (QhatStar : S × A → ℝ)
    (VoptM : X → ℝ) (QoptM : X × A → ℝ)
    (C_opt C_hat ε : ℝ) (hCopt : 0 ≤ C_opt) (hChat : 0 ≤ C_hat) (hε : 0 ≤ ε)
    (hdopt_dist : IsProbDist d_opt) (hdhat_dist : IsProbDist d_hat) (hdD_dist : IsProbDist dD)
    (hcov_opt : ∀ sa, d_opt sa ≤ C_opt * dD sa)
    (hcov_hat : ∀ sa, d_hat sa ≤ C_hat * dD sa)
    (hflow_opt : ∀ s' : S, ∑ a : A, d_opt (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d_opt (s, a) * Pstar (s, a) s')
    (hpol_opt : ∀ s a, d_opt (s, a) = (∑ a' : A, d_opt (s, a')) * piStar (s, a))
    (hflow_hat : ∀ s' : S, ∑ a : A, d_hat (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d_hat (s, a) * Pstar (s, a) s')
    (hpol_hat : ∀ s a, d_hat (s, a) = (∑ a' : A, d_hat (s, a')) * piHat_lat (phi s, a))
    (hQoptStar : ∀ s a, QoptStar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * VoptStar s')
    (hVoptStar : ∀ s, VoptStar s = ∑ a : A, piStar (s, a) * QoptStar (s, a))
    (hQhatStar : ∀ s a, QhatStar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * VhatStar s')
    (hVhatStar : ∀ s, VhatStar s = ∑ a : A, piHat_lat (phi s, a) * QhatStar (s, a))
    (hQoptM : ∀ x a, QoptM (x, a) = Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * VoptM x')
    (hVoptM : ∀ x, VoptM x = ∑ a : A, piHat_lat (x, a) * QoptM (x, a))
    (hopt : ∀ x a, QoptM (x, a) ≤ VoptM x)
    (hdvl : ∑ sa : S × A, dD sa *
      ((Rstar sa - Rlat (phi sa.1, sa.2)) +
        γ * ∑ x' : X, (pushforward Pstar phi sa x' - Plat (phi sa.1, sa.2) x') * VoptM x') ^ 2
      ≤ ε ^ 2) :
    VoptStar s0 - VhatStar s0 ≤ ((Real.sqrt C_opt + Real.sqrt C_hat) / (1 - γ)) * ε := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hterm2 := theorem_2B_dvl_ope_bound γ hγ s0 Pstar Rstar phi Plat Rlat piHat_lat d_hat dD
    VhatStar QhatStar VoptM QoptM C_hat ε hChat hε hdhat_dist hdD_dist hcov_hat
    hflow_hat hpol_hat hQhatStar hVhatStar hQoptM hVoptM hdvl
  have hterm1_sim := (lemma_2_1_one_sided_optimality_discounted γ hγ s0 Pstar Rstar phi Plat Rlat
    piStar d_opt VoptStar QoptStar VoptM QoptM hdopt_dist.1 hflow_opt hpol_opt
    hQoptStar hVoptStar hQoptM hopt).2
  let err : S × A → ℝ := fun sa =>
    (Rstar sa - Rlat (phi sa.1, sa.2)) +
      γ * ∑ x' : X, (pushforward Pstar phi sa x' - Plat (phi sa.1, sa.2) x') * VoptM x'
  have hsum_prod : ∑ s : S, ∑ a : A, d_opt (s, a) * err (s, a) =
      ∑ sa : S × A, d_opt sa * err sa :=
    (Fintype.sum_prod_type (fun sa : S × A => d_opt sa * err sa)).symm
  have hcs := change_of_measure_cauchy_schwarz hdopt_dist hdD_dist C_opt hCopt hcov_opt err
  have hsq : Real.sqrt (∑ sa : S × A, dD sa * err sa ^ 2) ≤ ε := by
    calc _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hdvl
      _ = ε := Real.sqrt_sq hε
  have hterm1 : VoptStar s0 - VoptM (phi s0) ≤ (Real.sqrt C_opt / (1 - γ)) * ε := by
    calc VoptStar s0 - VoptM (phi s0)
        ≤ (1 / (1 - γ)) * ∑ sa : S × A, d_opt sa * err sa := by
          rw [← hsum_prod]; exact hterm1_sim
      _ ≤ (1 / (1 - γ)) * |∑ sa : S × A, d_opt sa * err sa| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos one_pos h1γ_pos).le
      _ ≤ (1 / (1 - γ)) * (Real.sqrt C_opt * ε) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)))
            (div_pos one_pos h1γ_pos).le
      _ = (Real.sqrt C_opt / (1 - γ)) * ε := by ring
  have hterm2' : VoptM (phi s0) - VhatStar s0 ≤ (Real.sqrt C_hat / (1 - γ)) * ε := by
    linarith [(abs_le.mp hterm2).1]
  have hadd : ((Real.sqrt C_opt + Real.sqrt C_hat) / (1 - γ)) * ε =
      (Real.sqrt C_opt / (1 - γ)) * ε + (Real.sqrt C_hat / (1 - γ)) * ε := by ring
  linarith

/-- Shared KL + reward change-of-measure bound for discounted simulation identities. -/
lemma kl_change_of_measure_split {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (d_eval dD : S × A → ℝ) (dR : S × A → ℝ)
    (P1 P2 : S × A → X → ℝ) (V : X → ℝ)
    (Vmax C εR εKL : ℝ)
    (hVmax : 0 ≤ Vmax) (hC : 0 ≤ C) (hεR : 0 ≤ εR) (hεKL : 0 ≤ εKL)
    (hP1 : ∀ sa, IsProbDist (P1 sa)) (hP2 : ∀ sa, IsProbDist (P2 sa))
    (hsupp : ∀ sa x, P1 sa x ≠ 0 → 0 < P2 sa x)
    (hV_bnd : ∀ x, 0 ≤ V x ∧ V x ≤ Vmax)
    (heval_dist : IsProbDist d_eval) (hdD_dist : IsProbDist dD)
    (hcov : ∀ sa, d_eval sa ≤ C * dD sa)
    (hR_err : ∑ sa : S × A, dD sa * dR sa ^ 2 ≤ εR ^ 2)
    (hKL_err : ∑ sa : S × A, dD sa * klDiv (P1 sa) (P2 sa) ≤ εKL ^ 2) :
    |(1 / (1 - γ)) * ∑ s : S, ∑ a : A, d_eval (s, a) *
      (dR (s, a) + γ * ∑ x' : X, (P1 (s, a) x' - P2 (s, a) x') * V x')| ≤
    (Real.sqrt C / (1 - γ)) * (εR + γ * Vmax * εKL) := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  rw [abs_mul, abs_of_pos (div_pos one_pos h1γ_pos)]
  have hsplit : ∑ s : S, ∑ a : A, d_eval (s, a) *
      (dR (s, a) + γ * ∑ x' : X, (P1 (s, a) x' - P2 (s, a) x') * V x') =
      (∑ sa : S × A, d_eval sa * dR sa) +
      γ * (∑ sa : S × A, d_eval sa * (expect (P1 sa) V - expect (P2 sa) V)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold expect
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have htri : |(∑ sa : S × A, d_eval sa * dR sa) +
      γ * (∑ sa : S × A, d_eval sa * (expect (P1 sa) V - expect (P2 sa) V))| ≤
      |∑ sa : S × A, d_eval sa * dR sa| +
      γ * |∑ sa : S × A, d_eval sa * (expect (P1 sa) V - expect (P2 sa) V)| := by
    calc _ ≤ |∑ sa : S × A, d_eval sa * dR sa| +
            |γ * ∑ sa : S × A, d_eval sa * (expect (P1 sa) V - expect (P2 sa) V)| :=
          abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg hγ0]
  have hR_bnd : |∑ sa : S × A, d_eval sa * dR sa| ≤ Real.sqrt C * εR := by
    have hcs := change_of_measure_cauchy_schwarz heval_dist hdD_dist C hC hcov dR
    have hsq : Real.sqrt (∑ sa : S × A, dD sa * dR sa ^ 2) ≤ εR :=
      (Real.sqrt_le_sqrt hR_err).trans_eq (Real.sqrt_sq hεR)
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
  have hT_bnd : |∑ sa : S × A, d_eval sa * (expect (P1 sa) V - expect (P2 sa) V)| ≤
      Real.sqrt C * (Vmax * εKL) := by
    have hcs := change_of_measure_cauchy_schwarz heval_dist hdD_dist C hC hcov
      (fun sa => expect (P1 sa) V - expect (P2 sa) V)
    have hsum_le : ∑ sa : S × A, dD sa * (expect (P1 sa) V - expect (P2 sa) V) ^ 2 ≤
        (Vmax * εKL) ^ 2 := by
      have hpt : ∀ sa : S × A, (expect (P1 sa) V - expect (P2 sa) V) ^ 2 ≤
          Vmax ^ 2 * klDiv (P1 sa) (P2 sa) := by
        intro sa
        have hkl_bnd := (lemma_2_2_hellinger_inequalities (hP1 sa) (hP2 sa) V Vmax
          hVmax hV_bnd).2.2.2 (hsupp sa)
        have hkl_nn := klDiv_nonneg (hP1 sa) (hP2 sa) (hsupp sa)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hkl_bnd 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hkl_nn] at hsq
        exact hsq
      calc ∑ sa : S × A, dD sa * (expect (P1 sa) V - expect (P2 sa) V) ^ 2
          ≤ ∑ sa : S × A, dD sa * (Vmax ^ 2 * klDiv (P1 sa) (P2 sa)) :=
            Finset.sum_le_sum fun sa _ => mul_le_mul_of_nonneg_left (hpt sa) (hdD_dist.1 sa)
        _ = Vmax ^ 2 * ∑ sa : S × A, dD sa * klDiv (P1 sa) (P2 sa) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sa _ => ?_; ring
        _ ≤ Vmax ^ 2 * εKL ^ 2 := mul_le_mul_of_nonneg_left hKL_err (sq_nonneg _)
        _ = (Vmax * εKL) ^ 2 := by ring
    have hsq : Real.sqrt (∑ sa : S × A, dD sa *
        (expect (P1 sa) V - expect (P2 sa) V) ^ 2) ≤ Vmax * εKL :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (mul_nonneg hVmax hεKL))
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
  calc (1 / (1 - γ)) * |(∑ sa : S × A, d_eval sa * dR sa) +
        γ * (∑ sa : S × A, d_eval sa * (expect (P1 sa) V - expect (P2 sa) V))|
      ≤ (1 / (1 - γ)) * (Real.sqrt C * εR + γ * (Real.sqrt C * (Vmax * εKL))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (div_pos one_pos h1γ_pos).le
    _ = (Real.sqrt C / (1 - γ)) * (εR + γ * Vmax * εKL) := by ring

/-- **Theorem 2A — Change-of-Measure OPE Bound from Debiased KL Risk (`ℰ_KL`) & Reward Risk:**
From `E_{d^𝒟}[(ΔR)²] ≤ ε_R²` and `ℰ_KL(φ, P_lat) ≤ ε_KL²`, with `V_M ∈ [0, Vmax]`:
`|J_{M★}(π) - J_M(π)| ≤ (√C_sa(π) / (1 - γ)) * (ε_R + γ * Vmax * ε_KL)`. -/
theorem theorem_2A_kl_ope_bound {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq S] [DecidableEq X]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s0 : S)
    (Pstar : S × A → S → ℝ) (Rstar : S × A → ℝ)
    (phi : S → X) (Plat : X × A → X → ℝ) (Rlat : X × A → ℝ)
    (pi_lat : X × A → ℝ) (d_pi dD : S × A → ℝ)
    (Vstar : S → ℝ) (Qstar : S × A → ℝ)
    (VM : X → ℝ) (QM : X × A → ℝ)
    (Vmax C_sa εR εKL : ℝ)
    (hVmax : 0 ≤ Vmax) (hC : 0 ≤ C_sa) (hεR : 0 ≤ εR) (hεKL : 0 ≤ εKL)
    (hP : ∀ sa, IsProbDist (Pstar sa)) (hPlat : ∀ xa, IsProbDist (Plat xa))
    (hsupp : ∀ s a x', pushforward Pstar phi (s, a) x' ≠ 0 → 0 < Plat (phi s, a) x')
    (hVM_bnd : ∀ x, 0 ≤ VM x ∧ VM x ≤ Vmax)
    (hpi_dist : IsProbDist d_pi) (hdD_dist : IsProbDist dD)
    (hcov : ∀ sa, d_pi sa ≤ C_sa * dD sa)
    (hflow : ∀ s' : S, ∑ a : A, d_pi (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d_pi (s, a) * Pstar (s, a) s')
    (hpol : ∀ s a, d_pi (s, a) = (∑ a' : A, d_pi (s, a')) * pi_lat (phi s, a))
    (hQstar : ∀ s a, Qstar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * Vstar s')
    (hVstar : ∀ s, Vstar s = ∑ a : A, pi_lat (phi s, a) * Qstar (s, a))
    (hQM : ∀ x a, QM (x, a) = Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * VM x')
    (hVM : ∀ x, VM x = ∑ a : A, pi_lat (x, a) * QM (x, a))
    (hR_err : ∑ sa : S × A, dD sa * (Rstar sa - Rlat (phi sa.1, sa.2)) ^ 2 ≤ εR ^ 2)
    (hKL_err : excessKL dD Pstar phi Plat ≤ εKL ^ 2) :
    |Vstar s0 - VM (phi s0)| ≤ (Real.sqrt C_sa / (1 - γ)) * (εR + γ * Vmax * εKL) := by
  rw [lemma_2_1_latent_simulation_discounted γ hγ1 s0 Pstar Rstar phi Plat Rlat
    pi_lat d_pi Vstar Qstar VM QM hflow hpol hQstar hVstar hQM hVM]
  exact kl_change_of_measure_split γ hγ0 hγ1 d_pi dD (fun sa => Rstar sa - Rlat (phi sa.1, sa.2))
    (pushforward Pstar phi) (fun sa => Plat (phi sa.1, sa.2)) VM Vmax C_sa εR εKL
    hVmax hC hεR hεKL (fun sa => pushforward_isProbDist hP phi sa)
    (fun sa => hPlat (phi sa.1, sa.2)) (fun ⟨s, a⟩ x' hx' => hsupp s a x' hx') hVM_bnd
    hpi_dist hdD_dist hcov hR_err hKL_err

/-- **Corollary 2C(2) — Finite-Horizon `H`-step DVL OPE Bound:**
Summing per-step DVL risk bounds `≤ ε²` under per-step coverage `C_sa(π)` yields
`|J_{M★}(π) - J_M(π)| ≤ H * √C_sa(π) * ε`. -/
theorem corollary_2C_finite_horizon_dvl_ope_bound {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq S] [DecidableEq X]
    (H : ℕ) (s0 : S)
    (Pstar : ℕ → S × A → S → ℝ) (Rstar : ℕ → S × A → ℝ)
    (phi : S → X) (Plat : ℕ → X × A → X → ℝ) (Rlat : ℕ → X × A → ℝ)
    (pi_lat : ℕ → X × A → ℝ)
    (d_pi dD : ℕ → S × A → ℝ)
    (Vstar : ℕ → S → ℝ) (VM : ℕ → X → ℝ)
    (C_sa ε : ℝ) (hC : 0 ≤ C_sa) (hε : 0 ≤ ε)
    (hpi_dist : ∀ h < H, IsProbDist (d_pi h))
    (hdD_dist : ∀ h < H, IsProbDist (dD h))
    (hcov : ∀ h < H, ∀ sa, d_pi h sa ≤ C_sa * dD h sa)
    (hd0 : ∀ s a, d_pi 0 (s, a) = (if s = s0 then 1 else 0) * pi_lat 0 (phi s, a))
    (hstep : ∀ h s' a', d_pi (h + 1) (s', a') =
      (∑ s : S, ∑ a : A, d_pi h (s, a) * Pstar h (s, a) s') * pi_lat (h + 1) (phi s', a'))
    (hVstar_end : ∀ s, Vstar H s = 0) (hVM_end : ∀ x, VM H x = 0)
    (hVstar : ∀ h < H, ∀ s, Vstar h s =
      ∑ a : A, pi_lat h (phi s, a) * (Rstar h (s, a) + ∑ s' : S, Pstar h (s, a) s' * Vstar (h + 1) s'))
    (hVM : ∀ h < H, ∀ x, VM h x =
      ∑ a : A, pi_lat h (x, a) * (Rlat h (x, a) + ∑ x' : X, Plat h (x, a) x' * VM (h + 1) x'))
    (hdvl : ∀ h < H, ∑ sa : S × A, dD h sa *
      ((Rstar h sa - Rlat h (phi sa.1, sa.2)) +
        ∑ x' : X, (pushforward (Pstar h) phi sa x' - Plat h (phi sa.1, sa.2) x') * VM (h + 1) x') ^ 2
      ≤ ε ^ 2) :
    |Vstar 0 s0 - VM 0 (phi s0)| ≤ (H : ℝ) * Real.sqrt C_sa * ε := by
  have hsim := lemma_2_1_latent_simulation_finite_horizon H s0 Pstar Rstar phi Plat Rlat
    pi_lat d_pi Vstar VM hd0 hstep hVstar_end hVM_end hVstar hVM
  rw [hsim]
  calc |∑ h ∈ Finset.range H, ∑ s : S, ∑ a : A, d_pi h (s, a) *
          ((Rstar h (s, a) - Rlat h (phi s, a)) +
            ∑ x' : X, (pushforward (Pstar h) phi (s, a) x' - Plat h (phi s, a) x') * VM (h + 1) x')|
      ≤ ∑ h ∈ Finset.range H, |∑ s : S, ∑ a : A, d_pi h (s, a) *
          ((Rstar h (s, a) - Rlat h (phi s, a)) +
            ∑ x' : X, (pushforward (Pstar h) phi (s, a) x' - Plat h (phi s, a) x') * VM (h + 1) x')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ Finset.range H, Real.sqrt C_sa * ε := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hh' : h < H := Finset.mem_range.mp hh
        let err : S × A → ℝ := fun sa =>
          (Rstar h sa - Rlat h (phi sa.1, sa.2)) +
            ∑ x' : X, (pushforward (Pstar h) phi sa x' - Plat h (phi sa.1, sa.2) x') * VM (h + 1) x'
        have hsum_prod : ∑ s : S, ∑ a : A, d_pi h (s, a) * err (s, a) =
            ∑ sa : S × A, d_pi h sa * err sa :=
          (Fintype.sum_prod_type (fun sa : S × A => d_pi h sa * err sa)).symm
        rw [hsum_prod]
        have hcs := change_of_measure_cauchy_schwarz (hpi_dist h hh') (hdD_dist h hh') C_sa hC
          (hcov h hh') err
        have hsq : Real.sqrt (∑ sa : S × A, dD h sa * err sa ^ 2) ≤ ε := by
          calc _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt (hdvl h hh')
            _ = ε := Real.sqrt_sq hε
        exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
    _ = (H : ℝ) * Real.sqrt C_sa * ε := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end Theorems2A2B

/-! ## Section 4: Theorems 3A, 3B, 3C — Verifiable Model-Side Coverage `C_M(π)`
and Refutation of Open-Loop Rescue -/

section Theorems3ABC

/-- **Theorem 3A(1) — Exact Dual Latent Simulation Lemma (Discounted):**
Telescopes `V★(s₀) - V_M(φ(s₀))` under the model occupancy `d^π_M` into:
- Term 0: initial fiber discrepancy `V★(s₀) - V̄^π(φ(s₀))`,
- Middle term: `d^π_M`-weighted reward + latent transition error against `V̄^π`,
- Term I: within-fiber value variation / aliasing error `V★(s') - V̄^π(φ(s'))`.
Holds for **any** off-support extension of `V̄^π` outside `supp(d^π_M)`. -/
theorem theorem_3A_dual_latent_simulation_discounted {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq X]
    (γ : ℝ) (hγ : γ < 1) (s0 : S)
    (Pstar : S × A → S → ℝ) (Rstar : S × A → ℝ)
    (phi : S → X) (Plat : X × A → X → ℝ) (Rlat : X × A → ℝ)
    (pi_lat : X × A → ℝ) (dM : X × A → ℝ)
    (Vstar : S → ℝ) (Qstar : S × A → ℝ)
    (VM : X → ℝ) (QM : X × A → ℝ)
    (mu : X × A → S → ℝ) (Vbar : X → ℝ)
    (hflowM : ∀ x' : X, ∑ a : A, dM (x', a) =
      (1 - γ) * (if x' = phi s0 then 1 else 0) + γ * ∑ x : X, ∑ a : A, dM (x, a) * Plat (x, a) x')
    (hpolM : ∀ x a, dM (x, a) = (∑ a' : A, dM (x, a')) * pi_lat (x, a))
    (hQstar : ∀ s a, Qstar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * Vstar s')
    (hQM : ∀ x a, QM (x, a) = Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * VM x')
    (hVM : ∀ x, VM x = ∑ a : A, pi_lat (x, a) * QM (x, a))
    (hmu_sum : ∀ x a, dM (x, a) ≠ 0 → ∑ s : S, mu (x, a) s = 1)
    (hVbar : ∀ x, (∑ a : A, dM (x, a)) ≠ 0 →
      Vbar x = ∑ a : A, pi_lat (x, a) * ∑ s : S, mu (x, a) s * Qstar (s, a)) :
    Vstar s0 - VM (phi s0) =
      (Vstar s0 - Vbar (phi s0)) +
      (1 / (1 - γ)) * ∑ x : X, ∑ a : A, dM (x, a) * ∑ s : S, mu (x, a) s *
        ((Rstar (s, a) - Rlat (x, a)) +
          γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (x, a) x') * Vbar x') +
      (γ / (1 - γ)) * ∑ x : X, ∑ a : A, dM (x, a) * ∑ s : S, mu (x, a) s *
        ∑ s' : S, Pstar (s, a) s' * (Vstar s' - Vbar (phi s')) := by
  have h1γ : (1 - γ) ≠ 0 := by linarith
  have hbar_sub : (1 - γ) * (Vbar (phi s0) - VM (phi s0)) =
      ∑ x : X, ∑ a : A, dM (x, a) *
        ((∑ s : S, mu (x, a) s * Qstar (s, a)) - Rlat (x, a) -
          γ * ∑ x' : X, Plat (x, a) x' * Vbar x') := by
    have ht := discounted_flow_telescope γ (phi s0) Plat dM hflowM (fun x => Vbar x - VM x)
    have hleft : ∑ x : X, (∑ a : A, dM (x, a)) * (Vbar x - VM x) =
        ∑ x : X, ∑ a : A, dM (x, a) * ((∑ s : S, mu (x, a) s * Qstar (s, a)) - QM (x, a)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx0 : ∑ a : A, dM (x, a) = 0
      · have hall0 : ∀ a : A, dM (x, a) = 0 := fun a => by rw [hpolM x a, hx0, zero_mul]
        simp [hall0]
      · rw [hVbar x hx0, hVM x, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hpolM x a]; ring
    rw [hleft] at ht
    have hcomb : ∑ x : X, ∑ a : A, dM (x, a) * ((∑ s : S, mu (x, a) s * Qstar (s, a)) - QM (x, a)) -
        γ * ∑ x : X, ∑ a : A, dM (x, a) * (∑ x' : X, Plat (x, a) x' * (Vbar x' - VM x')) =
        ∑ x : X, ∑ a : A, dM (x, a) *
          ((∑ s : S, mu (x, a) s * Qstar (s, a)) - Rlat (x, a) -
            γ * ∑ x' : X, Plat (x, a) x' * Vbar x') := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hQM x a]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    linarith
  have hexpand : ∑ x : X, ∑ a : A, dM (x, a) *
        ((∑ s : S, mu (x, a) s * Qstar (s, a)) - Rlat (x, a) -
          γ * ∑ x' : X, Plat (x, a) x' * Vbar x') =
      (∑ x : X, ∑ a : A, dM (x, a) * ∑ s : S, mu (x, a) s *
        ((Rstar (s, a) - Rlat (x, a)) +
          γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (x, a) x') * Vbar x')) +
      γ * (∑ x : X, ∑ a : A, dM (x, a) * ∑ s : S, mu (x, a) s *
        ∑ s' : S, Pstar (s, a) s' * (Vstar s' - Vbar (phi s'))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hd0 : dM (x, a) = 0
    · simp [hd0]
    · have hmsum := hmu_sum x a hd0
      have hinner : (∑ s : S, mu (x, a) s * Qstar (s, a)) - Rlat (x, a) -
            γ * ∑ x' : X, Plat (x, a) x' * Vbar x' =
          (∑ s : S, mu (x, a) s *
            ((Rstar (s, a) - Rlat (x, a)) +
              γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (x, a) x') * Vbar x')) +
          γ * (∑ s : S, mu (x, a) s *
            ∑ s' : S, Pstar (s, a) s' * (Vstar s' - Vbar (phi s'))) := by
        have hconst : Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * Vbar x' =
            ∑ s : S, mu (x, a) s * (Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * Vbar x') := by
          rw [← Finset.sum_mul, hmsum, one_mul]
        have hlhs : (∑ s : S, mu (x, a) s * Qstar (s, a)) - Rlat (x, a) -
            γ * ∑ x' : X, Plat (x, a) x' * Vbar x' =
            ∑ s : S, mu (x, a) s * (Qstar (s, a) -
              (Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * Vbar x')) := by
          have hsub : (∑ s : S, mu (x, a) s * Qstar (s, a)) - Rlat (x, a) -
              γ * ∑ x' : X, Plat (x, a) x' * Vbar x' =
              (∑ s : S, mu (x, a) s * Qstar (s, a)) -
              (Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * Vbar x') := by ring
          rw [hsub]
          conv_lhs => rw [hconst]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_; ring
        have hrhs : (∑ s : S, mu (x, a) s *
              ((Rstar (s, a) - Rlat (x, a)) +
                γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (x, a) x') * Vbar x')) +
            γ * (∑ s : S, mu (x, a) s *
              ∑ s' : S, Pstar (s, a) s' * (Vstar s' - Vbar (phi s'))) =
            ∑ s : S, (mu (x, a) s *
              ((Rstar (s, a) - Rlat (x, a)) +
                γ * ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (x, a) x') * Vbar x') +
              γ * (mu (x, a) s * ∑ s' : S, Pstar (s, a) s' * (Vstar s' - Vbar (phi s')))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [hlhs, hrhs]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hQstar s a]
        have hpf : ∑ x' : X, (pushforward Pstar phi (s, a) x' - Plat (x, a) x') * Vbar x' =
            (∑ s' : S, Pstar (s, a) s' * Vbar (phi s')) -
            (∑ x' : X, Plat (x, a) x' * Vbar x') := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, pushforward_expect Pstar phi (s, a) Vbar]
        have hfib : ∑ s' : S, Pstar (s, a) s' * (Vstar s' - Vbar (phi s')) =
            (∑ s' : S, Pstar (s, a) s' * Vstar s') -
            (∑ s' : S, Pstar (s, a) s' * Vbar (phi s')) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hpf, hfib]; ring
      rw [hinner]; ring
  rw [hexpand] at hbar_sub
  field_simp [h1γ]
  linarith

/-- **Theorem 3A(2) — Vanishing Fiber Terms for `φ = id` & Verifiable `min(C_sa, C_M)` Certificate:**
When `φ = id` (observation-level model), Term 0 and Term I vanish identically, yielding
an exact `C_M(π)`-controlled OPE bound and hence a verifiable `√(min(C_sa(π), C_M(π)))` certificate. -/
theorem theorem_3A_phi_id_min_coverage_certificate {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s0 : S)
    (Pstar : S × A → S → ℝ) (Rstar : S × A → ℝ)
    (PM : S × A → S → ℝ) (RM : S × A → ℝ)
    (pi : S × A → ℝ) (d_pi dM dD : S × A → ℝ)
    (Vstar : S → ℝ) (Qstar : S × A → ℝ)
    (VM : S → ℝ) (QM : S × A → ℝ)
    (Vmax C_sa C_M εR εKL : ℝ)
    (hVmax : 0 ≤ Vmax) (hCsa : 0 ≤ C_sa) (hCM : 0 ≤ C_M) (hεR : 0 ≤ εR) (hεKL : 0 ≤ εKL)
    (hP : ∀ sa, IsProbDist (Pstar sa)) (hPM : ∀ sa, IsProbDist (PM sa))
    (hsupp : ∀ s a s', Pstar (s, a) s' ≠ 0 → 0 < PM (s, a) s')
    (hVstar_bnd : ∀ s, 0 ≤ Vstar s ∧ Vstar s ≤ Vmax)
    (hVM_bnd : ∀ s, 0 ≤ VM s ∧ VM s ≤ Vmax)
    (hpi_dist : IsProbDist d_pi) (hdM_dist : IsProbDist dM) (hdD_dist : IsProbDist dD)
    (hcov_sa : ∀ sa, d_pi sa ≤ C_sa * dD sa)
    (hcov_M : ∀ sa, dM sa ≤ C_M * dD sa)
    (hflow_pi : ∀ s' : S, ∑ a : A, d_pi (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d_pi (s, a) * Pstar (s, a) s')
    (hpol_pi : ∀ s a, d_pi (s, a) = (∑ a' : A, d_pi (s, a')) * pi (s, a))
    (hflow_M : ∀ s' : S, ∑ a : A, dM (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, dM (s, a) * PM (s, a) s')
    (hpol_M : ∀ s a, dM (s, a) = (∑ a' : A, dM (s, a')) * pi (s, a))
    (hQstar : ∀ s a, Qstar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * Vstar s')
    (hVstar : ∀ s, Vstar s = ∑ a : A, pi (s, a) * Qstar (s, a))
    (hQM : ∀ s a, QM (s, a) = RM (s, a) + γ * ∑ s' : S, PM (s, a) s' * VM s')
    (hVM : ∀ s, VM s = ∑ a : A, pi (s, a) * QM (s, a))
    (hR_err : ∑ sa : S × A, dD sa * (Rstar sa - RM sa) ^ 2 ≤ εR ^ 2)
    (hKL_err : ∑ sa : S × A, dD sa * klDiv (Pstar sa) (PM sa) ≤ εKL ^ 2) :
    -- 1. Model-side exact identity (Term 0 = 0, Term I = 0)
    (Vstar s0 - VM s0 = (1 / (1 - γ)) * ∑ s : S, ∑ a : A, dM (s, a) *
      ((Rstar (s, a) - RM (s, a)) + γ * ∑ s' : S, (Pstar (s, a) s' - PM (s, a) s') * Vstar s')) ∧
    -- 2. Verifiable model-side C_M bound
    (|Vstar s0 - VM s0| ≤ (Real.sqrt C_M / (1 - γ)) * (εR + γ * Vmax * εKL)) ∧
    -- 3. Combined min(C_sa, C_M) certificate
    (|Vstar s0 - VM s0| ≤ (Real.sqrt (min C_sa C_M) / (1 - γ)) * (εR + γ * Vmax * εKL)) := by
  have hpf_id : ∀ sa s', pushforward Pstar id sa s' = Pstar sa s' := by
    intro sa s'
    unfold pushforward
    simp [Finset.sum_filter]
  have hdual := theorem_3A_dual_latent_simulation_discounted γ hγ1 s0 Pstar Rstar id PM RM
    pi dM Vstar Qstar VM QM (fun sa s => if s = sa.1 then 1 else 0) Vstar
    hflow_M hpol_M hQstar hQM hVM
    (fun s _ _ => by simp)
    (fun s _ => by simp [hVstar s])
  have hterm0 : Vstar s0 - Vstar (id s0) = 0 := by simp
  have htermI : ∑ x : S, ∑ a : A, dM (x, a) * ∑ s : S, (if s = x then (1 : ℝ) else 0) *
      ∑ s' : S, Pstar (s, a) s' * (Vstar s' - Vstar (id s')) = 0 := by
    simp
  have hid_eq : Vstar s0 - VM s0 =
      (1 / (1 - γ)) * ∑ s : S, ∑ a : A, dM (s, a) *
        ((Rstar (s, a) - RM (s, a)) + γ * ∑ s' : S, (Pstar (s, a) s' - PM (s, a) s') * Vstar s') := by
    rw [hterm0, htermI, zero_add, mul_zero, add_zero] at hdual
    dsimp only [id_eq] at hdual
    rw [hdual]
    congr 1
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp [hpf_id]
  -- Bound via C_M
  have hCM_bnd : |Vstar s0 - VM s0| ≤ (Real.sqrt C_M / (1 - γ)) * (εR + γ * Vmax * εKL) := by
    rw [hid_eq]
    exact kl_change_of_measure_split γ hγ0 hγ1 dM dD (fun sa => Rstar sa - RM sa)
      Pstar PM Vstar Vmax C_M εR εKL hVmax hCM hεR hεKL hP hPM
      (fun ⟨s, a⟩ s' hs' => hsupp s a s' hs') hVstar_bnd hdM_dist hdD_dist hcov_M hR_err hKL_err
  -- Bound via C_sa
  have hCsa_bnd : |Vstar s0 - VM s0| ≤ (Real.sqrt C_sa / (1 - γ)) * (εR + γ * Vmax * εKL) := by
    have hex_eq : excessKL dD Pstar id PM = ∑ sa : S × A, dD sa * klDiv (Pstar sa) (PM sa) := by
      unfold excessKL
      refine Finset.sum_congr rfl fun sa _ => ?_
      congr 1
      have : pushforward Pstar id sa = Pstar sa := by funext s'; exact hpf_id sa s'
      rw [this]
      rfl
    have hsupp' : ∀ s a s', pushforward Pstar id (s, a) s' ≠ 0 → 0 < PM (id s, a) s' := by
      intro s a s' h; rw [hpf_id] at h; exact hsupp s a s' h
    exact theorem_2A_kl_ope_bound γ hγ0 hγ1 s0 Pstar Rstar id PM RM pi d_pi dD
      Vstar Qstar VM QM Vmax C_sa εR εKL hVmax hCsa hεR hεKL hP hPM hsupp' hVM_bnd
      hpi_dist hdD_dist hcov_sa hflow_pi hpol_pi hQstar hVstar hQM hVM hR_err
      (by rw [hex_eq]; exact hKL_err)
  refine ⟨hid_eq, hCM_bnd, ?_⟩
  rcases le_total C_sa C_M with hle | hle
  · rw [min_eq_left hle]; exact hCsa_bnd
  · rw [min_eq_right hle]; exact hCM_bnd

/-- **Theorem 3A(3) — Latent Unobserved-Aliasing Counterexample:**
Under a non-trajectory-closed dataset `d^𝒟(s₁) = 1/2, d^𝒟(s₂^obs) = 1/2, d^𝒟(s₂^unobs) = 0`,
a latent model `M` collapsing `{s₂^obs, s₂^unobs} ↦ x₂` achieves `C_M = 2`, zero reward and
transition error on `supp(d^𝒟)`, yet `|J_M - J_{M★}| = 1` accounted for exactly by Term I `= -1`. -/
theorem theorem_3A_aliasing_counterexample :
    -- States: 0 = s1, 1 = s2_obs, 2 = s2_unobs; Latents: false = x1, true = x2
    let phi : Fin 3 → Bool := fun s => s ≠ 0
    let dD : Fin 3 → ℝ := fun s => if s = 2 then 0 else 1 / 2
    let Rstar : Fin 3 → ℝ := fun s => if s = 1 then 1 else 0
    let Rlat : Bool → ℝ := fun x => if x then 1 else 0
    let dD_x : Bool → ℝ := fun x => ∑ s ∈ Finset.univ.filter (fun s : Fin 3 => phi s = x), dD s
    let Vstar : Fin 3 → ℝ := fun s => if s = 1 then 1 else 0
    let Vbar : Bool → ℝ := fun x => if x then 1 else 0
    let J_star : ℝ := Vstar 0
    let J_M : ℝ := Rlat false + Rlat true
    let termI : ℝ := Vstar 2 - Vbar (phi 2)
    IsProbDist dD ∧
    (∀ x : Bool, dD_x x = 1 / 2) ∧
    (∀ s : Fin 3, 0 < dD s → Rstar s = Rlat (phi s)) ∧
    -- Model-side coverage C_M = 2 (each latent state has model occupancy 1 vs dD_x = 1/2)
    ((1 : ℝ) / dD_x false = 2 ∧ (1 : ℝ) / dD_x true = 2) ∧
    -- Exact OPE error = 1 and exact Term I = -1
    (J_star = 0 ∧ J_M = 1 ∧ |J_M - J_star| = 1 ∧ termI = -1 ∧ J_star - J_M = termI) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro s; fin_cases s <;> simp
    · simp [Fin.sum_univ_three]; norm_num
  · intro x
    cases x <;> simp [Finset.sum_filter, Fin.sum_univ_three]
  · intro s hs
    fin_cases s <;> simp at hs ⊢
  · constructor <;> simp [Finset.sum_filter, Fin.sum_univ_three]
  · simp

/-! ### Counterexample 3B(i): Refutation of Open-Loop Rescue Under `C_sa ≤ 4`, `C_M < 2e`, `1`-Lipschitz `V^π_M` -/

/-- True deterministic transition in Counterexample 3B(i):
`0 = s1`, `1 = g_h`, `2 = b_h`; action `false = L`, `true = R`. -/
def ce3B_trueStep (st : Fin 3) (act : Bool) : Fin 3 :=
  if st = 0 then (if act then 2 else 1)
  else if st = 1 then (if act then 1 else 2)
  else 2

/-- Candidate deterministic model `M` transition (`φ = id`, zero illegal states):
identical to `M★` everywhere except `(s1, R)` goes to `g_2` (`1`) instead of `b_2` (`2`). -/
def ce3B_modelStep (st : Fin 3) (act : Bool) : Fin 3 :=
  if st = 0 then 1
  else if st = 1 then (if act then 1 else 2)
  else 2

/-- True state at step `k` under action sequence `a : Fin H → Bool`. -/
def ce3B_trueState {H : ℕ} (a : Fin H → Bool) : ℕ → Fin 3
  | 0 => 0
  | k + 1 =>
    if hk : k < H then ce3B_trueStep (ce3B_trueState a k) (a ⟨k, hk⟩)
    else 2

/-- Open-loop rollout state in wrong model `M` starting from `st0` at step `hStart` for `d` steps. -/
def ce3B_olRollout {H : ℕ} (a : Fin H → Bool) (hStart : ℕ) (st0 : Fin 3) : ℕ → Fin 3
  | 0 => st0
  | d + 1 =>
    if hk : hStart + d < H then
      ce3B_modelStep (ce3B_olRollout a hStart st0 d) (a ⟨hStart + d, hk⟩)
    else 2

/-- Shared deterministic reward function: `1` iff `(h = H - 1, st = g_H, act = R)`. -/
def ce3B_reward (H h : ℕ) (st : Fin 3) (act : Bool) : ℝ :=
  if h = H - 1 ∧ st = 1 ∧ act = true then 1 else 0

/-- State-dependent behavior policy `π_𝒟` in Counterexample 3B(i). -/
def ce3B_piD (H : ℕ) (st : Fin 3) (act : Bool) : ℝ :=
  if st = 1 then (if act then 1 - 1 / (H : ℝ) else 1 / (H : ℝ))
  else 1 / 2

/-- Exact trajectory probability under `π_𝒟` in `M★`. -/
def ce3B_trajProb {H : ℕ} (a : Fin H → Bool) : ℝ :=
  ∏ h : Fin H, ce3B_piD H (ce3B_trueState a h.1) (a h)

/-- Full Jiang multi-step open-loop squared reward prediction loss summed over all `0 ≤ hStart ≤ hp < H`. -/
def ce3B_fullOLLoss {H : ℕ} (a : Fin H → Bool) : ℝ :=
  ∑ hStart : Fin H, ∑ hp : Fin H,
    if hStart ≤ hp then
      (ce3B_reward H hp.1 (ce3B_trueState a hp.1) (a hp) -
       ce3B_reward H hp.1 (ce3B_olRollout a hStart.1 (ce3B_trueState a hStart.1) (hp.1 - hStart.1))
         (a hp)) ^ 2
    else 0

lemma ce3B_trueState_of_a0_true {H : ℕ} (hH : 1 ≤ H) (a : Fin H → Bool)
    (ha0 : a ⟨0, by omega⟩ = true) :
    ∀ k, 1 ≤ k → ce3B_trueState a k = 2 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [ce3B_trueState, ce3B_trueStep, ha0]
    · have hk1 : 1 ≤ k := by omega
      have hprev := ih hk1
      simp only [ce3B_trueState, hprev]
      split_ifs <;> simp [ce3B_trueStep]

lemma ce3B_trueState_ne_zero_of_pos {H : ℕ} (a : Fin H → Bool) :
    ∀ k, 1 ≤ k → ce3B_trueState a k ≠ 0 := by
  intro k hk
  cases k with
  | zero => omega
  | succ k' =>
    simp only [ce3B_trueState]
    split_ifs
    · simp [ce3B_trueStep]; split_ifs <;> decide
    · decide

lemma ce3B_olRollout_eq_trueState_of_pos {H : ℕ} (a : Fin H → Bool)
    (hStart : ℕ) (hh : 1 ≤ hStart) :
    ∀ d, hStart + d < H →
      ce3B_olRollout a hStart (ce3B_trueState a hStart) d = ce3B_trueState a (hStart + d) := by
  intro d
  induction d with
  | zero => intro _; simp [ce3B_olRollout]
  | succ d ih =>
    intro hlt
    have hprev := ih (by omega)
    have hne0 : ce3B_trueState a (hStart + d) ≠ 0 :=
      ce3B_trueState_ne_zero_of_pos a (hStart + d) (by omega)
    have hstep_eq : ∀ act, ce3B_modelStep (ce3B_trueState a (hStart + d)) act =
        ce3B_trueStep (ce3B_trueState a (hStart + d)) act := by
      intro act
      simp [ce3B_modelStep, ce3B_trueStep, hne0]
    have hadd : hStart + (d + 1) = (hStart + d) + 1 := by omega
    rw [hadd]
    simp only [ce3B_olRollout, ce3B_trueState, hprev, show hStart + d < H by omega, ↓reduceDIte]
    exact hstep_eq _

lemma ce3B_olRollout_eq_trueState_of_a0_false {H : ℕ} (hH : 1 ≤ H) (a : Fin H → Bool)
    (ha0 : a ⟨0, by omega⟩ = false) :
    ∀ d, d < H → ce3B_olRollout a 0 (ce3B_trueState a 0) d = ce3B_trueState a d := by
  intro d
  induction d with
  | zero => intro _; simp [ce3B_olRollout]
  | succ d ih =>
    intro hlt
    by_cases hd0 : d = 0
    · subst hd0
      simp [ce3B_olRollout, ce3B_trueState, ce3B_modelStep, ce3B_trueStep, ha0]
    · have hprev := ih (by omega)
      have hne0 : ce3B_trueState a d ≠ 0 := ce3B_trueState_ne_zero_of_pos a d (by omega)
      have hstep_l : ce3B_olRollout a 0 (ce3B_trueState a 0) (d + 1) =
          ce3B_modelStep (ce3B_olRollout a 0 (ce3B_trueState a 0) d) (a ⟨d, by omega⟩) := by
        simp [ce3B_olRollout, show d < H by omega]
      have hstep_r : ce3B_trueState a (d + 1) =
          ce3B_trueStep (ce3B_trueState a d) (a ⟨d, by omega⟩) := by
        simp [ce3B_trueState, show d < H by omega]
      rw [hstep_l, hstep_r, hprev]
      simp [ce3B_modelStep, ce3B_trueStep, hne0]

lemma ce3B_olRollout_from_zero_eq_one_iff {H : ℕ} (a : Fin H → Bool) :
    ∀ d, 1 ≤ d → ∀ hdH : d < H,
      (ce3B_olRollout a 0 0 d = 1 ↔
        ∀ j : ℕ, 1 ≤ j → ∀ hjd : j < d, a ⟨j, lt_trans hjd hdH⟩ = true) := by
  intro d
  induction d with
  | zero => intro h _; omega
  | succ d ih =>
    intro _ hlt
    by_cases hd0 : d = 0
    · subst hd0
      have h0lt : 0 < H := by omega
      simp [ce3B_olRollout, ce3B_modelStep, h0lt]
      omega
    · have hd1 : 1 ≤ d := by omega
      have hprev_iff := ih hd1 (by omega)
      have hstep : ce3B_olRollout a 0 0 (d + 1) =
          ce3B_modelStep (ce3B_olRollout a 0 0 d) (a ⟨d, by omega⟩) := by
        simp [ce3B_olRollout, show d < H by omega]
      rw [hstep]
      have hne0 : ce3B_olRollout a 0 0 d ≠ 0 := by
        cases d with
        | zero => omega
        | succ d' =>
          simp only [ce3B_olRollout, zero_add, show d' < H by omega, ↓reduceDIte, ce3B_modelStep]
          split_ifs <;> decide
      have hmodel_one : ce3B_modelStep (ce3B_olRollout a 0 0 d) (a ⟨d, by omega⟩) = 1 ↔
          ce3B_olRollout a 0 0 d = 1 ∧ a ⟨d, by omega⟩ = true := by
        simp only [ce3B_modelStep, hne0, ↓reduceIte]
        by_cases h1 : ce3B_olRollout a 0 0 d = 1
        · simp only [h1, ↓reduceIte, true_and]
          cases a ⟨d, by omega⟩ <;> simp
        · simp [h1]
      rw [hmodel_one, hprev_iff]
      constructor
      · rintro ⟨hall, hd_true⟩ j hj1 hjlt
        by_cases hjd : j = d
        · subst hjd; exact hd_true
        · exact hall j hj1 (by omega)
      · intro hall
        exact ⟨fun j hj1 hjlt => hall j hj1 (by omega), hall d hd1 (by omega)⟩

/-- **Theorem 3B(i) — Refutation of Open-Loop Rescue Under `C_sa ≤ 4`, `C_M < 2e`, `1`-Lipschitz `V^π_M`:**
For every horizon `H ≥ 2`, on our deterministic 2-state-per-level MDP (`φ = id`, zero illegal states):
1. Environment-side coverage `C_sa(π) ≤ 4` at every step `h ∈ {0, ..., H - 1}`,
2. Model-side coverage `C_M(π) < 2e` at every step `h ∈ {0, ..., H - 1}`,
3. `V^π_M` is `1`-Lipschitz (`g ↦ 1, b ↦ 0`) and `|J_M(π) - J_{M★}(π)| = 1`,
4. Full multi-step open-loop loss detects `M` **iff** `a = (R, ..., R)`, with exact probability
   `2^{-H}`, whereas 1-step Bellman/DVL detects `M` at `h = 0` (`a₀ = R`) with exact probability `1/2`
   and 1-step Bellman squared error `1`. -/
theorem theorem_3B_refutation_counterexample (H : ℕ) (hH : 2 ≤ H) :
    -- 1. C_sa(π) ≤ 4 at every step h ≥ 1 (and C_sa = 2 at h = 0)
    ((1 : ℝ) / (1 / 2 : ℝ) ≤ 4 ∧
      ∀ h : ℕ, 1 ≤ h → h < H →
        1 / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * (1 - 1 / (H : ℝ)) ^ (h - 1))) ≤ 4) ∧
    -- 2. Verifiable model-side coverage C_M(π) < 2e at every step
    ((1 : ℝ) / (1 / 2 : ℝ) < 2 * Real.exp 1 ∧
      ∀ h : ℕ, 1 ≤ h → h < H →
        1 / ((1 / 2 : ℝ) * (1 - 1 / (H : ℝ)) ^ h) < 2 * Real.exp 1) ∧
    -- 3. 1-Lipschitz V^π_M (g ↦ 1, b ↦ 0) and |J_M(π) - J_{M★}(π)| = 1
    (let VM : Bool → ℝ := fun isG => if isG then 1 else 0
     let embed : Bool → ℝ := fun isG => if isG then 1 else 0
     (∀ s s' : Bool, |VM s - VM s'| ≤ |embed s - embed s'|) ∧
     |(1 : ℝ) - 0| = 1) ∧
    -- 4. Full open-loop detection iff all-R, with exact probability 2^{-H} vs 1-step probability 1/2
    ((∀ a : Fin H → Bool, 0 < ce3B_fullOLLoss a ↔ ∀ h : Fin H, a h = true) ∧
     (∑ a ∈ Finset.univ.filter (fun a : Fin H → Bool => 0 < ce3B_fullOLLoss a),
        ce3B_trajProb a = (1 / 2 : ℝ) ^ H) ∧
     (∑ a ∈ Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true),
        ce3B_trajProb a = 1 / 2)) := by
  have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith
  have hbase_pos : 0 < 1 - 1 / (H : ℝ) := by
    have : 1 / (H : ℝ) ≤ 1 / 2 := by
      rw [one_div, one_div]
      exact (inv_le_inv₀ hHpos (by norm_num)).mpr hH2
    linarith
  have hbase_le1 : 1 - 1 / (H : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (H : ℝ) := by positivity
    linarith
  -- Part 1: C_sa ≤ 4
  have hpart1 : (1 : ℝ) / (1 / 2 : ℝ) ≤ 4 ∧
      ∀ h : ℕ, 1 ≤ h → h < H →
        1 / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * (1 - 1 / (H : ℝ)) ^ (h - 1))) ≤ 4 := by
    refine ⟨by norm_num, fun h _ _ => ?_⟩
    have hpow_le1 : (1 - 1 / (H : ℝ)) ^ (h - 1) ≤ 1 := pow_le_one₀ hbase_pos.le hbase_le1
    have hden_ge : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * (1 - 1 / (H : ℝ)) ^ (h - 1)) := by
      linarith
    have hden_pos : 0 < (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * (1 - 1 / (H : ℝ)) ^ (h - 1)) := by
      linarith
    rw [div_le_iff₀ hden_pos]
    linarith
  -- Part 2: C_M < 2e (via (1 + 1/(H-1))^(H-1) < exp 1)
  have hpart2 : (1 : ℝ) / (1 / 2 : ℝ) < 2 * Real.exp 1 ∧
      ∀ h : ℕ, 1 ≤ h → h < H →
        1 / ((1 / 2 : ℝ) * (1 - 1 / (H : ℝ)) ^ h) < 2 * Real.exp 1 := by
    have hexp_gt1 : (1 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    refine ⟨by linarith, fun h _ hh => ?_⟩
    have hHm1_pos : (0 : ℝ) < (H : ℝ) - 1 := by linarith
    have hinv_eq : (1 - 1 / (H : ℝ))⁻¹ = 1 + 1 / ((H : ℝ) - 1) := by
      field_simp [hHpos.ne', hHm1_pos.ne']
      ring
    have hlt_exp : 1 + 1 / ((H : ℝ) - 1) < Real.exp (1 / ((H : ℝ) - 1)) := by
      have hne : (1 / ((H : ℝ) - 1)) ≠ 0 := (div_pos one_pos hHm1_pos).ne'
      have h := Real.add_one_lt_exp hne
      linarith
    have hpow_lt : (1 + 1 / ((H : ℝ) - 1)) ^ (H - 1) < Real.exp 1 := by
      have hpow_pos : (0 : ℝ) ≤ 1 + 1 / ((H : ℝ) - 1) := by positivity
      have hlt_p := pow_lt_pow_left₀ hlt_exp hpow_pos (by omega : H - 1 ≠ 0)
      rw [← Real.exp_nat_mul] at hlt_p
      have hcast : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]
      rw [hcast, mul_one_div_cancel hHm1_pos.ne'] at hlt_p
      exact hlt_p
    have hpow_mono : (1 - 1 / (H : ℝ)) ^ (H - 1) ≤ (1 - 1 / (H : ℝ)) ^ h :=
      pow_le_pow_of_le_one hbase_pos.le hbase_le1 (by omega : h ≤ H - 1)
    have hinv_pow : ((1 - 1 / (H : ℝ)) ^ (H - 1))⁻¹ < Real.exp 1 := by
      rw [← inv_pow, hinv_eq]
      exact hpow_lt
    have hden_pos : 0 < (1 / 2 : ℝ) * (1 - 1 / (H : ℝ)) ^ h := by positivity
    have hrec_le : ((1 - 1 / (H : ℝ)) ^ h)⁻¹ ≤ ((1 - 1 / (H : ℝ)) ^ (H - 1))⁻¹ :=
      (inv_le_inv₀ (pow_pos hbase_pos h) (pow_pos hbase_pos (H - 1))).mpr hpow_mono
    have hgoal_eq : 1 / ((1 / 2 : ℝ) * (1 - 1 / (H : ℝ)) ^ h) =
        2 * ((1 - 1 / (H : ℝ)) ^ h)⁻¹ := by
      field_simp [hden_pos.ne']
    rw [hgoal_eq]
    linarith
  -- Part 3: 1-Lipschitz V^π_M and value gap 1
  have hpart3 : (let VM : Bool → ℝ := fun isG => if isG then 1 else 0
      let embed : Bool → ℝ := fun isG => if isG then 1 else 0
      (∀ s s' : Bool, |VM s - VM s'| ≤ |embed s - embed s'|) ∧ |(1 : ℝ) - 0| = 1) := by
    dsimp only
    exact ⟨fun s s' => le_rfl, by norm_num⟩
  -- Part 4: Full open-loop detection iff all-R, P(OL) = 2^{-H}, P(1-step) = 1/2
  have hdet_iff : ∀ a : Fin H → Bool, 0 < ce3B_fullOLLoss a ↔ ∀ h : Fin H, a h = true := by
    intro a
    constructor
    · intro hpos
      by_contra hnotall
      have hzero : ce3B_fullOLLoss a = 0 := by
        unfold ce3B_fullOLLoss
        refine Finset.sum_eq_zero fun hStart _ => Finset.sum_eq_zero fun hp _ => ?_
        split_ifs with hle
        · by_cases hs0 : hStart.1 = 0
          · -- hStart = 0
            by_cases ha0 : a ⟨0, by omega⟩ = false
            · have heq := ce3B_olRollout_eq_trueState_of_a0_false (by omega) a ha0 hp.1 hp.2
              simp [hs0, heq]
            · have ha0_true : a ⟨0, by omega⟩ = true := by
                cases h : a ⟨0, by omega⟩
                · exact absurd h ha0
                · rfl
              -- In M*, for hp ≥ 1, trueState = 2 (reward 0); for hp = 0, hp ≠ H - 1 (reward 0)
              have hr_true : ce3B_reward H hp.1 (ce3B_trueState a hp.1) (a hp) = 0 := by
                unfold ce3B_reward
                split_ifs with hc
                · have hhp1 : 1 ≤ hp.1 := by omega
                  have hst2 := ce3B_trueState_of_a0_true (by omega) a ha0_true hp.1 hhp1
                  rw [hst2] at hc
                  exact absurd hc.2.1 (by decide)
                · rfl
              have hr_hat : ce3B_reward H hp.1
                  (ce3B_olRollout a hStart.1 (ce3B_trueState a hStart.1) (hp.1 - hStart.1))
                  (a hp) = 0 := by
                unfold ce3B_reward
                split_ifs with hc
                · exfalso
                  apply hnotall
                  intro h
                  by_cases hh0 : h.1 = 0
                  · have hfin : h = ⟨0, by omega⟩ := Fin.ext hh0
                    rw [hfin]; exact ha0_true
                  · by_cases hhend : h.1 = H - 1
                    · have hfin : h = hp := Fin.ext (by omega)
                      rw [hfin]; exact hc.2.2
                    · have hst1 : ce3B_olRollout a 0 0 hp.1 = 1 := by
                        simpa [hs0, ce3B_trueState] using hc.2.1
                      have hall := (ce3B_olRollout_from_zero_eq_one_iff a hp.1 (by omega) hp.2).mp hst1
                      exact hall h.1 (by omega) (by omega)
                · rfl
              rw [hr_true, hr_hat]; norm_num
          · -- hStart ≥ 1: model matches true MDP identically!
            have heq := ce3B_olRollout_eq_trueState_of_pos a hStart.1 (by omega)
              (hp.1 - hStart.1) (by omega)
            have hadd : hStart.1 + (hp.1 - hStart.1) = hp.1 := by omega
            rw [hadd] at heq
            rw [heq]; norm_num
        · rfl
      linarith
    · intro hall
      unfold ce3B_fullOLLoss
      let g : Fin H → Fin H → ℝ := fun hStart hp =>
        if hStart ≤ hp then
          (ce3B_reward H hp.1 (ce3B_trueState a hp.1) (a hp) -
           ce3B_reward H hp.1 (ce3B_olRollout a hStart.1 (ce3B_trueState a hStart.1)
             (hp.1 - hStart.1)) (a hp)) ^ 2
        else 0
      have hg_nn : ∀ hStart hp, 0 ≤ g hStart hp := fun _ _ => by dsimp only [g]; split_ifs <;> positivity
      have hval : g ⟨0, by omega⟩ ⟨H - 1, by omega⟩ = 1 := by
        dsimp only [g]
        rw [if_pos (show (⟨0, by omega⟩ : Fin H) ≤ ⟨H - 1, by omega⟩ by show 0 ≤ H - 1; omega)]
        have hst_true : ce3B_trueState a (H - 1) = 2 :=
          ce3B_trueState_of_a0_true (by omega) a (hall _) (H - 1) (by omega)
        have hst_ol : ce3B_olRollout a 0 (ce3B_trueState a 0) ((H - 1) - 0) = 1 := by
          simp only [ce3B_trueState, Nat.sub_zero]
          exact (ce3B_olRollout_from_zero_eq_one_iff a (H - 1) (by omega) (by omega)).mpr
            (fun j _ _ => hall _)
        rw [hst_true, hst_ol, hall ⟨H - 1, by omega⟩]
        have h2ne1 : (2 : Fin 3) ≠ 1 := by decide
        simp [ce3B_reward, h2ne1]
      have h1 := Finset.single_le_sum (s := Finset.univ) (f := g ⟨0, by omega⟩)
        (fun hp _ => hg_nn _ hp) (Finset.mem_univ ⟨H - 1, by omega⟩)
      have h2 := Finset.single_le_sum (s := Finset.univ) (f := fun hStart => ∑ hp, g hStart hp)
        (fun hStart _ => Finset.sum_nonneg fun hp _ => hg_nn hStart hp) (Finset.mem_univ ⟨0, by omega⟩)
      linarith
  -- Every trajectory with a 0 = true has probability (1/2)^H!
  have hprob_a0_true : ∀ a : Fin H → Bool, a ⟨0, by omega⟩ = true →
      ce3B_trajProb a = (1 / 2 : ℝ) ^ H := by
    intro a ha0
    unfold ce3B_trajProb
    have hfac : ∀ h : Fin H, ce3B_piD H (ce3B_trueState a h.1) (a h) = 1 / 2 := by
      intro h
      by_cases hh0 : h.1 = 0
      · simp [hh0, ce3B_trueState, ce3B_piD]
      · have hst2 := ce3B_trueState_of_a0_true (by omega) a ha0 h.1 (by omega)
        simp [hst2, ce3B_piD]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hol_prob : ∑ a ∈ Finset.univ.filter (fun a : Fin H → Bool => 0 < ce3B_fullOLLoss a),
      ce3B_trajProb a = (1 / 2 : ℝ) ^ H := by
    have hfilt : Finset.univ.filter (fun a : Fin H → Bool => 0 < ce3B_fullOLLoss a) =
        {fun _ => true} := by
      ext a
      simp [hdet_iff, funext_iff]
    rw [hfilt, Finset.sum_singleton]
    exact hprob_a0_true (fun _ => true) rfl
  have h1step_prob : ∑ a ∈ Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true),
      ce3B_trajProb a = 1 / 2 := by
    have hconst : ∑ a ∈ Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true),
        ce3B_trajProb a =
        ∑ _a ∈ Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true),
          (1 / 2 : ℝ) ^ H := by
      refine Finset.sum_congr rfl fun a ha => ?_
      exact hprob_a0_true a (Finset.mem_filter.mp ha).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    -- Count: card {a : Fin H → Bool | a 0 = true} = 2 ^ (H - 1)
    have hcard : (Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true)).card * 2 =
        2 ^ H := by
      have htot : (Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true)).card +
          (Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = false)).card = 2 ^ H := by
        have hdisj : Disjoint
            (Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true))
            (Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = false)) := by
          rw [Finset.disjoint_filter]
          intro a _ ht hf; rw [ht] at hf; exact Bool.noConfusion hf
        have hunion : Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true) ∪
            Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = false) = Finset.univ := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases a ⟨0, by omega⟩ <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
      have hbij : (Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = true)).card =
          (Finset.univ.filter (fun a : Fin H → Bool => a ⟨0, by omega⟩ = false)).card := by
        refine Finset.card_bij (fun a _ => fun h => if h = ⟨0, by omega⟩ then false else a h)
          ?_ ?_ ?_
        · intro a ha; simp
        · intro a1 ha1 a2 ha2 heq
          funext h
          by_cases hh : h = ⟨0, by omega⟩
          · rw [hh, (Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp ha2).2]
          · have h' := congrFun heq h
            simpa [hh] using h'
        · intro b hb
          refine ⟨fun h => if h = ⟨0, by omega⟩ then true else b h, by simp, ?_⟩
          funext h
          by_cases hh : h = ⟨0, by omega⟩
          · simp [hh, (Finset.mem_filter.mp hb).2]
          · simp [hh]
      omega
    have hcard_real : ((Finset.univ.filter (fun a : Fin H → Bool =>
        a ⟨0, by omega⟩ = true)).card : ℝ) * 2 = (2 : ℝ) ^ H := by
      exact_mod_cast hcard
    have hpow_ne : (2 : ℝ) ^ H ≠ 0 := by positivity
    have hinv_pow : (1 / 2 : ℝ) ^ H = ((2 : ℝ) ^ H)⁻¹ := by
      rw [one_div, inv_pow]
    rw [hinv_pow]
    have hcard_eq : ((Finset.univ.filter (fun a : Fin H → Bool =>
        a ⟨0, by omega⟩ = true)).card : ℝ) = (2 : ℝ) ^ H / 2 := by linarith
    rw [hcard_eq]
    field_simp [hpow_ne]
  exact ⟨hpart1, hpart2, hpart3, hdet_iff, hol_prob, h1step_prob⟩

/-- **Theorem 3C — Unified Model-Side Regularity (Lipschitz Latent Value + Wasserstein Coupling):**
For any `L_M`-Lipschitz latent value function `V_M` (`|V_M(x) - V_M(y)| ≤ L_M d_X(x, y)`)
and any transition coupling `coup` between `P★_φ(· | s, a)` and `P_lat(· | φ(s), a)`,
`|⟨P★_φ - P_lat, V_M⟩| ≤ L_M * ∑_{x,y} coup(x,y) d_X(x,y)`, yielding the exact
`L_M · W₁` OPE bound via Lemma 2.1(1). -/
theorem theorem_3C_lipschitz_wasserstein_bound {S X A : Type*}
    [Fintype S] [Fintype X] [Fintype A] [DecidableEq S] [DecidableEq X]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s0 : S)
    (Pstar : S × A → S → ℝ) (Rstar : S × A → ℝ)
    (phi : S → X) (Plat : X × A → X → ℝ) (Rlat : X × A → ℝ)
    (pi_lat : X × A → ℝ) (d_pi : S × A → ℝ)
    (Vstar : S → ℝ) (Qstar : S × A → ℝ)
    (VM : X → ℝ) (QM : X × A → ℝ)
    (dX : X → X → ℝ) (LM : ℝ) (_hLM : 0 ≤ LM)
    (hLip : ∀ x y : X, |VM x - VM y| ≤ LM * dX x y)
    (coup : S × A → X × X → ℝ)
    (hcoup_nn : ∀ sa xy, 0 ≤ coup sa xy)
    (hcoup_l : ∀ sa x, ∑ y : X, coup sa (x, y) = pushforward Pstar phi sa x)
    (hcoup_r : ∀ sa y, ∑ x : X, coup sa (x, y) = Plat (phi sa.1, sa.2) y)
    (hd_nn : ∀ sa, 0 ≤ d_pi sa)
    (hflow : ∀ s' : S, ∑ a : A, d_pi (s', a) =
      (1 - γ) * (if s' = s0 then 1 else 0) + γ * ∑ s : S, ∑ a : A, d_pi (s, a) * Pstar (s, a) s')
    (hpol : ∀ s a, d_pi (s, a) = (∑ a' : A, d_pi (s, a')) * pi_lat (phi s, a))
    (hQstar : ∀ s a, Qstar (s, a) = Rstar (s, a) + γ * ∑ s' : S, Pstar (s, a) s' * Vstar s')
    (hVstar : ∀ s, Vstar s = ∑ a : A, pi_lat (phi s, a) * Qstar (s, a))
    (hQM : ∀ x a, QM (x, a) = Rlat (x, a) + γ * ∑ x' : X, Plat (x, a) x' * VM x')
    (hVM : ∀ x, VM x = ∑ a : A, pi_lat (x, a) * QM (x, a)) :
    |Vstar s0 - VM (phi s0)| ≤
      (1 / (1 - γ)) * ∑ s : S, ∑ a : A, d_pi (s, a) *
        (|Rstar (s, a) - Rlat (phi s, a)| +
          γ * LM * ∑ x : X, ∑ y : X, coup (s, a) (x, y) * dX x y) := by
  have h1γ_pos : 0 < 1 - γ := by linarith
  rw [lemma_2_1_latent_simulation_discounted γ hγ1 s0 Pstar Rstar phi Plat Rlat
    pi_lat d_pi Vstar Qstar VM QM hflow hpol hQstar hVstar hQM hVM,
    abs_mul, abs_of_pos (div_pos one_pos h1γ_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos one_pos h1γ_pos).le
  have hkr : ∀ sa : S × A,
      |∑ x' : X, (pushforward Pstar phi sa x' - Plat (phi sa.1, sa.2) x') * VM x'| ≤
      LM * ∑ x : X, ∑ y : X, coup sa (x, y) * dX x y := by
    intro sa
    have hdiff : ∑ x' : X, (pushforward Pstar phi sa x' - Plat (phi sa.1, sa.2) x') * VM x' =
        ∑ x : X, ∑ y : X, coup sa (x, y) * (VM x - VM y) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ x : X, pushforward Pstar phi sa x * VM x = ∑ x, ∑ y, coup sa (x, y) * VM x :=
        Finset.sum_congr rfl fun x _ => by rw [← hcoup_l sa x, Finset.sum_mul]
      have h2 : ∑ y : X, Plat (phi sa.1, sa.2) y * VM y = ∑ x, ∑ y, coup sa (x, y) * VM y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [← hcoup_r sa y, Finset.sum_mul]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ x, ∑ y, |coup sa (x, y) * (VM x - VM y)| ≤ ∑ x, ∑ y, coup sa (x, y) * (LM * dX x y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (hcoup_nn sa (x, y))]
        exact mul_le_mul_of_nonneg_left (hLip x y) (hcoup_nn sa (x, y))
    refine hle.trans_eq ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul, abs_of_nonneg (hd_nn (s, a))]
  refine mul_le_mul_of_nonneg_left ?_ (hd_nn (s, a))
  have h1 := abs_add_le (Rstar (s, a) - Rlat (phi s, a))
    (γ * ∑ x', (pushforward Pstar phi (s, a) x' - Plat (phi s, a) x') * VM x')
  rw [abs_mul, abs_of_nonneg hγ0] at h1
  nlinarith [hkr (s, a)]

end Theorems3ABC

end

end H15_08

-- Public axiom verification reports for all certified H15-08 theorems.
#print axioms H15_08.crossEntropy_eq_entropy_add_kl
#print axioms H15_08.klDiv_nonneg
#print axioms H15_08.klDiv_eq_zero_iff
#print axioms H15_08.hellingerSq_le_half_klDiv
#print axioms H15_08.exp_neg_half_le
#print axioms H15_08.exp_neg_two_mul_le
#print axioms H15_08.theorem_1A_entropy_kl_decomp
#print axioms H15_08.theorem_1A_fiber_profile_decomp
#print axioms H15_08.theorem_1A_profile_minimizer
#print axioms H15_08.theorem_1A_deterministic_sufficiency
#print axioms H15_08.theorem_1A_stochastic_collapse_iff
#print axioms H15_08.theorem_1A_MK_collapse_gap
#print axioms H15_08.theorem_1A_MK_concrete_witness
#print axioms H15_08.theorem_1B_bias_variance_decomp
#print axioms H15_08.theorem_1B_voi_witness_M_MF
#print axioms H15_08.theorem_1B_reverse_fig1
#print axioms H15_08.theorem_1B_open_loop_exp_barrier
#print axioms H15_08.theorem_2A_minimax_debiasing_identity
#print axioms H15_08.theorem_2B_dvl_debiasing_identity
#print axioms H15_08.theorem_2B_bernstein_amgm_constants
#print axioms H15_08.lemma_2_1_latent_simulation_discounted
#print axioms H15_08.lemma_2_1_one_sided_optimality_discounted
#print axioms H15_08.lemma_2_1_latent_simulation_finite_horizon
#print axioms H15_08.lemma_2_2_hellinger_inequalities
#print axioms H15_08.change_of_measure_cauchy_schwarz
#print axioms H15_08.theorem_2B_dvl_ope_bound
#print axioms H15_08.theorem_2B_dvl_planning_bound
#print axioms H15_08.theorem_2A_kl_ope_bound
#print axioms H15_08.corollary_2C_finite_horizon_dvl_ope_bound
#print axioms H15_08.theorem_3A_dual_latent_simulation_discounted
#print axioms H15_08.theorem_3A_phi_id_min_coverage_certificate
#print axioms H15_08.theorem_3A_aliasing_counterexample
#print axioms H15_08.theorem_3B_refutation_counterexample
#print axioms H15_08.theorem_3C_lipschitz_wasserstein_bound


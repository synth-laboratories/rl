import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.Monotone

-- Formalization of FRL-344: Independent symmetric noise reproducing two-arm half-Tsallis FTRL.
-- Standalone Lean 4.24.0 + Mathlib proof with zero sorrys and pure kernel Bernstein certificates.

set_option autoImplicit false

-- =============================================================================
-- Stage 0: Bernstein Theorem for Completely Monotone Functions and Laplace Uniqueness
-- =============================================================================
section Stage0_Bernstein

open scoped Topology ENNReal BigOperators
open MeasureTheory Filter Set Real

namespace FrontierRL.TsallisFTPL344

-- Complete monotonicity on (0, \infty).
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0) ∧
    ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n f x

lemma contDiffAt_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ (⊤ : ℕ∞) f x :=
  hf.contDiffAt (isOpen_Ioi.mem_nhds hx)

lemma contDiffOn_iteratedDeriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) :
    ∀ n : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv n f) (Ioi 0) := by
  intro n
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have h1 : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) (iteratedDeriv n f) (Ioi 0) := by
      simpa using ih
    exact h1.deriv_of_isOpen isOpen_Ioi (by simp)

lemma contDiffAt_iteratedDeriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv n f) x :=
  (contDiffOn_iteratedDeriv_of_contDiffOn_Ioi hf n).contDiffAt (isOpen_Ioi.mem_nhds hx)

lemma differentiableAt_iteratedDeriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (iteratedDeriv n f) x :=
  (contDiffAt_iteratedDeriv_of_contDiffOn_Ioi hf n hx).differentiableAt (by simp)

lemma continuousOn_iteratedDeriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) (n : ℕ) :
    ContinuousOn (iteratedDeriv n f) (Ioi 0) :=
  (contDiffOn_iteratedDeriv_of_contDiffOn_Ioi hf n).continuousOn

lemma iteratedDeriv_mul_of_contDiffOn_Ioi {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi 0)) :
    ∀ n : ℕ, ∀ x : ℝ, 0 < x →
      iteratedDeriv n (fun t => f t * g t) x =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv k f x * iteratedDeriv (n - k) g x := by
  intro n
  induction n with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    have hEq : iteratedDeriv n (fun t => f t * g t) =ᶠ[𝓝 x]
        fun t => ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k) g t := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact ih t ht
    rw [iteratedDeriv_succ, hEq.deriv_eq]
    have hdiff : ∀ k ∈ Finset.range (n + 1),
        HasDerivAt (fun t => (Nat.choose n k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k) g t)
          ((Nat.choose n k : ℝ) * (iteratedDeriv (k + 1) f x * iteratedDeriv (n - k) g x +
            iteratedDeriv k f x * iteratedDeriv (n - k + 1) g x)) x := by
      intro k _
      have hdf := (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hf k hx).hasDerivAt
      have hdg := (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hg (n - k) hx).hasDerivAt
      rw [← iteratedDeriv_succ] at hdf hdg
      have hmul := hdf.mul hdg
      simpa [mul_assoc, mul_add] using hmul.const_mul (Nat.choose n k : ℝ)
    have hsum : HasDerivAt
        (fun t => ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k) g t)
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (iteratedDeriv (k + 1) f x * iteratedDeriv (n - k) g x +
            iteratedDeriv k f x * iteratedDeriv (n - k + 1) g x)) x :=
      HasDerivAt.fun_sum hdiff
    rw [hsum.deriv]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (iteratedDeriv (k + 1) f x * iteratedDeriv (n - k) g x) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv (k + 1) f x * iteratedDeriv (n + 1 - (k + 1)) g x := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_assoc]
    have h2 :
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * (iteratedDeriv k f x * iteratedDeriv (n - k + 1) g x) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv k f x * iteratedDeriv (n + 1 - k) g x := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [hsub, mul_assoc]
    rw [h1, h2]
    -- Pascal's identity on Finset.range (n + 2)
    conv_rhs => rw [Finset.sum_range_succ']
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℝ) * iteratedDeriv (k + 1) f x *
            iteratedDeriv (n + 1 - (k + 1)) g x =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv (k + 1) f x * iteratedDeriv (n + 1 - (k + 1)) g x +
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n (k + 1) : ℝ) * iteratedDeriv (k + 1) f x *
            iteratedDeriv (n + 1 - (k + 1)) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hsplit]
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * iteratedDeriv k f x * iteratedDeriv (n + 1 - k) g x =
        (∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : ℝ) * iteratedDeriv (k + 1) f x *
            iteratedDeriv (n + 1 - (k + 1)) g x) +
        (Nat.choose n 0 : ℝ) * iteratedDeriv 0 f x * iteratedDeriv (n + 1 - 0) g x := by
      rw [Finset.sum_range_succ']
    have hlast :
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n (k + 1) : ℝ) * iteratedDeriv (k + 1) f x *
            iteratedDeriv (n + 1 - (k + 1)) g x =
        ∑ k ∈ Finset.range n,
          (Nat.choose n (k + 1) : ℝ) * iteratedDeriv (k + 1) f x *
            iteratedDeriv (n + 1 - (k + 1)) g x := by
      rw [Finset.sum_range_succ]
      simp
    rw [hshift, hlast]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    ring

lemma CompletelyMonotone.const_mul {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    {c : ℝ} (hc : 0 ≤ c) : CompletelyMonotone (fun x => c * f x) := by
  refine ⟨contDiffOn_const.mul hf.1, fun n x hx => ?_⟩
  have h : iteratedDeriv n (fun t => c * f t) x = c * iteratedDeriv n f x :=
    iteratedDeriv_const_mul ((contDiffAt_of_contDiffOn_Ioi hf.1 hx).of_le
      (WithTop.coe_le_coe.mpr le_top)) c
  rw [h]
  have h1 := hf.2 n x hx
  nlinarith

lemma CompletelyMonotone.mul {f g : ℝ → ℝ}
    (hf : CompletelyMonotone f) (hg : CompletelyMonotone g) :
    CompletelyMonotone (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun n x hx => ?_⟩
  rw [iteratedDeriv_mul_of_contDiffOn_Ioi hf.1 hg.1 n x hx, Finset.mul_sum]
  refine Finset.sum_nonneg fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (-1 : ℝ) ^ n = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hpow]
  have hf_k := hf.2 k x hx
  have hg_nk := hg.2 (n - k) x hx
  have hch : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
  have hre : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) *
      ((Nat.choose n k : ℝ) * iteratedDeriv k f x * iteratedDeriv (n - k) g x) =
      (Nat.choose n k : ℝ) * ((-1 : ℝ) ^ k * iteratedDeriv k f x) *
      ((-1 : ℝ) ^ (n - k) * iteratedDeriv (n - k) g x) := by ring
  rw [hre]
  positivity

-- Inductive cone for composition of a completely monotone function with a Bernstein function.
inductive CMCone (G ψ : ℝ → ℝ) : (ℝ → ℝ) → Prop
  | genG (k : ℕ) : CMCone G ψ (fun x => (-1 : ℝ) ^ k * iteratedDeriv k G (ψ x))
  | genPsi (r : ℕ) (hr : 1 ≤ r) : CMCone G ψ (fun x => (-1 : ℝ) ^ (r - 1) * iteratedDeriv r ψ x)
  | add {h₁ h₂ : ℝ → ℝ} : CMCone G ψ h₁ → CMCone G ψ h₂ → CMCone G ψ (fun x => h₁ x + h₂ x)
  | mul {h₁ h₂ : ℝ → ℝ} : CMCone G ψ h₁ → CMCone G ψ h₂ → CMCone G ψ (fun x => h₁ x * h₂ x)

lemma CMCone.nonneg {G ψ h : ℝ → ℝ}
    (hG : CompletelyMonotone G)
    (hψ_pos : ∀ x > 0, 0 < ψ x)
    (hψ' : CompletelyMonotone (deriv ψ))
    (hh : CMCone G ψ h) : ∀ x > 0, 0 ≤ h x := by
  induction hh with
  | genG k =>
    intro x hx
    exact hG.2 k (ψ x) (hψ_pos x hx)
  | genPsi r hr =>
    intro x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    have h1 : 1 + m - 1 = m := by omega
    have h2 : 1 + m = m + 1 := by omega
    rw [h1, h2, iteratedDeriv_succ']
    exact hψ'.2 m x hx
  | add _ _ ih₁ ih₂ =>
    intro x hx
    exact add_nonneg (ih₁ x hx) (ih₂ x hx)
  | mul _ _ ih₁ ih₂ =>
    intro x hx
    exact mul_nonneg (ih₁ x hx) (ih₂ x hx)

lemma CMCone.differentiableAt {G ψ h : ℝ → ℝ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Ioi 0))
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Ioi 0))
    (hψ_pos : ∀ x > 0, 0 < ψ x)
    (hh : CMCone G ψ h) : ∀ x > 0, DifferentiableAt ℝ h x := by
  induction hh with
  | genG k =>
    intro x hx
    have h1 := differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hG k (hψ_pos x hx)
    have h2 := (contDiffAt_of_contDiffOn_Ioi hψ hx).differentiableAt (by simp)
    exact (h1.comp x h2).const_mul _
  | genPsi r _ =>
    intro x hx
    exact (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hψ r hx).const_mul _
  | add _ _ ih₁ ih₂ =>
    intro x hx
    exact (ih₁ x hx).add (ih₂ x hx)
  | mul _ _ ih₁ ih₂ =>
    intro x hx
    exact (ih₁ x hx).mul (ih₂ x hx)

lemma CMCone.neg_deriv {G ψ h : ℝ → ℝ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Ioi 0))
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Ioi 0))
    (hψ_pos : ∀ x > 0, 0 < ψ x)
    (hh : CMCone G ψ h) :
    ∃ h' : ℝ → ℝ, CMCone G ψ h' ∧ ∀ x > 0, -deriv h x = h' x := by
  induction hh with
  | genG k =>
    refine ⟨fun x => ((-1 : ℝ) ^ (k + 1) * iteratedDeriv (k + 1) G (ψ x)) *
        ((-1 : ℝ) ^ (1 - 1) * iteratedDeriv 1 ψ x),
      CMCone.mul (CMCone.genG (k + 1)) (CMCone.genPsi 1 le_rfl), fun x hx => ?_⟩
    have h1 := (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hG k (hψ_pos x hx)).hasDerivAt
    have h2 := ((contDiffAt_of_contDiffOn_Ioi hψ hx).differentiableAt (by simp)).hasDerivAt
    have h3 : HasDerivAt (fun t => (-1 : ℝ) ^ k * iteratedDeriv k G (ψ t))
        ((-1 : ℝ) ^ k * (deriv (iteratedDeriv k G) (ψ x) * deriv ψ x)) x :=
      (h1.comp x h2).const_mul _
    rw [h3.deriv, ← iteratedDeriv_succ, iteratedDeriv_one]
    simp [pow_succ]
    ring
  | genPsi r hr =>
    refine ⟨fun x => (-1 : ℝ) ^ ((r + 1) - 1) * iteratedDeriv (r + 1) ψ x,
      CMCone.genPsi (r + 1) (by omega), fun x hx => ?_⟩
    have h1 := (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hψ r hx).hasDerivAt
    have h2 := h1.const_mul ((-1 : ℝ) ^ (r - 1))
    rw [h2.deriv, ← iteratedDeriv_succ]
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
    have hm : 1 + m - 1 = m := by omega
    have hm2 : 1 + m = m + 1 := by omega
    rw [hm, hm2, pow_succ]
    ring
  | @add h₁ h₂ hc₁' hc₂' ih₁ ih₂ =>
    obtain ⟨h₁', hc₁, heq₁⟩ := ih₁
    obtain ⟨h₂', hc₂, heq₂⟩ := ih₂
    refine ⟨fun x => h₁' x + h₂' x, CMCone.add hc₁ hc₂, fun x hx => ?_⟩
    have hd₁ := hc₁'.differentiableAt hG hψ hψ_pos x hx
    have hd₂ := hc₂'.differentiableAt hG hψ hψ_pos x hx
    rw [deriv_fun_add hd₁ hd₂, neg_add, heq₁ x hx, heq₂ x hx]
  | @mul h₁ h₂ hc₁' hc₂' ih₁ ih₂ =>
    obtain ⟨h₁', hc₁, heq₁⟩ := ih₁
    obtain ⟨h₂', hc₂, heq₂⟩ := ih₂
    refine ⟨fun x => h₁' x * h₂ x + h₁ x * h₂' x,
      CMCone.add (CMCone.mul hc₁ hc₂') (CMCone.mul hc₁' hc₂), fun x hx => ?_⟩
    have hd₁ := hc₁'.differentiableAt hG hψ hψ_pos x hx
    have hd₂ := hc₂'.differentiableAt hG hψ hψ_pos x hx
    rw [deriv_fun_mul hd₁ hd₂]
    have e1 := heq₁ x hx
    have e2 := heq₂ x hx
    dsimp only
    rw [← e1, ← e2]
    ring

lemma CompletelyMonotone.comp_bernstein {G ψ : ℝ → ℝ}
    (hG : CompletelyMonotone G)
    (hψ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Ioi 0))
    (hψ_pos : ∀ x > 0, 0 < ψ x)
    (hψ' : CompletelyMonotone (deriv ψ)) :
    CompletelyMonotone (fun x => G (ψ x)) := by
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (ψ x)) (Ioi 0) :=
    hG.1.comp hψ_smooth (fun x hx => hψ_pos x hx)
  refine ⟨hsmooth, ?_⟩
  have hcone : ∀ n : ℕ, ∃ h : ℝ → ℝ, CMCone G ψ h ∧
      ∀ x > 0, (-1 : ℝ) ^ n * iteratedDeriv n (fun t => G (ψ t)) x = h x := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun x => (-1 : ℝ) ^ 0 * iteratedDeriv 0 G (ψ x), CMCone.genG 0, fun x _ => ?_⟩
      simp
    | succ n ih =>
      obtain ⟨h, hc, heq⟩ := ih
      obtain ⟨h', hc', hderiv⟩ := hc.neg_deriv hG.1 hψ_smooth hψ_pos
      refine ⟨h', hc', fun x hx => ?_⟩
      have hEq : (fun t => (-1 : ℝ) ^ n * iteratedDeriv n (fun u => G (ψ u)) t) =ᶠ[𝓝 x] h := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
        exact heq t ht
      have hderiv_eq : deriv (fun t => (-1 : ℝ) ^ n * iteratedDeriv n (fun u => G (ψ u)) t) x =
          deriv h x := hEq.deriv_eq
      have hleft : deriv (fun t => (-1 : ℝ) ^ n * iteratedDeriv n (fun u => G (ψ u)) t) x =
          (-1 : ℝ) ^ n * iteratedDeriv (n + 1) (fun u => G (ψ u)) x := by
        rw [deriv_const_mul _ (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hsmooth n hx),
          ← iteratedDeriv_succ]
      rw [← hderiv x hx, ← hderiv_eq, hleft, pow_succ]
      ring
  intro n x hx
  obtain ⟨h, hc, heq⟩ := hcone n
  rw [heq x hx]
  exact hc.nonneg hG hψ_pos hψ' x hx

-- Elementary completely monotone functions.
lemma iteratedDeriv_exp_neg (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => Real.exp (-t)) x = (-1 : ℝ) ^ n * Real.exp (-x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t => Real.exp (-t)) =
        fun t => (-1 : ℝ) ^ n * Real.exp (-t) := funext ih
    rw [hfun]
    have h1 : HasDerivAt (fun t => (-1 : ℝ) ^ n * Real.exp (-t))
        ((-1 : ℝ) ^ n * (Real.exp (-x) * (-1))) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul _
    rw [h1.deriv, pow_succ]
    ring

lemma completelyMonotone_exp_neg : CompletelyMonotone (fun x => Real.exp (-x)) := by
  refine ⟨(Real.contDiff_exp.comp contDiff_neg).contDiffOn, fun n x _ => ?_⟩
  rw [iteratedDeriv_exp_neg]
  have : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Real.exp (-x)) = ((-1 : ℝ) ^ n) ^ 2 * Real.exp (-x) := by
    ring
  rw [this]
  positivity

lemma contDiffOn_add_rpow {a β : ℝ} (ha : 0 ≤ a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (a + x) ^ β) (Ioi 0) := by
  intro x hx
  have hpos : 0 < a + x := by linarith [mem_Ioi.mp hx]
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ β) (a + x) :=
    contDiffAt_infty.mpr fun m => Real.contDiffAt_rpow_const (n := m) (Or.inl hpos.ne')
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => a + t) x :=
    contDiffAt_const.add contDiffAt_id
  exact (h1.comp x h2).contDiffWithinAt

lemma iteratedDeriv_add_rpow_neg {a : ℝ} (ha : 0 ≤ a) :
    ∀ n : ℕ, ∀ β : ℝ, 0 < β → ∀ x : ℝ, 0 < x →
      (-1 : ℝ) ^ n * iteratedDeriv n (fun t => (a + t) ^ (-β)) x =
        (∏ k ∈ Finset.range n, (β + k)) * (a + x) ^ (-(β + n)) := by
  intro n
  induction n with
  | zero =>
    intro β _ x _
    simp
  | succ n ih =>
    intro β hβ x hx
    have hpos : 0 < a + x := by linarith
    have hEq : (fun t => (-1 : ℝ) ^ n * iteratedDeriv n (fun u => (a + u) ^ (-β)) t) =ᶠ[𝓝 x]
        fun t => (∏ k ∈ Finset.range n, (β + k)) * (a + t) ^ (-(β + n)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact ih β hβ t ht
    have hsmooth := contDiffOn_add_rpow (β := -β) ha
    have hdl : deriv (fun t => (-1 : ℝ) ^ n * iteratedDeriv n (fun u => (a + u) ^ (-β)) t) x =
        (-1 : ℝ) ^ n * iteratedDeriv (n + 1) (fun u => (a + u) ^ (-β)) x := by
      rw [deriv_const_mul _ (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hsmooth n hx),
        ← iteratedDeriv_succ]
    have hdr : HasDerivAt (fun t => (∏ k ∈ Finset.range n, (β + k)) * (a + t) ^ (-(β + n)))
        ((∏ k ∈ Finset.range n, (β + k)) *
          ((-(β + n)) * (a + x) ^ (-(β + n) - 1))) x := by
      have h1 := (Real.hasDerivAt_rpow_const (p := -(β + n)) (Or.inl hpos.ne')).comp x
        ((hasDerivAt_id x).const_add a)
      simpa using h1.const_mul (∏ k ∈ Finset.range n, (β + k))
    have heq := hEq.deriv_eq
    rw [hdl, hdr.deriv] at heq
    rw [Finset.prod_range_succ, Nat.cast_succ]
    have hexp : -(β + (n : ℝ)) - 1 = -(β + ((n : ℝ) + 1)) := by ring
    rw [hexp] at heq
    have hsign : (-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) (fun u => (a + u) ^ (-β)) x =
        -((-1 : ℝ) ^ n * iteratedDeriv (n + 1) (fun u => (a + u) ^ (-β)) x) := by
      rw [pow_succ]; ring
    rw [hsign, heq]
    ring

lemma completelyMonotone_add_rpow_neg {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) :
    CompletelyMonotone (fun x => (a + x) ^ (-β)) := by
  refine ⟨contDiffOn_add_rpow ha, fun n x hx => ?_⟩
  rw [iteratedDeriv_add_rpow_neg ha n β hβ x hx]
  have h1 : 0 ≤ ∏ k ∈ Finset.range n, (β + k) :=
    Finset.prod_nonneg fun k _ => by positivity
  have h2 : 0 ≤ (a + x) ^ (-(β + n)) := Real.rpow_nonneg (by linarith) _
  exact mul_nonneg h1 h2

-- Taylor's formula with integral remainder for smooth functions on (0, \infty).
lemma taylor_integral_remainder_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi 0)) {y a : ℝ} (hy : 0 < y) (hya : y ≤ a) :
    ∀ N : ℕ,
      f y = (∑ k ∈ Finset.range (N + 1),
          ((a - y) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a)) +
        (1 / (Nat.factorial N : ℝ)) *
          ∫ t in y..a, (t - y) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) := by
  intro N
  induction N with
  | zero =>
    have hcont : ContinuousOn (fun t => deriv f t) (uIcc y a) := by
      rw [uIcc_of_le hya]
      have h1 := continuousOn_iteratedDeriv_of_contDiffOn_Ioi hf 1
      refine (h1.mono (fun t ht => lt_of_lt_of_le hy ht.1)).congr fun t _ => ?_
      simp [iteratedDeriv_one]
    have hdiff : ∀ t ∈ uIcc y a, HasDerivAt f (deriv f t) t := by
      intro t ht
      rw [uIcc_of_le hya] at ht
      exact ((contDiffAt_of_contDiffOn_Ioi hf (lt_of_lt_of_le hy ht.1)).differentiableAt
        (by simp)).hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
      (hcont.intervalIntegrable)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, iteratedDeriv_zero, pow_one, neg_mul,
      iteratedDeriv_one, intervalIntegral.integral_neg]
    linarith
  | succ N ih =>
    rw [ih]
    conv_rhs => rw [Finset.sum_range_succ]
    -- Integration by parts on the remainder integral.
    set u : ℝ → ℝ := fun t => (t - y) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)
    set u' : ℝ → ℝ := fun t => (t - y) ^ N / (Nat.factorial N : ℝ)
    set v : ℝ → ℝ := fun t => (-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t
    set v' : ℝ → ℝ := fun t => (-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 2) f t
    have hu : ∀ t ∈ uIcc y a, HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => (s - y) ^ (N + 1)) ((N + 1 : ℝ) * (t - y) ^ N) t := by
        simpa using ((hasDerivAt_id t).sub_const y).pow (N + 1)
      have h2 := h1.div_const (Nat.factorial (N + 1) : ℝ)
      have hfac : ((N + 1 : ℝ) * (t - y) ^ N) / (Nat.factorial (N + 1) : ℝ) = u' t := by
        simp only [u', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hN1]
      rwa [hfac] at h2
    have hv : ∀ t ∈ uIcc y a, HasDerivAt v (v' t) t := by
      intro t ht
      rw [uIcc_of_le hya] at ht
      have h1 := (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hf (N + 1)
        (lt_of_lt_of_le hy ht.1)).hasDerivAt
      rw [← iteratedDeriv_succ] at h1
      exact h1.const_mul ((-1 : ℝ) ^ (N + 1))
    have hu'_int : IntervalIntegrable u' volume y a := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (((continuousOn_id.sub continuousOn_const).pow N).div_const _)
    have hv'_int : IntervalIntegrable v' volume y a := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hya]
      exact continuousOn_const.mul
        ((continuousOn_iteratedDeriv_of_contDiffOn_Ioi hf (N + 2)).mono
          fun t ht => lt_of_lt_of_le hy ht.1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hmul1 : (1 / (Nat.factorial N : ℝ)) *
        ∫ t in y..a, (t - y) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) =
        ∫ t in y..a, u' t * v t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [u', v]
      ring
    have hmul2 : ∫ t in y..a, u t * v' t =
        -((1 / (Nat.factorial (N + 1) : ℝ)) *
          ∫ t in y..a, (t - y) ^ (N + 1) * ((-1 : ℝ) ^ (N + 2) * iteratedDeriv (N + 2) f t)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [u, v', pow_succ]
      ring
    have hu_y : u y = 0 := by simp [u]
    rw [hmul1]
    rw [hu_y, zero_mul, sub_zero] at hibp
    have hibp' : ∫ t in y..a, u' t * v t = u a * v a - ∫ t in y..a, u t * v' t := by
      linarith
    rw [hibp', hmul2]
    simp only [u, v]
    ring

-- Completely monotone functions are antitone on [0, \infty) when continuous on [0, \infty).
lemma CompletelyMonotone.antitoneOn_Ici {f : ℝ → ℝ}
    (hf : CompletelyMonotone f) (hcont : ContinuousOn f (Ici 0)) :
    AntitoneOn f (Ici 0) := by
  have hanti : AntitoneOn f (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hf.1.continuousOn) ?_ ?_
    · intro x hx
      exact ((contDiffAt_of_contDiffOn_Ioi hf.1 (interior_subset hx)).differentiableAt
        (by simp)).differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      have h1 := hf.2 1 x hx'
      simp only [pow_one, neg_mul, one_mul, iteratedDeriv_one] at h1
      linarith
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
  · rcases eq_or_lt_of_le hxy with rfl | hypos
    · exact le_rfl
    · have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
        (hcont 0 (left_mem_Ici)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f y ≤ f t := by
        filter_upwards [Ioo_mem_nhdsGT hypos] with t ht
        exact hanti ht.1 hypos ht.2.le
      exact ge_of_tendsto htend hev
  · exact hanti hxpos (lt_of_lt_of_le hxpos hxy) hxy

-- Taylor series representation of a completely monotone function on (0, a).
lemma CompletelyMonotone.hasSum_taylor {f : ℝ → ℝ}
    (hf : CompletelyMonotone f) {x a : ℝ} (hx : 0 < x) (hxa : x < a) :
    HasSum (fun k : ℕ =>
        ((a - x) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a)) (f x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hrem : Tendsto (fun N : ℕ =>
        (1 / (Nat.factorial N : ℝ)) *
          ∫ t in x..a, (t - x) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t))
        atTop (𝓝 0) := by
      set r : ℝ := (a - x) / (a - x / 2)
      have hr0 : 0 < r := div_pos (by linarith) (by linarith)
      have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hbound : ∀ N : ℕ,
          0 ≤ (1 / (Nat.factorial N : ℝ)) *
            ∫ t in x..a, (t - x) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) ∧
          (1 / (Nat.factorial N : ℝ)) *
            ∫ t in x..a, (t - x) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) ≤
            r ^ N * f (x / 2) := by
        intro N
        have hcont1 : ContinuousOn
            (fun t => (t - x) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t)) (Icc x a) :=
          ((continuousOn_id.sub continuousOn_const).pow N).mul
            (continuousOn_const.mul ((continuousOn_iteratedDeriv_of_contDiffOn_Ioi hf.1 (N + 1)).mono
              fun t ht => lt_of_lt_of_le hx ht.1))
        have hcont2 : ContinuousOn
            (fun t => (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t))
            (Icc (x / 2) a) :=
          ((continuousOn_id.sub continuousOn_const).pow N).mul
            (continuousOn_const.mul ((continuousOn_iteratedDeriv_of_contDiffOn_Ioi hf.1 (N + 1)).mono
              fun t ht => lt_of_lt_of_le (by linarith) ht.1))
        have hnn1 : ∀ t ∈ Icc x a,
            0 ≤ (t - x) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) := fun t ht =>
          mul_nonneg (pow_nonneg (by linarith [ht.1]) N) (hf.2 (N + 1) t (lt_of_lt_of_le hx ht.1))
        have hnn2 : ∀ t ∈ Icc (x / 2) a,
            0 ≤ (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) := fun t ht =>
          mul_nonneg (pow_nonneg (by linarith [ht.1]) N)
            (hf.2 (N + 1) t (lt_of_lt_of_le (by linarith) ht.1))
        constructor
        · refine mul_nonneg (by positivity) ?_
          exact intervalIntegral.integral_nonneg hxa.le hnn1
        · have hstep1 :
              ∫ t in x..a, (t - x) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) ≤
              r ^ N *
                ∫ t in x..a, (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on hxa.le
              (hcont1.intervalIntegrable_of_Icc hxa.le)
              ((continuousOn_const.mul (hcont2.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable_of_Icc hxa.le)
              fun t ht => ?_
            have hle : t - x ≤ r * (t - x / 2) := by
              rw [show r * (t - x / 2) = ((a - x) * (t - x / 2)) / (a - x / 2) by
                simp only [r]; ring]
              rw [le_div_iff₀ (by linarith)]
              nlinarith [ht.1, ht.2]
            have hpow : (t - x) ^ N ≤ r ^ N * (t - x / 2) ^ N := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by linarith [ht.1]) hle N
            have hcm := hf.2 (N + 1) t (lt_of_lt_of_le hx ht.1)
            nlinarith
          have hstep2 :
              ∫ t in x..a, (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) ≤
              ∫ t in (x / 2)..a,
                (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (a := x / 2) (b := x) (c := a)
              ((hcont2.mono fun t ht => ⟨ht.1, le_trans ht.2 hxa.le⟩).intervalIntegrable_of_Icc
                (by linarith))
              ((hcont2.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩).intervalIntegrable_of_Icc hxa.le)
            have hnonneg :
                0 ≤ ∫ t in (x / 2)..x,
                  (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) :=
              intervalIntegral.integral_nonneg (by linarith)
                fun t ht => hnn2 t ⟨ht.1, le_trans ht.2 hxa.le⟩
            linarith
          have hstep3 :
              (1 / (Nat.factorial N : ℝ)) *
                ∫ t in (x / 2)..a,
                  (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) ≤
              f (x / 2) := by
            have htay := taylor_integral_remainder_Ioi hf.1 (by linarith : 0 < x / 2)
              (by linarith : x / 2 ≤ a) N
            have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1),
                ((a - x / 2) ^ k / (Nat.factorial k : ℝ)) *
                  ((-1 : ℝ) ^ k * iteratedDeriv k f a) :=
              Finset.sum_nonneg fun k _ =>
                mul_nonneg (div_nonneg (pow_nonneg (by linarith [hxa]) k) (Nat.cast_nonneg _))
                  (hf.2 k a (lt_trans hx hxa))
            linarith
          calc (1 / (Nat.factorial N : ℝ)) *
                ∫ t in x..a, (t - x) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t)
              ≤ (1 / (Nat.factorial N : ℝ)) * (r ^ N *
                  ∫ t in x..a,
                    (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t)) :=
                mul_le_mul_of_nonneg_left hstep1 (by positivity)
            _ ≤ (1 / (Nat.factorial N : ℝ)) * (r ^ N *
                  ∫ t in (x / 2)..a,
                    (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (by positivity))
                  (by positivity)
            _ = r ^ N * ((1 / (Nat.factorial N : ℝ)) *
                  ∫ t in (x / 2)..a,
                    (t - x / 2) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t)) := by ring
            _ ≤ r ^ N * f (x / 2) := mul_le_mul_of_nonneg_left hstep3 (by positivity)
      have htop : Tendsto (fun N : ℕ => r ^ N * f (x / 2)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (f (x / 2))
      exact squeeze_zero (fun N => (hbound N).1) (fun N => (hbound N).2) htop
    have hsucc : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
        ((a - x) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a))
        atTop (𝓝 (f x)) := by
      have heq : (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
          ((a - x) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a)) =
          fun N : ℕ => f x - (1 / (Nat.factorial N : ℝ)) *
            ∫ t in x..a, (t - x) ^ N * ((-1 : ℝ) ^ (N + 1) * iteratedDeriv (N + 1) f t) := by
        ext N
        linarith [taylor_integral_remainder_Ioi hf.1 hx hxa.le N]
      rw [heq]
      simpa using tendsto_const_nhds.sub hrem
    exact (tendsto_add_atTop_iff_nat 1).mp hsucc
  · intro k
    exact mul_nonneg (div_nonneg (pow_nonneg (by linarith) k) (Nat.cast_nonneg _))
      (hf.2 k a (lt_trans hx hxa))

-- Weights for Feller's discrete approximation of a completely monotone function.
noncomputable def fellerWeight (f : ℝ → ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  (a ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a)

lemma fellerWeight_nonneg {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 ≤ fellerWeight f a k :=
  mul_nonneg (div_nonneg (pow_nonneg ha.le k) (Nat.cast_nonneg _)) (hf.2 k a ha)

lemma hasSum_fellerWeight {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hcont : ContinuousOn f (Ici 0)) (hf0 : f 0 = 1) {a : ℝ} (ha : 0 < a) :
    HasSum (fellerWeight f a) 1 := by
  have hanti := hf.antitoneOn_Ici hcont
  have hfin : ∀ N : ℕ, ∑ k ∈ Finset.range N, fellerWeight f a k ≤ 1 := by
    intro N
    have hlim : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range N,
        ((a - x) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a))
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ k ∈ Finset.range N, fellerWeight f a k)) := by
      have h1 : Continuous (fun x : ℝ => ∑ k ∈ Finset.range N,
          ((a - x) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a)) := by
        continuity
      simpa [fellerWeight] using (h1.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        ∑ k ∈ Finset.range N,
          ((a - x) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a) ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT ha] with x hx
      have hsum := hf.hasSum_taylor hx.1 hx.2
      have h1 : ∑ k ∈ Finset.range N,
          ((a - x) ^ k / (Nat.factorial k : ℝ)) * ((-1 : ℝ) ^ k * iteratedDeriv k f a) ≤ f x :=
        hsum.summable.sum_le_tsum (Finset.range N) (fun k _ =>
          mul_nonneg (div_nonneg (pow_nonneg (by linarith [hx.2]) k) (Nat.cast_nonneg _))
            (hf.2 k a ha)) |>.trans (le_of_eq hsum.tsum_eq)
      have h2 : f x ≤ f 0 := hanti (left_mem_Ici) (le_of_lt hx.1) (le_of_lt hx.1)
      linarith
    exact le_of_tendsto hlim hle
  have hsumm : Summable (fellerWeight f a) :=
    summable_of_sum_range_le (fellerWeight_nonneg hf ha) hfin
  have htsum_le : ∑' k, fellerWeight f a k ≤ 1 :=
    hsumm.tsum_le_of_sum_range_le hfin
  have hge : 1 ≤ ∑' k, fellerWeight f a k := by
    have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← hf0]
      exact (hcont 0 left_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x ≤ ∑' k, fellerWeight f a k := by
      filter_upwards [Ioo_mem_nhdsGT ha] with x hx
      have hsum := hf.hasSum_taylor hx.1 hx.2
      rw [← hsum.tsum_eq]
      exact hsum.summable.tsum_le_tsum (fun k => by
        simp only [fellerWeight]
        have hpow : (a - x) ^ k ≤ a ^ k := pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) k
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) (hf.2 k a ha)) hsumm
    exact le_of_tendsto htend hev
  rw [show (1 : ℝ) = ∑' k, fellerWeight f a k from le_antisymm hge htsum_le]
  exact hsumm.hasSum

-- Feller approximating CDF on R.
noncomputable def fellerCDF (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t < 0 then 0 else ∑ k ∈ Finset.range (Nat.floor ((n + 1 : ℝ) * t) + 1),
    fellerWeight f (n + 1 : ℝ) k

lemma fellerCDF_nonneg {f : ℝ → ℝ} (hf : CompletelyMonotone f) (n : ℕ) (t : ℝ) :
    0 ≤ fellerCDF f n t := by
  unfold fellerCDF
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun k _ => fellerWeight_nonneg hf (by positivity) k

lemma fellerCDF_le_one {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hcont : ContinuousOn f (Ici 0)) (hf0 : f 0 = 1) (n : ℕ) (t : ℝ) :
    fellerCDF f n t ≤ 1 := by
  unfold fellerCDF
  split_ifs
  · norm_num
  · have hsum := hasSum_fellerWeight hf hcont hf0 (by positivity : (0 : ℝ) < n + 1)
    exact (hsum.summable.sum_le_tsum _ fun k _ => fellerWeight_nonneg hf (by positivity) k).trans
      (le_of_eq hsum.tsum_eq)

lemma fellerCDF_mono {f : ℝ → ℝ} (hf : CompletelyMonotone f) (n : ℕ) :
    Monotone (fellerCDF f n) := by
  intro x y hxy
  unfold fellerCDF
  split_ifs with hx hy hy
  · exact le_rfl
  · exact Finset.sum_nonneg fun k _ => fellerWeight_nonneg hf (by positivity) k
  · linarith
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ =>
      fellerWeight_nonneg hf (by positivity) k)
    refine Finset.range_mono (Nat.add_le_add_right ?_ 1)
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity))

lemma integral_exp_mul_fellerCDF {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hcont : ContinuousOn f (Ici 0)) (hf0 : f 0 = 1)
    (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), s * Real.exp (-s * t) * fellerCDF f n t =
      f ((n + 1 : ℝ) * (1 - Real.exp (-s / (n + 1 : ℝ)))) := by
  set a : ℝ := (n + 1 : ℝ)
  have ha : 0 < a := by positivity
  -- Express fellerCDF as a tsum of indicator terms for t > 0.
  have hcdf_eq : ∀ t : ℝ, 0 ≤ t →
      fellerCDF f n t = ∑' k : ℕ, if (k : ℝ) / a ≤ t then fellerWeight f a k else 0 := by
    intro t ht
    have hnot : ¬ t < 0 := not_lt.mpr ht
    simp only [fellerCDF, hnot, ↓reduceIte, a]
    rw [tsum_eq_sum (s := Finset.range (Nat.floor (a * t) + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ Nat.floor (a * t) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hle : (k : ℝ) / a ≤ t := by
        rw [div_le_iff₀ ha]
        calc (k : ℝ) ≤ (Nat.floor (a * t) : ℝ) := Nat.cast_le.mpr hk'
          _ ≤ a * t := Nat.floor_le (mul_nonneg ha.le ht)
          _ = t * a := mul_comm _ _
      simp only [a] at hle
      rw [if_pos hle]
    · intro k hk
      have hk' : Nat.floor (a * t) < k := by
        simp only [Finset.mem_range, not_lt] at hk
        omega
      have hgt : t < (k : ℝ) / a := by
        rw [lt_div_iff₀ ha]
        calc t * a = a * t := mul_comm _ _
          _ < (Nat.floor (a * t) : ℝ) + 1 := Nat.lt_floor_add_one (a * t)
          _ ≤ (k : ℝ) := by exact_mod_cast hk'
      simp only [a] at hgt
      rw [if_neg (not_le.mpr hgt)]
  have hsum_w := hasSum_fellerWeight hf hcont hf0 ha
  -- Compute each term's integral over Ioi 0.
  have hterm_int : ∀ k : ℕ,
      ∫ t in Ioi (0 : ℝ),
        (if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0) =
      fellerWeight f a k * Real.exp (-s * ((k : ℝ) / a)) := by
    intro k
    have hk0 : 0 ≤ (k : ℝ) / a := div_nonneg (Nat.cast_nonneg k) ha.le
    have hset : (fun t : ℝ =>
        if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0) =
        (Ici ((k : ℝ) / a)).indicator (fun t => s * Real.exp (-s * t) * fellerWeight f a k) := by
      ext t; simp [Set.indicator]
    rw [hset, setIntegral_indicator measurableSet_Ici]
    have hinter : (Ioi (0 : ℝ) ∩ Ici ((k : ℝ) / a) : Set ℝ) =ᵐ[volume] Ioi ((k : ℝ) / a) := by
      rcases eq_or_lt_of_le hk0 with hk0' | hk0'
      · rw [← hk0']
        have hEq : (Ioi (0 : ℝ) ∩ Ici (0 : ℝ) : Set ℝ) = Ioi 0 :=
          Set.inter_eq_left.mpr Ioi_subset_Ici_self
        rw [hEq]
      · have hEq : (Ioi (0 : ℝ) ∩ Ici ((k : ℝ) / a) : Set ℝ) = Ici ((k : ℝ) / a) :=
          Set.inter_eq_right.mpr (fun x hx => lt_of_lt_of_le hk0' hx)
        rw [hEq]
        exact Ioi_ae_eq_Ici.symm
    rw [setIntegral_congr_set hinter]
    have hmul : ∫ t in Ioi ((k : ℝ) / a), s * Real.exp (-s * t) * fellerWeight f a k =
        (s * fellerWeight f a k) * ∫ t in Ioi ((k : ℝ) / a), Real.exp (-s * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      ring
    rw [hmul, integral_exp_mul_Ioi (a := -s) (by linarith) ((k : ℝ) / a)]
    field_simp [hs.ne']
  -- Swap integral and tsum via dominated convergence / integral_tsum.
  have h_eq_integrand : EqOn (fun t => s * Real.exp (-s * t) * fellerCDF f n t)
      (fun t => ∑' k : ℕ,
        if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [hcdf_eq t (le_of_lt ht), ← tsum_mul_left]
    congr 1; ext k; split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq_integrand]
  have hint_exp : IntegrableOn (fun t : ℝ => s * Real.exp (-s * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul s
  have htsum_swap :
      ∫ t in Ioi (0 : ℝ), (∑' k : ℕ,
          if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0) =
      ∑' k : ℕ, ∫ t in Ioi (0 : ℝ),
        (if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0) := by
    refine integral_tsum ?_ ?_
    · intro k
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Ici
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        |>.mul continuous_const).aestronglyMeasurable
    · have hle_term : ∀ k : ℕ,
          ∫⁻ t in Ioi (0 : ℝ),
            ‖if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0‖ₑ ≤
          ENNReal.ofReal (fellerWeight f a k) := by
        intro k
        have hnn : ∀ t : ℝ, 0 ≤
            (if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0) := by
          intro t; split_ifs
          · exact mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)
              (fellerWeight_nonneg hf ha k)
          · exact le_rfl
        have hle_e : ∀ t ∈ Ioi (0 : ℝ),
            ‖if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0‖ₑ ≤
            ENNReal.ofReal (s * Real.exp (-s * t) * fellerWeight f a k) := by
          intro t _
          rw [Real.enorm_eq_ofReal (hnn t)]
          apply ENNReal.ofReal_le_ofReal
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)
              (fellerWeight_nonneg hf ha k)
        calc ∫⁻ t in Ioi (0 : ℝ),
              ‖if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0‖ₑ
            ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (s * Real.exp (-s * t) * fellerWeight f a k) :=
              setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t ht => hle_e t ht)
          _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), s * Real.exp (-s * t) * fellerWeight f a k) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hint_exp.mul_const _)]
              filter_upwards with t
              exact mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)
                (fellerWeight_nonneg hf ha k)
          _ = ENNReal.ofReal (fellerWeight f a k) := by
              congr 1
              rw [integral_mul_const, integral_const_mul,
                integral_exp_mul_Ioi (a := -s) (by linarith) 0]
              have hne : s ≠ 0 := hs.ne'
              field_simp [hne]
              simp
      exact ne_of_lt (calc ∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ),
              ‖if (k : ℝ) / a ≤ t then s * Real.exp (-s * t) * fellerWeight f a k else 0‖ₑ
          ≤ ∑' k : ℕ, ENNReal.ofReal (fellerWeight f a k) := ENNReal.tsum_le_tsum hle_term
        _ = ENNReal.ofReal (∑' k : ℕ, fellerWeight f a k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fellerWeight_nonneg hf ha) hsum_w.summable).symm
        _ = ENNReal.ofReal 1 := by rw [hsum_w.tsum_eq]
        _ < ⊤ := by simp)
  rw [htsum_swap]
  simp_rw [hterm_int]
  -- Evaluate the tsum using Taylor's series of f at a.
  set x : ℝ := a * (1 - Real.exp (-s / a))
  have hx0 : 0 < x := by
    have h1 : Real.exp (-s / a) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) ha)
    exact mul_pos ha (by linarith)
  have hxa : x < a := by
    have h1 : 0 < Real.exp (-s / a) := Real.exp_pos _
    nlinarith
  have htay := hf.hasSum_taylor hx0 hxa
  rw [← htay.tsum_eq]
  congr 1; ext k
  have hax : a - x = a * Real.exp (-s / a) := by simp only [x]; ring
  rw [hax, mul_pow, ← Real.exp_nat_mul]
  simp only [fellerWeight]
  have hexp : (k : ℝ) * (-s / a) = -s * ((k : ℝ) / a) := by ring
  rw [hexp]
  ring

-- Uniform tightness bound for Feller approximating CDFs.
lemma fellerCDF_tail_bound {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hcont : ContinuousOn f (Ici 0)) (hf0 : f 0 = 1)
    (n : ℕ) {M : ℝ} (hM : 0 < M) :
    1 - fellerCDF f n M ≤ (1 - f (1 / M)) / (1 - Real.exp (-1)) := by
  set s : ℝ := 1 / M
  have hs : 0 < s := by positivity
  have hanti := hf.antitoneOn_Ici hcont
  set a : ℝ := (n + 1 : ℝ)
  have ha : 0 < a := by positivity
  -- a * (1 - exp (-s / a)) ≤ s since 1 - exp (-u) ≤ u.
  have harg_le : a * (1 - Real.exp (-s / a)) ≤ s := by
    have h1 : 1 - s / a ≤ Real.exp (-s / a) := by
      have h2 := Real.add_one_le_exp (-s / a)
      have h3 : -s / a = -(s / a) := neg_div a s
      linarith
    have h2 : 1 - Real.exp (-s / a) ≤ s / a := by linarith
    calc a * (1 - Real.exp (-s / a)) ≤ a * (s / a) := mul_le_mul_of_nonneg_left h2 ha.le
      _ = s := mul_div_cancel₀ s ha.ne'
  have harg_nn : 0 ≤ a * (1 - Real.exp (-s / a)) := by
    have h1 : Real.exp (-s / a) ≤ 1 := Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
    exact mul_nonneg ha.le (by linarith)
  have hf_le : f s ≤ f (a * (1 - Real.exp (-s / a))) := hanti harg_nn hs.le harg_le
  rw [← integral_exp_mul_fellerCDF hf hcont hf0 n hs] at hf_le
  -- Split Ioi 0 into Ioc 0 M and Ioi M.
  have hsplit : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := (Set.Ioc_union_Ioi_eq_Ioi hM.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) M) (Ioi M) := Set.Ioc_disjoint_Ioi_same
  have hint : IntegrableOn (fun t : ℝ => s * Real.exp (-s * t) * fellerCDF f n t) (Ioi 0) volume := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul s) ?_ ?_
    · exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
        (fellerCDF_mono hf n).measurable.aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)
        (fellerCDF_nonneg hf n t))]
      exact mul_le_of_le_one_right (mul_nonneg hs.le (Real.exp_pos _).le)
        (fellerCDF_le_one hf hcont hf0 n t)
  have hint1 : IntegrableOn (fun t : ℝ => s * Real.exp (-s * t) * fellerCDF f n t) (Ioc 0 M) volume :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t : ℝ => s * Real.exp (-s * t) * fellerCDF f n t) (Ioi M) volume :=
    hint.mono_set (Set.Ioi_subset_Ioi hM.le)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2] at hf_le
  have hbound1 :
      ∫ t in Ioc (0 : ℝ) M, s * Real.exp (-s * t) * fellerCDF f n t ≤
      fellerCDF f n M * (1 - Real.exp (-1)) := by
    have hmono :
        ∫ t in Ioc (0 : ℝ) M, s * Real.exp (-s * t) * fellerCDF f n t ≤
        ∫ t in Ioc (0 : ℝ) M, s * Real.exp (-s * t) * fellerCDF f n M := by
      refine setIntegral_mono_on hint1
        ((IntegrableOn.mono_set ((integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul s)
          Set.Ioc_subset_Ioi_self).mul_const _) measurableSet_Ioc fun t ht => ?_
      exact mul_le_mul_of_nonneg_left (fellerCDF_mono hf n ht.2)
        (mul_nonneg hs.le (Real.exp_pos _).le)
    refine hmono.trans_eq ?_
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hM.le]
    have hftc : ∫ t in (0 : ℝ)..M, s * Real.exp (-s * t) = 1 - Real.exp (-1) := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) M,
          HasDerivAt (fun u => -Real.exp (-s * u)) (s * Real.exp (-s * t)) t := by
        intro t _
        have h1 := ((Real.hasDerivAt_exp (-s * t)).comp t
          ((hasDerivAt_id t).const_mul (-s))).neg
        simpa [Function.comp_def, mul_comm, mul_left_comm] using h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 M)]
      have hsM : -s * M = -1 := by simp only [s]; field_simp [hM.ne']
      rw [hsM]; simp; ring
    rw [hftc, mul_comm]
  have hbound2 :
      ∫ t in Ioi M, s * Real.exp (-s * t) * fellerCDF f n t ≤ Real.exp (-1) := by
    have hmono :
        ∫ t in Ioi M, s * Real.exp (-s * t) * fellerCDF f n t ≤
        ∫ t in Ioi M, s * Real.exp (-s * t) := by
      refine setIntegral_mono_on hint2
        (IntegrableOn.mono_set ((integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul s)
          (Set.Ioi_subset_Ioi hM.le)) measurableSet_Ioi fun t _ => ?_
      exact mul_le_of_le_one_right (mul_nonneg hs.le (Real.exp_pos _).le)
        (fellerCDF_le_one hf hcont hf0 n t)
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -s) (by linarith) M]
    have hsM : -s * M = -1 := by simp only [s]; field_simp [hM.ne']
    rw [hsM]; field_simp [hs.ne']
  have hden : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  rw [le_div_iff₀ hden]
  have hcomb : f s ≤ fellerCDF f n M * (1 - Real.exp (-1)) + Real.exp (-1) := by linarith
  nlinarith

-- Tonelli identity expressing Laplace transform of a measure on [0, \infty) via its CDF.
lemma laplace_eq_integral_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Iio 0) = 0) {s : ℝ} (hs : 0 < s) :
    ∫ x, Real.exp (-s * x) ∂μ =
      ∫ t in Ioi (0 : ℝ), s * Real.exp (-s * t) * μ.real (Iic t) := by
  -- Use lintegral_lintegral_swap on μ.restrict (Ici 0) and volume.restrict (Ioi 0).
  have hsupp_ae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    simpa [not_le] using hsupp
  have hint_lhs : Integrable (fun x : ℝ => Real.exp (-s * x)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hsupp_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
  have hint_rhs : IntegrableOn (fun t : ℝ => s * Real.exp (-s * t) * μ.real (Iic t))
      (Ioi 0) volume := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul s) ?_ ?_
    · refine ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable).mul ?_
      have hmono : Monotone (fun t : ℝ => μ.real (Iic t)) := fun a b hab =>
        measureReal_mono (Iic_subset_Iic.mpr hab)
      exact hmono.measurable.aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le)
        measureReal_nonneg)]
      exact mul_le_of_le_one_right (mul_nonneg hs.le (Real.exp_pos _).le)
        (by
          rw [Measure.real]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using (prob_le_one (μ := μ) (s := Iic t))))
  have hlhs_nn : 0 ≤ ∫ x, Real.exp (-s * x) ∂μ :=
    integral_nonneg fun x => (Real.exp_pos _).le
  have hrhs_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), s * Real.exp (-s * t) * μ.real (Iic t) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ =>
      mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) measureReal_nonneg
  rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn]
  rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun x => (Real.exp_pos _).le)]
  rw [ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun t =>
    mul_nonneg (mul_nonneg hs.le (Real.exp_pos _).le) measureReal_nonneg)]
  -- Rewrite LHS as a double lintegral using exp (-s*x) = ∫_{t > max x 0} s exp (-s*t) dt.
  have hexp_lint : ∀ x : ℝ, 0 ≤ x →
      ENNReal.ofReal (Real.exp (-s * x)) =
        ∫⁻ t in Ioi (0 : ℝ),
          if x ≤ t then ENNReal.ofReal (s * Real.exp (-s * t)) else 0 := by
    intro x hx
    have hset : (fun t : ℝ => if x ≤ t then ENNReal.ofReal (s * Real.exp (-s * t)) else 0) =
        (Ici x).indicator (fun t => ENNReal.ofReal (s * Real.exp (-s * t))) := by
      ext t; simp [Set.indicator]
    rw [hset, setLIntegral_indicator measurableSet_Ici]
    have hinter : (Ici x ∩ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioi x := by
      rcases eq_or_lt_of_le hx with rfl | hx'
      · have hEq : (Ici (0 : ℝ) ∩ Ioi (0 : ℝ) : Set ℝ) = Ioi 0 :=
          Set.inter_eq_right.mpr Ioi_subset_Ici_self
        rw [hEq]
      · have hEq : (Ici x ∩ Ioi (0 : ℝ) : Set ℝ) = Ici x :=
          Set.inter_eq_left.mpr (fun t ht => lt_of_lt_of_le hx' ht)
        rw [hEq]
        exact Ioi_ae_eq_Ici.symm
    rw [setLIntegral_congr hinter]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (a := -s) (by linarith) x).const_mul s)
      (ae_of_all _ fun t => mul_nonneg hs.le (Real.exp_pos _).le)]
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -s) (by linarith) x]
    congr 1; field_simp [hs.ne']
  have hl1 : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * x)) ∂μ =
      ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
        if x ≤ t then ENNReal.ofReal (s * Real.exp (-s * t)) else 0) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsupp_ae] with x hx
    exact hexp_lint x hx
  rw [hl1]
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      if p.1 ≤ p.2 then ENNReal.ofReal (s * Real.exp (-s * p.2)) else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_fst measurable_snd
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd))).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hind : (fun x : ℝ => if x ≤ t then ENNReal.ofReal (s * Real.exp (-s * t)) else 0) =
      (Iic t).indicator (fun _ => ENNReal.ofReal (s * Real.exp (-s * t))) := by
    ext x; simp [Set.indicator]
  rw [hind, lintegral_indicator measurableSet_Iic, setLIntegral_const]
  rw [ENNReal.ofReal_mul (mul_nonneg hs.le (Real.exp_pos _).le)]
  congr 1
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]

-- Bernstein's theorem on completely monotone functions.
theorem bernstein_theorem {f : ℝ → ℝ}
    (hf : CompletelyMonotone f)
    (hcont : ContinuousOn f (Ici 0))
    (hf0 : f 0 = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Iio 0) = 0 ∧
      ∀ s : ℝ, 0 ≤ s → f s = ∫ x, Real.exp (-s * x) ∂μ := by
  -- Extract a subsequence of Feller CDFs converging at every rational using compactness of Q -> [0,1].
  let seq : ℕ → (ℚ → Set.Icc (0 : ℝ) 1) := fun n q =>
    ⟨fellerCDF f n (q : ℝ), fellerCDF_nonneg hf n q, fellerCDF_le_one hf hcont hf0 n q⟩
  obtain ⟨g₀, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := seq) (fun _ => mem_univ _)
  let g : ℚ → ℝ := fun q => (g₀ q : ℝ)
  have hg_lim : ∀ q : ℚ, Tendsto (fun k => fellerCDF f (φ k) (q : ℝ)) atTop (𝓝 (g q)) := by
    intro q
    have h1 := (continuous_apply q).continuousAt.tendsto.comp hφ_lim
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hg_mono : Monotone g := by
    intro q₁ q₂ hq
    refine le_of_tendsto_of_tendsto (hg_lim q₁) (hg_lim q₂) ?_
    exact Eventually.of_forall fun k => fellerCDF_mono hf (φ k) (by exact_mod_cast hq)
  have hg_mem : ∀ q : ℚ, 0 ≤ g q ∧ g q ≤ 1 := fun q => (g₀ q).2
  have hg_neg : ∀ q : ℚ, q < 0 → g q = 0 := by
    intro q hq
    have h0 : ∀ k, fellerCDF f (φ k) (q : ℝ) = 0 := fun k => by
      have hqr : (q : ℝ) < 0 := by exact_mod_cast hq
      simp [fellerCDF, hqr]
    exact tendsto_nhds_unique (hg_lim q) ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k => (h0 k).symm)
  have hg_tail : ∀ q : ℚ, 0 < q →
      1 - g q ≤ (1 - f (1 / (q : ℝ))) / (1 - Real.exp (-1)) := by
    intro q hq
    have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    refine le_of_tendsto (tendsto_const_nhds.sub (hg_lim q)) ?_
    exact Eventually.of_forall fun k => fellerCDF_tail_bound hf hcont hf0 (φ k) hqr
  -- Define right-continuous limit CDF F(x) = inf { g(q) : x < q }.
  let Ffun : ℝ → ℝ := fun x => sInf (g '' {q : ℚ | x < (q : ℝ)})
  have hS_ne : ∀ x : ℝ, (g '' {q : ℚ | x < (q : ℝ)}).Nonempty := by
    intro x
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨g q, q, hq, rfl⟩
  have hS_bdd : ∀ x : ℝ, BddBelow (g '' {q : ℚ | x < (q : ℝ)}) := by
    intro x
    refine ⟨0, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact (hg_mem q).1
  have hF_nonneg : ∀ x : ℝ, 0 ≤ Ffun x := fun x =>
    le_csInf (hS_ne x) (by rintro _ ⟨q, _, rfl⟩; exact (hg_mem q).1)
  have hF_le_one : ∀ x : ℝ, Ffun x ≤ 1 := by
    intro x
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact (csInf_le (hS_bdd x) ⟨q, hq, rfl⟩).trans (hg_mem q).2
  have hF_mono : Monotone Ffun := by
    intro x y hxy
    exact csInf_le_csInf (hS_bdd x) (hS_ne y)
      (Set.image_mono fun q hq => lt_of_le_of_lt hxy hq)
  have hF_le_g : ∀ (x : ℝ) (q : ℚ), x < (q : ℝ) → Ffun x ≤ g q := fun x q hq =>
    csInf_le (hS_bdd x) ⟨q, hq, rfl⟩
  have hF_right : ∀ x : ℝ, ContinuousWithinAt Ffun (Ici x) x := by
    intro x
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨_, ⟨q, hxq, rfl⟩, hgq⟩ := exists_lt_of_csInf_lt (hS_ne x) (lt_add_of_pos_right (Ffun x) hε)
    have hxq' : x < (q : ℝ) := mem_setOf.mp hxq
    refine ⟨(q : ℝ) - x, by linarith, fun y hy hdist => ?_⟩
    have hyx : x ≤ y := mem_Ici.mp hy
    have hyq : y < (q : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
      linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hF_mono hyx))]
    have hFy : Ffun y ≤ g q := hF_le_g y q hyq
    linarith
  let F : StieltjesFunction := ⟨Ffun, hF_mono, hF_right⟩
  have hF_neg : ∀ x : ℝ, x < 0 → F x = 0 := by
    intro x hx
    obtain ⟨q, hxq, hq0⟩ := exists_rat_btwn hx
    have h1 : F x ≤ g q := hF_le_g x q hxq
    have h2 : g q = 0 := hg_neg q (by exact_mod_cast hq0)
    exact le_antisymm (h1.trans_eq h2) (hF_nonneg x)
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact (hF_neg x hx).symm
  have hF_top : Tendsto F atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hden : 0 < 1 - Real.exp (-1) := by
      have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have htend0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      rw [← hf0]
      exact (hcont 0 left_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hinv : Tendsto (fun M : ℝ => (1 - f (1 / M)) / (1 - Real.exp (-1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℝ => 1 / M) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨by simpa only [one_div] using tendsto_inv_atTop_zero,
          eventually_atTop.mpr ⟨1, fun M hM => mem_Ioi.mpr (by positivity)⟩⟩
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (htend0.comp h1)).div_const
        (1 - Real.exp (-1))
      simpa using h2
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hinv) ε hε
    refine ⟨max M₀ 1, fun x hx => ?_⟩
    have hxM : M₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hFx_le : F x ≤ 1 := hF_le_one x
    -- Every q > x has 1 - g q ≤ (1 - f(1/q)) / (1 - exp(-1)) ≤ (1 - f(1/x)) / (1 - exp(-1)).
    have hanti := hf.antitoneOn_Ici hcont
    have hbound : 1 - (1 - f (1 / x)) / (1 - Real.exp (-1)) ≤ F x := by
      refine le_csInf (hS_ne x) ?_
      rintro _ ⟨q, hxq, rfl⟩
      have hxq' : x < (q : ℝ) := mem_setOf.mp hxq
      have hq0r : (0 : ℝ) < (q : ℝ) := by linarith
      have hq0 : (0 : ℚ) < q := by exact_mod_cast hq0r
      have h1 : 1 - g q ≤ (1 - f (1 / (q : ℝ))) / (1 - Real.exp (-1)) := hg_tail q hq0
      have h2 : f (1 / x) ≤ f (1 / (q : ℝ)) :=
        hanti (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
          (one_div_le_one_div_of_le (by linarith) hxq'.le)
      have h3 : (1 - f (1 / (q : ℝ))) / (1 - Real.exp (-1)) ≤
          (1 - f (1 / x)) / (1 - Real.exp (-1)) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      linarith
    have hM := hM₀ x hxM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hM
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hFx_le)]
      linarith
    · refine div_nonneg ?_ hden.le
      have : f (1 / x) ≤ f 0 := hanti left_mem_Ici (mem_Ici.mpr (by positivity)) (by positivity)
      linarith
  -- Construct probability measure μ = F.measure.
  haveI : IsProbabilityMeasure F.measure := F.isProbabilityMeasure hF_bot hF_top
  have hsupp : F.measure (Iio 0) = 0 := by
    rw [F.measure_Iio hF_bot 0, sub_zero]
    have hll : Function.leftLim F 0 = 0 := by
      have htend : Tendsto F (𝓝[<] (0 : ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hF_neg x hx).symm
      exact leftLim_eq_of_tendsto (NeBot.ne inferInstance) htend
    rw [hll]; simp
  -- At every continuity point x of F, fellerCDF f (φ k) x → F x.
  have hconv_cont : ∀ x : ℝ, ContinuousAt F x →
      Tendsto (fun k => fellerCDF f (φ k) x) atTop (𝓝 (F x)) := by
    intro x hcx
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Upper bound: pick rational q₂ > x with g q₂ < F x + ε.
    obtain ⟨_, ⟨q₂, hxq₂, rfl⟩, hq₂_lt⟩ :=
      exists_lt_of_csInf_lt (hS_ne x) (lt_add_of_pos_right (F x) (half_pos hε))
    have hxq₂' : x < (q₂ : ℝ) := mem_setOf.mp hxq₂
    -- Lower bound: use continuity at x to pick δ > 0 so F y > F x - ε / 2 for y ∈ (x - δ, x),
    -- then pick rationals q₀ < q₁ < x with x - δ < q₀.
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hcx (ε / 2) (by linarith)
    obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_rat_btwn (sub_lt_self x hδ)
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn hq₀_lt
    have hFq₀ : F x - ε / 2 < F (q₀ : ℝ) := by
      have hdist : dist (q₀ : ℝ) x < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq₀_lt)]
        linarith
      have h1 := hδ_cont hdist
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hq₀_le_gq₁ : F (q₀ : ℝ) ≤ g q₁ := hF_le_g (q₀ : ℝ) q₁ hq₁_gt
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (hg_lim q₁)) (ε / 2) (by linarith)
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp (hg_lim q₂)) (ε / 2) (by linarith)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
    have h2 := hK₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq] at h1 h2 ⊢
    have hmono1 : fellerCDF f (φ k) (q₁ : ℝ) ≤ fellerCDF f (φ k) x :=
      fellerCDF_mono hf (φ k) hq₁_lt.le
    have hmono2 : fellerCDF f (φ k) x ≤ fellerCDF f (φ k) (q₂ : ℝ) :=
      fellerCDF_mono hf (φ k) hxq₂'.le
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  -- Match Laplace transforms for all s ≥ 0.
  refine ⟨F.measure, inferInstance, hsupp, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [hf0]
  · rw [laplace_eq_integral_cdf hsupp hs_pos]
    -- Show ∫_{t > 0} s exp(-s*t) fellerCDF f (φ k) t dt → ∫_{t > 0} s exp(-s*t) F.measure.real (Iic t) dt.
    have hF_eq_meas : ∀ t : ℝ, F.measure.real (Iic t) = F t := by
      intro t
      rw [Measure.real, F.measure_Iic hF_bot t, sub_zero,
        ENNReal.toReal_ofReal (hF_nonneg t)]
    simp_rw [hF_eq_meas]
    have h_ae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun k => s * Real.exp (-s * t) * fellerCDF f (φ k) t) atTop
          (𝓝 (s * Real.exp (-s * t) * F t)) := by
      have hcnt : {t : ℝ | ¬ ContinuousAt F t}.Countable := F.mono.countable_not_continuousAt
      have hzero : volume {t : ℝ | ¬ ContinuousAt F t} = 0 := hcnt.measure_zero volume
      have hae_vol : ∀ᵐ t ∂volume, ContinuousAt F t := by
        rw [ae_iff]
        exact hzero
      filter_upwards [ae_restrict_of_ae hae_vol] with t ht
      exact tendsto_const_nhds.mul (hconv_cont t ht)
    have hlim_int : Tendsto (fun k =>
        ∫ t in Ioi (0 : ℝ), s * Real.exp (-s * t) * fellerCDF f (φ k) t) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), s * Real.exp (-s * t) * F t)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => s * Real.exp (-s * t)) ?_ ?_ ?_ h_ae
      · intro k
        exact ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
          (fellerCDF_mono hf (φ k)).measurable.aestronglyMeasurable
      · exact (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul s
      · intro k
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs_pos.le (Real.exp_pos _).le)
          (fellerCDF_nonneg hf (φ k) t))]
        exact mul_le_of_le_one_right (mul_nonneg hs_pos.le (Real.exp_pos _).le)
          (fellerCDF_le_one hf hcont hf0 (φ k) t)
    -- Meanwhile the integrals equal f((φ k + 1) * (1 - exp (-s / (φ k + 1)))) → f s.
    have hlim_f : Tendsto (fun k =>
        ∫ t in Ioi (0 : ℝ), s * Real.exp (-s * t) * fellerCDF f (φ k) t) atTop (𝓝 (f s)) := by
      simp_rw [integral_exp_mul_fellerCDF hf hcont hf0 _ hs_pos]
      have harg : Tendsto (fun k => ((φ k : ℝ) + 1) * (1 - Real.exp (-s / ((φ k : ℝ) + 1))))
          atTop (𝓝 s) := by
        have hφ_top : Tendsto (fun k => (φ k : ℝ) + 1) atTop atTop := by
          have h1 : Tendsto (fun k : ℕ => (φ k : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
          exact tendsto_atTop_add_const_right atTop (1 : ℝ) h1
        -- Use (1 - exp (-s * u)) / u → s as u → 0+.
        have hderiv : HasDerivAt (fun u : ℝ => 1 - Real.exp (-s * u)) s 0 := by
          have h1 := ((Real.hasDerivAt_exp (-s * 0)).comp (0 : ℝ) ((hasDerivAt_id 0).const_mul (-s))).const_sub 1
          simpa using h1
        have hslope : Tendsto (fun u : ℝ => (1 - Real.exp (-s * u)) / u) (𝓝[≠] (0 : ℝ)) (𝓝 s) := by
          simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_inv_mul] using hderiv
        have hinv : Tendsto (fun k => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨tendsto_inv_atTop_zero.comp hφ_top,
            Eventually.of_forall fun k => inv_ne_zero (by positivity)⟩
        refine (hslope.comp hinv).congr fun k => ?_
        simp only [Function.comp_apply, div_eq_mul_inv, inv_inv]
        have he : -s * ((φ k : ℝ) + 1)⁻¹ = -s / ((φ k : ℝ) + 1) := by rw [div_eq_mul_inv]
        rw [he]; ring
      have hf_cont : ContinuousAt f s := (contDiffAt_of_contDiffOn_Ioi hf.1 hs_pos).continuousAt
      exact hf_cont.tendsto.comp harg
    exact tendsto_nhds_unique hlim_f hlim_int

-- If additionally f(s) → 0 as s → ∞, then μ({0}) = 0 so μ(Iic 0) = 0.
theorem bernstein_theorem_pos {f : ℝ → ℝ}
    (hf : CompletelyMonotone f)
    (hcont : ContinuousOn f (Ici 0))
    (hf0 : f 0 = 1)
    (hinf : Tendsto f atTop (𝓝 0)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧
      ∀ s : ℝ, 0 ≤ s → f s = ∫ x, Real.exp (-s * x) ∂μ := by
  obtain ⟨μ, hprob, hIio, hlap⟩ := bernstein_theorem hf hcont hf0
  haveI : IsProbabilityMeasure μ := hprob
  refine ⟨μ, hprob, ?_, hlap⟩
  have hzero_le : μ {0} = 0 := by
    have h1 : ∀ s : ℝ, 0 < s → μ.real {0} ≤ f s := by
      intro s hs
      rw [hlap s hs.le]
      have hsupp_ae : ∀ᵐ x ∂μ, 0 ≤ x := by
        rw [ae_iff]; simpa [not_le] using hIio
      have hint : Integrable (fun x : ℝ => Real.exp (-s * x)) μ := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
        filter_upwards [hsupp_ae] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx)
      calc μ.real {0} = ∫ x in ({0} : Set ℝ), (1 : ℝ) ∂μ := by simp [Measure.real]
        _ = ∫ x in ({0} : Set ℝ), Real.exp (-s * x) ∂μ := by
            refine setIntegral_congr_fun (measurableSet_singleton (0 : ℝ)) fun x hx => ?_
            simp [mem_singleton_iff.mp hx]
        _ ≤ ∫ x, Real.exp (-s * x) ∂μ :=
            setIntegral_le_integral hint (ae_of_all _ fun x => (Real.exp_pos _).le)
    have hle0 : μ.real {0} ≤ 0 :=
      ge_of_tendsto hinf (eventually_atTop.mpr ⟨1, fun s hs => h1 s (by linarith)⟩)
    have hreq0 : μ.real {0} = 0 := le_antisymm hle0 measureReal_nonneg
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreq0
    exact hreq0.resolve_right (measure_ne_top μ _)
  have hIic : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
  rw [hIic, measure_union (by simp) (measurableSet_singleton (0 : ℝ)), hIio, hzero_le, add_zero]

-- Uniqueness of Laplace transforms for finite Borel measures supported on [0, \infty).
theorem measure_eq_of_laplace_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (heq : ∀ s : ℝ, 0 ≤ s → ∫ x, Real.exp (-s * x) ∂μ = ∫ x, Real.exp (-s * x) ∂ν) :
    μ = ν := by
  -- Push forward along φ(x) = exp (-max x 0) : ℝ → ℝ, supported on [0, 1].
  let φ : ℝ → ℝ := fun x => Real.exp (-max x 0)
  have hφ_cont : Continuous φ :=
    Real.continuous_exp.comp (continuous_id.max continuous_const).neg
  have hφ_mem : ∀ x : ℝ, φ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [le_max_right x 0])⟩
  set μ' : Measure ℝ := μ.map φ
  set ν' : Measure ℝ := ν.map φ
  haveI : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map μ φ
  haveI : IsFiniteMeasure ν' := Measure.isFiniteMeasure_map ν φ
  have hμ'_supp : ∀ᵐ y ∂μ', y ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hφ_cont.measurable.aemeasurable measurableSet_Icc).mpr (ae_of_all _ hφ_mem)
  have hν'_supp : ∀ᵐ y ∂ν', y ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hφ_cont.measurable.aemeasurable measurableSet_Icc).mpr (ae_of_all _ hφ_mem)
  -- Moments of μ' and ν' agree for every n : ℕ.
  have hmom : ∀ n : ℕ, ∫ y, y ^ n ∂μ' = ∫ y, y ^ n ∂ν' := by
    intro n
    rw [integral_map hφ_cont.measurable.aemeasurable (continuous_pow n).aestronglyMeasurable,
      integral_map hφ_cont.measurable.aemeasurable (continuous_pow n).aestronglyMeasurable]
    have hμ_ae : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [not_le] using hμ
    have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := by rw [ae_iff]; simpa [not_le] using hν
    have h1 : ∫ x, (φ x) ^ n ∂μ = ∫ x, Real.exp (-(n : ℝ) * x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hμ_ae] with x hx
      simp only [φ, max_eq_left hx, ← Real.exp_nat_mul]
      congr 1; ring
    have h2 : ∫ x, (φ x) ^ n ∂ν = ∫ x, Real.exp (-(n : ℝ) * x) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hν_ae] with x hx
      simp only [φ, max_eq_left hx, ← Real.exp_nat_mul]
      congr 1; ring
    rw [h1, h2]
    exact heq (n : ℝ) (Nat.cast_nonneg n)
  -- Polynomials have equal integrals under μ' and ν'.
  have hpoly : ∀ p : Polynomial ℝ, ∫ y, p.eval y ∂μ' = ∫ y, p.eval y ∂ν' := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hp1 : Integrable (fun y => p.eval y) μ' := by
        have hbdd := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          p.continuous.continuousOn
        obtain ⟨C, hC⟩ := hbdd
        refine Integrable.mono' (integrable_const C) p.continuous.aestronglyMeasurable ?_
        filter_upwards [hμ'_supp] with y hy
        exact hC y hy
      have hq1 : Integrable (fun y => q.eval y) μ' := by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          q.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) q.continuous.aestronglyMeasurable ?_
        filter_upwards [hμ'_supp] with y hy
        exact hC y hy
      have hp2 : Integrable (fun y => p.eval y) ν' := by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          p.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) p.continuous.aestronglyMeasurable ?_
        filter_upwards [hν'_supp] with y hy
        exact hC y hy
      have hq2 : Integrable (fun y => q.eval y) ν' := by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          q.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) q.continuous.aestronglyMeasurable ?_
        filter_upwards [hν'_supp] with y hy
        exact hC y hy
      simp_rw [Polynomial.eval_add]
      rw [integral_add hp1 hq1, integral_add hp2 hq2, ihp, ihq]
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial]
      rw [integral_const_mul, integral_const_mul, hmom n]
  -- By Weierstrass approximation on [0, 1], integrals of all continuous functions agree.
  have hcont_eq : ∀ g : ℝ → ℝ, Continuous g → ∫ y, g y ∂μ' = ∫ y, g y ∂ν' := by
    intro g hg
    have hg1 : Integrable g μ' := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hg.continuousOn
      refine Integrable.mono' (integrable_const C) hg.aestronglyMeasurable ?_
      filter_upwards [hμ'_supp] with y hy
      exact hC y hy
    have hg2 : Integrable g ν' := by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hg.continuousOn
      refine Integrable.mono' (integrable_const C) hg.aestronglyMeasurable ?_
      filter_upwards [hν'_supp] with y hy
      exact hC y hy
    have hdiff_le : ∀ ε > 0, |∫ y, g y ∂μ' - ∫ y, g y ∂ν'| ≤ ε * (μ'.real univ + ν'.real univ) := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (0 : ℝ) 1 g hg.continuousOn ε hε
      have hp1 : Integrable (fun y => p.eval y) μ' := by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          p.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) p.continuous.aestronglyMeasurable ?_
        filter_upwards [hμ'_supp] with y hy
        exact hC y hy
      have hp2 : Integrable (fun y => p.eval y) ν' := by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          p.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) p.continuous.aestronglyMeasurable ?_
        filter_upwards [hν'_supp] with y hy
        exact hC y hy
      have h1 : |∫ y, (g y - p.eval y) ∂μ'| ≤ ε * μ'.real univ := by
        calc |∫ y, (g y - p.eval y) ∂μ'| ≤ ∫ y, |g y - p.eval y| ∂μ' := abs_integral_le_integral_abs
          _ ≤ ∫ _, ε ∂μ' := by
              refine integral_mono_ae (hg1.sub hp1).abs (integrable_const ε) ?_
              filter_upwards [hμ'_supp] with y hy
              rw [abs_sub_comm]; exact (hp y hy).le
          _ = ε * μ'.real univ := by simp [mul_comm]
      have h2 : |∫ y, (g y - p.eval y) ∂ν'| ≤ ε * ν'.real univ := by
        calc |∫ y, (g y - p.eval y) ∂ν'| ≤ ∫ y, |g y - p.eval y| ∂ν' := abs_integral_le_integral_abs
          _ ≤ ∫ _, ε ∂ν' := by
              refine integral_mono_ae (hg2.sub hp2).abs (integrable_const ε) ?_
              filter_upwards [hν'_supp] with y hy
              rw [abs_sub_comm]; exact (hp y hy).le
          _ = ε * ν'.real univ := by simp [mul_comm]
      rw [integral_sub hg1 hp1] at h1
      rw [integral_sub hg2 hp2] at h2
      have hpeq := hpoly p
      have htri : |∫ y, g y ∂μ' - ∫ y, g y ∂ν'| ≤
          |∫ y, g y ∂μ' - ∫ y, p.eval y ∂μ'| + |∫ y, g y ∂ν' - ∫ y, p.eval y ∂ν'| := by
        have : ∫ y, g y ∂μ' - ∫ y, g y ∂ν' =
            (∫ y, g y ∂μ' - ∫ y, p.eval y ∂μ') - (∫ y, g y ∂ν' - ∫ y, p.eval y ∂ν') := by
          linarith
        rw [this]
        exact abs_sub _ _
      linarith
    by_contra hne
    have hpos : 0 < |∫ y, g y ∂μ' - ∫ y, g y ∂ν'| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set M := μ'.real univ + ν'.real univ + 1
    have hM : 0 < M := by positivity
    have hε := hdiff_le (|∫ y, g y ∂μ' - ∫ y, g y ∂ν'| / (2 * M)) (by positivity)
    have h1 : |∫ y, g y ∂μ' - ∫ y, g y ∂ν'| / (2 * M) * (μ'.real univ + ν'.real univ) <
        |∫ y, g y ∂μ' - ∫ y, g y ∂ν'| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [measureReal_nonneg (μ := μ') (s := univ),
        measureReal_nonneg (μ := ν') (s := univ)]
    linarith
  -- Deduce charFun μ' = charFun ν', hence μ' = ν' by Lévy's uniqueness theorem.
  have hchar : charFun μ' = charFun ν' := by
    ext t
    rw [charFun_apply_real, charFun_apply_real]
    have hre : (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂μ').re =
        (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂ν').re := by
      have hint1 : Integrable (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) μ' :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
          rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
      have hint2 : Integrable (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) ν' :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
          rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
      change Complex.reCLM (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂μ') =
        Complex.reCLM (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂ν')
      rw [← Complex.reCLM.integral_comp_comm hint1, ← Complex.reCLM.integral_comp_comm hint2]
      have hre_fun : (fun y : ℝ => Complex.reCLM (Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))) =
          fun y => Real.cos (t * y) := by
        ext y; simp [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
      rw [hre_fun]
      exact hcont_eq _ (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have him : (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂μ').im =
        (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂ν').im := by
      have hint1 : Integrable (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) μ' :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
          rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
      have hint2 : Integrable (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) ν' :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
          rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
      change Complex.imCLM (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂μ') =
        Complex.imCLM (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂ν')
      rw [← Complex.imCLM.integral_comp_comm hint1, ← Complex.imCLM.integral_comp_comm hint2]
      have him_fun : (fun y : ℝ => Complex.imCLM (Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))) =
          fun y => Real.sin (t * y) := by
        ext y; simp [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
      rw [him_fun]
      exact hcont_eq _ (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    exact Complex.ext hre him
  have hmap_eq : μ' = ν' := Measure.ext_of_charFun hchar
  -- Pull back along ψ(y) = -Real.log y on (0, 1] to recover μ = ν.
  let ψ : ℝ → ℝ := fun y => -Real.log y
  have hψ_meas : Measurable ψ := Real.measurable_log.neg
  have hcomp_μ : μ'.map ψ = μ := by
    rw [Measure.map_map hψ_meas hφ_cont.measurable]
    have hae : ψ ∘ φ =ᵐ[μ] id := by
      have hμ_ae : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [not_le] using hμ
      filter_upwards [hμ_ae] with x hx
      simp [ψ, φ, max_eq_left hx]
    rw [Measure.map_congr hae, Measure.map_id]
  have hcomp_ν : ν'.map ψ = ν := by
    rw [Measure.map_map hψ_meas hφ_cont.measurable]
    have hae : ψ ∘ φ =ᵐ[ν] id := by
      have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := by rw [ae_iff]; simpa [not_le] using hν
      filter_upwards [hν_ae] with x hx
      simp [ψ, φ, max_eq_left hx]
    rw [Measure.map_congr hae, Measure.map_id]
  rw [← hcomp_μ, ← hcomp_ν, hmap_eq]

end FrontierRL.TsallisFTPL344

end Stage0_Bernstein

-- =============================================================================
-- Stage 1: Two-Arm Half-Tsallis FTRL vs FTPL Model, Algebraic Density H(z^2), and Normal Variance Mixture
-- =============================================================================
section Stage1_Model_Density

open scoped Topology ENNReal BigOperators Real
open MeasureTheory Filter Set Real

namespace FrontierRL.TsallisFTPL344

-- ============================================================================
-- Section 1: Exact Model Definitions (Verbatim from FRL-344)
-- ============================================================================

-- Two-arm half-Tsallis FTRL objective.
noncomputable def ftrlObj (s₁ s₂ p : ℝ) : ℝ :=
  s₁ * p + s₂ * (1 - p) + 2 * (Real.sqrt p + Real.sqrt (1 - p))

-- Required quantile function q(p) = (1 - p)^(-1/2) - p^(-1/2) on (0, 1).
noncomputable def tsallisQuantile (p : ℝ) : ℝ :=
  (1 - p) ^ (-(1 / 2 : ℝ)) - p ^ (-(1 / 2 : ℝ))

-- Closed-form completely monotone density profile H(u) for u ≥ 0.
noncomputable def Hfunc (u : ℝ) : ℝ :=
  2 / (Real.sqrt (1 + u) * (1 + Real.sqrt (1 + u)) ^ (3 / 2 : ℝ) *
    (3 + Real.sqrt (1 + u)) ^ (1 / 2 : ℝ))

-- Density of the noise difference Z = Y - X.
noncomputable def fZ (z : ℝ) : ℝ := Hfunc (z ^ 2)

-- Target law of Z = Y - X as a Borel measure on ℝ.
noncomputable def muZ : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal (fZ z))

-- ============================================================================
-- Section 2: Lemma 1 — FTRL Maximizer, Closed-Form Density, First Moment
-- ============================================================================

lemma hasDerivAt_tsallisQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt tsallisQuantile
      ((1 / 2 : ℝ) * ((1 - p) ^ (-(3 / 2 : ℝ)) + p ^ (-(3 / 2 : ℝ)))) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hd1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (1 - p) ^ (-(1 / 2 : ℝ) - 1) * (-1)) p :=
    (Real.hasDerivAt_rpow_const (Or.inl h1p.ne')).comp p ((hasDerivAt_id p).const_sub 1)
  have hd2 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * p ^ (-(1 / 2 : ℝ) - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inl hp0.ne')
  have hsub := hd1.sub hd2
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp] at hsub
  convert hsub using 1
  ring

lemma tsallisQuantile_strictMonoOn : StrictMonoOn tsallisQuantile (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro p hp
    exact (hasDerivAt_tsallisQuantile hp.1 hp.2).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    rw [(hasDerivAt_tsallisQuantile hp.1 hp.2).deriv]
    have h1 : 0 < (1 - p) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _
    have h2 : 0 < p ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hp.1 _
    positivity

lemma tsallisQuantile_symm {p : ℝ} : tsallisQuantile (1 - p) = -tsallisQuantile p := by
  simp only [tsallisQuantile, sub_sub_cancel]
  ring

lemma tsallisQuantile_half : tsallisQuantile (1 / 2 : ℝ) = 0 := by
  simp only [tsallisQuantile]
  norm_num

lemma tendsto_tsallisQuantile_atZero :
    Tendsto tsallisQuantile (𝓝[>] (0 : ℝ)) atBot := by
  have h1 : Tendsto (fun p : ℝ => (1 - p) ^ (-(1 / 2 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun p : ℝ => (1 - p) ^ (-(1 / 2 : ℝ))) 0 := by
      have hsub : ContinuousAt (fun p : ℝ => (1 : ℝ) - p) 0 := continuousAt_const.sub continuousAt_id
      have hrp : ContinuousAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) ((1 : ℝ) - 0) := by
        simpa using Real.continuousAt_rpow_const (x := (1 : ℝ)) (-(1 / 2 : ℝ)) (Or.inl one_ne_zero)
      exact hrp.comp hsub
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun p : ℝ => p ^ (-(1 / 2 : ℝ))) (𝓝[>] (0 : ℝ)) atTop := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun p hp => mem_Ioi.mpr (Real.sqrt_pos.mpr hp)⟩
    have hinv : Tendsto (fun p : ℝ => (Real.sqrt p)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsqrt
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hp)]
  have h3 : Tendsto (fun p : ℝ => -p ^ (-(1 / 2 : ℝ))) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_neg_atTop_atBot.comp h2
  refine (h1.add_atBot h3).congr fun p => ?_
  simp only [tsallisQuantile, sub_eq_add_neg]

lemma tendsto_tsallisQuantile_atOne :
    Tendsto tsallisQuantile (𝓝[<] (1 : ℝ)) atTop := by
  have hmap : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp => mem_Ioi.mpr (sub_pos.mpr hp)⟩
    have hc : ContinuousAt (fun p : ℝ => (1 : ℝ) - p) 1 := continuousAt_const.sub continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 := tendsto_neg_atBot_atTop.comp (tendsto_tsallisQuantile_atZero.comp hmap)
  refine h1.congr fun p => ?_
  simp only [Function.comp_apply, tsallisQuantile_symm, neg_neg]

lemma tsallisQuantile_surj (z : ℝ) : ∃! p ∈ Ioo (0 : ℝ) 1, tsallisQuantile p = z := by
  -- Use IVT between small a > 0 and large b < 1.
  obtain ⟨a, ⟨ha0, ha1⟩, haz⟩ : ∃ a ∈ Ioo (0 : ℝ) 1, tsallisQuantile a ≤ z := by
    have h1 : ∀ᶠ p in 𝓝[>] (0 : ℝ), tsallisQuantile p ≤ z :=
      (tendsto_atBot.mp tendsto_tsallisQuantile_atZero) z
    have h2 : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    obtain ⟨a, ha⟩ := (h2.and h1).exists
    exact ⟨a, ha.1, ha.2⟩
  obtain ⟨b, ⟨hb0, hb1⟩, hbz⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, z ≤ tsallisQuantile b := by
    have h1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), z ≤ tsallisQuantile p :=
      (tendsto_atTop.mp tendsto_tsallisQuantile_atOne) z
    have h2 : ∀ᶠ p in 𝓝[<] (1 : ℝ), p ∈ Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
    obtain ⟨b, hb⟩ := (h2.and h1).exists
    exact ⟨b, hb.1, hb.2⟩
  have hab : a ≤ b := by
    by_contra hba
    have hlt : b < a := lt_of_not_ge hba
    have hsm := tsallisQuantile_strictMonoOn ⟨hb0, hb1⟩ ⟨ha0, ha1⟩ hlt
    linarith
  have hcont : ContinuousOn tsallisQuantile (Icc a b) := fun p hp =>
    (hasDerivAt_tsallisQuantile (lt_of_lt_of_le ha0 hp.1)
      (lt_of_le_of_lt hp.2 hb1)).continuousAt.continuousWithinAt
  obtain ⟨p, hpab, hpz⟩ := intermediate_value_Icc hab hcont ⟨haz, hbz⟩
  refine ⟨p, ⟨⟨lt_of_lt_of_le ha0 hpab.1, lt_of_le_of_lt hpab.2 hb1⟩, hpz⟩, ?_⟩
  rintro p' ⟨hp', hp'z⟩
  exact tsallisQuantile_strictMonoOn.injOn hp' ⟨lt_of_lt_of_le ha0 hpab.1,
    lt_of_le_of_lt hpab.2 hb1⟩ (hp'z.trans hpz.symm)

-- Inverse quantile function qInv = q^{-1} : ℝ → (0, 1).
noncomputable def qInv (z : ℝ) : ℝ :=
  Classical.choose (tsallisQuantile_surj z)

lemma qInv_mem_Ioo (z : ℝ) : qInv z ∈ Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec (tsallisQuantile_surj z)).1.1

lemma tsallisQuantile_qInv (z : ℝ) : tsallisQuantile (qInv z) = z :=
  (Classical.choose_spec (tsallisQuantile_surj z)).1.2

lemma qInv_tsallisQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : qInv (tsallisQuantile p) = p :=
  ((Classical.choose_spec (tsallisQuantile_surj (tsallisQuantile p))).2 p ⟨hp, rfl⟩).symm

lemma qInv_strictMono : StrictMono qInv := by
  intro x y hxy
  by_contra hle
  have hge : qInv y ≤ qInv x := le_of_not_gt hle
  rcases eq_or_lt_of_le hge with heq | hlt
  · have : y = x := by rw [← tsallisQuantile_qInv y, ← tsallisQuantile_qInv x, heq]
    linarith
  · have h1 := tsallisQuantile_strictMonoOn (qInv_mem_Ioo y) (qInv_mem_Ioo x) hlt
    rw [tsallisQuantile_qInv, tsallisQuantile_qInv] at h1
    linarith

lemma qInv_neg (z : ℝ) : qInv (-z) = 1 - qInv z := by
  have hmem : 1 - qInv z ∈ Ioo (0 : ℝ) 1 := by
    have h := qInv_mem_Ioo z
    exact ⟨sub_pos.mpr h.2, by linarith [h.1]⟩
  have hq : tsallisQuantile (1 - qInv z) = -z := by
    rw [tsallisQuantile_symm, tsallisQuantile_qInv]
  rw [← hq, qInv_tsallisQuantile hmem]

lemma qInv_zero : qInv 0 = 1 / 2 := by
  rw [← tsallisQuantile_half, qInv_tsallisQuantile (by norm_num)]

lemma tendsto_qInv_atBot : Tendsto qInv atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set p := min (ε / 2) (1 / 2 : ℝ)
  have hp0 : 0 < p := lt_min (half_pos hε) (by norm_num)
  have hp1 : p < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine eventually_atBot.mpr ⟨tsallisQuantile p, fun z hz => ?_⟩
  have hqz : qInv z ≤ p := by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · rw [qInv_tsallisQuantile ⟨hp0, hp1⟩]
    · exact (qInv_strictMono hlt).le.trans_eq (qInv_tsallisQuantile ⟨hp0, hp1⟩)
  rw [Real.dist_eq, sub_zero, abs_of_pos (qInv_mem_Ioo z).1]
  have hpε : p < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  linarith

lemma tendsto_qInv_atTop : Tendsto qInv atTop (𝓝 1) := by
  have h1 : Tendsto (fun z : ℝ => 1 - qInv (-z)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_qInv_atBot.comp tendsto_neg_atTop_atBot)
  simpa [qInv_neg] using h1

-- Lemma 1(1): Unique maximizer of the two-arm half-Tsallis FTRL objective.
lemma hasDerivAt_ftrlObj (s₁ s₂ : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (ftrlObj s₁ s₂) ((s₁ - s₂) - tsallisQuantile p) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlin1 : HasDerivAt (fun x : ℝ => s₁ * x) s₁ p := by
    simpa using (hasDerivAt_id p).const_mul s₁
  have hlin2 : HasDerivAt (fun x : ℝ => s₂ * (1 - x)) (-s₂) p := by
    simpa using ((hasDerivAt_id p).const_sub 1).const_mul s₂
  have hsq1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt p)) p :=
    Real.hasDerivAt_sqrt hp0.ne'
  have hsq2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x))
      (1 / (2 * Real.sqrt (1 - p)) * (-1)) p :=
    (Real.hasDerivAt_sqrt h1p.ne').comp p ((hasDerivAt_id p).const_sub 1)
  have htot := (hlin1.add hlin2).add ((hsq1.add hsq2).const_mul 2)
  have hr1 : 2 * (1 / (2 * Real.sqrt p)) = p ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow]
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    field_simp [hsp]
  have hr2 : 2 * (1 / (2 * Real.sqrt (1 - p)) * (-1)) = -(1 - p) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg h1p.le, ← Real.sqrt_eq_rpow]
    have hsp : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
    field_simp [hsp]
  convert htot using 1
  simp only [tsallisQuantile]
  linarith [mul_add (2 : ℝ) (1 / (2 * Real.sqrt p)) (1 / (2 * Real.sqrt (1 - p)) * (-1))]

theorem ftrlObj_unique_maximizer (s₁ s₂ : ℝ) :
    ∃! p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, ftrlObj s₁ s₂ q ≤ ftrlObj s₁ s₂ p := by
  set pstar := qInv (s₁ - s₂)
  have hp_mem : pstar ∈ Ioo (0 : ℝ) 1 := qInv_mem_Ioo (s₁ - s₂)
  have hp_eq : tsallisQuantile pstar = s₁ - s₂ := tsallisQuantile_qInv (s₁ - s₂)
  have hcont : ContinuousOn (ftrlObj s₁ s₂) (Icc 0 1) := by
    unfold ftrlObj
    fun_prop
  have hmono_left : StrictMonoOn (ftrlObj s₁ s₂) (Icc 0 pstar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 pstar)
      (hcont.mono (Icc_subset_Icc_right hp_mem.2.le)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx1 : x < 1 := lt_trans hx.2 hp_mem.2
    rw [(hasDerivAt_ftrlObj s₁ s₂ hx.1 hx1).deriv]
    have hlt := tsallisQuantile_strictMonoOn ⟨hx.1, hx1⟩ hp_mem hx.2
    linarith
  have hanti_right : StrictAntiOn (ftrlObj s₁ s₂) (Icc pstar 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc pstar 1)
      (hcont.mono (Icc_subset_Icc_left hp_mem.1.le)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans hp_mem.1 hx.1
    rw [(hasDerivAt_ftrlObj s₁ s₂ hx0 hx.2).deriv]
    have hlt := tsallisQuantile_strictMonoOn hp_mem ⟨hx0, hx.2⟩ hx.1
    linarith
  have hmax : ∀ q ∈ Icc (0 : ℝ) 1, ftrlObj s₁ s₂ q ≤ ftrlObj s₁ s₂ pstar := by
    intro q hq
    rcases le_total q pstar with hle | hge
    · exact hmono_left.monotoneOn ⟨hq.1, hle⟩ ⟨hp_mem.1.le, le_rfl⟩ hle
    · exact hanti_right.antitoneOn ⟨le_rfl, hp_mem.2.le⟩ ⟨hge, hq.2⟩ hge
  refine ⟨pstar, ⟨⟨hp_mem.1.le, hp_mem.2.le⟩, hmax⟩, ?_⟩
  rintro q ⟨hq, hqmax⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono_left ⟨hq.1, hlt.le⟩ ⟨hp_mem.1.le, le_rfl⟩ hlt
    linarith [hqmax pstar ⟨hp_mem.1.le, hp_mem.2.le⟩]
  · have := hanti_right ⟨le_rfl, hp_mem.2.le⟩ ⟨hgt.le, hq.2⟩ hgt
    linarith [hqmax pstar ⟨hp_mem.1.le, hp_mem.2.le⟩]

lemma ftrlObj_maximizer_eq_qInv (s₁ s₂ : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ q ∈ Icc (0 : ℝ) 1, ftrlObj s₁ s₂ q ≤ ftrlObj s₁ s₂ p) :
    p = qInv (s₁ - s₂) := by
  obtain ⟨p₀, hp₀, huniq⟩ := ftrlObj_unique_maximizer s₁ s₂
  have h1 := huniq p ⟨hp, hmax⟩
  have hpstar_mem : qInv (s₁ - s₂) ∈ Icc (0 : ℝ) 1 :=
    ⟨(qInv_mem_Ioo _).1.le, (qInv_mem_Ioo _).2.le⟩
  have h2 : ∀ q ∈ Icc (0 : ℝ) 1, ftrlObj s₁ s₂ q ≤ ftrlObj s₁ s₂ (qInv (s₁ - s₂)) := by
    -- Re-use uniqueness: p₀ must equal qInv (s₁ - s₂) via derivative vanishing or direct check.
    have hp_eq := (Classical.choose_spec (ftrlObj_unique_maximizer s₁ s₂)).1
    intro q hq
    have hcont : ContinuousOn (ftrlObj s₁ s₂) (Icc 0 1) := by unfold ftrlObj; fun_prop
    have hp_mem := qInv_mem_Ioo (s₁ - s₂)
    have hmono : StrictMonoOn (ftrlObj s₁ s₂) (Icc 0 (qInv (s₁ - s₂))) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc_right hp_mem.2.le)) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_ftrlObj s₁ s₂ hx.1 (lt_trans hx.2 hp_mem.2)).deriv]
      linarith [tsallisQuantile_strictMonoOn ⟨hx.1, lt_trans hx.2 hp_mem.2⟩ hp_mem hx.2,
        tsallisQuantile_qInv (s₁ - s₂)]
    have hanti : StrictAntiOn (ftrlObj s₁ s₂) (Icc (qInv (s₁ - s₂)) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc_left hp_mem.1.le)) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_ftrlObj s₁ s₂ (lt_trans hp_mem.1 hx.1) hx.2).deriv]
      linarith [tsallisQuantile_strictMonoOn hp_mem ⟨lt_trans hp_mem.1 hx.1, hx.2⟩ hx.1,
        tsallisQuantile_qInv (s₁ - s₂)]
    rcases le_total q (qInv (s₁ - s₂)) with hle | hge
    · exact hmono.monotoneOn ⟨hq.1, hle⟩ ⟨hp_mem.1.le, le_rfl⟩ hle
    · exact hanti.antitoneOn ⟨le_rfl, hp_mem.2.le⟩ ⟨hge, hq.2⟩ hge
  have h3 := huniq (qInv (s₁ - s₂)) ⟨hpstar_mem, h2⟩
  exact h1.trans h3.symm

-- Exact algebraic identity: fZ(q(p)) * q'(p) = 1 for all p ∈ (0, 1).
lemma Hfunc_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Hfunc u := by
  unfold Hfunc
  have h1 : 0 < 1 + u := by linarith
  have hr : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr h1
  have h2 : 0 < (1 + Real.sqrt (1 + u)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : 0 < (3 + Real.sqrt (1 + u)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  positivity

lemma fZ_pos (z : ℝ) : 0 < fZ z := Hfunc_pos (sq_nonneg z)

lemma fZ_even (z : ℝ) : fZ (-z) = fZ z := by simp [fZ]

lemma continuous_Hfunc_Ici : ContinuousOn Hfunc (Ici 0) := by
  intro u hu
  have h1 : 0 < 1 + u := by linarith [mem_Ici.mp hu]
  have hr : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr h1
  have hd : Real.sqrt (1 + u) * (1 + Real.sqrt (1 + u)) ^ (3 / 2 : ℝ) *
      (3 + Real.sqrt (1 + u)) ^ (1 / 2 : ℝ) ≠ 0 := by
    have h2 : 0 < (1 + Real.sqrt (1 + u)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h3 : 0 < (3 + Real.sqrt (1 + u)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hc_r : ContinuousAt (fun x : ℝ => Real.sqrt (1 + x)) u :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hc1 : ContinuousAt (fun x : ℝ => (1 + Real.sqrt (1 + x)) ^ (3 / 2 : ℝ)) u :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).comp (continuousAt_const.add hc_r)
  have hc2 : ContinuousAt (fun x : ℝ => (3 + Real.sqrt (1 + x)) ^ (1 / 2 : ℝ)) u :=
    (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).comp (continuousAt_const.add hc_r)
  exact (continuousAt_const.div ((hc_r.mul hc1).mul hc2) hd).continuousWithinAt

lemma continuous_fZ : Continuous fZ := by
  have h : ContinuousOn fZ univ :=
    continuous_Hfunc_Ici.comp (continuous_pow 2).continuousOn (fun x _ => sq_nonneg x)
  exact continuousOn_univ.mp h

lemma fZ_mul_deriv_tsallisQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    fZ (tsallisQuantile p) *
      ((1 / 2 : ℝ) * ((1 - p) ^ (-(3 / 2 : ℝ)) + p ^ (-(3 / 2 : ℝ)))) = 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set a : ℝ := (1 - p) ^ (-(1 / 2 : ℝ))
  set b : ℝ := p ^ (-(1 / 2 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos h1p _
  have hb : 0 < b := Real.rpow_pos_of_pos hp0 _
  have ha2 : a ^ 2 = (1 - p)⁻¹ := by
    rw [show a ^ 2 = ((1 - p) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) by norm_cast]
    rw [← Real.rpow_mul h1p.le]
    norm_num
    exact Real.rpow_neg_one (1 - p)
  have hb2 : b ^ 2 = p⁻¹ := by
    rw [show b ^ 2 = (p ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) by norm_cast]
    rw [← Real.rpow_mul hp0.le]
    norm_num
    exact Real.rpow_neg_one p
  have ha3 : a ^ 3 = (1 - p) ^ (-(3 / 2 : ℝ)) := by
    rw [show a ^ 3 = ((1 - p) ^ (-(1 / 2 : ℝ))) ^ (3 : ℝ) by norm_cast]
    rw [← Real.rpow_mul h1p.le]
    norm_num
  have hb3 : b ^ 3 = p ^ (-(3 / 2 : ℝ)) := by
    rw [show b ^ 3 = (p ^ (-(1 / 2 : ℝ))) ^ (3 : ℝ) by norm_cast]
    rw [← Real.rpow_mul hp0.le]
    norm_num
  -- Note a^2 + b^2 = (a * b)^2 since (1 - p)⁻¹ + p⁻¹ = (p * (1 - p))⁻¹.
  have hab_sq : a ^ 2 + b ^ 2 = (a * b) ^ 2 := by
    rw [mul_pow, ha2, hb2]
    field_simp [h1p.ne', hp0.ne']
    ring
  -- Also ab ≥ 2 since p(1-p) ≤ 1/4.
  have hab_ge : 2 ≤ a * b := by
    have h4 : (2 : ℝ) ^ 2 ≤ (a * b) ^ 2 := by
      rw [mul_pow, ha2, hb2, ← mul_inv]
      have hw : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have hwpos : 0 < (1 - p) * p := mul_pos h1p hp0
      have h1 : (4 : ℝ) ≤ ((1 - p) * p)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hwpos]
        linarith
      linarith
    nlinarith [mul_pos ha hb]
  set r : ℝ := Real.sqrt (1 + (a - b) ^ 2)
  have hr_eq : r = a * b - 1 := by
    have hsq : 1 + (a - b) ^ 2 = (a * b - 1) ^ 2 := by
      have : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
      rw [this, hab_sq]
      ring
    rw [show r = Real.sqrt (1 + (a - b) ^ 2) from rfl, hsq, Real.sqrt_sq (by linarith)]
  have hr_pos : 0 < r := by linarith
  have hab_r : a * b = r + 1 := by linarith
  have hsum_sq : (a + b) ^ 2 = (r + 1) * (r + 3) := by
    have : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    rw [this, hab_sq, hab_r]
    ring
  have hsum_eq : a + b = (r + 1) ^ (1 / 2 : ℝ) * (r + 3) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by linarith) (by linarith), ← hsum_sq, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by linarith)]
  have hquad : a ^ 2 - a * b + b ^ 2 = r * (r + 1) := by
    have : a ^ 2 - a * b + b ^ 2 = (a ^ 2 + b ^ 2) - a * b := by ring
    rw [this, hab_sq, hab_r]
    ring
  have hcube : a ^ 3 + b ^ 3 = r * (1 + r) ^ (3 / 2 : ℝ) * (3 + r) ^ (1 / 2 : ℝ) := by
    have hfac : a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by ring
    rw [hfac, hsum_eq, hquad]
    have hr1 : (1 + r) ^ (3 / 2 : ℝ) = (r + 1) ^ (1 / 2 : ℝ) * (r + 1) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
        add_comm]
    rw [hr1, add_comm 3 r]
    ring
  simp only [fZ, Hfunc, tsallisQuantile]
  change (2 / (r * (1 + r) ^ (3 / 2 : ℝ) * (3 + r) ^ (1 / 2 : ℝ))) *
    ((1 / 2 : ℝ) * ((1 - p) ^ (-(3 / 2 : ℝ)) + p ^ (-(3 / 2 : ℝ)))) = 1
  rw [← ha3, ← hb3, hcube]
  have hden : r * (1 + r) ^ (3 / 2 : ℝ) * (3 + r) ^ (1 / 2 : ℝ) ≠ 0 := by
    have h1 : 0 < (1 + r) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < (3 + r) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  field_simp [hden]

-- Derivative of qInv is fZ!
lemma hasDerivAt_qInv (z : ℝ) : HasDerivAt qInv (fZ z) z := by
  set p := qInv z
  have hp := qInv_mem_Ioo z
  have hq := hasDerivAt_tsallisQuantile hp.1 hp.2
  set d := (1 / 2 : ℝ) * ((1 - p) ^ (-(3 / 2 : ℝ)) + p ^ (-(3 / 2 : ℝ)))
  have hd_pos : 0 < d := by
    have h1 : 0 < (1 - p) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _
    have h2 : 0 < p ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hp.1 _
    positivity
  have hcont_qInv : ContinuousAt qInv z := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set p₁ := max (p / 2) (p - ε / 2)
    set p₂ := min ((1 + p) / 2) (p + ε / 2)
    have hp₁_mem : p₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (half_pos hp.1) (le_max_left _ _),
        max_lt (by linarith [hp.2]) (by linarith [hp.2])⟩
    have hp₂_mem : p₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by linarith [hp.1]) (by linarith [hp.1]),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [hp.2])⟩
    have hp₁_lt : p₁ < p := max_lt (by linarith [hp.1]) (by linarith)
    have hp₂_gt : p < p₂ := lt_min (by linarith [hp.2]) (by linarith)
    have hq₁ : tsallisQuantile p₁ < z := by
      simpa [p, tsallisQuantile_qInv] using tsallisQuantile_strictMonoOn hp₁_mem hp hp₁_lt
    have hq₂ : z < tsallisQuantile p₂ := by
      simpa [p, tsallisQuantile_qInv] using tsallisQuantile_strictMonoOn hp hp₂_mem hp₂_gt
    refine ⟨min (z - tsallisQuantile p₁) (tsallisQuantile p₂ - z),
      lt_min (by linarith) (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy1 : tsallisQuantile p₁ < y := by linarith [(abs_lt.mp hy).1, min_le_left (z - tsallisQuantile p₁) (tsallisQuantile p₂ - z)]
    have hy2 : y < tsallisQuantile p₂ := by linarith [(abs_lt.mp hy).2, min_le_right (z - tsallisQuantile p₁) (tsallisQuantile p₂ - z)]
    have hqInv1 : p₁ < qInv y := by
      simpa [qInv_tsallisQuantile hp₁_mem] using qInv_strictMono hy1
    have hqInv2 : qInv y < p₂ := by
      simpa [qInv_tsallisQuantile hp₂_mem] using qInv_strictMono hy2
    rw [abs_lt]
    constructor
    · linarith [le_max_right (p / 2) (p - ε / 2)]
    · linarith [min_le_right ((1 + p) / 2) (p + ε / 2)]
  have hinv := HasDerivAt.of_local_left_inverse hcont_qInv
    (by simpa [p, tsallisQuantile_qInv] using hq) hd_pos.ne'
    (Eventually.of_forall fun y => tsallisQuantile_qInv y)
  have hprod : fZ z * d = 1 := by
    have h1 := fZ_mul_deriv_tsallisQuantile hp.1 hp.2
    simpa [p, d, tsallisQuantile_qInv] using h1
  have heq : d⁻¹ = fZ z := by
    have : fZ z = d⁻¹ := eq_inv_of_mul_eq_one_left hprod
    exact this.symm
  rwa [heq] at hinv

-- Decay bound fZ(z) ≤ 2 / (1 + z^2)^(3/2) for integrability.
lemma fZ_le_decay (z : ℝ) : fZ z ≤ 2 / (1 + z ^ 2) ^ (3 / 2 : ℝ) := by
  simp only [fZ, Hfunc]
  set r := Real.sqrt (1 + z ^ 2)
  have hr : 1 ≤ r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hden_pos : 0 < (1 + z ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hden_le : (1 + z ^ 2) ^ (3 / 2 : ℝ) ≤ r * (1 + r) ^ (3 / 2 : ℝ) * (3 + r) ^ (1 / 2 : ℝ) := by
    have h1 : (1 + z ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 := by
      rw [show r ^ 3 = (Real.sqrt (1 + z ^ 2)) ^ (3 : ℝ) by norm_cast, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h1]
    have h2 : r ^ (3 / 2 : ℝ) ≤ (1 + r) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : r ^ (1 / 2 : ℝ) ≤ (3 + r) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h4 : r * r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r ^ 3 := by
      rw [mul_assoc, ← Real.rpow_add (by linarith)]
      norm_num
      ring
    calc r ^ 3 = r * r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := h4.symm
      _ ≤ r * (1 + r) ^ (3 / 2 : ℝ) * (3 + r) ^ (1 / 2 : ℝ) := by
        have ha : 0 ≤ r := by linarith
        have hb : 0 ≤ r ^ (3 / 2 : ℝ) := by positivity
        have hc : 0 ≤ r ^ (1 / 2 : ℝ) := by positivity
        have hd : 0 ≤ (1 + r) ^ (3 / 2 : ℝ) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h2 ha) h3 hc (mul_nonneg ha hd)
  exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le

lemma integrable_fZ : Integrable fZ volume := by
  have hint_tail : IntegrableOn (fun z : ℝ => 2 / (1 + z ^ 2) ^ (3 / 2 : ℝ)) (Ioi 1) volume := by
    have hp : IntegrableOn (fun z : ℝ => (2 : ℝ) * z ^ (-(3 : ℝ))) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) zero_lt_one).const_mul 2
    have hcont_d : Continuous (fun z : ℝ => 2 / (1 + z ^ 2) ^ (3 / 2 : ℝ)) := by
      refine continuous_const.div ?_ (fun z => (Real.rpow_pos_of_pos (by positivity) _).ne')
      exact (continuous_const.add (continuous_pow 2)).rpow_const (fun z => Or.inl (by positivity))
    refine Integrable.mono' hp hcont_d.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := lt_trans zero_lt_one hz
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : z ^ 2 ≤ 1 + z ^ 2 := by linarith
    have h2 : z ^ (3 : ℝ) ≤ (1 + z ^ 2) ^ (3 / 2 : ℝ) := by
      have : z ^ (3 : ℝ) = (z ^ 2) ^ (3 / 2 : ℝ) := by
        rw [show z ^ 2 = z ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hz0.le]
        norm_num
      rw [this]
      exact Real.rpow_le_rpow (sq_nonneg z) h1 (by norm_num)
    rw [Real.rpow_neg hz0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hz0 _) h2
  have hint_pos : IntegrableOn fZ (Ioi 0) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · exact (continuous_fZ.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · refine Integrable.mono' hint_tail continuous_fZ.aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_pos (fZ_pos z)]
      exact fZ_le_decay z
  have hint_neg : IntegrableOn fZ (Iic 0) volume := by
    have h1 : IntegrableOn fZ (Iio 0) volume := by
      simpa [fZ_even] using hint_pos.comp_neg
    exact h1.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_neg.union hint_pos

lemma integral_Iic_fZ (z : ℝ) : ∫ x in Iic z, fZ x = qInv z := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := z)
    (fun x _ => hasDerivAt_qInv x) integrable_fZ.integrableOn tendsto_qInv_atBot
  simpa using h

lemma integral_fZ : ∫ x : ℝ, fZ x = 1 := by
  have h := integral_of_hasDerivAt_of_tendsto (fun x => hasDerivAt_qInv x)
    integrable_fZ tendsto_qInv_atBot tendsto_qInv_atTop
  simpa using h

lemma integral_Iic_fZ_tsallisQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∫ x in Iic (tsallisQuantile p), fZ x = p := by
  rw [integral_Iic_fZ, qInv_tsallisQuantile hp]

instance isProbabilityMeasure_muZ : IsProbabilityMeasure muZ := by
  refine ⟨?_⟩
  unfold muZ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_fZ (ae_of_all _ fun z => (fZ_pos z).le)]
  rw [integral_fZ]
  simp

lemma muZ_Iic (z : ℝ) : muZ (Iic z) = ENNReal.ofReal (qInv z) := by
  unfold muZ
  rw [withDensity_apply _ measurableSet_Iic]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_fZ.integrableOn
    (ae_of_all _ fun x => (fZ_pos x).le)]
  rw [integral_Iic_fZ]

lemma muZ_Iic_tsallisQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    muZ (Iic (tsallisQuantile p)) = ENNReal.ofReal p := by
  rw [muZ_Iic, qInv_tsallisQuantile hp]

lemma muZ_symm : muZ.map Neg.neg = muZ := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs]
  unfold muZ
  rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have h := lintegral_neg_eq_self (μ := volume)
    (fun z => (s.indicator (fun x => ENNReal.ofReal (fZ x))) z)
  rw [← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  rw [← h]
  congr 1; ext z
  simp only [Set.indicator, fZ_even, Set.mem_preimage]
  rfl

-- Exact first absolute moment: ∫ |z| fZ(z) dz = 4 (√2 - 1).
lemma integrable_abs_mul_fZ : Integrable (fun z : ℝ => |z| * fZ z) volume := by
  have hint_tail : IntegrableOn (fun z : ℝ => (2 : ℝ) * z ^ (-(2 : ℝ))) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one).const_mul 2
  have hint_pos : IntegrableOn (fun z : ℝ => |z| * fZ z) (Ioi 0) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · exact ((continuous_abs.mul continuous_fZ).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    · refine Integrable.mono' hint_tail (continuous_abs.mul continuous_fZ).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 < z := lt_trans zero_lt_one hz
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (abs_pos.mpr hz0.ne') (fZ_pos z)),
        abs_of_pos hz0]
      have h1 : fZ z ≤ 2 / z ^ (3 : ℝ) := by
        refine (fZ_le_decay z).trans ?_
        have h2 : z ^ (3 : ℝ) ≤ (1 + z ^ 2) ^ (3 / 2 : ℝ) := by
          have : z ^ (3 : ℝ) = (z ^ 2) ^ (3 / 2 : ℝ) := by
            rw [show z ^ 2 = z ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hz0.le]
            norm_num
          rw [this]
          exact Real.rpow_le_rpow (sq_nonneg z) (by linarith) (by norm_num)
        exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hz0 _) h2
      calc z * fZ z ≤ z * (2 / z ^ (3 : ℝ)) := mul_le_mul_of_nonneg_left h1 hz0.le
        _ = 2 * z ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg hz0.le, show z ^ (3 : ℝ) = z * z ^ (2 : ℝ) by
              rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hz0, Real.rpow_one]]
            have hne : z ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hz0 _).ne'
            field_simp [hz0.ne', hne]
  have hint_neg : IntegrableOn (fun z : ℝ => |z| * fZ z) (Iic 0) volume := by
    have h1 : IntegrableOn (fun z : ℝ => |z| * fZ z) (Iio 0) volume := by
      simpa [fZ_even] using hint_pos.comp_neg
    exact h1.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_neg.union hint_pos

theorem integral_abs_mul_fZ : ∫ z : ℝ, |z| * fZ z = 4 * (Real.sqrt 2 - 1) := by
  let G : ℝ → ℝ := fun z => -2 * Real.sqrt (1 - qInv z) - 2 * Real.sqrt (qInv z)
  have hG_deriv : ∀ z : ℝ, HasDerivAt G (z * fZ z) z := by
    intro z
    have hp := qInv_mem_Ioo z
    have h1p : 0 < 1 - qInv z := sub_pos.mpr hp.2
    have hq := hasDerivAt_qInv z
    have hd1 : HasDerivAt (fun x => Real.sqrt (1 - qInv x))
        (1 / (2 * Real.sqrt (1 - qInv z)) * (-fZ z)) z := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sqrt h1p.ne').comp z (hq.const_sub 1)
    have hd2 : HasDerivAt (fun x => Real.sqrt (qInv x))
        (1 / (2 * Real.sqrt (qInv z)) * fZ z) z := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hp.1.ne').comp z hq
    have htot := (hd1.const_mul (-2)).sub (hd2.const_mul 2)
    convert htot using 1
    have h1 : (-2 : ℝ) * (1 / (2 * Real.sqrt (1 - qInv z)) * (-fZ z)) =
        (1 - qInv z) ^ (-(1 / 2 : ℝ)) * fZ z := by
      rw [Real.rpow_neg h1p.le, ← Real.sqrt_eq_rpow]
      have hne : Real.sqrt (1 - qInv z) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
      field_simp [hne]
    have h2 : (2 : ℝ) * (1 / (2 * Real.sqrt (qInv z)) * fZ z) =
        (qInv z) ^ (-(1 / 2 : ℝ)) * fZ z := by
      rw [Real.rpow_neg hp.1.le, ← Real.sqrt_eq_rpow]
      have hne : Real.sqrt (qInv z) ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
      field_simp [hne]
    rw [h1, h2, ← sub_mul]
    have hqz := tsallisQuantile_qInv z
    simp only [tsallisQuantile] at hqz
    rw [hqz]
  have hG_top : Tendsto G atTop (𝓝 (-2)) := by
    have h1 : Tendsto (fun z => -2 * Real.sqrt (1 - qInv z)) atTop (𝓝 (-2 * Real.sqrt (1 - 1))) :=
      tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub tendsto_qInv_atTop))
    have h2 : Tendsto (fun z => 2 * Real.sqrt (qInv z)) atTop (𝓝 (2 * Real.sqrt 1)) :=
      tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_qInv_atTop)
    simpa [G] using h1.sub h2
  have hG0 : G 0 = -2 * Real.sqrt 2 := by
    simp only [G, qInv_zero]
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith
  have hint_pos : ∫ z in Ioi (0 : ℝ), |z| * fZ z = 2 * (Real.sqrt 2 - 1) := by
    have hcongr : ∫ z in Ioi (0 : ℝ), |z| * fZ z = ∫ z in Ioi (0 : ℝ), z * fZ z :=
      setIntegral_congr_fun measurableSet_Ioi fun z hz => by rw [abs_of_pos hz]
    rw [hcongr]
    have hint' : IntegrableOn (fun z : ℝ => z * fZ z) (Ioi 0) volume :=
      (integrable_abs_mul_fZ.integrableOn).congr_fun (fun z hz => by rw [abs_of_pos hz])
        measurableSet_Ioi
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hG_deriv z) hint' hG_top
    rw [h, hG0]
    ring
  have hint_neg : ∫ z in Iic (0 : ℝ), |z| * fZ z = 2 * (Real.sqrt 2 - 1) := by
    have h1 : ∫ z in Iic (0 : ℝ), |z| * fZ z = ∫ z in Ioi (0 : ℝ), |-z| * fZ (-z) := by
      have := integral_comp_neg_Ioi (0 : ℝ) (fun z : ℝ => |z| * fZ z)
      simpa using this.symm
    rw [h1]
    simp only [abs_neg, fZ_even]
    exact hint_pos
  have hsplit : ∫ z : ℝ, |z| * fZ z =
      (∫ z in Iic (0 : ℝ), |z| * fZ z) + ∫ z in Ioi (0 : ℝ), |z| * fZ z := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_abs_mul_fZ.integrableOn integrable_abs_mul_fZ.integrableOn]
  rw [hsplit, hint_neg, hint_pos]
  ring

-- Lemma 1(2): Tie-freeness and FTPL-FTRL equivalence for absolutely continuous D.
lemma prod_diag_zero_of_ac {D : Measure ℝ} [IsProbabilityMeasure D] (hac : D ≪ volume) :
    (D.prod D) {xy : ℝ × ℝ | xy.1 = xy.2} = 0 := by
  have hmeas : MeasurableSet {xy : ℝ × ℝ | xy.1 = xy.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hmeas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas)).mpr ?_
  refine ae_of_all _ fun x => ?_
  dsimp only
  have hsec : Prod.mk x ⁻¹' {xy : ℝ × ℝ | xy.1 = xy.2} = {x} := by
    ext y; simp [eq_comm]
  rw [hsec]
  exact hac (measure_singleton x)

lemma ftpl_iff_diff_eq_muZ {D : Measure ℝ} [IsProbabilityMeasure D] :
    (∀ p ∈ Ioo (0 : ℝ) 1,
      (D.prod D) {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile p} = ENNReal.ofReal p) ↔
    (D.prod D).map (fun xy : ℝ × ℝ => xy.2 - xy.1) = muZ := by
  have hmeas : Measurable (fun xy : ℝ × ℝ => xy.2 - xy.1) := measurable_snd.sub measurable_fst
  haveI : IsProbabilityMeasure ((D.prod D).map (fun xy : ℝ × ℝ => xy.2 - xy.1)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  constructor
  · intro h
    refine Measure.ext_of_Iic _ _ fun z => ?_
    rw [Measure.map_apply hmeas measurableSet_Iic, muZ_Iic]
    have hpre : (fun xy : ℝ × ℝ => xy.2 - xy.1) ⁻¹' Iic z =
        {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile (qInv z)} := by
      ext xy; simp [tsallisQuantile_qInv]
    rw [hpre]
    exact h (qInv z) (qInv_mem_Ioo z)
  · intro h p hp
    have h1 : ((D.prod D).map (fun xy : ℝ × ℝ => xy.2 - xy.1)) (Iic (tsallisQuantile p)) =
        muZ (Iic (tsallisQuantile p)) := by rw [h]
    rw [Measure.map_apply hmeas measurableSet_Iic, muZ_Iic_tsallisQuantile hp] at h1
    simpa [Set.preimage, Set.mem_Iic] using h1

lemma ftrl_ftpl_iff_quantile {D : Measure ℝ} [IsProbabilityMeasure D] :
    (∀ s₁ s₂ : ℝ, ∃! p ∈ Icc (0 : ℝ) 1,
      (∀ q ∈ Icc (0 : ℝ) 1, ftrlObj s₁ s₂ q ≤ ftrlObj s₁ s₂ p) ∧
      (D.prod D) {xy : ℝ × ℝ | s₂ + xy.2 ≤ s₁ + xy.1} = ENNReal.ofReal p) ↔
    (∀ p ∈ Ioo (0 : ℝ) 1,
      (D.prod D) {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile p} = ENNReal.ofReal p) := by
  constructor
  · intro h p hp
    obtain ⟨p', ⟨hp', hmax, hprob⟩, _⟩ := h (tsallisQuantile p) 0
    have hp'_eq : p' = p := by
      rw [ftrlObj_maximizer_eq_qInv (tsallisQuantile p) 0 hp' hmax, sub_zero,
        qInv_tsallisQuantile hp]
    rw [hp'_eq] at hprob
    convert hprob using 2
    ext xy; simp [add_comm]
  · intro h s₁ s₂
    obtain ⟨pstar, ⟨hpstar, hmax⟩, huniq⟩ := ftrlObj_unique_maximizer s₁ s₂
    have hp_eq : pstar = qInv (s₁ - s₂) := ftrlObj_maximizer_eq_qInv s₁ s₂ hpstar hmax
    have hp_mem : pstar ∈ Ioo (0 : ℝ) 1 := hp_eq ▸ qInv_mem_Ioo (s₁ - s₂)
    have hq : tsallisQuantile pstar = s₁ - s₂ := hp_eq ▸ tsallisQuantile_qInv (s₁ - s₂)
    have hprob : (D.prod D) {xy : ℝ × ℝ | s₂ + xy.2 ≤ s₁ + xy.1} = ENNReal.ofReal pstar := by
      have hset : {xy : ℝ × ℝ | s₂ + xy.2 ≤ s₁ + xy.1} =
          {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile pstar} := by
        ext xy; simp [hq]; constructor <;> intro hxy <;> linarith
      rw [hset]
      exact h pstar hp_mem
    refine ⟨pstar, ⟨hpstar, hmax, hprob⟩, ?_⟩
    rintro p ⟨hp, hpmax, _⟩
    exact huniq p ⟨hp, hpmax⟩

-- ============================================================================
-- Section 3: Lemma 2 — Complete Monotonicity of H and Normal Variance Mixture
-- ============================================================================

theorem completelyMonotone_Hfunc : CompletelyMonotone Hfunc := by
  let G : ℝ → ℝ := fun r =>
    2 * ((0 + r) ^ (-(1 : ℝ)) * ((1 + r) ^ (-(3 / 2 : ℝ)) * (3 + r) ^ (-(1 / 2 : ℝ))))
  have hG : CompletelyMonotone G :=
    ((completelyMonotone_add_rpow_neg le_rfl one_pos).mul
      ((completelyMonotone_add_rpow_neg zero_le_one (by norm_num)).mul
        (completelyMonotone_add_rpow_neg (by norm_num) (by norm_num)))).const_mul (by norm_num)
  let ψ : ℝ → ℝ := fun u => (1 + u) ^ (1 / 2 : ℝ)
  have hψ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ψ (Ioi 0) := contDiffOn_add_rpow zero_le_one
  have hψ_pos : ∀ u > 0, 0 < ψ u := fun u hu => Real.rpow_pos_of_pos (by linarith) _
  have hψ_deriv_eq : EqOn (deriv ψ) (fun u => (1 / 2 : ℝ) * (1 + u) ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
    intro u hu
    have hpos : 0 < 1 + u := by linarith [mem_Ioi.mp hu]
    have hd : HasDerivAt ψ ((1 / 2 : ℝ) * (1 + u) ^ (1 / 2 - 1 : ℝ)) u := by
      simpa [ψ, Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')).comp u
          ((hasDerivAt_id u).const_add 1)
    rw [hd.deriv]
    norm_num
  have hψ' : CompletelyMonotone (deriv ψ) := by
    have hcm0 : CompletelyMonotone (fun u => (1 / 2 : ℝ) * (1 + u) ^ (-(1 / 2 : ℝ))) :=
      (completelyMonotone_add_rpow_neg zero_le_one (by norm_num)).const_mul (by norm_num)
    refine ⟨hcm0.1.congr (fun u hu => hψ_deriv_eq hu), fun n u hu => ?_⟩
    have heq_nhds : deriv ψ =ᶠ[𝓝 u] fun t => (1 / 2 : ℝ) * (1 + t) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
      exact hψ_deriv_eq ht
    rw [heq_nhds.iteratedDeriv_eq n]
    exact hcm0.2 n u hu
  have hcomp : CompletelyMonotone (fun u => G (ψ u)) :=
    hG.comp_bernstein hψ_smooth hψ_pos hψ'
  have hEq : EqOn Hfunc (fun u => G (ψ u)) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < 1 + u := by linarith [mem_Ioi.mp hu]
    have hr : ψ u = Real.sqrt (1 + u) := (Real.sqrt_eq_rpow (1 + u)).symm
    simp only [Hfunc, G, zero_add, hr]
    rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_one,
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    have h1 : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr hu0
    have h2 : 0 < (1 + Real.sqrt (1 + u)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h3 : 0 < (3 + Real.sqrt (1 + u)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    field_simp [h1.ne', h2.ne', h3.ne']
  refine ⟨hcomp.1.congr hEq, fun n u hu => ?_⟩
  have heq_nhds : Hfunc =ᶠ[𝓝 u] fun t => G (ψ t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact hEq ht
  rw [heq_nhds.iteratedDeriv_eq n]
  exact hcomp.2 n u hu

lemma tendsto_Hfunc_atTop : Tendsto Hfunc atTop (𝓝 0) := by
  have hbound : ∀ u : ℝ, 0 ≤ u → 0 ≤ Hfunc u ∧ Hfunc u ≤ 2 / Real.sqrt (1 + u) := by
    intro u hu
    refine ⟨(Hfunc_pos hu).le, ?_⟩
    simp only [Hfunc]
    have hr : 1 ≤ Real.sqrt (1 + u) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith)
    have h1 : 1 ≤ (1 + Real.sqrt (1 + u)) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : 1 ≤ (3 + Real.sqrt (1 + u)) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hden : Real.sqrt (1 + u) ≤
        Real.sqrt (1 + u) * (1 + Real.sqrt (1 + u)) ^ (3 / 2 : ℝ) *
          (3 + Real.sqrt (1 + u)) ^ (1 / 2 : ℝ) := by
      have h12 : 1 ≤ (1 + Real.sqrt (1 + u)) ^ (3 / 2 : ℝ) *
          (3 + Real.sqrt (1 + u)) ^ (1 / 2 : ℝ) := by nlinarith
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by linarith) h12
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hden
  have hlim : Tendsto (fun u : ℝ => 2 / Real.sqrt (1 + u)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun u : ℝ => Real.sqrt (1 + u)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max b 0 ^ 2, fun u hu => ?_⟩
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsq)
  exact squeeze_zero' (eventually_atTop.mpr ⟨0, fun u hu => (hbound u hu).1⟩)
    (eventually_atTop.mpr ⟨0, fun u hu => (hbound u hu).2⟩) hlim

-- Gaussian integral helpers for Lemma 2(3) and Theorem 1.
lemma gaussian_density_integral {v : ℝ} (hv : 0 < v) :
    ∫ z : ℝ, (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) = 1 := by
  rw [integral_const_mul]
  have h : (fun z : ℝ => Real.exp (-(z ^ 2) / (2 * v))) =
      fun z : ℝ => Real.exp (-(2 * v)⁻¹ * z ^ 2) := by
    ext z; congr 1; ring
  rw [h, integral_gaussian (2 * v)⁻¹]
  have h1 : π / (2 * v)⁻¹ = 2 * π * v := by field_simp [hv.ne']
  rw [h1]
  have hne : Real.sqrt (2 * π * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact inv_mul_cancel₀ hne

lemma gaussian_charFun_integral {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ∫ z : ℝ, Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
        (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ) =
      ((Real.exp (-(t ^ 2) * v / 2) : ℝ) : ℂ) := by
  set b : ℂ := (((2 * v)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by simp [b]; positivity
  have hgauss := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-t * v)
  have hpi : ((π : ℂ) / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * π * v) : ℝ) : ℂ) := by
    have h1 : (π : ℂ) / b = ((2 * π * v : ℝ) : ℂ) := by
      simp only [b, Complex.ofReal_inv, div_inv_eq_mul]
      push_cast; ring
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  rw [hpi] at hgauss
  -- Rewrite integrand in hgauss.
  have hfun : (fun z : ℝ => Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
        (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ)) =
      fun z : ℝ => (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(t ^ 2) * v / 2) : ℝ) : ℂ) *
        Complex.exp (-b * ((z : ℂ) + ((-t * v : ℝ) : ℂ) * Complex.I) ^ 2) := by
    ext z
    push_cast [Complex.ofReal_exp]
    have h1 : Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
        ((↑(Real.sqrt (2 * π * v)))⁻¹ * Complex.exp (-((z : ℂ) ^ 2) / (2 * (v : ℂ)))) =
        (↑(Real.sqrt (2 * π * v)))⁻¹ *
          Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I + -((z : ℂ) ^ 2) / (2 * (v : ℂ))) := by
      rw [Complex.exp_add]; ring
    have h2 : (↑(Real.sqrt (2 * π * v)))⁻¹ * Complex.exp (-((t : ℂ) ^ 2) * (v : ℂ) / 2) *
        Complex.exp (-b * ((z : ℂ) + -(t : ℂ) * (v : ℂ) * Complex.I) ^ 2) =
        (↑(Real.sqrt (2 * π * v)))⁻¹ *
          Complex.exp (-((t : ℂ) ^ 2) * (v : ℂ) / 2 +
            -b * ((z : ℂ) + -(t : ℂ) * (v : ℂ) * Complex.I) ^ 2) := by
      rw [Complex.exp_add]; ring
    rw [h1, h2]
    congr 2
    simp only [b]
    push_cast
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hvC]
    linear_combination (t : ℂ) ^ 2 * (v : ℂ) ^ 2 * hI2
  rw [hfun, integral_const_mul, hgauss]
  push_cast
  have hne : (Real.sqrt (2 * π * v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

lemma gaussian_abs_moment {v : ℝ} (hv : 0 < v) :
    ∫ z : ℝ, |z| * ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) =
      Real.sqrt (2 * v / π) := by
  have hint : Integrable (fun z : ℝ => |z| * Real.exp (-(z ^ 2) / (2 * v))) volume := by
    have h1 : Integrable (fun z : ℝ => z * Real.exp (-(2 * v)⁻¹ * z ^ 2)) volume :=
      integrable_mul_exp_neg_mul_sq (by positivity)
    refine h1.abs.congr (ae_of_all _ fun z => ?_)
    dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    congr 2; ring
  have hpull : ∫ z : ℝ, |z| * ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) =
      (Real.sqrt (2 * π * v))⁻¹ * ∫ z : ℝ, |z| * Real.exp (-(z ^ 2) / (2 * v)) := by
    rw [← integral_const_mul]
    congr 1; ext z; ring
  rw [hpull]
  have hpos_int : ∫ z in Ioi (0 : ℝ), z * Real.exp (-(z ^ 2) / (2 * v)) = v := by
    let F : ℝ → ℝ := fun z => -v * Real.exp (-(z ^ 2) / (2 * v))
    have hF_deriv : ∀ z : ℝ, HasDerivAt F (z * Real.exp (-(z ^ 2) / (2 * v))) z := by
      intro z
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * v)) (-z / v) z := by
        have := ((hasDerivAt_pow 2 z).neg).div_const (2 * v)
        convert this using 1; field_simp [hv.ne']; ring
      have h2 := ((Real.hasDerivAt_exp _).comp z h1).const_mul (-v)
      convert h2 using 1
      field_simp [hv.ne']
    have hF_top : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ => -(z ^ 2) / (2 * v)) atTop atBot := by
        have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num)
        have hneg : Tendsto (fun z : ℝ => -(z ^ 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp hsq
        exact Tendsto.atBot_div_const (by positivity) hneg
      have h2 := (tendsto_const_nhds (x := -v)).mul (Real.tendsto_exp_atBot.comp h1)
      simpa [F] using h2
    have hint_pos : IntegrableOn (fun z : ℝ => z * Real.exp (-(z ^ 2) / (2 * v))) (Ioi 0) volume :=
      hint.integrableOn.congr_fun (fun z hz => by rw [abs_of_pos hz]) measurableSet_Ioi
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => hF_deriv z) hint_pos hF_top
    simpa [F] using h
  have hfull : ∫ z : ℝ, |z| * Real.exp (-(z ^ 2) / (2 * v)) = 2 * v := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
    have h1 : ∫ z in Ioi (0 : ℝ), |z| * Real.exp (-(z ^ 2) / (2 * v)) = v := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun z hz => by rw [abs_of_pos hz]]
      exact hpos_int
    have h2 : ∫ z in Iic (0 : ℝ), |z| * Real.exp (-(z ^ 2) / (2 * v)) = v := by
      have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun z : ℝ => |z| * Real.exp (-(z ^ 2) / (2 * v)))
      rw [show ∫ z in Iic (0 : ℝ), |z| * Real.exp (-(z ^ 2) / (2 * v)) =
          ∫ z in Ioi (0 : ℝ), |-z| * Real.exp (-((-z) ^ 2) / (2 * v)) by
        simpa using hneg.symm]
      simp only [abs_neg, neg_sq]
      exact h1
    rw [h1, h2]; ring
  rw [hfull]
  have hsq : Real.sqrt (2 * π * v) * Real.sqrt (2 * v / π) = 2 * v := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : 2 * π * v * (2 * v / π) = (2 * v) ^ 2 := by
      field_simp [Real.pi_ne_zero]
    rw [hmul, Real.sqrt_sq (by positivity)]
  have hne : Real.sqrt (2 * π * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]
  linarith

-- Characteristic function of muZ from any normal variance mixing measure on (0, ∞).
lemma charFun_muZ_eq_of_gaussian_mix (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_supp : ν (Iic 0) = 0)
    (hν_rep : ∀ z : ℝ, fZ z = ∫ v, (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) ∂ν)
    (t : ℝ) :
    charFun muZ t = ((∫ v, Real.exp (-(t ^ 2 / 2) * v) ∂ν : ℝ) : ℂ) := by
  have hν_ae : ∀ᵐ v ∂ν, 0 < v := by rw [ae_iff]; simpa [not_lt] using hν_supp
  rw [charFun_apply_real]
  unfold muZ
  rw [integral_withDensity_eq_integral_toReal_smul continuous_fZ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hrew : ∫ z : ℝ, (ENNReal.ofReal (fZ z)).toReal •
        Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) =
      ∫ z : ℝ, (∫ v, Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
        (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ) ∂ν) := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (fZ_pos z).le, Complex.real_smul, hν_rep z]
    have hnn_int : Integrable (fun v : ℝ =>
        (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) ν := by
      by_contra hnot
      have h0 := integral_undef hnot
      have hz := hν_rep z
      rw [h0] at hz
      linarith [fZ_pos z]
    have hofR : ((∫ v, (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) ∂ν : ℝ) : ℂ) =
        ∫ v, (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ) ∂ν :=
      (Complex.ofRealCLM.integral_comp_comm hnn_int).symm
    rw [hofR, mul_comm, ← integral_const_mul]
  rw [hrew]
  have hint2d : Integrable (Function.uncurry fun z v : ℝ =>
      Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
        (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ))
      (volume.prod ν) := by
    have hm : Measurable (Function.uncurry fun z v : ℝ =>
        Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
          (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ)) :=
      (Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
          measurable_const)).mul
        (Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)).inv.mul
            (Real.continuous_exp.measurable.comp (((measurable_fst.pow_const 2).neg).div
              (measurable_const.mul measurable_snd)))))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
    have hinner : ∀ z : ℝ,
        ∫⁻ v, ‖Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
          (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ)‖ₑ ∂ν =
        ENNReal.ofReal (fZ z) := by
      intro z
      have hnorm : ∀ v : ℝ,
          ‖Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
            (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) := by
        intro v
        rw [enorm_mul, ← Complex.ofReal_mul]
        have h1 : ‖Complex.exp (((t * z : ℝ) : ℂ) * Complex.I)‖ = 1 :=
          Complex.norm_exp_ofReal_mul_I (t * z)
        rw [show ‖Complex.exp (((t * z : ℝ) : ℂ) * Complex.I)‖ₑ = 1 by
          rw [← ofReal_norm_eq_enorm, h1, ENNReal.ofReal_one], one_mul]
        rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      simp_rw [hnorm]
      have hnn_int : Integrable (fun v : ℝ =>
          (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) ν := by
        by_contra hnot
        have h0 := integral_undef hnot
        have hz := hν_rep z
        rw [h0] at hz
        linarith [fZ_pos z]
      rw [← ofReal_integral_eq_lintegral_ofReal hnn_int
        (ae_of_all _ fun v => by positivity), ← hν_rep z]
    simp_rw [Function.uncurry_apply_pair, hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_fZ
      (ae_of_all _ fun z => (fZ_pos z).le), integral_fZ, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  rw [integral_integral_swap hint2d]
  have hcongr : ∫ v, (∫ z : ℝ, Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) *
        (((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) : ℝ) : ℂ)) ∂ν =
      ∫ v, ((Real.exp (-(t ^ 2 / 2) * v) : ℝ) : ℂ) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hν_ae] with v hv
    rw [gaussian_charFun_integral hv t]
    congr 2; ring
  rw [hcongr]
  have hint_exp : Integrable (fun v : ℝ => Real.exp (-(t ^ 2 / 2) * v)) ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hν_ae] with v hv
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hv.le)
  exact Complex.ofRealCLM.integral_comp_comm hint_exp

-- Lemma 2(3): Existence and uniqueness of the normal variance mixing measure ρ on (0, ∞).
theorem exists_unique_mixing_measure_rho :
    ∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Iic 0) = 0 ∧
      ∀ z : ℝ, fZ z = ∫ v, (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) ∂ρ := by
  have hH0 : 0 < Hfunc 0 := Hfunc_pos le_rfl
  let f : ℝ → ℝ := fun u => (Hfunc 0)⁻¹ * Hfunc u
  have hf_cm : CompletelyMonotone f := completelyMonotone_Hfunc.const_mul (inv_nonneg.mpr hH0.le)
  have hf_cont : ContinuousOn f (Ici 0) := continuousOn_const.mul continuous_Hfunc_Ici
  have hf0 : f 0 = 1 := inv_mul_cancel₀ hH0.ne'
  have hfinf : Tendsto f atTop (𝓝 0) := by
    simpa [f] using tendsto_const_nhds.mul tendsto_Hfunc_atTop
  obtain ⟨μH, hμH_prob, hμH_supp, hμH_lap⟩ := bernstein_theorem_pos hf_cm hf_cont hf0 hfinf
  haveI : IsProbabilityMeasure μH := hμH_prob
  have hμH_ae : ∀ᵐ l ∂μH, 0 < l := by
    rw [ae_iff]; simpa [not_lt] using hμH_supp
  -- Define tilted measure μ₁ and pushforward ρ under l ↦ (2 * l)⁻¹.
  let w : ℝ → ℝ≥0∞ := fun l => ENNReal.ofReal (Hfunc 0 * Real.sqrt (π / l))
  have hw_meas : Measurable w :=
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (measurable_const.div measurable_id))).ennreal_ofReal
  let μ₁ : Measure ℝ := μH.withDensity w
  let inv2 : ℝ → ℝ := fun l => (2 * l)⁻¹
  have hinv2_meas : Measurable inv2 := (measurable_const.mul measurable_id).inv
  let ρ : Measure ℝ := μ₁.map inv2
  have hρ_supp : ρ (Iic 0) = 0 := by
    rw [Measure.map_apply hinv2_meas measurableSet_Iic]
    unfold μ₁
    rw [withDensity_apply _ (hinv2_meas measurableSet_Iic)]
    refine setLIntegral_measure_zero _ _ ?_
    refine measure_mono_null ?_ hμH_supp
    intro l hl
    simp only [Set.mem_preimage, Set.mem_Iic, inv2] at hl
    by_contra hpos
    have hlt : 0 < l := lt_of_not_ge hpos
    have : 0 < (2 * l)⁻¹ := by positivity
    linarith
  -- Prove SigmaFinite ρ via countable cover {v ≤ (n + 1) / 2}.
  have hρ_sfin : SigmaFinite ρ := by
    refine ⟨⟨{
      set := fun n : ℕ => Iic (((n + 1 : ℕ) : ℝ) / 2)
      set_mem := fun _ => trivial
      finite := fun n => ?_
      spanning := ?_
    }⟩⟩
    · rw [Measure.map_apply hinv2_meas measurableSet_Iic]
      unfold μ₁
      rw [withDensity_apply _ (hinv2_meas measurableSet_Iic)]
      -- On {inv2 l ≤ (n+1)/2} ∩ {l > 0}, l ≥ 1/(n+1), so w(l) ≤ ofReal (H(0) * √(π * (n+1))).
      have hbound : ∀ᵐ l ∂(μH.restrict (inv2 ⁻¹' Iic (((n + 1 : ℕ) : ℝ) / 2))),
          w l ≤ ENNReal.ofReal (Hfunc 0 * Real.sqrt (π * (n + 1 : ℝ))) := by
        filter_upwards [ae_restrict_of_ae hμH_ae,
          ae_restrict_mem (hinv2_meas measurableSet_Iic)] with l hl0 hle
        simp only [Set.mem_preimage, Set.mem_Iic, inv2] at hle
        have hlinv : 1 / (n + 1 : ℝ) ≤ l := by
          have h1 : (2 * l)⁻¹ ≤ (n + 1 : ℝ) / 2 := by exact_mod_cast hle
          have h2 : 1 ≤ ((n + 1 : ℝ) / 2) * (2 * l) := (inv_le_iff_one_le_mul₀ (by positivity)).mp h1
          rw [div_le_iff₀ (by positivity)]
          linarith
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hH0.le
        rw [div_le_iff₀ hl0]
        calc π = π * ((n + 1 : ℝ) * (1 / (n + 1 : ℝ))) := by
              field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]
          _ ≤ π * ((n + 1 : ℝ) * l) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlinv (by positivity))
                Real.pi_pos.le
          _ = π * (n + 1 : ℝ) * l := by ring
      calc ∫⁻ l in inv2 ⁻¹' Iic (((n + 1 : ℕ) : ℝ) / 2), w l ∂μH
          ≤ ∫⁻ _ in inv2 ⁻¹' Iic (((n + 1 : ℕ) : ℝ) / 2),
              ENNReal.ofReal (Hfunc 0 * Real.sqrt (π * (n + 1 : ℝ))) ∂μH :=
            lintegral_mono_ae hbound
        _ = ENNReal.ofReal (Hfunc 0 * Real.sqrt (π * (n + 1 : ℝ))) *
              μH (inv2 ⁻¹' Iic (((n + 1 : ℕ) : ℝ) / 2)) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μH _)
    · ext v
      simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * v)
      exact ⟨n, by push_cast; linarith⟩
  haveI : SigmaFinite ρ := hρ_sfin
  -- Compute lintegral of Gaussian kernel against ρ for every z : ℝ.
  have hgauss_lint : ∀ z : ℝ,
      ∫⁻ v, ENNReal.ofReal ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) ∂ρ =
      ENNReal.ofReal (fZ z) := by
    intro z
    have hmeas_g : Measurable (fun v : ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)))) :=
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.mul
        (Real.continuous_exp.measurable.comp (measurable_const.div
          (measurable_const.mul measurable_id)))).ennreal_ofReal
    rw [lintegral_map hmeas_g hinv2_meas]
    unfold μ₁
    have hcomp_meas : Measurable (fun l : ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * π * inv2 l))⁻¹ * Real.exp (-(z ^ 2) / (2 * inv2 l)))) :=
      hmeas_g.comp hinv2_meas
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hcomp_meas]
    have hcongr : ∫⁻ l, w l * ENNReal.ofReal ((Real.sqrt (2 * π * inv2 l))⁻¹ *
          Real.exp (-(z ^ 2) / (2 * inv2 l))) ∂μH =
        ∫⁻ l, ENNReal.ofReal (Hfunc 0 * Real.exp (-(z ^ 2) * l)) ∂μH := by
      refine lintegral_congr_ae ?_
      filter_upwards [hμH_ae] with l hl
      simp only [w, inv2]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h1 : 2 * π * (2 * l)⁻¹ = π / l := by field_simp [hl.ne']
      have h2 : -(z ^ 2) / (2 * (2 * l)⁻¹) = -(z ^ 2) * l := by field_simp [hl.ne']
      rw [h1, h2]
      have hne : Real.sqrt (π / l) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    change ∫⁻ l, w l * ENNReal.ofReal ((Real.sqrt (2 * π * inv2 l))⁻¹ *
          Real.exp (-(z ^ 2) / (2 * inv2 l))) ∂μH = ENNReal.ofReal (fZ z)
    rw [hcongr]
    have hint : Integrable (fun l : ℝ => Hfunc 0 * Real.exp (-(z ^ 2) * l)) μH := by
      refine Integrable.mono' (integrable_const (Hfunc 0))
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
      filter_upwards [hμH_ae] with l hl
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hH0 (Real.exp_pos _))]
      exact mul_le_of_le_one_right hH0.le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hl.le))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun l => (mul_pos hH0 (Real.exp_pos _)).le)]
    rw [integral_const_mul, ← hμH_lap (z ^ 2) (sq_nonneg z)]
    simp only [f, fZ]
    congr 1
    field_simp [hH0.ne']
  -- Deduce ρ(univ) = 1 via Tonelli.
  have hρ_prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    have hρ_ae : ∀ᵐ v ∂ρ, 0 < v := by rw [ae_iff]; simpa [not_lt] using hρ_supp
    have hmeas_2d : Measurable (Function.uncurry fun z v : ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)))) :=
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)).inv.mul
        (Real.continuous_exp.measurable.comp (((measurable_fst.pow_const 2).neg).div
          (measurable_const.mul measurable_snd)))).ennreal_ofReal
    have hton := lintegral_lintegral_swap (μ := volume) (ν := ρ) hmeas_2d.aemeasurable
    have hlhs : ∫⁻ z, ∫⁻ v,
        ENNReal.ofReal ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) ∂ρ = 1 := by
      simp_rw [hgauss_lint]
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_fZ
        (ae_of_all _ fun z => (fZ_pos z).le), integral_fZ, ENNReal.ofReal_one]
    have hrhs : ∫⁻ v, ∫⁻ z,
        ENNReal.ofReal ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) ∂volume ∂ρ =
        ρ univ := by
      calc ∫⁻ v, ∫⁻ z,
            ENNReal.ofReal ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) ∂volume ∂ρ
          = ∫⁻ v, (1 : ℝ≥0∞) ∂ρ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hρ_ae] with v hv
            have hint : Integrable (fun z : ℝ =>
                (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) volume := by
              have h1 := (integrable_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)).const_mul
                (Real.sqrt (2 * π * v))⁻¹
              refine h1.congr (ae_of_all _ fun z => ?_)
              dsimp only
              congr 2; ring
            rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => by positivity)]
            rw [gaussian_density_integral hv, ENNReal.ofReal_one]
        _ = ρ univ := by rw [lintegral_const, one_mul]
    rw [← hrhs, ← hton, hlhs]
  haveI : IsProbabilityMeasure ρ := hρ_prob
  -- Convert lintegral equality to Bochner integral equality for fZ z.
  have hrep : ∀ z : ℝ,
      fZ z = ∫ v, (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) ∂ρ := by
    intro z
    have hmeas_g : Measurable (fun v : ℝ =>
        (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) :=
      (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.mul
        (Real.continuous_exp.measurable.comp (measurable_const.div
          (measurable_const.mul measurable_id)))
    have hfin : ∫⁻ v, ‖(Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))‖ₑ ∂ρ < ⊤ := by
      have heq : ∫⁻ v, ‖(Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))‖ₑ ∂ρ =
          ENNReal.ofReal (fZ z) := by
        rw [← hgauss_lint z]
        refine lintegral_congr fun v => ?_
        rw [Real.enorm_eq_ofReal (by positivity)]
      rw [heq]; exact ENNReal.ofReal_lt_top
    have hint : Integrable (fun v : ℝ =>
        (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) ρ :=
      ⟨hmeas_g.aestronglyMeasurable, hfin⟩
    have hnn : 0 ≤ ∫ v, (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) ∂ρ :=
      integral_nonneg fun v => by positivity
    rw [← ENNReal.ofReal_eq_ofReal_iff (fZ_pos z).le hnn,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v => by positivity),
      hgauss_lint z]
  -- Prove uniqueness via Laplace transform uniqueness.
  refine ⟨ρ, ⟨hρ_prob, hρ_supp, hrep⟩, ?_⟩
  rintro ρ' ⟨hρ'_prob, hρ'_supp, hρ'_rep⟩
  haveI : IsProbabilityMeasure ρ' := hρ'_prob
  refine measure_eq_of_laplace_eq
    (measure_mono_null Iio_subset_Iic_self hρ'_supp)
    (measure_mono_null Iio_subset_Iic_self hρ_supp) ?_
  intro s hs
  have h1 := charFun_muZ_eq_of_gaussian_mix ρ' hρ'_supp hρ'_rep (Real.sqrt (2 * s))
  have h2 := charFun_muZ_eq_of_gaussian_mix ρ hρ_supp hrep (Real.sqrt (2 * s))
  have h3 : ((∫ v, Real.exp (-(Real.sqrt (2 * s) ^ 2 / 2) * v) ∂ρ' : ℝ) : ℂ) =
      ((∫ v, Real.exp (-(Real.sqrt (2 * s) ^ 2 / 2) * v) ∂ρ : ℝ) : ℂ) := h1.symm.trans h2
  have h4 := Complex.ofReal_injective h3
  have hsq : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
  simp only [hsq] at h4
  convert h4 using 2 <;> (ext v; congr 1; ring)

-- Pick the canonical mixing measure ρ and record its properties.
noncomputable def rhoMix : Measure ℝ :=
  Classical.choose exists_unique_mixing_measure_rho

instance isProbabilityMeasure_rhoMix : IsProbabilityMeasure rhoMix :=
  (Classical.choose_spec exists_unique_mixing_measure_rho).1.1

lemma rhoMix_Iic_zero : rhoMix (Iic 0) = 0 :=
  (Classical.choose_spec exists_unique_mixing_measure_rho).1.2.1

lemma fZ_eq_gaussian_mix (z : ℝ) :
    fZ z = ∫ v, (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) ∂rhoMix :=
  (Classical.choose_spec exists_unique_mixing_measure_rho).1.2.2 z

noncomputable def laplaceV (s : ℝ) : ℝ :=
  ∫ v, Real.exp (-s * v) ∂rhoMix

lemma laplaceV_pos {s : ℝ} (hs : 0 ≤ s) : 0 < laplaceV s := by
  have hsupp : ∀ᵐ v ∂rhoMix, 0 < v := by rw [ae_iff]; simpa [not_lt] using rhoMix_Iic_zero
  have hint : Integrable (fun v : ℝ => Real.exp (-s * v)) rhoMix := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hsupp] with v hv
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.le)
  unfold laplaceV
  have h0 : 0 ≤ ∫ v, Real.exp (-s * v) ∂rhoMix := integral_nonneg fun v => (Real.exp_pos _).le
  rcases eq_or_lt_of_le h0 with heq | hpos
  · exfalso
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun v => (Real.exp_pos _).le) hint).mp heq.symm
    have hcontra : ∀ᵐ v ∂rhoMix, False := by
      filter_upwards [hae0] with v hv
      exact (Real.exp_pos (-s * v)).ne' hv
    have huniv : rhoMix univ = 0 := by
      rw [ae_iff] at hcontra
      simp at hcontra
    exact absurd huniv (by simp)
  · exact hpos

theorem charFun_muZ_eq_laplaceV (t : ℝ) :
    charFun muZ t = ((laplaceV (t ^ 2 / 2) : ℝ) : ℂ) :=
  charFun_muZ_eq_of_gaussian_mix rhoMix rhoMix_Iic_zero fZ_eq_gaussian_mix t

-- First moment of √V under rhoMix equals √(π / 2) * 4 * (√2 - 1).
lemma integrable_sqrt_rhoMix_and_eq :
    Integrable (fun v : ℝ => Real.sqrt v) rhoMix ∧
      Real.sqrt (2 / π) * ∫ v, Real.sqrt v ∂rhoMix = 4 * (Real.sqrt 2 - 1) := by
  have hsupp : ∀ᵐ v ∂rhoMix, 0 < v := by rw [ae_iff]; simpa [not_lt] using rhoMix_Iic_zero
  have hmeas_2d : Measurable (Function.uncurry fun z v : ℝ =>
      ENNReal.ofReal (|z| * ((Real.sqrt (2 * π * v))⁻¹ *
        Real.exp (-(z ^ 2) / (2 * v))))) :=
    ((continuous_abs.measurable.comp measurable_fst).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)).inv.mul
        (Real.continuous_exp.measurable.comp (((measurable_fst.pow_const 2).neg).div
          (measurable_const.mul measurable_snd))))).ennreal_ofReal
  have hton := lintegral_lintegral_swap (μ := volume) (ν := rhoMix) hmeas_2d.aemeasurable
  have hlhs : ∫⁻ z, ∫⁻ v,
      ENNReal.ofReal (|z| * ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)))) ∂rhoMix =
      ENNReal.ofReal (4 * (Real.sqrt 2 - 1)) := by
    have hinner : ∀ z : ℝ,
        ∫⁻ v, ENNReal.ofReal (|z| * ((Real.sqrt (2 * π * v))⁻¹ *
          Real.exp (-(z ^ 2) / (2 * v)))) ∂rhoMix = ENNReal.ofReal (|z| * fZ z) := by
      intro z
      simp_rw [ENNReal.ofReal_mul (abs_nonneg z)]
      rw [lintegral_const_mul _ (by fun_prop)]
      have hnn_int : Integrable (fun v : ℝ =>
          (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v))) rhoMix := by
        by_contra hnot
        have h0 := integral_undef hnot
        have hfz := fZ_eq_gaussian_mix z
        rw [h0] at hfz
        linarith [fZ_pos z]
      rw [← ofReal_integral_eq_lintegral_ofReal hnn_int
        (ae_of_all _ fun v => by positivity), ← fZ_eq_gaussian_mix z]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_abs_mul_fZ
      (ae_of_all _ fun z => mul_nonneg (abs_nonneg z) (fZ_pos z).le), integral_abs_mul_fZ]
  have hrhs : ∫⁻ v, ∫⁻ z,
      ENNReal.ofReal (|z| * ((Real.sqrt (2 * π * v))⁻¹ *
        Real.exp (-(z ^ 2) / (2 * v)))) ∂volume ∂rhoMix =
      ENNReal.ofReal (Real.sqrt (2 / π)) * ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂rhoMix := by
    have hinner : ∀ᵐ v ∂rhoMix,
        ∫⁻ z, ENNReal.ofReal (|z| * ((Real.sqrt (2 * π * v))⁻¹ *
          Real.exp (-(z ^ 2) / (2 * v)))) ∂volume =
        ENNReal.ofReal (Real.sqrt (2 / π)) * ENNReal.ofReal (Real.sqrt v) := by
      filter_upwards [hsupp] with v hv
      have hint : Integrable (fun z : ℝ =>
          |z| * ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)))) volume := by
        have h1 := (integrable_mul_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)).abs.const_mul
          (Real.sqrt (2 * π * v))⁻¹
        refine h1.congr (ae_of_all _ fun z => ?_)
        dsimp only
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have : -(2 * v)⁻¹ * z ^ 2 = -(z ^ 2) / (2 * v) := by ring
        rw [this]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun z => mul_nonneg (abs_nonneg z) (by positivity)),
        gaussian_abs_moment hv, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← Real.sqrt_mul (by positivity)]
      congr 2; ring
    rw [lintegral_congr_ae hinner, lintegral_const_mul _ (by fun_prop)]
  have heq_lint : ENNReal.ofReal (Real.sqrt (2 / π)) *
      ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂rhoMix = ENNReal.ofReal (4 * (Real.sqrt 2 - 1)) := by
    rw [← hrhs, ← hton, hlhs]
  have hfin : ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂rhoMix < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top] at heq_lint
    · exact ENNReal.ofReal_ne_top heq_lint.symm
    · exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  have hint_sq : Integrable (fun v : ℝ => Real.sqrt v) rhoMix := by
    refine ⟨Real.continuous_sqrt.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    convert hfin using 1
    refine lintegral_congr fun v => ?_
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg v)]
  refine ⟨hint_sq, ?_⟩
  have hnn1 : 0 ≤ Real.sqrt (2 / π) * ∫ v, Real.sqrt v ∂rhoMix :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun v => Real.sqrt_nonneg v)
  have hnn2 : 0 ≤ 4 * (Real.sqrt 2 - 1) := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [← ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun v => Real.sqrt_nonneg v)]
  exact heq_lint

end FrontierRL.TsallisFTPL344

end Stage1_Model_Density

-- =============================================================================
-- Stage 2A: Branch-Cut Analytic Continuation phiZ on the Closed Right Half-Plane
-- =============================================================================
section Stage2A_BranchCut

open scoped Topology ENNReal BigOperators Real ComplexConjugate
open MeasureTheory Filter Set Complex

namespace FrontierRL.TsallisFTPL344

-- ============================================================================
-- Section 1: Principal Complex Square Root Helpers
-- ============================================================================

lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, ← Complex.cpow_add _ _ hw]
  norm_num

lemma norm_cpow_ofReal {w : ℂ} (hw : w ≠ 0) (r : ℝ) : ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

lemma norm_cpow_half (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_ofReal hw, Real.sqrt_eq_rpow]

lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  have hnn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.le
  refine lt_of_le_of_ne hnn ?_
  intro h0
  have him0 := (Complex.arg_eq_zero_iff.mp h0.symm).2
  linarith

lemma arg_mem_Ioo_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))

lemma continuousAt_cpow_const_of_slitPlane {w : ℂ} (hw : w ∈ slitPlane) (p : ℂ) :
    ContinuousAt (fun z : ℂ => z ^ p) w :=
  (Complex.hasStrictDerivAt_cpow_const (c := p) hw).continuousAt

lemma hasDerivAt_comp_real_complex {g : ℂ → ℂ} {h : ℝ → ℂ} {g' h' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' (h x)) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun t : ℝ => g (h t)) (g' * h') x := by
  have h1 : HasFDerivAt g ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g').restrictScalars ℝ) (h x) :=
    hg.hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp_hasDerivAt x hh
  simpa [Function.comp_def, mul_comm] using h2

lemma tendsto_complex_of_re_im {α : Type*} {l : Filter α} {f : α → ℂ} {z : ℂ}
    (hre : Tendsto (fun a => (f a).re) l (𝓝 z.re))
    (him : Tendsto (fun a => (f a).im) l (𝓝 z.im)) :
    Tendsto f l (𝓝 z) := by
  have h1 : Tendsto (fun a => ((f a).re : ℂ) + ((f a).im : ℂ) * I) l
      (𝓝 ((z.re : ℂ) + (z.im : ℂ) * I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul tendsto_const_nhds)
  simpa [Complex.re_add_im] using h1

lemma integral_Ioi_zero_of_hasDerivAt_of_tendsto {f f' : ℝ → ℂ} {a b : ℂ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f' (Ioi 0))
    (hint : IntegrableOn f' (Ioi 0) volume)
    (h0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hinf : Tendsto f atTop (𝓝 b)) :
    ∫ x in Ioi (0 : ℝ), f' x = b - a := by
  have hsub : ∀ (ε R : ℝ), 0 < ε → ε ≤ R → ∫ x in ε..R, f' x = f R - f ε := by
    intro ε R hε hεR
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hderiv x (lt_of_lt_of_le hε (by rw [uIcc_of_le hεR] at hx; exact hx.1)))
      ((hcont.mono fun x hx => lt_of_lt_of_le hε (by rw [uIcc_of_le hεR] at hx; exact hx.1)).intervalIntegrable)
  -- Fix ε > 0, let R → ∞ to get ∫_{Ioi ε} f' = b - f ε.
  have hε_eq : ∀ ε : ℝ, 0 < ε → ∫ x in Ioi ε, f' x = b - f ε := by
    intro ε hε
    have hl1 : Tendsto (fun R : ℝ => ∫ x in ε..R, f' x) atTop (𝓝 (∫ x in Ioi ε, f' x)) :=
      intervalIntegral_tendsto_integral_Ioi ε (hint.mono_set (Set.Ioi_subset_Ioi hε.le)) tendsto_id
    have hl2 : Tendsto (fun R : ℝ => ∫ x in ε..R, f' x) atTop (𝓝 (b - f ε)) := by
      refine (hinf.sub tendsto_const_nhds).congr' ?_
      filter_upwards [eventually_ge_atTop ε] with R hR
      exact (hsub ε R hε hR).symm
    exact tendsto_nhds_unique hl1 hl2
  -- Let ε → 0+ in hε_eq using DCT on indicator of Ioi ε.
  have hlim_int : Tendsto (fun ε : ℝ => ∫ x in Ioi ε, f' x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Ioi (0 : ℝ), f' x)) := by
    have hrew : ∀ ε : ℝ, 0 < ε →
        ∫ x in Ioi ε, f' x = ∫ x in Ioi (0 : ℝ), (Ioi ε).indicator f' x := by
      intro ε hε
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hε.le)]
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun ε x => (Ioi ε).indicator f' x) (fun x => ‖f' x‖) ?_ ?_ hint.norm ?_).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact hint.aestronglyMeasurable.indicator measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards with x
      exact norm_indicator_le_norm_self f' x
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx0] with ε hε
      simp [Set.indicator, hε.2]
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hrew ε (mem_Ioi.mp hε)).symm
  have hlim_rhs : Tendsto (fun ε : ℝ => ∫ x in Ioi ε, f' x) (𝓝[>] (0 : ℝ)) (𝓝 (b - a)) := by
    refine (tendsto_const_nhds.sub h0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hε_eq ε (mem_Ioi.mp hε)).symm
  exact tendsto_nhds_unique hlim_int hlim_rhs

lemma integral_Ioi_zero_of_hasDerivAt_of_tendsto_real {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f' (Ioi 0))
    (hint : IntegrableOn f' (Ioi 0) volume)
    (h0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hinf : Tendsto f atTop (𝓝 b)) :
    ∫ x in Ioi (0 : ℝ), f' x = b - a := by
  have hC := integral_Ioi_zero_of_hasDerivAt_of_tendsto
    (f := fun x => (f x : ℂ)) (f' := fun x => (f' x : ℂ)) (a := (a : ℂ)) (b := (b : ℂ))
    (fun x hx => (hderiv x hx).ofReal_comp)
    (Complex.continuous_ofReal.comp_continuousOn hcont)
    (Complex.ofRealCLM.integrable_comp hint)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hinf)
  change ∫ x in Ioi (0 : ℝ), Complex.ofRealCLM (f' x) = (b : ℂ) - (a : ℂ) at hC
  rw [Complex.ofRealCLM.integral_comp_comm hint] at hC
  exact Complex.ofReal_injective (by simpa using hC)

lemma cpow_half_re_pos_of_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) :
    0 < (w ^ (1 / 2 : ℂ)).re := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
  have hre : ((Complex.log w * (1 / 2 : ℂ))).im = w.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  rw [hre]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have harg := Complex.arg_mem_Ioc w
  have hne_pi : w.arg ≠ Real.pi := by
    intro hpi
    have him : w.im = 0 := Complex.arg_eq_pi_iff.mp hpi |>.2
    have hre_neg : w.re < 0 := Complex.arg_eq_pi_iff.mp hpi |>.1
    rcases hw with hpos | him_ne
    · linarith
    · exact him_ne him
  have hlt : w.arg < Real.pi := lt_of_le_of_ne harg.2 hne_pi
  constructor <;> linarith [harg.1]

lemma cpow_half_re_im_formula {w : ℂ} (hw : w ≠ 0) :
    (w ^ (1 / 2 : ℂ)).re = Real.sqrt ‖w‖ * Real.cos (w.arg / 2) ∧
    (w ^ (1 / 2 : ℂ)).im = Real.sqrt ‖w‖ * Real.sin (w.arg / 2) := by
  have h1 : w ^ (1 / 2 : ℂ) = Complex.exp (Complex.log w * (1 / 2 : ℂ)) :=
    Complex.cpow_def_of_ne_zero hw (1 / 2 : ℂ)
  have hre : (Complex.log w * (1 / 2 : ℂ)).re = Real.log ‖w‖ / 2 := by
    simp [Complex.mul_re, Complex.log_re]; ring
  have him : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  have hexp : Real.exp (Real.log ‖w‖ / 2) = Real.sqrt ‖w‖ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
    congr 1; ring
  constructor
  · rw [h1, Complex.exp_re, hre, him, hexp]
  · rw [h1, Complex.exp_im, hre, him, hexp]

lemma cpow_half_conj {w : ℂ} (hw : w ∈ slitPlane) :
    (conj w) ^ (1 / 2 : ℂ) = conj (w ^ (1 / 2 : ℂ)) := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hcw : conj w ∈ slitPlane := by
    rcases hw with h | h
    · left; simpa using h
    · right; simpa using h
  have hcw0 : conj w ≠ 0 := slitPlane_ne_zero hcw
  have harg : (conj w).arg = -w.arg := by
    refine Complex.arg_conj _ |>.trans ?_
    have hne : w.arg ≠ Real.pi := by
      intro hpi
      rcases hw with hpos | him
      · linarith [(Complex.arg_eq_pi_iff.mp hpi).1]
      · exact him (Complex.arg_eq_pi_iff.mp hpi).2
    simp [hne]
  obtain ⟨hr1, hi1⟩ := cpow_half_re_im_formula hcw0
  obtain ⟨hr2, hi2⟩ := cpow_half_re_im_formula hw0
  apply Complex.ext
  · rw [Complex.conj_re, hr1, hr2, harg, neg_div, Real.cos_neg, Complex.norm_conj]
  · rw [Complex.conj_im, hi1, hi2, harg, neg_div, Real.sin_neg, Complex.norm_conj]; ring

lemma cpow_conj {w : ℂ} (hw : w ∈ slitPlane) (r : ℝ) :
    (conj w) ^ (r : ℂ) = conj (w ^ (r : ℂ)) := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have hcw : conj w ∈ slitPlane := by
    rcases hw with h | h
    · left; simpa using h
    · right; simpa using h
  have hcw0 : conj w ≠ 0 := slitPlane_ne_zero hcw
  have harg : (conj w).arg = -w.arg := by
    refine (Complex.arg_conj _).trans ?_
    have hne : w.arg ≠ Real.pi := by
      intro hpi
      rcases hw with hpos | him
      · linarith [(Complex.arg_eq_pi_iff.mp hpi).1]
      · exact him (Complex.arg_eq_pi_iff.mp hpi).2
    simp [hne]
  rw [Complex.cpow_def_of_ne_zero hcw0, Complex.cpow_def_of_ne_zero hw0, ← Complex.exp_conj]
  congr 1
  apply Complex.ext
  · simp [Complex.log_re, Complex.log_im]
  · simp [Complex.log_re, Complex.log_im, harg]

lemma cpow_half_ofReal_pos {x : ℝ} (hx : 0 ≤ x) :
    ((x : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hx,
    Real.sqrt_eq_rpow]

lemma norm_add_ge_of_re_pos {c : ℝ} (hc : 0 ≤ c) {w : ℂ} (hw : 0 ≤ w.re) :
    Real.sqrt (c ^ 2 + ‖w‖ ^ 2) ≤ ‖(c : ℂ) + w‖ := by
  have h1 : ‖(c : ℂ) + w‖ ^ 2 = (c + w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  calc Real.sqrt (c ^ 2 + ‖w‖ ^ 2)
      ≤ Real.sqrt (‖(c : ℂ) + w‖ ^ 2) := Real.sqrt_le_sqrt (by rw [h1, h2]; nlinarith)
    _ = ‖(c : ℂ) + w‖ := Real.sqrt_sq (norm_nonneg _)

-- ============================================================================
-- Section 2: Holomorphic Integrand F(z) on Doubly Slit Plane Ω
-- ============================================================================

noncomputable def gC (z : ℂ) : ℂ :=
  (1 - I * z) ^ (1 / 2 : ℂ) * (1 + I * z) ^ (1 / 2 : ℂ)

noncomputable def FC (z : ℂ) : ℂ :=
  2 / (gC z * (1 + gC z) ^ (3 / 2 : ℂ) * (3 + gC z) ^ (1 / 2 : ℂ))

def slitOmega : Set ℂ :=
  {z : ℂ | (1 - I * z) ∈ slitPlane ∧ (1 + I * z) ∈ slitPlane}

lemma mem_slitOmega_iff (z : ℂ) :
    z ∈ slitOmega ↔ (0 < 1 + z.im ∨ z.re ≠ 0) ∧ (0 < 1 - z.im ∨ z.re ≠ 0) := by
  simp only [slitOmega, mem_setOf_eq, mem_slitPlane_iff, sub_re, add_re, one_re, mul_re, I_re,
    I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add, sub_im, add_im, one_im,
    mul_im, zero_add, neg_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.imp (fun h => by linarith) id⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.imp (fun h => by linarith) id⟩

lemma isOpen_slitOmega : IsOpen slitOmega := by
  have h1 : Continuous (fun z : ℂ => 1 - I * z) := by fun_prop
  have h2 : Continuous (fun z : ℂ => 1 + I * z) := by fun_prop
  exact (Complex.isOpen_slitPlane.preimage h1).inter (Complex.isOpen_slitPlane.preimage h2)

lemma gC_re_pos_of_mem_slitOmega_upper {z : ℂ} (hz : z ∈ slitOmega) (hy : 0 ≤ z.im) :
    0 < (gC z).re := by
  have h1 : (1 - I * z) ∈ slitPlane := hz.1
  have h2 : (1 + I * z) ∈ slitPlane := hz.2
  have h10 : 1 - I * z ≠ 0 := slitPlane_ne_zero h1
  have h20 : 1 + I * z ≠ 0 := slitPlane_ne_zero h2
  obtain ⟨hr1, hi1⟩ := cpow_half_re_im_formula h10
  obtain ⟨hr2, hi2⟩ := cpow_half_re_im_formula h20
  have hre : (gC z).re =
      Real.sqrt ‖1 - I * z‖ * Real.sqrt ‖1 + I * z‖ *
        Real.cos ((1 - I * z).arg / 2 + (1 + I * z).arg / 2) := by
    simp only [gC, Complex.mul_re, hr1, hi1, hr2, hi2, Real.cos_add]
    ring
  rw [hre]
  refine mul_pos (mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr h10))
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr h20))) (Real.cos_pos_of_mem_Ioo ?_)
  have h1_re : 0 < (1 - I * z).re := by simp; linarith
  have h1_im : (1 - I * z).im = -z.re := by simp
  have h2_im : (1 + I * z).im = z.re := by simp
  rcases lt_trichotomy z.re 0 with hx | hx | hx
  · -- x < 0: arg(1-iz) ∈ (0, π/2), arg(1+iz) ∈ (-π, 0)
    have ha1_pos : 0 < (1 - I * z).arg := arg_pos_of_im_pos (by rw [h1_im]; linarith)
    have ha1_lt : (1 - I * z).arg < Real.pi / 2 := (arg_mem_Ioo_of_re_pos h1_re).2
    have ha2_neg : (1 + I * z).arg < 0 :=
      Complex.arg_neg_iff.mpr (by rw [h2_im]; linarith)
    have ha2_gt : -Real.pi < (1 + I * z).arg := (Complex.arg_mem_Ioc _).1
    constructor <;> linarith
  · -- x = 0: z = i y with 0 ≤ y < 1, both args = 0
    have h2_re : 0 < (1 + I * z).re := by
      rcases h2 with h | h
      · exact h
      · exfalso; exact h (by simp [hx])
    have ha1 : (1 - I * z).arg = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨h1_re.le, by simp [hx]⟩
    have ha2 : (1 + I * z).arg = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨h2_re.le, by simp [hx]⟩
    rw [ha1, ha2]
    constructor <;> linarith [Real.pi_pos]
  · -- x > 0: arg(1-iz) ∈ (-π/2, 0), arg(1+iz) ∈ (0, π)
    have ha1_gt : -(Real.pi / 2) < (1 - I * z).arg := (arg_mem_Ioo_of_re_pos h1_re).1
    have ha1_neg : (1 - I * z).arg < 0 :=
      Complex.arg_neg_iff.mpr (by rw [h1_im]; linarith)
    have ha2_pos : 0 < (1 + I * z).arg := arg_pos_of_im_pos (by rw [h2_im]; linarith)
    have ha2_lt : (1 + I * z).arg < Real.pi := by
      have hle := (Complex.arg_mem_Ioc (1 + I * z)).2
      refine lt_of_le_of_ne hle ?_
      intro hpi
      have him0 := (Complex.arg_eq_pi_iff.mp hpi).2
      rw [h2_im] at him0; linarith
    constructor <;> linarith

lemma differentiableAt_FC_of_mem_slitOmega_upper {z : ℂ} (hz : z ∈ slitOmega) (hy : 0 ≤ z.im) :
    DifferentiableAt ℂ FC z := by
  have hg_diff : DifferentiableAt ℂ gC z := by
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => (1 - I * w) ^ (1 / 2 : ℂ)) z :=
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 1 - I * w) z).cpow_const hz.1
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => (1 + I * w) ^ (1 / 2 : ℂ)) z :=
      (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 1 + I * w) z).cpow_const hz.2
    exact hd1.mul hd2
  have hgre : 0 < (gC z).re := gC_re_pos_of_mem_slitOmega_upper hz hy
  have hg_ne : gC z ≠ 0 := fun h => by rw [h] at hgre; simp at hgre
  have h1g : (1 + gC z) ∈ slitPlane := Or.inl (by simp; linarith)
  have h3g : (3 + gC z) ∈ slitPlane := Or.inl (by simp; linarith)
  have hd1g : DifferentiableAt ℂ (fun w => (1 + gC w) ^ (3 / 2 : ℂ)) z :=
    (differentiableAt_const (1 : ℂ) |>.add hg_diff).cpow_const h1g
  have hd3g : DifferentiableAt ℂ (fun w => (3 + gC w) ^ (1 / 2 : ℂ)) z :=
    (differentiableAt_const (3 : ℂ) |>.add hg_diff).cpow_const h3g
  have hden_ne : gC z * (1 + gC z) ^ (3 / 2 : ℂ) * (3 + gC z) ^ (1 / 2 : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hg_ne ?_) ?_
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h1g))
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h3g))
  exact (differentiableAt_const (2 : ℂ)).div ((hg_diff.mul hd1g).mul hd3g) hden_ne

lemma FC_ofReal (x : ℝ) : FC (x : ℂ) = (fZ x : ℂ) := by
  have hx_mem : (x : ℂ) ∈ slitOmega := by
    rw [mem_slitOmega_iff]; simp
  have h1 : 1 - I * (x : ℂ) = conj (1 + I * (x : ℂ)) := by
    apply Complex.ext <;> simp
  have h2 : (1 + I * (x : ℂ)) ∈ slitPlane := hx_mem.2
  have hg_eq : gC (x : ℂ) = ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) := by
    unfold gC
    rw [h1, cpow_half_conj h2, Complex.conj_mul']
    have hnorm : ‖(1 + I * (x : ℂ)) ^ (1 / 2 : ℂ)‖ ^ 2 = Real.sqrt (1 + x ^ 2) := by
      rw [norm_cpow_half, Real.sq_sqrt (norm_nonneg _)]
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    rw [← Complex.ofReal_pow, hnorm]
  unfold FC fZ Hfunc
  rw [hg_eq]
  have h1r : (1 : ℂ) + ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) =
      (((1 + Real.sqrt (1 + x ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
  have h3r : (3 : ℂ) + ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) =
      (((3 + Real.sqrt (1 + x ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
  have hr : 0 ≤ Real.sqrt (1 + x ^ 2) := Real.sqrt_nonneg _
  rw [h1r, h3r,
    show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by linarith), ← Complex.ofReal_cpow (by linarith)]
  push_cast; rfl

-- Norm estimates for FC on the upper half-plane slit along [i, i∞).
lemma norm_gC (z : ℂ) : ‖gC z‖ = Real.sqrt (‖1 - I * z‖ * ‖1 + I * z‖) := by
  unfold gC
  rw [norm_mul, norm_cpow_half, norm_cpow_half, ← Real.sqrt_mul (norm_nonneg _)]

lemma norm_FC_le_of_re_pos {z : ℂ} (hz : z ∈ slitOmega) (hy : 0 ≤ z.im) :
    ‖FC z‖ ≤ 2 / (‖gC z‖ * (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) * (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ)) := by
  have hgre : 0 < (gC z).re := gC_re_pos_of_mem_slitOmega_upper hz hy
  have hg_pos : 0 < ‖gC z‖ := norm_pos_iff.mpr (fun h => by rw [h] at hgre; simp at hgre)
  have h1g_ne : (1 : ℂ) + gC z ≠ 0 := slitPlane_ne_zero (Or.inl (by simp; linarith))
  have h3g_ne : (3 : ℂ) + gC z ≠ 0 := slitPlane_ne_zero (Or.inl (by simp; linarith))
  have h1_ge : Real.sqrt (1 + ‖gC z‖ ^ 2) ≤ ‖(1 : ℂ) + gC z‖ := by
    simpa using norm_add_ge_of_re_pos (c := 1) zero_le_one hgre.le
  have h3_ge : Real.sqrt (9 + ‖gC z‖ ^ 2) ≤ ‖(3 : ℂ) + gC z‖ := by
    simpa [show (3 : ℝ) ^ 2 = 9 by norm_num] using
      norm_add_ge_of_re_pos (c := 3) (by norm_num) hgre.le
  have h1p : (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) ≤ ‖(1 + gC z) ^ (3 / 2 : ℂ)‖ := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_ofReal h1g_ne]
    calc (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ)
        = (Real.sqrt (1 + ‖gC z‖ ^ 2)) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ ‖(1 : ℂ) + gC z‖ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) h1_ge (by norm_num)
  have h3p : (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) ≤ ‖(3 + gC z) ^ (1 / 2 : ℂ)‖ := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_ofReal h3g_ne]
    calc (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ)
        = (Real.sqrt (9 + ‖gC z‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ ‖(3 : ℂ) + gC z‖ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) h3_ge (by norm_num)
  unfold FC
  rw [norm_div, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  have h1 := mul_le_mul_of_nonneg_left h1p hg_pos.le
  exact mul_le_mul h1 h3p (by positivity) (mul_nonneg hg_pos.le (norm_nonneg _))

lemma norm_FC_le_inv_cube {z : ℂ} (hz : z ∈ slitOmega) (hy : 0 ≤ z.im) (hR : 2 ≤ ‖z‖) :
    ‖FC z‖ ≤ 16 / ‖z‖ ^ 3 := by
  have hg2 : (3 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ‖gC z‖ ^ 2 := by
    rw [norm_gC, Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← norm_mul]
    have hid : (1 - I * z) * (1 + I * z) = 1 + z ^ 2 := by
      linear_combination -(z ^ 2) * Complex.I_sq
    rw [hid]
    have htri : ‖z ^ 2‖ - ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) + z ^ 2‖ := by
      have := norm_sub_norm_le (z ^ 2) (-1 : ℂ)
      simpa [add_comm, sub_neg_eq_add] using this
    rw [norm_pow, norm_one] at htri
    nlinarith
  have hg_ge : (1 / 2 : ℝ) * ‖z‖ ≤ ‖gC z‖ := by
    have h1 : ((1 / 2 : ℝ) * ‖z‖) ^ 2 ≤ ‖gC z‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg z, norm_nonneg (gC z)]
  have hg_pos : 0 < ‖gC z‖ := by linarith
  have hbase := norm_FC_le_of_re_pos hz hy
  refine hbase.trans ?_
  have h1 : ‖gC z‖ ^ (3 / 2 : ℝ) ≤ (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) := by
    calc ‖gC z‖ ^ (3 / 2 : ℝ) = (‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) := by
          rw [show ‖gC z‖ ^ 2 = ‖gC z‖ ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_mul (norm_nonneg _)]; norm_num
      _ ≤ (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)
  have h3 : ‖gC z‖ ^ (1 / 2 : ℝ) ≤ (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) := by
    calc ‖gC z‖ ^ (1 / 2 : ℝ) = (‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) := by
          rw [show ‖gC z‖ ^ 2 = ‖gC z‖ ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_mul (norm_nonneg _)]; norm_num
      _ ≤ (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)
  have hcube : ‖gC z‖ ^ 3 ≤
      ‖gC z‖ * (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) * (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) := by
    have hmul : ‖gC z‖ * ‖gC z‖ ^ (3 / 2 : ℝ) * ‖gC z‖ ^ (1 / 2 : ℝ) = ‖gC z‖ ^ 3 := by
      rw [mul_assoc, ← Real.rpow_add hg_pos]; norm_num; ring
    rw [← hmul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hg_pos.le) h3 (by positivity)
      (mul_nonneg hg_pos.le (by positivity))
  have h8 : (1 / 8 : ℝ) * ‖z‖ ^ 3 ≤ ‖gC z‖ ^ 3 := by
    have : ((1 / 2 : ℝ) * ‖z‖) ^ 3 ≤ ‖gC z‖ ^ 3 :=
      pow_le_pow_left₀ (by positivity) hg_ge 3
    linarith
  calc 2 / (‖gC z‖ * (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) * (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ))
      ≤ 2 / ((1 / 8 : ℝ) * ‖z‖ ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (h8.trans hcube)
    _ = 16 / ‖z‖ ^ 3 := by ring

lemma norm_FC_le_inv_sqrt {z : ℂ} (hz : z ∈ slitOmega) (hy : 0 ≤ z.im) (hne : z.im ≠ 1) :
    ‖FC z‖ ≤ 2 / Real.sqrt |1 - z.im| := by
  have h1_ge : 1 ≤ ‖1 - I * z‖ := by
    have hre : (1 - I * z).re = 1 + z.im := by simp
    calc (1 : ℝ) ≤ |1 + z.im| := by rw [abs_of_nonneg (by linarith)]; linarith
      _ = |(1 - I * z).re| := by rw [hre]
      _ ≤ ‖1 - I * z‖ := Complex.abs_re_le_norm _
  have h2_ge : |1 - z.im| ≤ ‖1 + I * z‖ := by
    have hre : (1 + I * z).re = 1 - z.im := by simp [sub_eq_add_neg]
    rw [← hre]; exact Complex.abs_re_le_norm _
  have hg_ge : Real.sqrt |1 - z.im| ≤ ‖gC z‖ := by
    rw [norm_gC]
    refine Real.sqrt_le_sqrt ?_
    calc |1 - z.im| = 1 * |1 - z.im| := (one_mul _).symm
      _ ≤ ‖1 - I * z‖ * ‖1 + I * z‖ :=
          mul_le_mul h1_ge h2_ge (abs_nonneg _) (norm_nonneg _)
  have hpos : 0 < Real.sqrt |1 - z.im| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
  refine (norm_FC_le_of_re_pos hz hy).trans ?_
  have h1 : 1 ≤ (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [sq_nonneg ‖gC z‖]) (by norm_num)
  have h3 : 1 ≤ (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [sq_nonneg ‖gC z‖]) (by norm_num)
  have hden : Real.sqrt |1 - z.im| ≤
      ‖gC z‖ * (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) * (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) := by
    have h13 : 1 ≤ (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) * (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) := by nlinarith
    calc Real.sqrt |1 - z.im| ≤ ‖gC z‖ := hg_ge
      _ ≤ ‖gC z‖ * ((1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) * (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ)) :=
          le_mul_of_one_le_right (norm_nonneg _) h13
      _ = _ := by ring
  exact div_le_div_of_nonneg_left (by norm_num) hpos hden

-- ============================================================================
-- Section 3: Lip Limits, Btilde, PReal, BReal, and Algebraic Collapse
-- ============================================================================

noncomputable def Btilde (s : ℝ) : ℝ :=
  let r : ℝ := Real.sqrt (s * (s + 2))
  (2 / r) * ((1 / ((1 + I * r) ^ (3 / 2 : ℂ) * (3 + I * r) ^ (1 / 2 : ℂ))).re * 2)

-- Equivalent complex-sum form of Btilde.
noncomputable def BtildeC (s : ℝ) : ℂ :=
  let r : ℝ := Real.sqrt (s * (s + 2))
  (2 / (r : ℂ)) *
    (1 / ((1 + I * (r : ℂ)) ^ (3 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)) +
     1 / ((1 - I * (r : ℂ)) ^ (3 / 2 : ℂ) * (3 - I * (r : ℂ)) ^ (1 / 2 : ℂ)))

lemma BtildeC_eq_ofReal (s : ℝ) : BtildeC s = (Btilde s : ℂ) := by
  set r : ℝ := Real.sqrt (s * (s + 2))
  have h1 : (1 + I * (r : ℂ)) ∈ slitPlane := Or.inl (by simp)
  have h3 : (3 + I * (r : ℂ)) ∈ slitPlane := Or.inl (by simp)
  have hconj1 : 1 - I * (r : ℂ) = conj (1 + I * (r : ℂ)) := by apply Complex.ext <;> simp
  have hconj3 : 3 - I * (r : ℂ) = conj (3 + I * (r : ℂ)) := by apply Complex.ext <;> simp
  have hpow1 : (1 - I * (r : ℂ)) ^ (3 / 2 : ℂ) = conj ((1 + I * (r : ℂ)) ^ (3 / 2 : ℂ)) := by
    rw [hconj1, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, cpow_conj h1]
  have hpow3 : (3 - I * (r : ℂ)) ^ (1 / 2 : ℂ) = conj ((3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)) := by
    rw [hconj3, cpow_half_conj h3]
  have hsum : ∀ w : ℂ, w + conj w = (((w.re * 2 : ℝ) : ℂ)) := fun w => by
    apply Complex.ext <;> simp [mul_two]
  unfold BtildeC Btilde
  dsimp only
  rw [show Real.sqrt (s * (s + 2)) = r from rfl, hpow1, hpow3]
  have hinv : 1 / (conj ((1 + I * (r : ℂ)) ^ (3 / 2 : ℂ)) * conj ((3 + I * (r : ℂ)) ^ (1 / 2 : ℂ))) =
      conj (1 / ((1 + I * (r : ℂ)) ^ (3 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ))) := by
    simp [map_mul]
  rw [hinv, hsum]
  push_cast; rfl

-- Lip limit of I * (FC(ε + i(1+s)) - FC(-ε + i(1+s))) as ε → 0+.
lemma tendsto_cpow_half_neg_add_I {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => (-(s : ℂ) + (ε : ℂ) * I) ^ (1 / 2 : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝 (I * (Real.sqrt s : ℂ))) := by
  have harg : Tendsto (fun ε : ℝ => (-(s : ℂ) + (ε : ℂ) * I).arg) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
    -- For ε > 0, re = -s < 0 and im = ε > 0, so arg = π - arctan(ε / s) → π.
    have h1 : Tendsto (fun ε : ℝ => Real.pi - Real.arctan (ε / s)) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
      have hc : ContinuousAt (fun ε : ℝ => Real.pi - Real.arctan (ε / s)) 0 :=
        continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
          (continuousAt_id.div_const s))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := mem_Ioi.mp hε
    have hmem : Real.pi - Real.arctan (ε / s) ∈ Ioc (-Real.pi) Real.pi := by
      have hpos : 0 < Real.arctan (ε / s) := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono (div_pos hε' hs)
      have hlt : Real.arctan (ε / s) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      constructor <;> linarith [Real.pi_pos]
    set ρ : ℝ := ‖-(s : ℂ) + (ε : ℂ) * I‖
    have hρ : 0 < ρ := norm_pos_iff.mpr (fun h => by
      have := congr_arg Complex.re h; simp at this; linarith)
    set θ : ℝ := Real.pi - Real.arctan (ε / s)
    have hpolar : -(s : ℂ) + (ε : ℂ) * I =
        (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) * (ρ : ℂ) := by
      have hρ_eq : ρ = Real.sqrt (s ^ 2 + ε ^ 2) := by
        simp only [ρ, Complex.norm_def, Complex.normSq_apply]
        congr 1; simp [sq]
      have hcos : Real.cos θ = -s / ρ := by
        simp only [θ]
        rw [Real.cos_pi_sub, Real.cos_arctan, hρ_eq]
        have hsq : 1 + (ε / s) ^ 2 = (s ^ 2 + ε ^ 2) / s ^ 2 := by field_simp [hs.ne']
        rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
        have hne : Real.sqrt (s ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hs.ne', hne]
      have hsin : Real.sin θ = ε / ρ := by
        simp only [θ]
        rw [Real.sin_pi_sub, Real.sin_arctan, hρ_eq]
        have hsq : 1 + (ε / s) ^ 2 = (s ^ 2 + ε ^ 2) / s ^ 2 := by field_simp [hs.ne']
        rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
        have hne : Real.sqrt (s ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hs.ne', hne]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      apply Complex.ext
      · simp; field_simp [hρ.ne']
      · simp; field_simp [hρ.ne']
    conv_rhs => rw [hpolar]
    rw [mul_comm, Complex.arg_mul_cos_add_sin_mul_I hρ hmem]
  have hnorm : Tendsto (fun ε : ℝ => Real.sqrt ‖-(s : ℂ) + (ε : ℂ) * I‖) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt s)) := by
    have hc : ContinuousAt (fun ε : ℝ => Real.sqrt ‖-(s : ℂ) + (ε : ℂ) * I‖) 0 := by fun_prop
    simpa [Complex.norm_real, abs_of_pos hs] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hre : Tendsto (fun ε : ℝ => ((-(s : ℂ) + (ε : ℂ) * I) ^ (1 / 2 : ℂ)).re) (𝓝[>] (0 : ℝ))
      (𝓝 0) := by
    have hlim : Tendsto (fun ε : ℝ =>
        Real.sqrt ‖-(s : ℂ) + (ε : ℂ) * I‖ * Real.cos ((-(s : ℂ) + (ε : ℂ) * I).arg / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt s * Real.cos (Real.pi / 2))) :=
      hnorm.mul (Real.continuous_cos.continuousAt.tendsto.comp (harg.div_const 2))
    rw [Real.cos_pi_div_two, mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : -(s : ℂ) + (ε : ℂ) * I ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    exact (cpow_half_re_im_formula hne).1.symm
  have him : Tendsto (fun ε : ℝ => ((-(s : ℂ) + (ε : ℂ) * I) ^ (1 / 2 : ℂ)).im) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt s)) := by
    have hlim : Tendsto (fun ε : ℝ =>
        Real.sqrt ‖-(s : ℂ) + (ε : ℂ) * I‖ * Real.sin ((-(s : ℂ) + (ε : ℂ) * I).arg / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt s * Real.sin (Real.pi / 2))) :=
      hnorm.mul (Real.continuous_sin.continuousAt.tendsto.comp (harg.div_const 2))
    rw [Real.sin_pi_div_two, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : -(s : ℂ) + (ε : ℂ) * I ≠ 0 := fun h => by
      have := congr_arg Complex.re h; simp at this; linarith
    exact (cpow_half_re_im_formula hne).2.symm
  exact tendsto_complex_of_re_im (by simpa using hre) (by simpa using him)

lemma tendsto_FC_right_lip {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => FC ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 / ((I * (Real.sqrt (s * (s + 2)) : ℂ)) *
        (1 + I * (Real.sqrt (s * (s + 2)) : ℂ)) ^ (3 / 2 : ℂ) *
        (3 + I * (Real.sqrt (s * (s + 2)) : ℂ)) ^ (1 / 2 : ℂ)))) := by
  set r : ℝ := Real.sqrt (s * (s + 2))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hg1 : Tendsto (fun ε : ℝ => (1 - I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sqrt (s + 2) : ℝ) : ℂ)) := by
    have hmem : ((s + 2 : ℝ) : ℂ) ∈ slitPlane := Or.inl (by simp; linarith)
    have hval : ((s + 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (s + 2) : ℝ) : ℂ) :=
      cpow_half_ofReal_pos (by linarith)
    rw [← hval]
    have hlin : Tendsto (fun ε : ℝ => 1 - I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 ((s + 2 : ℝ) : ℂ)) := by
      have hc : ContinuousAt (fun ε : ℝ => 1 - I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) 0 := by
        fun_prop
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      convert ht using 2
      push_cast; linear_combination ((1 + s : ℂ)) * Complex.I_sq
    exact (continuousAt_cpow_const_of_slitPlane hmem (1 / 2 : ℂ)).tendsto.comp hlin
  have hg2 : Tendsto (fun ε : ℝ => (1 + I * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (I * (Real.sqrt s : ℂ))) := by
    refine (tendsto_cpow_half_neg_add_I hs).congr fun ε => ?_
    congr 1; push_cast; linear_combination -((1 + s : ℂ)) * Complex.I_sq
  have hg : Tendsto (fun ε : ℝ => gC ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) (𝓝[>] (0 : ℝ))
      (𝓝 (I * (r : ℂ))) := by
    have hmul := hg1.mul hg2
    have hprod : ((Real.sqrt (s + 2) : ℝ) : ℂ) * (I * (Real.sqrt s : ℂ)) = I * (r : ℂ) := by
      have : Real.sqrt (s + 2) * Real.sqrt s = r := by
        rw [← Real.sqrt_mul (by linarith), mul_comm]
      rw [← this]; push_cast; ring
    rwa [hprod] at hmul
  have h1s : (1 + I * (r : ℂ)) ∈ slitPlane := Or.inl (by simp)
  have h3s : (3 + I * (r : ℂ)) ∈ slitPlane := Or.inl (by simp)
  have h1p := (continuousAt_cpow_const_of_slitPlane h1s (3 / 2 : ℂ)).tendsto.comp
    (tendsto_const_nhds.add hg)
  have h3p := (continuousAt_cpow_const_of_slitPlane h3s (1 / 2 : ℂ)).tendsto.comp
    (tendsto_const_nhds.add hg)
  have hden_ne : (I * (r : ℂ)) * (1 + I * (r : ℂ)) ^ (3 / 2 : ℂ) *
      (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hr_pos.ne')) ?_) ?_
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h1s))
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h3s))
  exact tendsto_const_nhds.div ((hg.mul h1p).mul h3p) hden_ne

lemma FC_neg_conj {z : ℂ} (hz : z ∈ slitOmega) (hy : 0 ≤ z.im) :
    FC (-conj z) = conj (FC z) := by
  have h1 : 1 - I * (-conj z) = conj (1 - I * z) := by apply Complex.ext <;> simp
  have h2 : 1 + I * (-conj z) = conj (1 + I * z) := by apply Complex.ext <;> simp
  have hg : gC (-conj z) = conj (gC z) := by
    unfold gC
    rw [h1, h2, cpow_half_conj hz.1, cpow_half_conj hz.2, map_mul]
  have hgre : 0 < (gC z).re := gC_re_pos_of_mem_slitOmega_upper hz hy
  have h1s : (1 + gC z) ∈ slitPlane := Or.inl (by simp; linarith)
  have h3s : (3 + gC z) ∈ slitPlane := Or.inl (by simp; linarith)
  unfold FC
  rw [hg]
  have ha1 : (1 : ℂ) + conj (gC z) = conj (1 + gC z) := by simp
  have ha3 : (3 : ℂ) + conj (gC z) = conj (3 + gC z) := by simp [map_ofNat]
  rw [ha1, ha3, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    cpow_conj h1s, cpow_half_conj h3s]
  simp [map_div₀, map_mul, map_ofNat]

lemma tendsto_lip_diff {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ε : ℝ => I * (FC ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) -
        FC (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I))) (𝓝[>] (0 : ℝ))
      (𝓝 (Btilde s : ℂ)) := by
  set r : ℝ := Real.sqrt (s * (s + 2))
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hR := tendsto_FC_right_lip hs
  have hL : Tendsto (fun ε : ℝ => FC (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) (𝓝[>] (0 : ℝ))
      (𝓝 (conj (2 / ((I * (r : ℂ)) * (1 + I * (r : ℂ)) ^ (3 / 2 : ℂ) *
        (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ))))) := by
    have hconj := (Complex.continuous_conj.continuousAt.tendsto).comp hR
    refine hconj.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := mem_Ioi.mp hε
    have hz : ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) ∈ slitOmega := by
      rw [mem_slitOmega_iff]; simp [hε'.ne']
    have hneg : -conj ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) = -(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    dsimp only [Function.comp_apply]
    rw [← FC_neg_conj hz (by simp; linarith), hneg]
  have htot := (tendsto_const_nhds (x := I)).mul (hR.sub hL)
  rw [← BtildeC_eq_ofReal s]
  have heq_target : I * (2 / ((I * (r : ℂ)) * (1 + I * (r : ℂ)) ^ (3 / 2 : ℂ) *
        (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)) -
      conj (2 / ((I * (r : ℂ)) * (1 + I * (r : ℂ)) ^ (3 / 2 : ℂ) *
        (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)))) = BtildeC s := by
    have h1s : (1 + I * (r : ℂ)) ∈ slitPlane := Or.inl (by simp)
    have h3s : (3 + I * (r : ℂ)) ∈ slitPlane := Or.inl (by simp)
    have h1c : conj ((1 + I * (r : ℂ)) ^ (3 / 2 : ℂ)) = (1 - I * (r : ℂ)) ^ (3 / 2 : ℂ) := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, ← cpow_conj h1s]
      congr 1; apply Complex.ext <;> simp
    have h3c : conj ((3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)) = (3 - I * (r : ℂ)) ^ (1 / 2 : ℂ) := by
      rw [← cpow_half_conj h3s]
      congr 1; apply Complex.ext <;> simp
    unfold BtildeC
    dsimp only
    rw [show Real.sqrt (s * (s + 2)) = r from rfl]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, h1c, h3c]
    have hne_r : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hne1 : (1 + I * (r : ℂ)) ^ (3 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h1s))
    have hne3 : (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h3s))
    have hne1' : (1 - I * (r : ℂ)) ^ (3 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (Or.inl (by simp))))
    have hne3' : (3 - I * (r : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (Or.inl (by simp))))
    field_simp [hne_r, Complex.I_ne_zero, hne1, hne3, hne1', hne3']
    ring
  rwa [heq_target] at htot

-- Algebraic collapse definitions PReal and BReal on s > 0.
noncomputable def vReal (s : ℝ) : ℝ :=
  (1 + s) + Real.sqrt ((1 + s) ^ 2 + 8)

noncomputable def PReal (s : ℝ) : ℝ :=
  let v := vReal s
  1 - v ^ 3 * Real.sqrt (v ^ 2 - 16) / (v ^ 2 - 8) ^ 2

noncomputable def BReal (s : ℝ) : ℝ :=
  let v := vReal s
  32 * v ^ 4 * (24 - v ^ 2) / (Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8))

lemma vReal_gt_four {s : ℝ} (hs : 0 < s) : 4 < vReal s := by
  unfold vReal
  have hsq : 3 < Real.sqrt ((1 + s) ^ 2 + 8) := by
    calc (3 : ℝ) = Real.sqrt 9 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < Real.sqrt ((1 + s) ^ 2 + 8) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  linarith

lemma vReal_identities {s : ℝ} (hs : 0 < s) :
    vReal s ^ 2 - 8 = 2 * vReal s * (1 + s) ∧
    vReal s ^ 2 + 8 = 2 * vReal s * Real.sqrt ((1 + s) ^ 2 + 8) := by
  set z := 1 + s
  set ζ := Real.sqrt (z ^ 2 + 8)
  have hζ2 : ζ ^ 2 = z ^ 2 + 8 := Real.sq_sqrt (by positivity)
  constructor
  · change (z + ζ) ^ 2 - 8 = 2 * (z + ζ) * z
    nlinarith
  · change (z + ζ) ^ 2 + 8 = 2 * (z + ζ) * ζ
    nlinarith

lemma hasDerivAt_vReal {s : ℝ} (hs : 0 < s) :
    HasDerivAt vReal (vReal s / Real.sqrt ((1 + s) ^ 2 + 8)) s := by
  have hpos : 0 < (1 + s) ^ 2 + 8 := by positivity
  have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  have hd2 : HasDerivAt (fun x : ℝ => (1 + x) ^ 2 + 8) (2 * (1 + s)) s := by
    have h := (hd1.pow 2).add_const 8
    simpa using h
  have hd3 : HasDerivAt (fun x : ℝ => Real.sqrt ((1 + x) ^ 2 + 8))
      (1 / (2 * Real.sqrt ((1 + s) ^ 2 + 8)) * (2 * (1 + s))) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos.ne').comp s hd2
  have htot := hd1.add hd3
  convert htot using 1
  unfold vReal
  have hne : Real.sqrt ((1 + s) ^ 2 + 8) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]
  ring

lemma hasDerivAt_PReal {s : ℝ} (hs : 0 < s) :
    HasDerivAt PReal (-BReal s) s := by
  set v := vReal s
  have hv4 : 4 < v := vReal_gt_four hs
  have hv16 : 0 < v ^ 2 - 16 := by nlinarith
  have hv8 : 0 < v ^ 2 - 8 := by nlinarith
  have hζ_pos : 0 < Real.sqrt ((1 + s) ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
  have hdv := hasDerivAt_vReal hs
  have hdv_eq : v / Real.sqrt ((1 + s) ^ 2 + 8) = 2 * v ^ 2 / (v ^ 2 + 8) := by
    have h2 := (vReal_identities hs).2
    have hv8p : v ^ 2 + 8 ≠ 0 := by positivity
    field_simp [hζ_pos.ne', hv8p]
    linarith [h2]
  rw [hdv_eq] at hdv
  have hd_v3 : HasDerivAt (fun x => vReal x ^ 3) (3 * v ^ 2 * (2 * v ^ 2 / (v ^ 2 + 8))) s := by
    simpa using hdv.pow 3
  have hd_sq : HasDerivAt (fun x => Real.sqrt (vReal x ^ 2 - 16))
      (1 / (2 * Real.sqrt (v ^ 2 - 16)) * (2 * v * (2 * v ^ 2 / (v ^ 2 + 8)))) s := by
    have h1 : HasDerivAt (fun x => vReal x ^ 2 - 16) (2 * v * (2 * v ^ 2 / (v ^ 2 + 8))) s := by
      simpa using (hdv.pow 2).sub_const 16
    simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hv16.ne').comp s h1
  have hd_num := hd_v3.mul hd_sq
  have hd_den : HasDerivAt (fun x => (vReal x ^ 2 - 8) ^ 2)
      (2 * (v ^ 2 - 8) * (2 * v * (2 * v ^ 2 / (v ^ 2 + 8)))) s := by
    have h1 : HasDerivAt (fun x => vReal x ^ 2 - 8) (2 * v * (2 * v ^ 2 / (v ^ 2 + 8))) s := by
      simpa using (hdv.pow 2).sub_const 8
    simpa using h1.pow 2
  have hd_quot := hd_num.div hd_den (by positivity)
  have htot := hd_quot.const_sub 1
  convert htot using 1
  unfold BReal
  change -(32 * v ^ 4 * (24 - v ^ 2) / (Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8))) =
    -(((3 * v ^ 2 * (2 * v ^ 2 / (v ^ 2 + 8)) * Real.sqrt (v ^ 2 - 16) +
        v ^ 3 * (1 / (2 * Real.sqrt (v ^ 2 - 16)) * (2 * v * (2 * v ^ 2 / (v ^ 2 + 8))))) *
      (v ^ 2 - 8) ^ 2 -
      v ^ 3 * Real.sqrt (v ^ 2 - 16) * (2 * (v ^ 2 - 8) * (2 * v * (2 * v ^ 2 / (v ^ 2 + 8))))) /
      ((v ^ 2 - 8) ^ 2) ^ 2)
  have hsq_ne : Real.sqrt (v ^ 2 - 16) ≠ 0 := (Real.sqrt_pos.mpr hv16).ne'
  have hsq2 : Real.sqrt (v ^ 2 - 16) ^ 2 = v ^ 2 - 16 := Real.sq_sqrt hv16.le
  have hv8p : v ^ 2 + 8 ≠ 0 := by positivity
  field_simp [hsq_ne, hv8.ne', hv8p]
  nlinarith [hsq2]

private lemma hPR_alg {v z ζ : ℝ} (hv : v ≠ 0) (hv8 : v ^ 2 - 8 ≠ 0)
    (hz : v ^ 2 - 8 = 2 * v * z) (hζ : v ^ 2 + 8 = 2 * v * ζ) :
    (2 * v ^ 3) ^ 2 * (v ^ 2 - 16) / ((v ^ 2 - 8) ^ 2) ^ 2 =
    (2 + 8 / z ^ 2 - 16 / z ^ 4) + 2 * ζ / z := by
  have hz_eq : z = (v ^ 2 - 8) / (2 * v) := by field_simp [hv]; linarith
  have hζ_eq : ζ = (v ^ 2 + 8) / (2 * v) := by field_simp [hv]; linarith
  rw [hζ_eq, hz_eq]
  field_simp [hv, hv8]
  ring

private lemma re_u1_sq_eq {t : ℝ} (ht : 0 < t) :
    let z : ℝ := 1 + t
    (2 * ((1 - 4 / (1 + I * (Real.sqrt (t * (t + 2)) : ℂ)) ^ 2) ^ (1 / 2 : ℂ)).re) ^ 2 =
    (2 + 8 / z ^ 2 - 16 / z ^ 4) + 2 * Real.sqrt (z ^ 2 + 8) / z ∧
    0 < ((1 - 4 / (1 + I * (Real.sqrt (t * (t + 2)) : ℂ)) ^ 2) ^ (1 / 2 : ℂ)).re := by
  intro z
  have hz1 : 1 < z := by linarith
  set r : ℝ := Real.sqrt (t * (t + 2))
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = z ^ 2 - 1 := by
    rw [Real.sq_sqrt (by positivity)]; simp only [z]; ring
  set w₁ : ℂ := 1 + I * (r : ℂ)
  set w₂ : ℂ := 1 - I * (r : ℂ)
  have hw12 : w₁ * w₂ = (z : ℂ) ^ 2 := by
    have h1 : w₁ * w₂ = 1 + (r : ℂ) ^ 2 := by
      simp only [w₁, w₂]; linear_combination -(r : ℂ) ^ 2 * Complex.I_sq
    rw [h1]; norm_cast; linarith
  have hw1_ne : w₁ ≠ 0 := fun h => by have := congr_arg Complex.re h; simp [w₁] at this
  have hw2_ne : w₂ ≠ 0 := fun h => by have := congr_arg Complex.re h; simp [w₂] at this
  have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  set ξ₁ : ℂ := 1 - 4 / w₁ ^ 2
  have hξ1_im : 0 < ξ₁.im := by
    have hrew : ξ₁ = 1 - 4 * w₂ ^ 2 / (z : ℂ) ^ 4 := by
      have h : w₁ ^ 2 * w₂ ^ 2 = (z : ℂ) ^ 4 := by rw [← mul_pow, hw12]; ring
      simp only [ξ₁]
      field_simp [hw1_ne, hz_ne]
      linear_combination 4 * h
    rw [hrew]
    have hw2sq : w₂ ^ 2 = (((1 - r ^ 2 : ℝ) : ℂ)) - (((2 * r : ℝ) : ℂ)) * I := by
      simp only [w₂]; push_cast; linear_combination (r : ℂ) ^ 2 * Complex.I_sq
    rw [hw2sq, show (z : ℂ) ^ 4 = ((z ^ 4 : ℝ) : ℂ) by push_cast; rfl]
    have him_eq : (1 - 4 * (((1 - r ^ 2 : ℝ) : ℂ) - ((2 * r : ℝ) : ℂ) * I) / ((z ^ 4 : ℝ) : ℂ)).im =
        8 * r / z ^ 4 := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.div_ofReal_im, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [him_eq]; positivity
  have hξ1_slit : ξ₁ ∈ slitPlane := Or.inr hξ1_im.ne'
  have hξ1_ne : ξ₁ ≠ 0 := slitPlane_ne_zero hξ1_slit
  set u₁ : ℂ := ξ₁ ^ (1 / 2 : ℂ)
  have hu1_re : 0 < u₁.re := cpow_half_re_pos_of_mem_slitPlane hξ1_slit
  set u₂ : ℂ := conj u₁
  have hu1_sq : u₁ ^ 2 = ξ₁ := cpow_half_sq hξ1_ne
  have hu2_sq : u₂ ^ 2 = conj ξ₁ := by simp [u₂, ← map_pow, hu1_sq]
  have hconj_w1 : conj w₁ = w₂ := by apply Complex.ext <;> simp [w₁, w₂]
  have hconjξ : conj ξ₁ = 1 - 4 / w₂ ^ 2 := by
    simp only [ξ₁, map_sub, map_one, map_div₀, map_ofNat, map_pow, hconj_w1]
  have hwsum : w₁ ^ 2 + w₂ ^ 2 = ((4 - 2 * z ^ 2 : ℝ) : ℂ) := by
    have h : w₁ ^ 2 + w₂ ^ 2 = 2 - 2 * (r : ℂ) ^ 2 := by
      simp only [w₁, w₂]; linear_combination 2 * (r : ℂ) ^ 2 * Complex.I_sq
    rw [h]; norm_cast; linarith
  have hwprod : w₁ ^ 2 * w₂ ^ 2 = (z : ℂ) ^ 4 := by rw [← mul_pow, hw12]; ring
  have hprod_sq : (u₁ * u₂) ^ 2 = (((1 + 8 / z ^ 2 : ℝ) : ℂ)) := by
    rw [mul_pow, hu1_sq, hu2_sq, hconjξ]
    have h1 : (1 - 4 / w₁ ^ 2) * (1 - 4 / w₂ ^ 2) =
        (w₁ ^ 2 * w₂ ^ 2 - 4 * (w₁ ^ 2 + w₂ ^ 2) + 16) / (w₁ ^ 2 * w₂ ^ 2) := by
      field_simp [hw1_ne, hw2_ne]; ring
    rw [h1, hwprod, hwsum]
    push_cast; field_simp [hz_ne]; ring
  have hprod_real : u₁ * u₂ = (((‖u₁‖ ^ 2 : ℝ) : ℂ)) := by
    rw [show u₂ = conj u₁ from rfl, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  have hu1_norm : ‖u₁‖ ^ 2 = Real.sqrt (z ^ 2 + 8) / z := by
    have hsq_real : (‖u₁‖ ^ 2) ^ 2 = 1 + 8 / z ^ 2 := by
      have h := hprod_sq
      rw [hprod_real, ← Complex.ofReal_pow] at h
      exact Complex.ofReal_injective h
    have hpos1 : 0 ≤ ‖u₁‖ ^ 2 := sq_nonneg _
    have hpos2 : 0 ≤ Real.sqrt (z ^ 2 + 8) / z := by positivity
    have hsq2 : (Real.sqrt (z ^ 2 + 8) / z) ^ 2 = 1 + 8 / z ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [(by linarith : z ≠ 0)]
    nlinarith [sq_nonneg (‖u₁‖ ^ 2 - Real.sqrt (z ^ 2 + 8) / z)]
  have hsum_sq2 : u₁ ^ 2 + u₂ ^ 2 = (((2 + 8 / z ^ 2 - 16 / z ^ 4 : ℝ) : ℂ)) := by
    rw [hu1_sq, hu2_sq, hconjξ]
    have h1 : (1 - 4 / w₁ ^ 2) + (1 - 4 / w₂ ^ 2) =
        2 - 4 * (w₁ ^ 2 + w₂ ^ 2) / (w₁ ^ 2 * w₂ ^ 2) := by
      field_simp [hw1_ne, hw2_ne]; ring
    rw [h1, hwprod, hwsum]
    push_cast; field_simp [hz_ne]; ring
  have hsum_sq : (u₁ + u₂) ^ 2 = (((2 + 8 / z ^ 2 - 16 / z ^ 4) +
      2 * Real.sqrt (z ^ 2 + 8) / z : ℝ) : ℂ) := by
    calc (u₁ + u₂) ^ 2 = (u₁ ^ 2 + u₂ ^ 2) + 2 * (u₁ * u₂) := by ring
      _ = (((2 + 8 / z ^ 2 - 16 / z ^ 4 : ℝ) : ℂ)) +
            2 * (((Real.sqrt (z ^ 2 + 8) / z : ℝ) : ℂ)) := by
          rw [hsum_sq2, hprod_real, hu1_norm]
      _ = _ := by push_cast; ring
  have hu12_real : u₁ + u₂ = ((2 * u₁.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [u₂, two_mul]
  rw [hu12_real, ← Complex.ofReal_pow] at hsum_sq
  exact ⟨Complex.ofReal_injective hsum_sq, hu1_re⟩

-- Split algebraic collapse into fast lemmas to avoid heartbeat pressure.
lemma re_u1_eq_one_sub_PReal {t : ℝ} (ht : 0 < t) :
    ((1 - 4 / (1 + I * (Real.sqrt (t * (t + 2)) : ℂ)) ^ 2) ^ (1 / 2 : ℂ)).re = 1 - PReal t := by
  obtain ⟨hre_sq, hu1_re⟩ := re_u1_sq_eq ht
  have hv4 : 4 < vReal t := vReal_gt_four ht
  have hv_id := vReal_identities ht
  have hPR_sq : (2 * (1 - PReal t)) ^ 2 =
      (2 + 8 / (1 + t) ^ 2 - 16 / (1 + t) ^ 4) + 2 * Real.sqrt ((1 + t) ^ 2 + 8) / (1 + t) := by
    unfold PReal
    have h1 : 2 * (1 - (1 - vReal t ^ 3 * Real.sqrt (vReal t ^ 2 - 16) / (vReal t ^ 2 - 8) ^ 2)) =
        2 * vReal t ^ 3 * Real.sqrt (vReal t ^ 2 - 16) / (vReal t ^ 2 - 8) ^ 2 := by ring
    rw [h1, div_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
    exact hPR_alg (by linarith) (by nlinarith) hv_id.1 hv_id.2
  have hPR_pos : 0 ≤ 1 - PReal t := by
    unfold PReal
    rw [sub_sub_cancel]
    have hv8 : 0 < (vReal t ^ 2 - 8) ^ 2 := sq_pos_of_pos (by nlinarith)
    exact div_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (Real.sqrt_nonneg _)) hv8.le
  have hsq_eq : (2 * ((1 - 4 / (1 + I * (Real.sqrt (t * (t + 2)) : ℂ)) ^ 2) ^ (1 / 2 : ℂ)).re) ^ 2 =
      (2 * (1 - PReal t)) ^ 2 := hre_sq.trans hPR_sq.symm
  nlinarith [hu1_re, hPR_pos, hsq_eq]

-- Algebraic collapse: Btilde s = BReal s for all s > 0!
theorem Btilde_eq_BReal {s : ℝ} (hs : 0 < s) : Btilde s = BReal s := by
  set z : ℝ := 1 + s
  set r : ℝ := Real.sqrt (s * (s + 2))
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = z ^ 2 - 1 := by rw [Real.sq_sqrt (by positivity)]; simp only [z]; ring
  set w₁ : ℂ := 1 + I * (r : ℂ)
  set w₂ : ℂ := 1 - I * (r : ℂ)
  have hw12 : w₁ * w₂ = (z : ℂ) ^ 2 := by
    have h1 : w₁ * w₂ = 1 + (r : ℂ) ^ 2 := by
      simp only [w₁, w₂]; linear_combination -(r : ℂ) ^ 2 * Complex.I_sq
    rw [h1]; norm_cast; linarith
  have hw1_slit : w₁ ∈ slitPlane := Or.inl (by simp [w₁])
  have hw2_slit : w₂ ∈ slitPlane := Or.inl (by simp [w₂])
  have h3_slit : (3 + I * (r : ℂ)) ∈ slitPlane := Or.inl (by simp)
  have hw1_ne : w₁ ≠ 0 := slitPlane_ne_zero hw1_slit
  have hw2_ne : w₂ ≠ 0 := slitPlane_ne_zero hw2_slit
  set ξ₁ : ℂ := 1 - 4 / w₁ ^ 2
  have hξ1_im : 0 < ξ₁.im := by
    have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hrew : ξ₁ = 1 - 4 * w₂ ^ 2 / (z : ℂ) ^ 4 := by
      have h : w₁ ^ 2 * w₂ ^ 2 = (z : ℂ) ^ 4 := by rw [← mul_pow, hw12]; ring
      simp only [ξ₁]; field_simp [hw1_ne, hz_ne]; linear_combination 4 * h
    rw [hrew]
    have hw2sq : w₂ ^ 2 = (((1 - r ^ 2 : ℝ) : ℂ)) - (((2 * r : ℝ) : ℂ)) * I := by
      simp only [w₂]; push_cast; linear_combination (r : ℂ) ^ 2 * Complex.I_sq
    rw [hw2sq, show (z : ℂ) ^ 4 = ((z ^ 4 : ℝ) : ℂ) by push_cast; rfl]
    have him_eq : (1 - 4 * (((1 - r ^ 2 : ℝ) : ℂ) - ((2 * r : ℝ) : ℂ) * I) / ((z ^ 4 : ℝ) : ℂ)).im =
        8 * r / z ^ 4 := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.div_ofReal_im, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [him_eq]; positivity
  have hξ1_slit : ξ₁ ∈ slitPlane := Or.inr hξ1_im.ne'
  set u₁ : ℂ := ξ₁ ^ (1 / 2 : ℂ)
  -- Show w₁ * u₁ = I * w₂^(1/2) * (3 + I*r)^(1/2) (both have same square and lie in Im > 0).
  have hwu : w₁ * u₁ = I * w₂ ^ (1 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ) := by
    have hsq : (w₁ * u₁) ^ 2 = (I * w₂ ^ (1 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 := by
      rw [mul_pow, cpow_half_sq (slitPlane_ne_zero hξ1_slit), mul_pow, mul_pow,
        cpow_half_sq hw2_ne, cpow_half_sq (slitPlane_ne_zero h3_slit), Complex.I_sq]
      have h1 : w₁ ^ 2 * ξ₁ = w₁ ^ 2 - 4 := by
        simp only [ξ₁]; field_simp [hw1_ne]
      rw [h1]
      simp only [w₁, w₂]; ring
    have him_lhs : 0 < (w₁ * u₁).im := by
      have hu_re : 0 < u₁.re := cpow_half_re_pos_of_mem_slitPlane hξ1_slit
      have hu_im : 0 < u₁.im := by
        obtain ⟨_, hi⟩ := cpow_half_re_im_formula (slitPlane_ne_zero hξ1_slit)
        rw [hi]
        refine mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr (slitPlane_ne_zero hξ1_slit)))
          (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
        · have := arg_pos_of_im_pos hξ1_im; linarith
        · have := (Complex.arg_mem_Ioc ξ₁).2; linarith [Real.pi_pos]
      have hw1_re : w₁.re = 1 := by simp [w₁]
      have hw1_im : w₁.im = r := by simp [w₁]
      rw [Complex.mul_im, hw1_re, hw1_im]
      nlinarith
    have him_rhs : 0 < (I * w₂ ^ (1 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)).im := by
      have hre_prod : 0 < (w₂ ^ (1 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)).re := by
        obtain ⟨hr1, hi1⟩ := cpow_half_re_im_formula hw2_ne
        obtain ⟨hr2, hi2⟩ := cpow_half_re_im_formula (slitPlane_ne_zero h3_slit)
        rw [Complex.mul_re, hr1, hi1, hr2, hi2]
        have hcos : Real.sqrt ‖w₂‖ * Real.cos (w₂.arg / 2) *
              (Real.sqrt ‖3 + I * (r : ℂ)‖ * Real.cos ((3 + I * (r : ℂ)).arg / 2)) -
            Real.sqrt ‖w₂‖ * Real.sin (w₂.arg / 2) *
              (Real.sqrt ‖3 + I * (r : ℂ)‖ * Real.sin ((3 + I * (r : ℂ)).arg / 2)) =
            Real.sqrt ‖w₂‖ * Real.sqrt ‖3 + I * (r : ℂ)‖ *
              Real.cos (w₂.arg / 2 + (3 + I * (r : ℂ)).arg / 2) := by
          rw [Real.cos_add]; ring
        rw [hcos]
        refine mul_pos (mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hw2_ne))
          (Real.sqrt_pos.mpr (norm_pos_iff.mpr (slitPlane_ne_zero h3_slit))))
          (Real.cos_pos_of_mem_Ioo ?_)
        have ha1 := arg_mem_Ioo_of_re_pos (by simp [w₂] : 0 < w₂.re)
        have ha2 := arg_mem_Ioo_of_re_pos (by simp : 0 < (3 + I * (r : ℂ)).re)
        constructor <;> linarith [ha1.1, ha1.2, ha2.1, ha2.2]
      simpa [mul_assoc] using hre_prod
    have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hpm with h | h
    · exact h
    · exfalso
      have him_eq := congr_arg Complex.im h
      rw [Complex.neg_im] at him_eq
      linarith
  have hw12_half : w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ) = (z : ℂ) := by
    have hconj : w₂ = conj w₁ := by apply Complex.ext <;> simp [w₁, w₂]
    rw [hconj, cpow_half_conj hw1_slit, mul_comm, Complex.conj_mul', norm_cpow_half,
      ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
    have hnorm : ‖w₁‖ = z := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have h1 : w₁.re = 1 := by simp [w₁]
      have h2 : w₁.im = r := by simp [w₁]
      rw [h1, h2]
      have h3 : 1 * 1 + r * r = z ^ 2 := by nlinarith [hr2]
      rw [h3, Real.sqrt_sq (by linarith : 0 ≤ z)]
    rw [hnorm]
  have hdr : HasDerivAt (fun t : ℝ => Real.sqrt (t * (t + 2))) (z / r) s := by
    have h1 : HasDerivAt (fun t : ℝ => t * (t + 2)) (2 * z) s := by
      have := (hasDerivAt_id s).mul ((hasDerivAt_id s).add_const 2)
      convert this using 1; simp only [z, id_eq]; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t * (t + 2)))
        (1 / (2 * r) * (2 * z)) s := by
      simpa [Function.comp_def, r] using (Real.hasDerivAt_sqrt (by positivity : s * (s + 2) ≠ 0)).comp s h1
    convert h2 using 1
    field_simp [hr.ne']
  have hdw1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + I * ((Real.sqrt (t * (t + 2)) : ℝ) : ℂ))
      (I * ((z / r : ℝ) : ℂ)) s := by
    have h1 : HasDerivAt (fun t : ℝ => ((Real.sqrt (t * (t + 2)) : ℝ) : ℂ))
        (((z / r : ℝ) : ℂ)) s := hdr.ofReal_comp
    have h2 := (h1.const_mul I).const_add (1 : ℂ)
    simpa using h2
  have hdξ1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - 4 / (1 + I * ((Real.sqrt (t * (t + 2)) : ℝ) : ℂ)) ^ 2)
      (8 * (I * ((z / r : ℝ) : ℂ)) / w₁ ^ 3) s := by
    have hsq := hdw1.pow 2
    have hdiv := (hasDerivAt_const s (4 : ℂ)).div hsq (pow_ne_zero 2 hw1_ne)
    have hsub := hdiv.const_sub 1
    convert hsub using 1
    dsimp only [Pi.pow_apply]
    change 8 * (I * ↑(z / r)) / w₁ ^ 3 =
      -((0 * w₁ ^ 2 - 4 * (↑(2 : ℕ) * w₁ ^ (2 - 1) * (I * ↑(z / r)))) / (w₁ ^ 2) ^ 2)
    field_simp [hw1_ne]
    ring
  have hdu1 : HasDerivAt
      (fun t : ℝ => (1 - 4 / (1 + I * ((Real.sqrt (t * (t + 2)) : ℝ) : ℂ)) ^ 2) ^ (1 / 2 : ℂ))
      (4 / ((r : ℂ) * w₁ ^ (3 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ))) s := by
    have hcpow : HasDerivAt (fun w : ℂ => w ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * ξ₁ ^ ((1 / 2 : ℂ) - 1)) ξ₁ :=
      (Complex.hasStrictDerivAt_cpow_const hξ1_slit).hasDerivAt
    have hcomp := hasDerivAt_comp_real_complex
      (g := fun w : ℂ => w ^ (1 / 2 : ℂ))
      (h := fun t : ℝ => (1 : ℂ) - 4 / (1 + I * ((Real.sqrt (t * (t + 2)) : ℝ) : ℂ)) ^ 2)
      hcpow hdξ1
    convert hcomp using 1
    have hξneg : ξ₁ ^ ((1 / 2 : ℂ) - 1) = u₁⁻¹ := by
      have : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
      rw [this, Complex.cpow_neg]
    rw [hξneg]
    have hu1_ne : u₁ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hξ1_slit))
    have hw1_32 : w₁ ^ (3 / 2 : ℂ) * w₁ ^ (1 / 2 : ℂ) = w₁ ^ 2 := by
      rw [← Complex.cpow_add _ _ hw1_ne]; norm_num
    have hw1h_ne : w₁ ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw1_ne)
    have hw2h_ne : w₂ ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw2_ne)
    have h3h_ne : (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h3_slit))
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hu1_inv : u₁⁻¹ = w₁ / (I * w₂ ^ (1 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hw2h_ne) h3h_ne), ← hwu]
      field_simp [hu1_ne]
    have hw1_3 : w₁ ^ (3 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw1_ne)
    have hdiv_r : ((z / r : ℝ) : ℂ) = (w₁ ^ (1 / 2 : ℂ) * w₂ ^ (1 / 2 : ℂ)) / (r : ℂ) := by
      rw [Complex.ofReal_div, hw12_half]
    rw [hu1_inv, hdiv_r]
    have hpow3 : w₁ ^ 3 = w₁ * (w₁ ^ (3 / 2 : ℂ) * w₁ ^ (1 / 2 : ℂ)) := by
      rw [hw1_32]; ring
    rw [hpow3]
    field_simp [hrC, hw1_ne, hw1_3, hw1h_ne, hw2h_ne, h3h_ne, Complex.I_ne_zero]
    ring
  have hd_re : HasDerivAt (fun t : ℝ => 1 - PReal t)
      (4 / ((r : ℂ) * w₁ ^ (3 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ))).re s := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdu1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact (re_u1_eq_one_sub_PReal ht).symm
  have hd_P : HasDerivAt (fun t : ℝ => 1 - PReal t) (BReal s) s := by
    simpa using (hasDerivAt_PReal hs).const_sub 1
  have huniq := hd_re.unique hd_P
  have hBt : (4 / ((r : ℂ) * w₁ ^ (3 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ))).re = Btilde s := by
    unfold Btilde
    dsimp only
    rw [show Real.sqrt (s * (s + 2)) = r from rfl]
    have hrew : 4 / ((r : ℂ) * w₁ ^ (3 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ)) =
        (((4 / r : ℝ) : ℂ)) * (1 / (w₁ ^ (3 / 2 : ℂ) * (3 + I * (r : ℂ)) ^ (1 / 2 : ℂ))) := by
      push_cast; ring
    rw [hrew, Complex.re_ofReal_mul]
    simp only [w₁]; ring
  linarith

-- ============================================================================
-- Section 4: Decay, Integrability, Moment Identity, and Three-Rectangle Proof
-- ============================================================================

lemma tendsto_PReal_atZero : Tendsto PReal (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hv_lim : Tendsto vReal (𝓝[>] (0 : ℝ)) (𝓝 4) := by
    have hc : ContinuousAt vReal 0 := by unfold vReal; fun_prop
    have h0 : vReal 0 = 4 := by
      unfold vReal; norm_num
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s => vReal s ^ 3 * Real.sqrt (vReal s ^ 2 - 16) / (vReal s ^ 2 - 8) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (4 ^ 3 * Real.sqrt (4 ^ 2 - 16) / (4 ^ 2 - 8) ^ 2)) := by
    refine ((hv_lim.pow 3).mul (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hv_lim.pow 2).sub tendsto_const_nhds))).div
      (((hv_lim.pow 2).sub tendsto_const_nhds).pow 2) (by norm_num)
  have hval : 1 - 4 ^ 3 * Real.sqrt (4 ^ 2 - 16) / (4 ^ 2 - 8) ^ 2 = 1 := by norm_num
  simpa [PReal, hval] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

lemma tendsto_PReal_atTop : Tendsto PReal atTop (𝓝 0) := by
  have hv_top : Tendsto vReal atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max b 0, fun s hs => ?_⟩
    unfold vReal
    have : 0 ≤ Real.sqrt ((1 + s) ^ 2 + 8) := Real.sqrt_nonneg _
    linarith [le_max_left b 0, le_max_right b 0]
  have hinv : Tendsto (fun s => (vReal s)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hv_top
  have h1 : Tendsto (fun s => Real.sqrt (1 - 16 * (vReal s)⁻¹ ^ 2) / (1 - 8 * (vReal s)⁻¹ ^ 2) ^ 2)
      atTop (𝓝 1) := by
    have ha : Tendsto (fun s => 1 - 16 * (vReal s)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (16 : ℝ))).mul (hinv.pow 2))
    have hb : Tendsto (fun s => (1 - 8 * (vReal s)⁻¹ ^ 2) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (8 : ℝ))).mul (hinv.pow 2))).pow 2
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp ha).div hb one_ne_zero
  have h2 : Tendsto PReal atTop (𝓝 (1 - 1)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hv4 : 4 < vReal s := vReal_gt_four hs
    have hv0 : vReal s ≠ 0 := by linarith
    unfold PReal
    congr 1
    have hsq : Real.sqrt (vReal s ^ 2 - 16) = vReal s * Real.sqrt (1 - 16 * (vReal s)⁻¹ ^ 2) := by
      calc Real.sqrt (vReal s ^ 2 - 16)
          = Real.sqrt (vReal s ^ 2 * (1 - 16 * (vReal s)⁻¹ ^ 2)) := by
            congr 1; field_simp [hv0]
        _ = Real.sqrt (vReal s ^ 2) * Real.sqrt (1 - 16 * (vReal s)⁻¹ ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = vReal s * Real.sqrt (1 - 16 * (vReal s)⁻¹ ^ 2) := by
            rw [Real.sqrt_sq (by linarith)]
    rw [hsq]
    have hv8 : vReal s ^ 2 - 8 ≠ 0 := by nlinarith
    have hden : 1 - 8 * (vReal s)⁻¹ ^ 2 ≠ 0 := by
      have hpos : 0 < 1 - 8 * (vReal s)⁻¹ ^ 2 := by
        rw [inv_pow, sub_pos, mul_inv_lt_iff₀ (by positivity)]; nlinarith
      exact hpos.ne'
    field_simp [hv0, hv8, hden]
  simpa using h2

lemma BReal_bound_small {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    |BReal s| ≤ 21 / Real.sqrt s := by
  set v := vReal s
  have hv4 : 4 < v := vReal_gt_four hs
  have hv_le : v ≤ 6 := by
    change (1 + s) + Real.sqrt ((1 + s) ^ 2 + 8) ≤ 6
    have hsq : Real.sqrt ((1 + s) ^ 2 + 8) ≤ 4 := by
      calc Real.sqrt ((1 + s) ^ 2 + 8) ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 4 := Real.sqrt_sq (by norm_num)
    linarith
  have hv16 : 8 * s ≤ v ^ 2 - 16 := by
    have h1 := (vReal_identities hs).1
    nlinarith
  have hsq_ge : Real.sqrt (8 * s) ≤ Real.sqrt (v ^ 2 - 16) := Real.sqrt_le_sqrt hv16
  have hden_ge : Real.sqrt (8 * s) * 8 ^ 3 * 24 ≤
      Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8) := by
    have ha : 8 ≤ v ^ 2 - 8 := by nlinarith
    have hb : 24 ≤ v ^ 2 + 8 := by nlinarith
    have hpow : 8 ^ 3 ≤ (v ^ 2 - 8) ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
    have h1 := mul_le_mul hsq_ge hpow (by positivity) (Real.sqrt_nonneg _)
    exact mul_le_mul h1 hb (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  unfold BReal
  change |32 * v ^ 4 * (24 - v ^ 2) / (Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8))| ≤ _
  have hden_pos : 0 < Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8) :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (pow_pos (by nlinarith) 3)) (by positivity)
  rw [abs_div, abs_of_pos hden_pos]
  have hnum_le : |32 * v ^ 4 * (24 - v ^ 2)| ≤ 32 * 6 ^ 4 * 12 := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4))]
    have h24 : |24 - v ^ 2| ≤ 12 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hv4_le : v ^ 4 ≤ 6 ^ 4 := pow_le_pow_left₀ (by linarith) hv_le 4
    nlinarith [abs_nonneg (24 - v ^ 2)]
  have hsq8 : Real.sqrt (8 * s) = Real.sqrt 8 * Real.sqrt s := Real.sqrt_mul (by norm_num) s
  have hsq8_ge : 2 ≤ Real.sqrt 8 := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 8 := Real.sqrt_le_sqrt (by norm_num)
  calc |32 * v ^ 4 * (24 - v ^ 2)| / (Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8))
      ≤ (32 * 6 ^ 4 * 12) / (Real.sqrt (8 * s) * 8 ^ 3 * 24) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ ≤ (32 * 6 ^ 4 * 12) / ((2 * Real.sqrt s) * 8 ^ 3 * 24) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [hsq8]
        nlinarith [Real.sqrt_nonneg s]
    _ ≤ 21 / Real.sqrt s := by
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hs)]
        nlinarith [Real.sqrt_pos.mpr hs]

lemma BReal_bound_large {s : ℝ} (hs : 1 ≤ s) :
    |BReal s| ≤ 64 / s ^ 3 := by
  set v := vReal s
  have hv_ge : 2 * s + 2 ≤ v := by
    change 2 * s + 2 ≤ (1 + s) + Real.sqrt ((1 + s) ^ 2 + 8)
    have h1 : 1 + s ≤ Real.sqrt ((1 + s) ^ 2 + 8) := by
      calc 1 + s = Real.sqrt ((1 + s) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt ((1 + s) ^ 2 + 8) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hv5 : 5 ≤ v := by
    change 5 ≤ (1 + s) + Real.sqrt ((1 + s) ^ 2 + 8)
    have hsq3 : 3 ≤ Real.sqrt ((1 + s) ^ 2 + 8) := by
      calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt ((1 + s) ^ 2 + 8) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hv16_ge : (1 / 2 : ℝ) * v ≤ Real.sqrt (v ^ 2 - 16) := by
    calc (1 / 2 : ℝ) * v = Real.sqrt (((1 / 2 : ℝ) * v) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (v ^ 2 - 16) := Real.sqrt_le_sqrt (by nlinarith)
  have hv8_ge : (1 / 2 : ℝ) * v ^ 2 ≤ v ^ 2 - 8 := by nlinarith
  have hv8p_ge : v ^ 2 ≤ v ^ 2 + 8 := by linarith
  have hnum_le : |32 * v ^ 4 * (24 - v ^ 2)| ≤ 32 * v ^ 6 := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4))]
    have h24 : |24 - v ^ 2| ≤ v ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hmul : 32 * v ^ 4 * |24 - v ^ 2| ≤ 32 * v ^ 4 * v ^ 2 :=
      mul_le_mul_of_nonneg_left h24 (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 4))
    linarith [show 32 * v ^ 4 * v ^ 2 = 32 * v ^ 6 by ring]
  have hden_ge : (1 / 16 : ℝ) * v ^ 9 ≤
      Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8) := by
    have hpow : ((1 / 2 : ℝ) * v ^ 2) ^ 3 ≤ (v ^ 2 - 8) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hv8_ge 3
    have h1 := mul_le_mul hv16_ge hpow (by positivity) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul h1 hv8p_ge (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by nlinarith) 3))
    linarith [show ((1 / 2 : ℝ) * v) * ((1 / 2 : ℝ) * v ^ 2) ^ 3 * v ^ 2 = (1 / 16 : ℝ) * v ^ 9 by ring]
  unfold BReal
  change |32 * v ^ 4 * (24 - v ^ 2) / (Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8))| ≤ _
  have hden_pos : 0 < Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8) :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (pow_pos (by nlinarith) 3)) (by positivity)
  rw [abs_div, abs_of_pos hden_pos]
  have hv3 : 8 * s ^ 3 ≤ v ^ 3 := by
    have : (2 * s) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith
  calc |32 * v ^ 4 * (24 - v ^ 2)| / (Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8))
      ≤ (32 * v ^ 6) / ((1 / 16 : ℝ) * v ^ 9) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos (by norm_num) (pow_pos (by linarith) 9)) hden_ge
    _ = 512 / v ^ 3 := by field_simp [(by linarith : v ≠ 0)]; ring
    _ ≤ 512 / (8 * s ^ 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hv3
    _ = 64 / s ^ 3 := by ring

lemma continuousOn_BReal : ContinuousOn BReal (Ioi 0) := by
  intro s hs
  have hv4 : 4 < vReal s := vReal_gt_four (mem_Ioi.mp hs)
  have hcv : ContinuousAt vReal s := by unfold vReal; fun_prop
  have hden : Real.sqrt (vReal s ^ 2 - 16) * (vReal s ^ 2 - 8) ^ 3 * (vReal s ^ 2 + 8) ≠ 0 := by
    have h1 : 0 < Real.sqrt (vReal s ^ 2 - 16) := Real.sqrt_pos.mpr (by nlinarith)
    have h2 : 0 < vReal s ^ 2 - 8 := by nlinarith
    positivity
  unfold BReal
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.div ?_ ?_ hden
  · exact (continuousAt_const.mul (hcv.pow 4)).mul (continuousAt_const.sub (hcv.pow 2))
  · exact ((Real.continuous_sqrt.continuousAt.comp ((hcv.pow 2).sub continuousAt_const)).mul
      (((hcv.pow 2).sub continuousAt_const).pow 3)).mul ((hcv.pow 2).add continuousAt_const)

lemma integrableOn_one_add_mul_abs_BReal :
    IntegrableOn (fun s : ℝ => (1 + s) * |BReal s|) (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun s : ℝ => (42 : ℝ) * s ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume := by
      have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).const_mul 42
    refine Integrable.mono' hdom
      (((continuousOn_const.add continuousOn_id).mul continuousOn_BReal.abs).mono
        Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hs.1]) (abs_nonneg _))]
    have h1 := BReal_bound_small hs.1 hs.2
    rw [Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    calc (1 + s) * |BReal s| ≤ 2 * (21 / Real.sqrt s) :=
          mul_le_mul (by linarith [hs.2]) h1 (abs_nonneg _) (by norm_num)
      _ = 42 / Real.sqrt s := by ring
  · have hdom : IntegrableOn (fun s : ℝ => (128 : ℝ) * s ^ (-(2 : ℝ))) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) zero_lt_one).const_mul 128
    refine Integrable.mono' hdom
      (((continuousOn_const.add continuousOn_id).mul continuousOn_BReal.abs).mono
        (Set.Ioi_subset_Ioi zero_le_one) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : 1 ≤ s := le_of_lt hs
    have hs0 : 0 < s := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
    have h1 := BReal_bound_large hs1
    rw [Real.rpow_neg hs0.le, show s ^ (2 : ℝ) = s ^ 2 by norm_cast, ← div_eq_mul_inv]
    calc (1 + s) * |BReal s| ≤ (2 * s) * (64 / s ^ 3) :=
          mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith)
      _ = 128 / s ^ 2 := by field_simp [hs0.ne']; ring

lemma integrableOn_BReal : IntegrableOn BReal (Ioi 0) volume := by
  refine Integrable.mono' integrableOn_one_add_mul_abs_BReal
    (continuousOn_BReal.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs]
  have hs0 : 0 < s := mem_Ioi.mp hs
  nlinarith [abs_nonneg (BReal s)]

lemma integral_BReal : ∫ s in Ioi (0 : ℝ), BReal s = 1 := by
  have h := integral_Ioi_zero_of_hasDerivAt_of_tendsto_real
    (f := fun s => -PReal s) (f' := BReal) (a := -1) (b := 0)
    (fun s hs => by simpa using (hasDerivAt_PReal (mem_Ioi.mp hs)).neg)
    continuousOn_BReal
    integrableOn_BReal
    (by simpa using tendsto_PReal_atZero.neg)
    (by simpa using tendsto_PReal_atTop.neg)
  linarith

-- Exact moment identity: ∫_{s > 0} (1 + s) * BReal s ds = 0.
lemma integral_one_add_mul_BReal : ∫ s in Ioi (0 : ℝ), (1 + s) * BReal s = 0 := by
  let A : ℝ → ℝ := fun s => 8 * Real.sqrt (vReal s ^ 2 - 16) / (vReal s ^ 2 - 8)
  have hA_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt A ((1 + s) * BReal s) s := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    set v := vReal s
    have hv4 : 4 < v := vReal_gt_four hs0
    have hv16 : 0 < v ^ 2 - 16 := by nlinarith
    have hv8 : 0 < v ^ 2 - 8 := by nlinarith
    have hv_id := vReal_identities hs0
    have hζ_pos : 0 < Real.sqrt ((1 + s) ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
    have hdv := hasDerivAt_vReal hs0
    have hdv_eq : v / Real.sqrt ((1 + s) ^ 2 + 8) = 2 * v ^ 2 / (v ^ 2 + 8) := by
      field_simp [hζ_pos.ne', (by positivity : v ^ 2 + 8 ≠ 0)]
      linarith [hv_id.2]
    rw [hdv_eq] at hdv
    have hd_sq : HasDerivAt (fun x => Real.sqrt (vReal x ^ 2 - 16))
        (1 / (2 * Real.sqrt (v ^ 2 - 16)) * (2 * v * (2 * v ^ 2 / (v ^ 2 + 8)))) s := by
      have h1 : HasDerivAt (fun x => vReal x ^ 2 - 16) (2 * v * (2 * v ^ 2 / (v ^ 2 + 8))) s := by
        simpa using (hdv.pow 2).sub_const 16
      simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hv16.ne').comp s h1
    have hd_den : HasDerivAt (fun x => vReal x ^ 2 - 8) (2 * v * (2 * v ^ 2 / (v ^ 2 + 8))) s := by
      simpa using (hdv.pow 2).sub_const 8
    have hd_A := (hd_sq.const_mul 8).div hd_den hv8.ne'
    convert hd_A using 1
    unfold BReal
    change (1 + s) * (32 * v ^ 4 * (24 - v ^ 2) /
      (Real.sqrt (v ^ 2 - 16) * (v ^ 2 - 8) ^ 3 * (v ^ 2 + 8))) =
      (8 * (1 / (2 * Real.sqrt (v ^ 2 - 16)) * (2 * v * (2 * v ^ 2 / (v ^ 2 + 8)))) *
        (v ^ 2 - 8) -
      8 * Real.sqrt (v ^ 2 - 16) * (2 * v * (2 * v ^ 2 / (v ^ 2 + 8)))) / (v ^ 2 - 8) ^ 2
    have hz_eq : 1 + s = (v ^ 2 - 8) / (2 * v) := by
      field_simp [(by linarith : v ≠ 0)]; linarith [hv_id.1]
    rw [hz_eq]
    have hsq_ne : Real.sqrt (v ^ 2 - 16) ≠ 0 := (Real.sqrt_pos.mpr hv16).ne'
    have hsq2 : Real.sqrt (v ^ 2 - 16) ^ 2 = v ^ 2 - 16 := Real.sq_sqrt hv16.le
    have hv0 : v ≠ 0 := by linarith
    have hv8p : v ^ 2 + 8 ≠ 0 := by positivity
    field_simp [hsq_ne, hv8.ne', hv0, hv8p]
    nlinarith [hsq2]
  have hA_zero : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hv_lim : Tendsto vReal (𝓝[>] (0 : ℝ)) (𝓝 4) := by
      have hc : ContinuousAt vReal 0 := by unfold vReal; fun_prop
      have h0 : vReal 0 = 4 := by
        unfold vReal; norm_num
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h := ((tendsto_const_nhds (x := (8 : ℝ))).mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((hv_lim.pow 2).sub (tendsto_const_nhds (x := (16 : ℝ)))))).div
      ((hv_lim.pow 2).sub (tendsto_const_nhds (x := (8 : ℝ)))) (by norm_num)
    have hval : 8 * Real.sqrt (4 ^ 2 - 16) / (4 ^ 2 - 8) = 0 := by norm_num
    simpa [A, hval] using h
  have hA_top : Tendsto A atTop (𝓝 0) := by
    have hbound : ∀ s : ℝ, 1 ≤ s → 0 ≤ A s ∧ A s ≤ 8 / s := by
      intro s hs
      have hv4 : 4 < vReal s := vReal_gt_four (by linarith)
      have hv_ge : 2 * s + 2 ≤ vReal s := by
        unfold vReal
        have h1 : 1 + s ≤ Real.sqrt ((1 + s) ^ 2 + 8) := by
          calc 1 + s = Real.sqrt ((1 + s) ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt ((1 + s) ^ 2 + 8) := Real.sqrt_le_sqrt (by linarith)
        linarith
      refine ⟨div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by nlinarith), ?_⟩
      unfold A
      have hsq_le : Real.sqrt (vReal s ^ 2 - 16) ≤ vReal s := by
        calc Real.sqrt (vReal s ^ 2 - 16) ≤ Real.sqrt (vReal s ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = vReal s := Real.sqrt_sq (by linarith)
      have hden_ge : (1 / 2 : ℝ) * vReal s ^ 2 ≤ vReal s ^ 2 - 8 := by nlinarith
      calc 8 * Real.sqrt (vReal s ^ 2 - 16) / (vReal s ^ 2 - 8)
          ≤ 8 * vReal s / ((1 / 2 : ℝ) * vReal s ^ 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
        _ = 16 / vReal s := by field_simp [(by linarith : vReal s ≠ 0)]; ring
        _ ≤ 16 / (2 * s) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = 8 / s := by ring
    have hlim : Tendsto (fun s : ℝ => 8 / s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (8 : ℝ))).mul tendsto_inv_atTop_zero
    exact squeeze_zero' (eventually_atTop.mpr ⟨1, fun s hs => (hbound s hs).1⟩)
      (eventually_atTop.mpr ⟨1, fun s hs => (hbound s hs).2⟩) hlim
  have hint : IntegrableOn (fun s : ℝ => (1 + s) * BReal s) (Ioi 0) volume := by
    refine Integrable.mono' integrableOn_one_add_mul_abs_BReal
      (((continuousOn_const.add continuousOn_id).mul continuousOn_BReal).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [mem_Ioi.mp hs])]
  have h := integral_Ioi_zero_of_hasDerivAt_of_tendsto_real hA_deriv
    ((continuousOn_const.add continuousOn_id).mul continuousOn_BReal) hint hA_zero hA_top
  linarith

-- Helper 0: short lip integral bound on [1 - δ, 1 + δ] at x ≠ 0.
private lemma branchCut_short_lip_bound {t δ x : ℝ} (ht : 0 < t)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hx : x ≠ 0) :
    let f : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * FC z
    ‖∫ y in (1 - δ)..(1 + δ), f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 8 * Real.sqrt δ := by
  intro f
  have hf_diff : ∀ z ∈ slitOmega, 0 ≤ z.im → DifferentiableAt ℂ f z := by
    intro z hz hy
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (I * (t : ℂ) * w)) z := by fun_prop
    exact h1.mul (differentiableAt_FC_of_mem_slitOmega_upper hz hy)
  have hf_norm_le : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ ‖FC z‖ := by
    intro z hy
    simp only [f, norm_mul, Complex.norm_exp]
    have hre : (I * (t : ℂ) * z).re = -t * z.im := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hcont_v : ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    rw [uIcc_of_le hab] at hy
    have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ slitOmega := by
      rw [mem_slitOmega_iff]; constructor <;> right <;> simp [hx]
    have hlin : ContinuousAt (fun u : ℝ => (x : ℂ) + (u : ℂ) * I) y := by fun_prop
    exact ((hf_diff _ hmem (by simp; linarith [hy.1])).continuousAt.comp
      (f := fun u : ℝ => (x : ℂ) + (u : ℂ) * I) hlin).continuousWithinAt
  have hsplit_s : (∫ y in (1 - δ)..(1 + δ), f ((x : ℂ) + (y : ℂ) * I)) =
      (∫ y in (1 - δ)..1, f ((x : ℂ) + (y : ℂ) * I)) +
      (∫ y in (1 : ℝ)..(1 + δ), f ((x : ℂ) + (y : ℂ) * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_v (1 - δ) 1 (by linarith) (by linarith))
      (hcont_v 1 (1 + δ) (by norm_num) (by linarith))).symm
  rw [hsplit_s]
  have hbot_half : ‖∫ y in (1 - δ)..1, f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 4 * Real.sqrt δ := by
    have hdom : IntervalIntegrable (fun y : ℝ => 2 / Real.sqrt (1 - y)) volume (1 - δ) 1 := by
      have h1 : IntervalIntegrable (fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ))) volume 0 δ :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
      have h2 : IntervalIntegrable (fun y : ℝ => 2 * (1 - y) ^ (-(1 / 2 : ℝ))) volume (1 - δ) 1 := by
        have hsub := (h1.comp_sub_left (1 : ℝ)).symm
        simpa only [sub_zero] using hsub
      refine h2.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [uIoc_of_le (by linarith : 1 - δ ≤ 1)] at hy
      rw [Real.rpow_neg (by linarith [hy.2]), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have hne1 : ∀ᵐ (y : ℝ) ∂volume, y ≠ 1 := by
      rw [ae_iff]; simp
    have hle : ∀ᵐ (y : ℝ) ∂volume, y ∈ Ioc (1 - δ) 1 →
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 2 / Real.sqrt (1 - y) := by
      filter_upwards [hne1] with y hyne hy
      have hylt : y < 1 := lt_of_le_of_ne hy.2 hyne
      have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ slitOmega := by
        rw [mem_slitOmega_iff]; constructor <;> right <;> simp [hx]
      have h1 := (hf_norm_le _ (by simp; linarith [hy.1])).trans
        (norm_FC_le_inv_sqrt hmem (by simp; linarith [hy.1]) (by simp; linarith))
      simpa [abs_of_pos (sub_pos.mpr hylt)] using h1
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
      (by linarith : 1 - δ ≤ 1) hle hdom
    refine hnorm_le.trans_eq ?_
    have hcomp : ∫ y in (1 - δ)..1, 2 / Real.sqrt (1 - y) =
        ∫ u in (0 : ℝ)..δ, 2 * u ^ (-(1 / 2 : ℝ)) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := 1 - δ) (b := 1)
      simp only [sub_self, sub_sub_cancel] at h
      rw [← h]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le (by linarith : 1 - δ ≤ 1)] at hy
      rw [Real.rpow_neg (by linarith [hy.2]), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [hcomp, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    rw [Real.zero_rpow (by norm_num), sub_zero]
    have : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
    rw [this, ← Real.sqrt_eq_rpow]; ring
  have htop_half : ‖∫ y in (1 : ℝ)..(1 + δ), f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 4 * Real.sqrt δ := by
    have hdom : IntervalIntegrable (fun y : ℝ => 2 / Real.sqrt (y - 1)) volume 1 (1 + δ) := by
      have h1 : IntervalIntegrable (fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ))) volume 0 δ :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
      have h2 : IntervalIntegrable (fun y : ℝ => 2 * (y - 1) ^ (-(1 / 2 : ℝ))) volume 1 (1 + δ) := by
        have hsub := h1.comp_sub_right (1 : ℝ)
        simpa only [zero_add, add_comm δ 1] using hsub
      refine h2.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [uIoc_of_le (by linarith : (1 : ℝ) ≤ 1 + δ)] at hy
      rw [Real.rpow_neg (by linarith [hy.1]), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have hle : ∀ y ∈ Ioc (1 : ℝ) (1 + δ),
        ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 2 / Real.sqrt (y - 1) := by
      intro y hy
      have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ slitOmega := by
        rw [mem_slitOmega_iff]; constructor <;> right <;> simp [hx]
      have h1 := (hf_norm_le _ (by simp; linarith [hy.1])).trans
        (norm_FC_le_inv_sqrt hmem (by simp; linarith [hy.1]) (by simp; linarith [hy.1]))
      have habs : |1 - y| = y - 1 := by rw [abs_sub_comm, abs_of_pos (by linarith [hy.1])]
      simpa [habs] using h1
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le
      (by linarith : (1 : ℝ) ≤ 1 + δ)
      (ae_of_all _ fun y hy => hle y hy)
      hdom
    refine hnorm_le.trans_eq ?_
    have hcomp : ∫ y in (1 : ℝ)..(1 + δ), 2 / Real.sqrt (y - 1) =
        ∫ u in (0 : ℝ)..δ, 2 * u ^ (-(1 / 2 : ℝ)) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := 1) (b := 1 + δ)
      simp only [sub_self, add_sub_cancel_left] at h
      rw [← h]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with y hy
      rw [uIoc_of_le (by linarith : (1 : ℝ) ≤ 1 + δ)] at hy
      rw [Real.rpow_neg (by linarith [hy.1]), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rw [hcomp, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    rw [Real.zero_rpow (by norm_num), sub_zero]
    have : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
    rw [this, ← Real.sqrt_eq_rpow]; ring
  exact (norm_add_le _ _).trans (by linarith)

-- Helper 0b: outer rectangle edge bounds at height R and |x| = R.
private lemma branchCut_outer_h_bound {t R a b : ℝ} (ht : 0 < t) (hR : 2 ≤ R)
    (hab : a ≤ b) (hlen : b - a ≤ R) (hside : 0 < a ∨ b < 0) :
    let f : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * FC z
    ‖∫ x in a..b, f ((x : ℂ) + (R : ℂ) * I)‖ ≤ 16 / R ^ 2 := by
  intro f
  have hf_norm_le : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ ‖FC z‖ := by
    intro z hy
    simp only [f, norm_mul, Complex.norm_exp]
    have hre : (I * (t : ℂ) * z).re = -t * z.im := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hle : ∀ x ∈ uIoc a b, ‖f ((x : ℂ) + (R : ℂ) * I)‖ ≤ 16 / R ^ 3 := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hmem : ((x : ℂ) + (R : ℂ) * I) ∈ slitOmega := by
      rw [mem_slitOmega_iff]
      rcases hside with ha | hb
      · constructor <;> right <;> simp <;> linarith [hx.1]
      · constructor <;> right <;> simp <;> linarith [hx.2]
    have hnorm_ge : R ≤ ‖(x : ℂ) + (R : ℂ) * I‖ := by
      calc R = |((x : ℂ) + (R : ℂ) * I).im| := by simp [abs_of_pos (by linarith : 0 < R)]
        _ ≤ ‖(x : ℂ) + (R : ℂ) * I‖ := Complex.abs_im_le_norm _
    refine (hf_norm_le _ (by simp; linarith)).trans ?_
    refine (norm_FC_le_inv_cube hmem (by simp; linarith) (by linarith)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by linarith) hnorm_ge 3)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  calc ‖∫ x in a..b, f ((x : ℂ) + (R : ℂ) * I)‖ ≤ (16 / R ^ 3) * (b - a) := h1
    _ ≤ (16 / R ^ 3) * R := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 16 / R ^ 2 := by field_simp [(by linarith : R ≠ 0)]

private lemma branchCut_outer_v_bound {t R x : ℝ} (ht : 0 < t) (hR : 2 ≤ R) (hx : |x| = R) :
    let f : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * FC z
    ‖∫ y in (0 : ℝ)..R, f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 16 / R ^ 2 := by
  intro f
  have hf_norm_le : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ ‖FC z‖ := by
    intro z hy
    simp only [f, norm_mul, Complex.norm_exp]
    have hre : (I * (t : ℂ) * z).re = -t * z.im := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hle : ∀ y ∈ uIoc (0 : ℝ) R, ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 16 / R ^ 3 := by
    intro y hy
    rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ R)] at hy
    have hxne : x ≠ 0 := fun h => by rw [h, abs_zero] at hx; linarith
    have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ slitOmega := by
      rw [mem_slitOmega_iff]; constructor <;> right <;> simp [hxne]
    have hnorm_ge : R ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      calc R = |((x : ℂ) + (y : ℂ) * I).re| := by simp [hx]
        _ ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
    refine (hf_norm_le _ (by simp; linarith [hy.1])).trans ?_
    refine (norm_FC_le_inv_cube hmem (by simp; linarith [hy.1]) (by linarith)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by linarith) hnorm_ge 3)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [sub_zero, abs_of_pos (by linarith : 0 < R)] at h1
  calc ‖∫ y in (0 : ℝ)..R, f ((x : ℂ) + (y : ℂ) * I)‖ ≤ (16 / R ^ 3) * R := h1
    _ = 16 / R ^ 2 := by field_simp [(by linarith : R ≠ 0)]

-- Helper 1a for branch-cut deformation: exact 3-rectangle algebraic identity.
private lemma branchCut_eps_decomp {t R δ ε : ℝ} (hR : 2 ≤ R)
    (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hεδ : ε < δ) :
    let f : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * FC z
    (∫ x in (-R)..R, f (x : ℂ)) -
      I * (∫ s in δ..(R - 1),
        (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I))) =
      (∫ x in (-ε)..ε, f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)) +
      I * (∫ y in (1 - δ)..(1 + δ), f ((ε : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (1 - δ)..(1 + δ), f (-(ε : ℂ) + (y : ℂ) * I)) +
      (∫ x in ε..R, f ((x : ℂ) + (R : ℂ) * I)) +
      (∫ x in (-R)..(-ε), f ((x : ℂ) + (R : ℂ) * I)) -
      I * (∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * I)) +
      I * (∫ y in (0 : ℝ)..R, f (-(R : ℂ) + (y : ℂ) * I)) := by
  intro f
  have hf_diff : ∀ z ∈ slitOmega, 0 ≤ z.im → DifferentiableAt ℂ f z := by
    intro z hz hy
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (I * (t : ℂ) * w)) z := by fun_prop
    exact h1.mul (differentiableAt_FC_of_mem_slitOmega_upper hz hy)
  have hεR : ε < R := by linarith
  have hR1 : (∫ x in (-R)..R, f ((x : ℂ) + (0 : ℝ) * I)) -
      (∫ x in (-R)..R, f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)) +
      I * (∫ y in (0 : ℝ)..(1 - δ), f ((R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (0 : ℝ)..(1 - δ), f (-(R : ℂ) + (y : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((-R : ℝ) + (0 : ℝ) * I) ((R : ℝ) + ((1 - δ : ℝ) : ℂ) * I) (by
        intro z hz
        have him : z.im ∈ uIcc (0 : ℝ) (1 - δ) := by simpa using hz.2
        rw [uIcc_of_le (by linarith)] at him
        have hmem : z ∈ slitOmega := by
          rw [mem_slitOmega_iff]; constructor <;> left <;> linarith [him.1, him.2]
        exact (hf_diff z hmem him.1).differentiableWithinAt)
    simpa [smul_eq_mul] using h
  have hR2 : (∫ x in ε..R, f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)) -
      (∫ x in ε..R, f ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y in (1 - δ)..R, f ((R : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (1 - δ)..R, f ((ε : ℂ) + (y : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((ε : ℝ) + ((1 - δ : ℝ) : ℂ) * I) ((R : ℝ) + (R : ℂ) * I) (by
        intro z hz
        have hre : z.re ∈ uIcc ε R := by simpa using hz.1
        have him : z.im ∈ uIcc (1 - δ) R := by simpa using hz.2
        rw [uIcc_of_le (by linarith)] at hre
        rw [uIcc_of_le (by linarith)] at him
        have hmem : z ∈ slitOmega := by
          rw [mem_slitOmega_iff]; constructor <;> right <;> linarith [hre.1]
        exact (hf_diff z hmem (by linarith [him.1])).differentiableWithinAt)
    simpa [smul_eq_mul] using h
  have hR3 : (∫ x in (-R)..(-ε), f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)) -
      (∫ x in (-R)..(-ε), f ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y in (1 - δ)..R, f (-(ε : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (1 - δ)..R, f (-(R : ℂ) + (y : ℂ) * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((-R : ℝ) + ((1 - δ : ℝ) : ℂ) * I) ((-ε : ℝ) + (R : ℂ) * I) (by
        intro z hz
        have hre : z.re ∈ uIcc (-R) (-ε) := by simpa using hz.1
        have him : z.im ∈ uIcc (1 - δ) R := by simpa using hz.2
        rw [uIcc_of_le (by linarith)] at hre
        rw [uIcc_of_le (by linarith)] at him
        have hmem : z ∈ slitOmega := by
          rw [mem_slitOmega_iff]; constructor <;> right <;> linarith [hre.2]
        exact (hf_diff z hmem (by linarith [him.1])).differentiableWithinAt)
    simpa [smul_eq_mul] using h
  have hcont_h : ∀ (y : ℝ), 0 ≤ y → y ≠ 1 → ∀ (a b : ℝ),
      (y < 1 ∨ (0 < a ∧ a ≤ b) ∨ (a ≤ b ∧ b < 0)) →
      IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro y hy _ a b hcond
    refine ContinuousOn.intervalIntegrable fun x hx => ?_
    have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ slitOmega := by
      rw [mem_slitOmega_iff]
      rcases hcond with hylt | ⟨ha, hab⟩ | ⟨hab, hb⟩
      · constructor <;> left <;> simp <;> linarith
      · rw [uIcc_of_le hab] at hx
        constructor <;> right <;> simp <;> linarith [hx.1]
      · rw [uIcc_of_le hab] at hx
        constructor <;> right <;> simp <;> linarith [hx.2]
    have hlin : ContinuousAt (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) x := by fun_prop
    exact ((hf_diff _ hmem (by simp [hy])).continuousAt.comp
      (f := fun u : ℝ => (u : ℂ) + (y : ℂ) * I) hlin).continuousWithinAt
  have hcont_v : ∀ (x : ℝ), x ≠ 0 → ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume a b := by
    intro x hx a b ha hab
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    rw [uIcc_of_le hab] at hy
    have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ slitOmega := by
      rw [mem_slitOmega_iff]; constructor <;> right <;> simp [hx]
    have hlin : ContinuousAt (fun u : ℝ => (x : ℂ) + (u : ℂ) * I) y := by fun_prop
    exact ((hf_diff _ hmem (by simp; linarith [hy.1])).continuousAt.comp
      (f := fun u : ℝ => (x : ℂ) + (u : ℂ) * I) hlin).continuousWithinAt
  have hbridge : (∫ x in (-R)..(-ε), f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)) +
      (∫ x in (-ε)..ε, f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)) +
      (∫ x in ε..R, f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)) =
      ∫ x in (-R)..R, f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_h (1 - δ) (by linarith) (by linarith) (-R) (-ε) (Or.inl (by linarith)))
      (hcont_h (1 - δ) (by linarith) (by linarith) (-ε) ε (Or.inl (by linarith)))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_h (1 - δ) (by linarith) (by linarith) (-R) ε (Or.inl (by linarith)))
      (hcont_h (1 - δ) (by linarith) (by linarith) ε R (Or.inl (by linarith)))
    rw [h12, h123]
  have hvR : (∫ y in (0 : ℝ)..(1 - δ), f ((R : ℂ) + (y : ℂ) * I)) +
      (∫ y in (1 - δ)..R, f ((R : ℂ) + (y : ℂ) * I)) =
      ∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_v R (by linarith) 0 (1 - δ) le_rfl (by linarith))
      (hcont_v R (by linarith) (1 - δ) R (by linarith) (by linarith))
  have hvNegR : (∫ y in (0 : ℝ)..(1 - δ), f (-(R : ℂ) + (y : ℂ) * I)) +
      (∫ y in (1 - δ)..R, f (-(R : ℂ) + (y : ℂ) * I)) =
      ∫ y in (0 : ℝ)..R, f (-(R : ℂ) + (y : ℂ) * I) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_v (-R) (by linarith) 0 (1 - δ) le_rfl (by linarith))
      (hcont_v (-R) (by linarith) (1 - δ) R (by linarith) (by linarith))
    simpa only [Complex.ofReal_neg] using h1
  have hlip_split_R : (∫ y in (1 - δ)..R, f ((ε : ℂ) + (y : ℂ) * I)) =
      (∫ y in (1 - δ)..(1 + δ), f ((ε : ℂ) + (y : ℂ) * I)) +
      (∫ y in (1 + δ)..R, f ((ε : ℂ) + (y : ℂ) * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_v ε hε0.ne' (1 - δ) (1 + δ) (by linarith) (by linarith))
      (hcont_v ε hε0.ne' (1 + δ) R (by linarith) (by linarith))).symm
  have hlip_split_L : (∫ y in (1 - δ)..R, f (-(ε : ℂ) + (y : ℂ) * I)) =
      (∫ y in (1 - δ)..(1 + δ), f (-(ε : ℂ) + (y : ℂ) * I)) +
      (∫ y in (1 + δ)..R, f (-(ε : ℂ) + (y : ℂ) * I)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_v (-ε) (by linarith) (1 - δ) (1 + δ) (by linarith) (by linarith))
      (hcont_v (-ε) (by linarith) (1 + δ) R (by linarith) (by linarith))
    simpa only [Complex.ofReal_neg] using h1.symm
  have hshift_lip : (∫ y in (1 + δ)..R, f ((ε : ℂ) + (y : ℂ) * I)) -
      (∫ y in (1 + δ)..R, f (-(ε : ℂ) + (y : ℂ) * I)) =
      ∫ s in δ..(R - 1),
        (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) := by
    rw [← intervalIntegral.integral_sub
      (hcont_v ε hε0.ne' (1 + δ) R (by linarith) (by linarith))
      (by simpa only [Complex.ofReal_neg] using
        hcont_v (-ε) (by linarith) (1 + δ) R (by linarith) (by linarith))]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun y : ℝ => f ((ε : ℂ) + (y : ℂ) * I) - f (-(ε : ℂ) + (y : ℂ) * I))
      (1 : ℝ) (a := δ) (b := R - 1)
    simpa [add_sub_cancel] using hcomp.symm
  have hbot : (∫ x in (-R)..R, f ((x : ℂ) + (0 : ℝ) * I)) = ∫ x in (-R)..R, f (x : ℂ) := by
    simp
  rw [hbot] at hR1
  linear_combination hR1 + hR2 + hR3 - hbridge - I * hvR + I * hvNegR +
    I * hlip_split_R - I * hlip_split_L + I * hshift_lip

-- Helper 1b for branch-cut deformation: three-rectangle bound for fixed R ≥ 2, δ ∈ (0, 1/2), ε ∈ (0, δ).
private lemma branchCut_eps_bound {t R δ ε : ℝ} (ht : 0 < t) (hR : 2 ≤ R)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε0 : 0 < ε) (hεδ : ε < δ) :
    let f : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * FC z
    ‖(∫ x in (-R)..R, f (x : ℂ)) -
      I * (∫ s in δ..(R - 1),
        (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)))‖ ≤
    96 / R ^ 2 + 16 * Real.sqrt δ + 4 * ε / Real.sqrt δ := by
  intro f
  have hf_norm_le : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ ‖FC z‖ := by
    intro z hy
    simp only [f, norm_mul, Complex.norm_exp]
    have hre : (I * (t : ℂ) * z).re = -t * z.im := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [branchCut_eps_decomp hR hδ1 hε0 hεδ]
  -- 1) Bridge [-ε, ε] at height 1 - δ: ≤ 4 * ε / √δ.
  have ht1 : ‖∫ x in (-ε)..ε, f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)‖ ≤
      4 * ε / Real.sqrt δ := by
    have hle : ∀ x ∈ uIoc (-ε) ε,
        ‖f ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I)‖ ≤ 2 / Real.sqrt δ := by
      intro x _
      have hmem : ((x : ℂ) + ((1 - δ : ℝ) : ℂ) * I) ∈ slitOmega := by
        rw [mem_slitOmega_iff]; constructor <;> left <;> simp <;> linarith
      have h1 := (hf_norm_le _ (by simp; linarith)).trans
        (norm_FC_le_inv_sqrt hmem (by simp; linarith) (by simp; linarith))
      simpa [abs_of_pos hδ0] using h1
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [sub_neg_eq_add, abs_of_pos (by linarith)] at h1
    linarith [show (2 / Real.sqrt δ) * (ε + ε) = 4 * ε / Real.sqrt δ by ring]
  -- 2 & 3) Short lips [1 - δ, 1 + δ] at ±ε: each ≤ 8 * √δ.
  have ht2 : ‖I * ∫ y in (1 - δ)..(1 + δ), f ((ε : ℂ) + (y : ℂ) * I)‖ ≤ 8 * Real.sqrt δ := by
    rw [norm_mul, Complex.norm_I, one_mul]; exact branchCut_short_lip_bound ht hδ0 hδ1 hε0.ne'
  have ht3 : ‖I * ∫ y in (1 - δ)..(1 + δ), f (-(ε : ℂ) + (y : ℂ) * I)‖ ≤ 8 * Real.sqrt δ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    simpa only [Complex.ofReal_neg] using
      branchCut_short_lip_bound ht hδ0 hδ1 (neg_ne_zero.mpr hε0.ne')
  -- 4-7) Outer edges: each ≤ 16 / R^2.
  have ht4 : ‖∫ x in ε..R, f ((x : ℂ) + (R : ℂ) * I)‖ ≤ 16 / R ^ 2 :=
    branchCut_outer_h_bound ht hR (by linarith) (by linarith) (Or.inl hε0)
  have ht5 : ‖∫ x in (-R)..(-ε), f ((x : ℂ) + (R : ℂ) * I)‖ ≤ 16 / R ^ 2 :=
    branchCut_outer_h_bound ht hR (by linarith) (by linarith) (Or.inr (by linarith))
  have ht6 : ‖I * ∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * I)‖ ≤ 16 / R ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact branchCut_outer_v_bound (x := R) ht hR (abs_of_pos (by linarith))
  have ht7 : ‖I * ∫ y in (0 : ℝ)..R, f (-(R : ℂ) + (y : ℂ) * I)‖ ≤ 16 / R ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    simpa only [Complex.ofReal_neg] using
      branchCut_outer_v_bound (x := -R) ht hR (by rw [abs_neg, abs_of_pos (by linarith)])
  have h7_le : ∀ a b c d e g h : ℂ,
      ‖a + b - c + d + e - g + h‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖g‖ + ‖h‖ := fun a b c d e g h => by
    calc ‖a + b - c + d + e - g + h‖
        ≤ ‖a + b - c + d + e - g‖ + ‖h‖ := norm_add_le _ _
      _ ≤ ‖a + b - c + d + e‖ + ‖g‖ + ‖h‖ := by linarith [norm_sub_le (a + b - c + d + e) g]
      _ ≤ ‖a + b - c + d‖ + ‖e‖ + ‖g‖ + ‖h‖ := by linarith [norm_add_le (a + b - c + d) e]
      _ ≤ ‖a + b - c‖ + ‖d‖ + ‖e‖ + ‖g‖ + ‖h‖ := by linarith [norm_add_le (a + b - c) d]
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖g‖ + ‖h‖ := by linarith [norm_sub_le (a + b) c]
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖g‖ + ‖h‖ := by linarith [norm_add_le a b]
  have h64 : 64 / R ^ 2 ≤ 96 / R ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine (h7_le _ _ _ _ _ _ _).trans ?_
  have hsum : 4 * ε / Real.sqrt δ + 8 * Real.sqrt δ + 8 * Real.sqrt δ +
      16 / R ^ 2 + 16 / R ^ 2 + 16 / R ^ 2 + 16 / R ^ 2 ≤
      96 / R ^ 2 + 16 * Real.sqrt δ + 4 * ε / Real.sqrt δ := by
    have h4 : 16 / R ^ 2 + 16 / R ^ 2 + 16 / R ^ 2 + 16 / R ^ 2 = 64 / R ^ 2 := by ring
    linarith [h64, h4]
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    ht1 ht2) ht3) ht4) ht5) ht6) ht7).trans hsum

-- Helper 2: let ε → 0+ via DCT on [δ, R - 1].
private lemma branchCut_delta_bound {t R δ : ℝ} (ht : 0 < t) (hR : 2 ≤ R)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let f : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * FC z
    ‖(∫ x in (-R)..R, f (x : ℂ)) -
      ∫ s in δ..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)‖ ≤
    96 / R ^ 2 + 16 * Real.sqrt δ := by
  intro f
  have hf_diff : ∀ z ∈ slitOmega, 0 ≤ z.im → DifferentiableAt ℂ f z := by
    intro z hz hy
    have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (I * (t : ℂ) * w)) z := by fun_prop
    exact h1.mul (differentiableAt_FC_of_mem_slitOmega_upper hz hy)
  let lipDom : ℝ → ℝ := fun s =>
    4 / (Real.sqrt (s * (s + 2)) * (1 + s * (s + 2)) ^ (3 / 4 : ℝ) *
      (9 + s * (s + 2)) ^ (1 / 4 : ℝ))
  have hlip_bound : ∀ (ε s : ℝ), 0 < ε → 0 < s →
      ‖I * (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I))‖ ≤
        Real.exp (-t * (1 + s)) * lipDom s := by
    intro ε s hε hs
    have hside : ∀ (x : ℝ), x ≠ 0 →
        ‖f ((x : ℂ) + ((1 + s : ℝ) : ℂ) * I)‖ ≤ Real.exp (-t * (1 + s)) * (lipDom s / 2) := by
      intro x hx
      set z : ℂ := (x : ℂ) + ((1 + s : ℝ) : ℂ) * I
      have hz_mem : z ∈ slitOmega := by rw [mem_slitOmega_iff]; simp [z, hx]
      have hz_im : z.im = 1 + s := by simp [z]
      have hre : (I * (t : ℂ) * z).re = -t * (1 + s) := by simp [z, Complex.mul_re]
      simp only [f, norm_mul, Complex.norm_exp, hre]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hg1 : s + 2 ≤ ‖1 - I * z‖ := by
        have h1 : (1 - I * z).re = 2 + s := by simp [z]; ring
        calc s + 2 = |(1 - I * z).re| := by rw [h1, abs_of_pos (by linarith)]; ring
          _ ≤ ‖1 - I * z‖ := Complex.abs_re_le_norm _
      have hg2 : s ≤ ‖1 + I * z‖ := by
        have h2 : (1 + I * z).re = -s := by simp [z]
        calc s = |(1 + I * z).re| := by rw [h2, abs_neg, abs_of_pos hs]
          _ ≤ ‖1 + I * z‖ := Complex.abs_re_le_norm _
      have hg_ge : Real.sqrt (s * (s + 2)) ≤ ‖gC z‖ := by
        rw [norm_gC]
        exact Real.sqrt_le_sqrt (by rw [mul_comm]; exact mul_le_mul hg1 hg2 hs.le (norm_nonneg _))
      have hg2_ge : s * (s + 2) ≤ ‖gC z‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_ge 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      refine (norm_FC_le_of_re_pos hz_mem (by linarith [hz_im])).trans ?_
      have h1 : (1 + s * (s + 2)) ^ (3 / 4 : ℝ) ≤ (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h3 : (9 + s * (s + 2)) ^ (1 / 4 : ℝ) ≤ (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hden : Real.sqrt (s * (s + 2)) * (1 + s * (s + 2)) ^ (3 / 4 : ℝ) *
            (9 + s * (s + 2)) ^ (1 / 4 : ℝ) ≤
          ‖gC z‖ * (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) * (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ) := by
        have ha := mul_le_mul hg_ge h1 (by positivity) (norm_nonneg _)
        exact mul_le_mul ha h3 (by positivity) (mul_nonneg (norm_nonneg _) (by positivity))
      simp only [lipDom]
      calc 2 / (‖gC z‖ * (1 + ‖gC z‖ ^ 2) ^ (3 / 4 : ℝ) * (9 + ‖gC z‖ ^ 2) ^ (1 / 4 : ℝ))
          ≤ 2 / (Real.sqrt (s * (s + 2)) * (1 + s * (s + 2)) ^ (3 / 4 : ℝ) *
              (9 + s * (s + 2)) ^ (1 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ = _ := by ring
    rw [norm_mul, Complex.norm_I, one_mul]
    have htri := norm_sub_le (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I))
      (f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I))
    have hpos := hside ε hε.ne'
    have hneg := hside (-ε) (neg_ne_zero.mpr hε.ne')
    simp only [Complex.ofReal_neg] at hneg
    linarith
  have hlip_lim : Tendsto (fun ε : ℝ =>
      I * ∫ s in δ..(R - 1),
        (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in δ..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ))) := by
    have hrew : ∀ ε : ℝ,
        I * ∫ s in δ..(R - 1),
          (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) =
        ∫ s in Ioc δ (R - 1),
          I * (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) := by
      intro ε
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    simp_rw [hrew]
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hdom_const : ∀ s ∈ Ioc δ (R - 1),
        Real.exp (-t * (1 + s)) * lipDom s ≤ 4 / Real.sqrt (δ * (δ + 2)) := by
      intro s hs
      have hs0 : 0 < s := lt_trans hδ0 hs.1
      have hexp : Real.exp (-t * (1 + s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : 1 ≤ (1 + s * (s + 2)) ^ (3 / 4 : ℝ) :=
        Real.one_le_rpow (by nlinarith) (by norm_num)
      have h3 : 1 ≤ (9 + s * (s + 2)) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by nlinarith) (by norm_num)
      have hsq : Real.sqrt (δ * (δ + 2)) ≤ Real.sqrt (s * (s + 2)) :=
        Real.sqrt_le_sqrt (by nlinarith [hs.1])
      have hlip_le : lipDom s ≤ 4 / Real.sqrt (δ * (δ + 2)) := by
        unfold lipDom
        refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) ?_
        have h13 : 1 ≤ (1 + s * (s + 2)) ^ (3 / 4 : ℝ) * (9 + s * (s + 2)) ^ (1 / 4 : ℝ) := by nlinarith
        calc Real.sqrt (δ * (δ + 2)) ≤ Real.sqrt (s * (s + 2)) := hsq
          _ ≤ Real.sqrt (s * (s + 2)) * ((1 + s * (s + 2)) ^ (3 / 4 : ℝ) * (9 + s * (s + 2)) ^ (1 / 4 : ℝ)) :=
              le_mul_of_one_le_right (Real.sqrt_nonneg _) h13
          _ = _ := by ring
      calc Real.exp (-t * (1 + s)) * lipDom s ≤ 1 * lipDom s :=
            mul_le_mul_of_nonneg_right hexp (by unfold lipDom; positivity)
        _ = lipDom s := one_mul _
        _ ≤ 4 / Real.sqrt (δ * (δ + 2)) := hlip_le
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => 4 / Real.sqrt (δ * (δ + 2))) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := mem_Ioi.mp hε
      have hcont : ContinuousOn (fun s : ℝ =>
          I * (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)))
          (Ioc δ (R - 1)) := by
        intro s hs
        have hmem1 : ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) ∈ slitOmega := by
          rw [mem_slitOmega_iff]; constructor <;> right <;> simp [hε0.ne']
        have hmem2 : (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) ∈ slitOmega := by
          rw [mem_slitOmega_iff]; constructor <;> right <;> simp [hε0.ne']
        have hlin1 : ContinuousAt (fun u : ℝ => (ε : ℂ) + ((1 + u : ℝ) : ℂ) * I) s := by fun_prop
        have hlin2 : ContinuousAt (fun u : ℝ => -(ε : ℂ) + ((1 + u : ℝ) : ℂ) * I) s := by fun_prop
        have h1 := (hf_diff _ hmem1 (by simp; linarith [hs.1])).continuousAt.comp
          (f := fun u : ℝ => (ε : ℂ) + ((1 + u : ℝ) : ℂ) * I) hlin1
        have h2 := (hf_diff _ hmem2 (by simp; linarith [hs.1])).continuousAt.comp
          (f := fun u : ℝ => -(ε : ℂ) + ((1 + u : ℝ) : ℂ) * I) hlin2
        exact (continuousAt_const.mul (h1.sub h2)).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hlip_bound ε s (mem_Ioi.mp hε) (lt_trans hδ0 hs.1)).trans (hdom_const s hs)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := lt_trans hδ0 hs.1
      have hexp1 : Tendsto (fun ε : ℝ => Complex.exp (I * (t : ℂ) * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)))
          (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-((t * (1 + s) : ℝ) : ℂ)))) := by
        have hc : ContinuousAt (fun ε : ℝ =>
            Complex.exp (I * (t : ℂ) * ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I))) 0 := by fun_prop
        convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) using 3
        push_cast; linear_combination -(t : ℂ) * (1 + (s : ℂ)) * Complex.I_sq
      have hexp2 : Tendsto (fun ε : ℝ => Complex.exp (I * (t : ℂ) * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)))
          (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-((t * (1 + s) : ℝ) : ℂ)))) := by
        have hc : ContinuousAt (fun ε : ℝ =>
            Complex.exp (I * (t : ℂ) * (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I))) 0 := by fun_prop
        convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) using 3
        push_cast; linear_combination -(t : ℂ) * (1 + (s : ℂ)) * Complex.I_sq
      have hR_lim := tendsto_FC_right_lip hs0
      have hL_lim : Tendsto (fun ε : ℝ => FC (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)) (𝓝[>] (0 : ℝ))
          (𝓝 (conj (2 / ((I * (Real.sqrt (s * (s + 2)) : ℂ)) *
            (1 + I * (Real.sqrt (s * (s + 2)) : ℂ)) ^ (3 / 2 : ℂ) *
            (3 + I * (Real.sqrt (s * (s + 2)) : ℂ)) ^ (1 / 2 : ℂ))))) := by
        have hconj := Complex.continuous_conj.continuousAt.tendsto.comp hR_lim
        refine hconj.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        dsimp only [Function.comp_apply]
        have hmem : ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) ∈ slitOmega := by
          rw [mem_slitOmega_iff]; simp [(mem_Ioi.mp hε).ne']
        have hneg : -conj ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) = -(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [← FC_neg_conj hmem (by simp; linarith), hneg]
      have h1 := (tendsto_const_nhds (x := I)).mul ((hexp1.mul hR_lim).sub (hexp2.mul hL_lim))
      have htarget : I * (Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) *
          (2 / ((I * (Real.sqrt (s * (s + 2)) : ℂ)) *
            (1 + I * (Real.sqrt (s * (s + 2)) : ℂ)) ^ (3 / 2 : ℂ) *
            (3 + I * (Real.sqrt (s * (s + 2)) : ℂ)) ^ (1 / 2 : ℂ))) -
          Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) *
          conj (2 / ((I * (Real.sqrt (s * (s + 2)) : ℂ)) *
            (1 + I * (Real.sqrt (s * (s + 2)) : ℂ)) ^ (3 / 2 : ℂ) *
            (3 + I * (Real.sqrt (s * (s + 2)) : ℂ)) ^ (1 / 2 : ℂ)))) =
          Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ) := by
        have hdiff := tendsto_nhds_unique (tendsto_lip_diff hs0) (tendsto_const_nhds.mul (hR_lim.sub hL_lim))
        rw [← Btilde_eq_BReal hs0, hdiff]
        ring
      rwa [htarget] at h1
  have hlhs_lim : Tendsto (fun ε : ℝ =>
      ‖(∫ x in (-R)..R, f (x : ℂ)) -
        I * (∫ s in δ..(R - 1),
          (f ((ε : ℂ) + ((1 + s : ℝ) : ℂ) * I) - f (-(ε : ℂ) + ((1 + s : ℝ) : ℂ) * I)))‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 ‖(∫ x in (-R)..R, f (x : ℂ)) -
        ∫ s in δ..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)‖) :=
    (tendsto_const_nhds.sub hlip_lim).norm
  have hrhs_lim : Tendsto (fun ε : ℝ => 96 / R ^ 2 + 16 * Real.sqrt δ + 4 * ε / Real.sqrt δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (96 / R ^ 2 + 16 * Real.sqrt δ)) := by
    have hc : ContinuousAt (fun ε : ℝ => 96 / R ^ 2 + 16 * Real.sqrt δ + 4 * ε / Real.sqrt δ) 0 := by
      fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (by filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
        exact branchCut_eps_bound ht hR hδ0 hδ1 hε.1 hε.2)

-- Helper 3: let δ → 0+ in branchCut_delta_bound.
private lemma branchCut_R_bound {t R : ℝ} (ht : 0 < t) (hR : 2 ≤ R) :
    let f : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * FC z
    ‖(∫ x in (-R)..R, f (x : ℂ)) -
      ∫ s in (0 : ℝ)..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)‖ ≤
    96 / R ^ 2 := by
  intro f
  have hint_B_Ioc : IntegrableOn
      (fun s : ℝ => Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)) (Ioc 0 (R - 1)) volume := by
    refine ((integrableOn_BReal.mono_set Set.Ioc_subset_Ioi_self).norm).mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
        (((Complex.continuous_ofReal.comp_continuousOn continuousOn_BReal).mono
          Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-((t * (1 + s) : ℝ) : ℂ)).re = -t * (1 + s) := by simp
      rw [hre]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
  have hint_B : IntegrableOn
      (fun s : ℝ => Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)) (uIcc 0 (R - 1)) volume := by
    rw [uIcc_of_le (by linarith)]
    exact hint_B_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hlim_δ : Tendsto (fun δ : ℝ =>
      ∫ s in δ..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in (0 : ℝ)..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ))) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left hint_B
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ R - 1)] at hc
    have h1 : ContinuousWithinAt (fun δ : ℝ =>
        ∫ s in δ..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ))
        (Icc 0 (R - 1)) 0 := hc 0 (left_mem_Icc.mpr (by linarith))
    refine h1.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < R - 1)] with δ hδ
    exact ⟨hδ.1.le, hδ.2.le⟩
  have hlhs : Tendsto (fun δ : ℝ =>
      ‖(∫ x in (-R)..R, f (x : ℂ)) -
        ∫ s in δ..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 ‖(∫ x in (-R)..R, f (x : ℂ)) -
        ∫ s in (0 : ℝ)..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)‖) :=
    (tendsto_const_nhds.sub hlim_δ).norm
  have hrhs : Tendsto (fun δ : ℝ => 96 / R ^ 2 + 16 * Real.sqrt δ) (𝓝[>] (0 : ℝ))
      (𝓝 (96 / R ^ 2)) := by
    have hc : ContinuousAt (fun δ : ℝ => 96 / R ^ 2 + 16 * Real.sqrt δ) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
        exact branchCut_delta_bound ht hR hδ.1 hδ.2)

-- Three-rectangle branch-cut deformation theorem:
-- For all t > 0, charFun muZ t = ∫_{s > 0} exp (-t * (1 + s)) * BReal s ds.
theorem charFun_muZ_eq_branchCut {t : ℝ} (ht : 0 < t) :
    charFun muZ t = ∫ s in Ioi (0 : ℝ), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ) := by
  let f : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * FC z
  have hint_f : Integrable (fun x : ℝ => f (x : ℂ)) volume := by
    have hcongr : (fun x : ℝ => f (x : ℂ)) =
        fun x : ℝ => Complex.exp (I * (t : ℂ) * (x : ℂ)) * (fZ x : ℂ) := by
      ext x; simp [f, FC_ofReal]
    rw [hcongr]
    refine integrable_fZ.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).mul
        (Complex.continuous_ofReal.comp continuous_fZ)).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fZ_pos x)]
      have h1 : ‖Complex.exp (I * (t : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show I * (t : ℂ) * (x : ℂ) = (((t * x : ℝ) : ℂ) * I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
  have hint_B_all : IntegrableOn
      (fun s : ℝ => Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)) (Ioi 0) volume := by
    refine integrableOn_BReal.norm.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
        ((Complex.continuous_ofReal.comp_continuousOn continuousOn_BReal).aestronglyMeasurable
          measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-((t * (1 + s) : ℝ) : ℂ)).re = -t * (1 + s) := by simp
      rw [hre]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs]))
  have hlim_lhs : Tendsto (fun R : ℝ => ∫ x in (-R)..R, f (x : ℂ)) atTop
      (𝓝 (∫ x : ℝ, f (x : ℂ))) :=
    intervalIntegral_tendsto_integral hint_f tendsto_neg_atTop_atBot tendsto_id
  have hlim_rhs : Tendsto (fun R : ℝ =>
      ∫ s in (0 : ℝ)..(R - 1), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_B_all
      (tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun R hR => by linarith⟩)
  have hlim_zero : Tendsto (fun R : ℝ => 96 / R ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (96 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  have hnorm_zero : ‖(∫ x : ℝ, f (x : ℂ)) -
      ∫ s in Ioi (0 : ℝ), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto (hlim_lhs.sub hlim_rhs).norm hlim_zero
      (eventually_atTop.mpr ⟨2, fun R hR => branchCut_R_bound ht hR⟩)
  have heq_f : ∫ x : ℝ, f (x : ℂ) =
      ∫ s in Ioi (0 : ℝ), Complex.exp (-((t * (1 + s) : ℝ) : ℂ)) * (BReal s : ℂ) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
  rw [← heq_f, charFun_apply_real]
  unfold muZ
  rw [integral_withDensity_eq_integral_toReal_smul continuous_fZ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [f]
  rw [ENNReal.toReal_ofReal (fZ_pos x).le, Complex.real_smul, FC_ofReal]
  ring_nf

-- ============================================================================
-- Section 5: Extension of phiZ to Closed Right Half-Plane {Re t ≥ 0}
-- ============================================================================

noncomputable def phiZ (t : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), Complex.exp (-t * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ)

noncomputable def C1_const : ℝ :=
  ∫ s in Ioi (0 : ℝ), (1 + s) * |BReal s|

lemma C1_const_pos : 0 < C1_const := by
  have hnn : 0 ≤ C1_const := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    mul_nonneg (by linarith [mem_Ioi.mp hs]) (abs_nonneg _)
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
        mul_nonneg (by linarith [mem_Ioi.mp hs]) (abs_nonneg _))
      integrableOn_one_add_mul_abs_BReal).mp h0.symm
    have hB0 : ∫ s in Ioi (0 : ℝ), BReal s = 0 := by
      have h1 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), BReal s = 0 := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with s hs hpos
        have hpos1 : (1 + s) ≠ 0 := by linarith [mem_Ioi.mp hpos]
        exact abs_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hpos1)
      exact integral_eq_zero_of_ae h1
    linarith [integral_BReal]
  · exact hpos

lemma phiZ_zero : phiZ 0 = 1 := by
  unfold phiZ
  simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
  change ∫ s in Ioi (0 : ℝ), Complex.ofRealCLM (BReal s) = 1
  rw [Complex.ofRealCLM.integral_comp_comm integrableOn_BReal]
  simp [integral_BReal]

lemma phiZ_ofReal_eq_charFun {t : ℝ} (ht : 0 ≤ t) :
    phiZ (t : ℂ) = charFun muZ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [phiZ_zero, charFun_zero]
  · rw [charFun_muZ_eq_branchCut hpos]
    unfold phiZ
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    push_cast; ring_nf

lemma phiZ_conj {t : ℂ} : phiZ (conj t) = conj (phiZ t) := by
  unfold phiZ
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp [← Complex.exp_conj]

lemma norm_phiZ_sub_one_le {t : ℂ} (ht : 0 ≤ t.re) :
    ‖phiZ t - 1‖ ≤ C1_const * ‖t‖ := by
  have hB_meas : AEStronglyMeasurable (fun s : ℝ => (BReal s : ℂ)) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_BReal).aestronglyMeasurable
      measurableSet_Ioi
  have hint_t : IntegrableOn
      (fun s : ℝ => Complex.exp (-t * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ)) (Ioi 0) volume := by
    refine integrableOn_BReal.norm.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hB_meas
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      have hre : (-t * ((1 + s : ℝ) : ℂ)).re = -t.re * (1 + s) := by simp
      rw [hre]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs]))
  have hint_1 : IntegrableOn (fun s : ℝ => (BReal s : ℂ)) (Ioi 0) volume :=
    Complex.ofRealCLM.integrable_comp integrableOn_BReal
  have hsub : phiZ t - 1 =
      ∫ s in Ioi (0 : ℝ), (Complex.exp (-t * ((1 + s : ℝ) : ℂ)) - 1) * (BReal s : ℂ) := by
    calc phiZ t - 1 = phiZ t - phiZ 0 := by rw [phiZ_zero]
      _ = (∫ s in Ioi (0 : ℝ), Complex.exp (-t * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ)) -
            (∫ s in Ioi (0 : ℝ), (BReal s : ℂ)) := by
          unfold phiZ; simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
      _ = ∫ s in Ioi (0 : ℝ),
            (Complex.exp (-t * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ) - (BReal s : ℂ)) :=
          (integral_sub hint_t hint_1).symm
      _ = ∫ s in Ioi (0 : ℝ), (Complex.exp (-t * ((1 + s : ℝ) : ℂ)) - 1) * (BReal s : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
  rw [hsub]
  have hexp_lip : ∀ w : ℂ, 0 ≤ w.re → ‖Complex.exp (-w) - 1‖ ≤ ‖w‖ := by
    intro w hw
    have hftc : Complex.exp (-w) - 1 = ∫ u in (0 : ℝ)..1, (-w) * Complex.exp (-(u : ℂ) * w) := by
      have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * w))
            ((-w) * Complex.exp (-(u : ℂ) * w)) u := by
        intro u _
        have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * w) (-w) u := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := u)).neg).mul_const w
          simpa using this
        have h2 := hasDerivAt_comp_real_complex (Complex.hasDerivAt_exp _) h1
        simpa [mul_comm] using h2
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      simpa using h.symm
    rw [hftc]
    have hle : ∀ u ∈ uIoc (0 : ℝ) 1, ‖(-w) * Complex.exp (-(u : ℂ) * w)‖ ≤ ‖w‖ := by
      intro u hu
      rw [uIoc_of_le zero_le_one] at hu
      rw [norm_mul, norm_neg, Complex.norm_exp]
      have hre : (-(u : ℂ) * w).re = -u * w.re := by simp
      rw [hre]
      exact mul_le_of_le_one_right (norm_nonneg w)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simpa using h1
  have hint_sub : IntegrableOn
      (fun s : ℝ => (Complex.exp (-t * ((1 + s : ℝ) : ℂ)) - 1) * (BReal s : ℂ)) (Ioi 0) volume :=
    (hint_t.sub hint_1).congr (by filter_upwards with s; dsimp; ring)
  calc ‖∫ s in Ioi (0 : ℝ), (Complex.exp (-t * ((1 + s : ℝ) : ℂ)) - 1) * (BReal s : ℂ)‖
      ≤ ∫ s in Ioi (0 : ℝ), ‖(Complex.exp (-t * ((1 + s : ℝ) : ℂ)) - 1) * (BReal s : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), ((1 + s) * |BReal s|) * ‖t‖ := by
        refine setIntegral_mono_on hint_sub.norm
          (integrableOn_one_add_mul_abs_BReal.mul_const ‖t‖) measurableSet_Ioi fun s hs => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hw : 0 ≤ (t * ((1 + s : ℝ) : ℂ)).re := by simp; nlinarith [mem_Ioi.mp hs]
        have h1 := hexp_lip (t * ((1 + s : ℝ) : ℂ)) hw
        rw [← neg_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [mem_Ioi.mp hs])] at h1
        have h2 : ‖Complex.exp (-t * ((1 + s : ℝ) : ℂ)) - 1‖ ≤ (1 + s) * ‖t‖ := by
          simpa [mul_comm] using h1
        calc ‖Complex.exp (-t * ((1 + s : ℝ) : ℂ)) - 1‖ * |BReal s|
            ≤ ((1 + s) * ‖t‖) * |BReal s| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
          _ = ((1 + s) * |BReal s|) * ‖t‖ := by ring
    _ = C1_const * ‖t‖ := by rw [integral_mul_const]; rfl

lemma continuousOn_phiZ : ContinuousOn phiZ {t : ℂ | 0 ≤ t.re} := by
  intro t₀ _
  rw [ContinuousWithinAt]
  have hB_meas : AEStronglyMeasurable (fun s : ℝ => (BReal s : ℂ)) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_BReal).aestronglyMeasurable
      measurableSet_Ioi
  refine tendsto_integral_filter_of_dominated_convergence (fun s => |BReal s|) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hB_meas
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-t * ((1 + s : ℝ) : ℂ)).re = -t.re * (1 + s) := by simp
    rw [hre]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [mem_setOf.mp ht, mem_Ioi.mp hs]))
  · exact integrableOn_BReal.abs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hc : Continuous (fun t : ℂ => Complex.exp (-t * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ)) := by
      fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

lemma differentiableOn_phiZ : DifferentiableOn ℂ phiZ {t : ℂ | 0 < t.re} := by
  intro t₀ ht₀
  have ht₀' : 0 < t₀.re := mem_setOf.mp ht₀
  have hB_meas : AEStronglyMeasurable (fun s : ℝ => (BReal s : ℂ)) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_BReal).aestronglyMeasurable
      measurableSet_Ioi
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable
      (fun s : ℝ => Complex.exp (-t * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ))
      (volume.restrict (Ioi 0)) := fun t =>
    ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hB_meas
  have hF_int : IntegrableOn
      (fun s : ℝ => Complex.exp (-t₀ * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ)) (Ioi 0) volume := by
    refine integrableOn_BReal.norm.mono' (hF_meas t₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : (-t₀ * ((1 + s : ℝ) : ℂ)).re = -t₀.re * (1 + s) := by simp
    rw [hre]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs]))
  have hF'_meas : AEStronglyMeasurable
      (fun s : ℝ => (-((1 + s : ℝ) : ℂ)) * Complex.exp (-t₀ * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ))
      (volume.restrict (Ioi 0)) := by
    have hc : Continuous (fun s : ℝ =>
        (-((1 + s : ℝ) : ℂ)) * Complex.exp (-t₀ * ((1 + s : ℝ) : ℂ))) := by fun_prop
    exact hc.aestronglyMeasurable.mul hB_meas
  have hhd : HasDerivAt phiZ
      (∫ s in Ioi (0 : ℝ), (-((1 + s : ℝ) : ℂ)) * Complex.exp (-t₀ * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ))
      t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := t₀.re / 2)
      (F := fun t s => Complex.exp (-t * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ))
      (F' := fun t s => (-((1 + s : ℝ) : ℂ)) * Complex.exp (-t * ((1 + s : ℝ) : ℂ)) * (BReal s : ℂ))
      (bound := fun s => (1 + s) * |BReal s|)
      (half_pos ht₀')
      (Eventually.of_forall hF_meas) hF_int hF'_meas ?_
      integrableOn_one_add_mul_abs_BReal ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
      have htre : 0 < t.re := by
        have hd : ‖t - t₀‖ < t₀.re / 2 := Metric.mem_ball.mp ht
        have h1 : |t.re - t₀.re| ≤ ‖t - t₀‖ := by
          simpa using Complex.abs_re_le_norm (t - t₀)
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 hd)).1]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith [mem_Ioi.mp hs]),
        Complex.norm_exp]
      have hre : (-t * ((1 + s : ℝ) : ℂ)).re = -t.re * (1 + s) := by simp
      rw [hre]
      have hexp : Real.exp (-t.re * (1 + s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs])
      calc (1 + s) * Real.exp (-t.re * (1 + s)) * |BReal s|
          ≤ (1 + s) * 1 * |BReal s| := by
            have h1 : 0 ≤ 1 + s := by linarith [mem_Ioi.mp hs]
            gcongr
        _ = (1 + s) * |BReal s| := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ t _
      have h1 : HasDerivAt (fun w : ℂ => -w * ((1 + s : ℝ) : ℂ)) (-((1 + s : ℝ) : ℂ)) t := by
        simpa using (hasDerivAt_neg t).mul_const ((1 + s : ℝ) : ℂ)
      have h2 := ((Complex.hasDerivAt_exp _).comp t h1).mul_const (BReal s : ℂ)
      convert h2 using 1; ring
  exact hhd.differentiableAt.differentiableWithinAt

end FrontierRL.TsallisFTPL344

end Stage2A_BranchCut

-- =============================================================================
-- Stage 2B: Contour Rotation, Uniform Asymptotics, and Non-Oscillatory Laplace Representation Psi(y)
-- =============================================================================
section Stage2B_Rotation

open scoped BigOperators Topology ComplexConjugate
open MeasureTheory Set Filter Complex

namespace FrontierRL.TsallisFTPL344

-- ============================================================================
-- Section 1: Analytic Continuation of P(s) and B(s) to U_Q4 ⊇ Q4_bar \ {0}
-- ============================================================================

noncomputable def zetaC (z : ℂ) : ℂ :=
  (z ^ 2 + 8) ^ (1 / 2 : ℂ)

noncomputable def vC (z : ℂ) : ℂ :=
  z + zetaC z

noncomputable def SC (z : ℂ) : ℂ :=
  (vC z - 4) ^ (1 / 2 : ℂ) * (vC z + 4) ^ (1 / 2 : ℂ)

noncomputable def PC (s : ℂ) : ℂ :=
  1 - vC (1 + s) * SC (1 + s) / (4 * (1 + s) ^ 2)

noncomputable def BC (s : ℂ) : ℂ :=
  2 * (24 - vC (1 + s) ^ 2) / (SC (1 + s) * (1 + s) ^ 3 * zetaC (1 + s))

def Q4_bar : Set ℂ :=
  {s : ℂ | 0 ≤ s.re ∧ s.im ≤ 0}

def Q1_bar : Set ℂ :=
  {t : ℂ | 0 ≤ t.re ∧ 0 ≤ t.im}

def U_Q4 : Set ℂ :=
  {s : ℂ | (1 + s) ^ 2 + 8 ∈ slitPlane ∧
    vC (1 + s) - 4 ∈ slitPlane ∧
    vC (1 + s) + 4 ∈ slitPlane ∧
    (1 + s) ≠ 0 ∧ zetaC (1 + s) ≠ 0}

-- Helper: two complex numbers with positive real part and equal squares are equal.
lemma eq_of_sq_eq_of_re_pos {a b : ℂ} (hsq : a ^ 2 = b ^ 2) (ha : 0 < a.re) (hb : 0 < b.re) :
    a = b := by
  have h0 : (a - b) * (a + b) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp h0 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre := congr_arg Complex.re hadd
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith

lemma zetaC_sq {z : ℂ} (h : z ^ 2 + 8 ∈ slitPlane) : zetaC z ^ 2 = z ^ 2 + 8 :=
  cpow_half_sq (slitPlane_ne_zero h)

lemma vC_identities {z : ℂ} (h : z ^ 2 + 8 ∈ slitPlane) :
    vC z ^ 2 - 8 = 2 * vC z * z ∧ vC z ^ 2 + 8 = 2 * vC z * zetaC z := by
  have hsq : zetaC z ^ 2 = z ^ 2 + 8 := zetaC_sq h
  unfold vC
  exact ⟨by linear_combination hsq, by linear_combination -hsq⟩

lemma SC_sq {z : ℂ} (h1 : vC z - 4 ∈ slitPlane) (h2 : vC z + 4 ∈ slitPlane) :
    SC z ^ 2 = vC z ^ 2 - 16 := by
  unfold SC
  rw [mul_pow, cpow_half_sq (slitPlane_ne_zero h1), cpow_half_sq (slitPlane_ne_zero h2)]
  ring

lemma SC_ne_zero {z : ℂ} (h1 : vC z - 4 ∈ slitPlane) (h2 : vC z + 4 ∈ slitPlane) :
    SC z ≠ 0 := by
  unfold SC
  exact mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h1)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h2)))

-- Elementary square-root sign/norm relations on Q4_bar.
lemma sq_re_im_norm {w u : ℂ} (hsq : w ^ 2 = u) :
    2 * w.re ^ 2 = ‖u‖ + u.re ∧ 2 * w.re * w.im = u.im := by
  have hre : w.re ^ 2 - w.im ^ 2 = u.re := by
    have h := congr_arg Complex.re hsq
    simp only [sq, Complex.mul_re] at h; linarith
  have him : 2 * w.re * w.im = u.im := by
    have h := congr_arg Complex.im hsq
    simp only [sq, Complex.mul_im] at h; linarith
  have hn : w.re ^ 2 + w.im ^ 2 = ‖u‖ := by
    have h1 : ‖w‖ ^ 2 = ‖u‖ := by rw [← norm_pow, hsq]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    linarith
  exact ⟨by linarith, him⟩

-- Core geometry on Q4_bar split into sign and norm halves to keep heartbeats low.
lemma Q4_bar_signs {s : ℂ} (hs : s ∈ Q4_bar) :
    let z := 1 + s
    1 ≤ z.re ∧ z.im ≤ 0 ∧
    1 ≤ ‖z‖ ∧ ‖s‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + ‖s‖ ∧
    z ^ 2 + 8 ∈ slitPlane ∧
    z.re < (zetaC z).re ∧ (zetaC z).im ≤ 0 ∧
    (s.im < 0 → (zetaC z).im < 0) ∧
    2 * z.re < (vC z).re ∧ (vC z).im ≤ 0 ∧
    (s.im < 0 → (vC z).im < 0) ∧
    vC z + 4 ∈ slitPlane := by
  intro z
  have hsre : 0 ≤ s.re := hs.1
  have hsim : s.im ≤ 0 := hs.2
  have hzre : 1 ≤ z.re := by simp [z]; linarith
  have hzim : z.im ≤ 0 := by simp [z]; linarith
  have hznorm_sq : ‖z‖ ^ 2 = 1 + 2 * s.re + ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hznorm1 : 1 ≤ ‖z‖ := by
    have : 1 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖s‖]
    nlinarith [norm_nonneg z]
  have hznorm_ge_s : ‖s‖ ≤ ‖z‖ := by
    have : ‖s‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg s, norm_nonneg z]
  have hznorm_le : ‖z‖ ≤ 1 + ‖s‖ := by
    simpa [z] using norm_add_le (1 : ℂ) s
  have hz2_re : (z ^ 2 + 8).re = z.re ^ 2 - z.im ^ 2 + 8 := by
    simp [sq, Complex.mul_re]
  have hz2_im : (z ^ 2 + 8).im = 2 * z.re * z.im := by
    simp [sq, Complex.mul_im]; ring
  have hz2_slit : z ^ 2 + 8 ∈ slitPlane := by
    rcases eq_or_lt_of_le hzim with h0 | hlt
    · left; rw [hz2_re, h0]; nlinarith
    · right; rw [hz2_im]; nlinarith
  have hz2_norm_sq : ‖z ^ 2 + 8‖ ^ 2 = (‖z‖ ^ 2 - 8) ^ 2 + 32 * z.re ^ 2 := by
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hz2_re, hz2_im, hn]
    ring
  have hz2_norm_gt : ‖z‖ ^ 2 - 8 < ‖z ^ 2 + 8‖ := by
    have h1 : (‖z‖ ^ 2 - 8) ^ 2 < ‖z ^ 2 + 8‖ ^ 2 := by rw [hz2_norm_sq]; nlinarith
    nlinarith [norm_nonneg (z ^ 2 + 8)]
  have hζ_re_pos : 0 < (zetaC z).re := cpow_half_re_pos_of_mem_slitPlane hz2_slit
  obtain ⟨hζ_re_sq, hζ_im_eq⟩ := sq_re_im_norm (zetaC_sq hz2_slit)
  have hζ_re_gt : z.re < (zetaC z).re := by
    have h1 : 2 * z.re ^ 2 < 2 * (zetaC z).re ^ 2 := by
      rw [hζ_re_sq, hz2_re]
      have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      linarith [hz2_norm_gt, hn]
    nlinarith
  have hζ_im_le : (zetaC z).im ≤ 0 := by rw [hz2_im] at hζ_im_eq; nlinarith
  have hζ_im_lt : s.im < 0 → (zetaC z).im < 0 := by
    intro hlt; have hzim_lt : z.im < 0 := by simp [z]; linarith
    rw [hz2_im] at hζ_im_eq; nlinarith
  have hv_re_gt : 2 * z.re < (vC z).re := by simp only [vC, Complex.add_re]; linarith
  have hv_im_le : (vC z).im ≤ 0 := by simp only [vC, Complex.add_im]; linarith
  have hv_im_lt : s.im < 0 → (vC z).im < 0 := by
    intro hlt; have hzim_lt : z.im < 0 := by simp [z]; linarith
    simp only [vC, Complex.add_im]; linarith [hζ_im_lt hlt]
  have hv4_slit : vC z + 4 ∈ slitPlane := by
    left; simp only [Complex.add_re, Complex.re_ofNat]; linarith
  exact ⟨hzre, hzim, hznorm1, hznorm_ge_s, hznorm_le, hz2_slit, hζ_re_gt, hζ_im_le, hζ_im_lt,
    hv_re_gt, hv_im_le, hv_im_lt, hv4_slit⟩

lemma Q4_bar_norms {s : ℂ} (hs : s ∈ Q4_bar) :
    let z := 1 + s
    ‖z‖ / 2 ≤ ‖zetaC z‖ ∧ ‖zetaC z‖ ≤ 3 * ‖z‖ ∧
    ‖z‖ ≤ ‖vC z‖ ∧ ‖vC z‖ ≤ ‖vC z + 4‖ ∧ ‖vC z‖ ≤ 4 * ‖z‖ := by
  intro z
  have hb := Q4_bar_signs hs
  have hzre : 1 ≤ z.re := hb.1
  have hzim : z.im ≤ 0 := hb.2.1
  have hznorm1 : 1 ≤ ‖z‖ := hb.2.2.1
  have hz2_slit : z ^ 2 + 8 ∈ slitPlane := hb.2.2.2.2.2.1
  have hζ_re_gt : z.re < (zetaC z).re := hb.2.2.2.2.2.2.1
  have hζ_im_le : (zetaC z).im ≤ 0 := hb.2.2.2.2.2.2.2.1
  have hv_re_gt : 2 * z.re < (vC z).re := hb.2.2.2.2.2.2.2.2.2.1
  have hz2_norm_sq : ‖z ^ 2 + 8‖ ^ 2 = (‖z‖ ^ 2 - 8) ^ 2 + 32 * z.re ^ 2 := by
    have hz2_re : (z ^ 2 + 8).re = z.re ^ 2 - z.im ^ 2 + 8 := by simp [sq, Complex.mul_re]
    have hz2_im : (z ^ 2 + 8).im = 2 * z.re * z.im := by simp [sq, Complex.mul_im]; ring
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hz2_re, hz2_im, hn]; ring
  have hζ2 : ‖zetaC z‖ ^ 2 = ‖z ^ 2 + 8‖ := by
    rw [← norm_pow, zetaC_sq hz2_slit]
  have hζ_norm_ge : ‖z‖ / 2 ≤ ‖zetaC z‖ := by
    have h3 : ‖z‖ ^ 4 ≤ 3 * ‖z ^ 2 + 8‖ ^ 2 := by
      rw [hz2_norm_sq]
      have hsq : 0 ≤ (‖z‖ ^ 2 - 12) ^ 2 := sq_nonneg _
      nlinarith
    have h4 : ‖z‖ ^ 2 ≤ 4 * ‖z ^ 2 + 8‖ := by
      have : (‖z‖ ^ 2) ^ 2 ≤ (4 * ‖z ^ 2 + 8‖) ^ 2 := by nlinarith [sq_nonneg ‖z ^ 2 + 8‖]
      nlinarith [sq_nonneg ‖z‖, norm_nonneg (z ^ 2 + 8)]
    nlinarith [norm_nonneg (zetaC z), norm_nonneg z]
  have hζ_norm_le : ‖zetaC z‖ ≤ 3 * ‖z‖ := by
    have h1 : ‖z ^ 2 + 8‖ ≤ ‖z‖ ^ 2 + 8 := by
      calc ‖z ^ 2 + 8‖ ≤ ‖z ^ 2‖ + ‖(8 : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ ^ 2 + 8 := by rw [norm_pow]; norm_num
    nlinarith [norm_nonneg (zetaC z)]
  have hv_norm_ge : ‖z‖ ≤ ‖vC z‖ := by
    have h1 : ‖z‖ ^ 2 ≤ ‖vC z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [vC, Complex.add_re, Complex.add_im]
      nlinarith
    nlinarith [norm_nonneg z, norm_nonneg (vC z)]
  have hv4_norm_ge : ‖vC z‖ ≤ ‖vC z + 4‖ := by
    have h1 : ‖vC z‖ ^ 2 ≤ ‖vC z + 4‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
      nlinarith
    nlinarith [norm_nonneg (vC z), norm_nonneg (vC z + 4)]
  have hv_norm_le : ‖vC z‖ ≤ 4 * ‖z‖ := by
    calc ‖vC z‖ = ‖z + zetaC z‖ := rfl
      _ ≤ ‖z‖ + ‖zetaC z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 3 * ‖z‖ := by linarith
      _ = 4 * ‖z‖ := by ring
  exact ⟨hζ_norm_ge, hζ_norm_le, hv_norm_ge, hv4_norm_ge, hv_norm_le⟩

lemma Q4_bar_basic {s : ℂ} (hs : s ∈ Q4_bar) :
    let z := 1 + s
    1 ≤ z.re ∧ z.im ≤ 0 ∧
    1 ≤ ‖z‖ ∧ ‖s‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + ‖s‖ ∧
    z ^ 2 + 8 ∈ slitPlane ∧
    z.re < (zetaC z).re ∧ (zetaC z).im ≤ 0 ∧
    (s.im < 0 → (zetaC z).im < 0) ∧
    2 * z.re < (vC z).re ∧ (vC z).im ≤ 0 ∧
    (s.im < 0 → (vC z).im < 0) ∧
    vC z + 4 ∈ slitPlane ∧
    ‖z‖ / 2 ≤ ‖zetaC z‖ ∧ ‖zetaC z‖ ≤ 3 * ‖z‖ ∧
    ‖z‖ ≤ ‖vC z‖ ∧ ‖vC z‖ ≤ ‖vC z + 4‖ ∧ ‖vC z‖ ≤ 4 * ‖z‖ := by
  have h1 := Q4_bar_signs hs
  have h2 := Q4_bar_norms hs
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

lemma Q4_bar_sub_zero_subset_U_Q4 {s : ℂ} (hs : s ∈ Q4_bar) (hne : s ≠ 0) :
    s ∈ U_Q4 := by
  have hb := Q4_bar_basic hs
  refine ⟨hb.2.2.2.2.2.1, ?_, hb.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · -- vC (1 + s) - 4 ∈ slitPlane
    rcases eq_or_lt_of_le hs.2 with h0 | hlt
    · -- s.im = 0, so s.re > 0, z.re > 1, (vC z).re > 2 * z.re? Wait: z = 1 + s.re > 1 ⇒ (zetaC z).re > 3!
      have hsre_pos : 0 < s.re := by
        rcases eq_or_lt_of_le hs.1 with hr0 | hrp
        · exfalso; exact hne (Complex.ext hr0.symm h0)
        · exact hrp
      have hz_real : 1 + s = (((1 + s.re : ℝ) : ℂ)) := by
        apply Complex.ext <;> simp [h0]
      have hz2_real : (1 + s) ^ 2 + 8 = ((((1 + s.re) ^ 2 + 8 : ℝ) : ℂ)) := by
        rw [hz_real]; push_cast; ring
      have hζ_val : zetaC (1 + s) = ((Real.sqrt ((1 + s.re) ^ 2 + 8) : ℝ) : ℂ) := by
        unfold zetaC; rw [hz2_real, cpow_half_ofReal_pos (by positivity)]
      have hsq3 : 3 < Real.sqrt ((1 + s.re) ^ 2 + 8) := by
        rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
      left
      simp only [vC, Complex.sub_re, Complex.add_re, Complex.one_re, hζ_val,
        Complex.ofReal_re, Complex.re_ofNat]
      linarith
    · right
      simp only [Complex.sub_im, Complex.im_ofNat, sub_zero]
      exact (hb.2.2.2.2.2.2.2.2.2.2.2.1 hlt).ne
  · intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.zero_re] at hre
    linarith [hb.1]
  · intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.zero_re] at hre
    linarith [hb.1, hb.2.2.2.2.2.2.1]

-- Exact factorization: vC (1 + s) - 4 = s * (vC (1 + s) + 4) / (zetaC (1 + s) + 3).
lemma vC_sub_four_eq {s : ℂ} (hs : s ∈ Q4_bar) :
    vC (1 + s) - 4 = s * (vC (1 + s) + 4) / (zetaC (1 + s) + 3) := by
  have hb := Q4_bar_basic hs
  have hζ3_ne : zetaC (1 + s) + 3 ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith [hb.1, hb.2.2.2.2.2.2.1]
  rw [eq_div_iff hζ3_ne]
  have hsq : zetaC (1 + s) ^ 2 = (1 + s) ^ 2 + 8 := zetaC_sq hb.2.2.2.2.2.1
  unfold vC
  linear_combination hsq

-- Derivative P'(s) = -B(s) and differentiability of B on U_Q4.
lemma hasDerivAt_zetaC_shift {s : ℂ} (hs : s ∈ U_Q4) :
    HasDerivAt (fun w : ℂ => zetaC (1 + w)) ((1 + s) / zetaC (1 + s)) s := by
  have h1 : HasDerivAt (fun w : ℂ => (1 + w) ^ 2 + 8) (2 * (1 + s)) s := by
    have ha : HasDerivAt (fun w : ℂ => 1 + w) 1 s := (hasDerivAt_id s).const_add 1
    have hp := ha.pow 2
    simpa using hp.add_const 8
  have hcp : HasDerivAt (fun u : ℂ => u ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * ((1 + s) ^ 2 + 8) ^ ((1 / 2 : ℂ) - 1)) ((1 + s) ^ 2 + 8) :=
    (Complex.hasStrictDerivAt_cpow_const hs.1).hasDerivAt
  have hcomp := hcp.comp s h1
  convert hcomp using 1
  have hneg : ((1 + s) ^ 2 + 8) ^ ((1 / 2 : ℂ) - 1) = (zetaC (1 + s))⁻¹ := by
    have : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
    rw [this, Complex.cpow_neg]; rfl
  rw [hneg]
  field_simp [hs.2.2.2.2]

lemma hasDerivAt_vC_shift {s : ℂ} (hs : s ∈ U_Q4) :
    HasDerivAt (fun w : ℂ => vC (1 + w)) (vC (1 + s) / zetaC (1 + s)) s := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + w) 1 s := (hasDerivAt_id s).const_add 1
  have h2 := h1.add (hasDerivAt_zetaC_shift hs)
  convert h2 using 1
  unfold vC
  field_simp [hs.2.2.2.2]
  ring

lemma hasDerivAt_SC_shift {s : ℂ} (hs : s ∈ U_Q4) :
    HasDerivAt (fun w : ℂ => SC (1 + w)) (vC (1 + s) ^ 2 / (SC (1 + s) * zetaC (1 + s))) s := by
  have hdv := hasDerivAt_vC_shift hs
  have h1 : HasDerivAt (fun w : ℂ => (vC (1 + w) - 4) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * ((vC (1 + s) - 4) ^ (1 / 2 : ℂ))⁻¹ * (vC (1 + s) / zetaC (1 + s))) s := by
    have hcp : HasDerivAt (fun u : ℂ => u ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * (vC (1 + s) - 4) ^ ((1 / 2 : ℂ) - 1)) (vC (1 + s) - 4) :=
      (Complex.hasStrictDerivAt_cpow_const hs.2.1).hasDerivAt
    have hcomp := hcp.comp s (hdv.sub_const 4)
    convert hcomp using 1
    have : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
    rw [this, Complex.cpow_neg]
  have h2 : HasDerivAt (fun w : ℂ => (vC (1 + w) + 4) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * ((vC (1 + s) + 4) ^ (1 / 2 : ℂ))⁻¹ * (vC (1 + s) / zetaC (1 + s))) s := by
    have hcp : HasDerivAt (fun u : ℂ => u ^ (1 / 2 : ℂ))
        ((1 / 2 : ℂ) * (vC (1 + s) + 4) ^ ((1 / 2 : ℂ) - 1)) (vC (1 + s) + 4) :=
      (Complex.hasStrictDerivAt_cpow_const hs.2.2.1).hasDerivAt
    have hcomp := hcp.comp s (hdv.add_const 4)
    convert hcomp using 1
    have : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
    rw [this, Complex.cpow_neg]
  have hmul := h1.mul h2
  convert hmul using 1
  set a := (vC (1 + s) - 4) ^ (1 / 2 : ℂ)
  set b := (vC (1 + s) + 4) ^ (1 / 2 : ℂ)
  have ha0 : a ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs.2.1))
  have hb0 : b ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs.2.2.1))
  have ha2 : a ^ 2 = vC (1 + s) - 4 := cpow_half_sq (slitPlane_ne_zero hs.2.1)
  have hb2 : b ^ 2 = vC (1 + s) + 4 := cpow_half_sq (slitPlane_ne_zero hs.2.2.1)
  have hS : SC (1 + s) = a * b := rfl
  rw [hS]
  field_simp [ha0, hb0, hs.2.2.2.2]
  linear_combination -(vC (1 + s)) * (ha2 + hb2)

lemma hasDerivAt_PC {s : ℂ} (hs : s ∈ U_Q4) :
    HasDerivAt PC (-BC s) s := by
  have hdv := hasDerivAt_vC_shift hs
  have hdS := hasDerivAt_SC_shift hs
  have hnum : HasDerivAt (fun w : ℂ => vC (1 + w) * SC (1 + w))
      ((vC (1 + s) / zetaC (1 + s)) * SC (1 + s) +
        vC (1 + s) * (vC (1 + s) ^ 2 / (SC (1 + s) * zetaC (1 + s)))) s :=
    hdv.mul hdS
  have hden : HasDerivAt (fun w : ℂ => 4 * (1 + w) ^ 2) (8 * (1 + s)) s := by
    have h1 : HasDerivAt (fun w : ℂ => (1 + w) ^ 2) (2 * (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).pow 2
    convert h1.const_mul 4 using 1; ring
  have hden0 : 4 * (1 + s) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs.2.2.2.1)
  have hPC := (hnum.div hden hden0).const_sub 1
  convert hPC using 1
  unfold BC
  set v : ℂ := vC (1 + s)
  set ζ : ℂ := zetaC (1 + s)
  set S : ℂ := SC (1 + s)
  set z : ℂ := 1 + s
  have hS0 : S ≠ 0 := SC_ne_zero hs.2.1 hs.2.2.1
  have hS2 : S ^ 2 = v ^ 2 - 16 := SC_sq hs.2.1 hs.2.2.1
  have hv_id : v ^ 2 - 8 = 2 * v * z ∧ v ^ 2 + 8 = 2 * v * ζ := vC_identities hs.1
  have hz0 : z ≠ 0 := hs.2.2.2.1
  have hζ0 : ζ ≠ 0 := hs.2.2.2.2
  have hv0 : v ≠ 0 := by
    intro h; have := hv_id.1; rw [h] at this; norm_num at this
  have hv8 : v ^ 2 - 8 ≠ 0 := by
    intro h; rw [h] at hv_id; exact mul_ne_zero (mul_ne_zero (by norm_num) hv0) hz0 hv_id.1.symm
  have hv8p : v ^ 2 + 8 ≠ 0 := by
    intro h; rw [h] at hv_id; exact mul_ne_zero (mul_ne_zero (by norm_num) hv0) hζ0 hv_id.2.symm
  have hz_eq : z = (v ^ 2 - 8) / (2 * v) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hv0)]; linear_combination -hv_id.1
  have hζ_eq : ζ = (v ^ 2 + 8) / (2 * v) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hv0)]; linear_combination -hv_id.2
  change -(2 * (24 - v ^ 2) / (S * z ^ 3 * ζ)) =
    -(((v / ζ * S + v * (v ^ 2 / (S * ζ))) * (4 * z ^ 2) - v * S * (8 * z)) / (4 * z ^ 2) ^ 2)
  field_simp [hS0, hz0, hζ0]
  rw [hS2, hz_eq, hζ_eq]
  field_simp [hv0, hv8, hv8p]
  ring

lemma differentiableAt_BC {s : ℂ} (hs : s ∈ U_Q4) : DifferentiableAt ℂ BC s := by
  have hdv : DifferentiableAt ℂ (fun w => vC (1 + w)) s := (hasDerivAt_vC_shift hs).differentiableAt
  have hdS : DifferentiableAt ℂ (fun w => SC (1 + w)) s := (hasDerivAt_SC_shift hs).differentiableAt
  have hdζ : DifferentiableAt ℂ (fun w => zetaC (1 + w)) s := (hasDerivAt_zetaC_shift hs).differentiableAt
  have hdz : DifferentiableAt ℂ (fun w => (1 + w) ^ 3) s := by fun_prop
  have hnum : DifferentiableAt ℂ (fun w => 2 * (24 - vC (1 + w) ^ 2)) s := by
    exact (differentiableAt_const _).mul ((differentiableAt_const _).sub (hdv.pow 2))
  have hden : DifferentiableAt ℂ (fun w => SC (1 + w) * (1 + w) ^ 3 * zetaC (1 + w)) s :=
    (hdS.mul hdz).mul hdζ
  have hden0 : SC (1 + s) * (1 + s) ^ 3 * zetaC (1 + s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (SC_ne_zero hs.2.1 hs.2.2.1) (pow_ne_zero 3 hs.2.2.2.1)) hs.2.2.2.2
  exact hnum.div hden hden0

lemma differentiableOn_BC : DifferentiableOn ℂ BC U_Q4 :=
  fun _ hs => (differentiableAt_BC hs).differentiableWithinAt

lemma PC_ofReal {s : ℝ} (hs : 0 < s) : PC (s : ℂ) = (PReal s : ℂ) := by
  have hz : 1 + (s : ℂ) = ((1 + s : ℝ) : ℂ) := by push_cast; rfl
  have hζ : zetaC (1 + (s : ℂ)) = ((Real.sqrt ((1 + s) ^ 2 + 8) : ℝ) : ℂ) := by
    unfold zetaC; rw [hz]
    rw [show ((1 + s : ℝ) : ℂ) ^ 2 + 8 = ((((1 + s) ^ 2 + 8 : ℝ) : ℂ)) by push_cast; ring]
    exact cpow_half_ofReal_pos (by positivity)
  have hv : vC (1 + (s : ℂ)) = (vReal s : ℂ) := by
    unfold vC vReal; rw [hζ, hz]; push_cast; rfl
  have hv4 : 4 < vReal s := vReal_gt_four hs
  have hS : SC (1 + (s : ℂ)) = ((Real.sqrt (vReal s ^ 2 - 16) : ℝ) : ℂ) := by
    unfold SC; rw [hv]
    rw [show (vReal s : ℂ) - 4 = ((vReal s - 4 : ℝ) : ℂ) by push_cast; rfl,
      show (vReal s : ℂ) + 4 = ((vReal s + 4 : ℝ) : ℂ) by push_cast; rfl,
      cpow_half_ofReal_pos (by linarith), cpow_half_ofReal_pos (by linarith)]
    norm_cast
    rw [← Real.sqrt_mul (by linarith)]
    congr 1; ring
  unfold PC PReal
  rw [hv, hS, hz]
  push_cast
  have hv_id := vReal_identities hs
  have h1 : (1 + s : ℂ) = ((vReal s : ℂ) ^ 2 - 8) / (2 * (vReal s : ℂ)) := by
    have hv0 : (vReal s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [eq_div_iff (mul_ne_zero (by norm_num) hv0)]
    norm_cast; linarith [hv_id.1]
  rw [h1]
  have hv0 : (vReal s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hv8 : (vReal s : ℂ) ^ 2 - 8 ≠ 0 := by
    intro h; have := congr_arg Complex.re h
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.re_ofNat, Complex.zero_re] at this
    nlinarith
  field_simp [hv0, hv8]
  ring

lemma BC_ofReal {s : ℝ} (hs : 0 < s) : BC (s : ℂ) = (BReal s : ℂ) := by
  have hz : 1 + (s : ℂ) = ((1 + s : ℝ) : ℂ) := by push_cast; rfl
  have hζ : zetaC (1 + (s : ℂ)) = ((Real.sqrt ((1 + s) ^ 2 + 8) : ℝ) : ℂ) := by
    unfold zetaC; rw [hz]
    rw [show ((1 + s : ℝ) : ℂ) ^ 2 + 8 = ((((1 + s) ^ 2 + 8 : ℝ) : ℂ)) by push_cast; ring]
    exact cpow_half_ofReal_pos (by positivity)
  have hv : vC (1 + (s : ℂ)) = (vReal s : ℂ) := by
    unfold vC vReal; rw [hζ, hz]; push_cast; rfl
  have hv4 : 4 < vReal s := vReal_gt_four hs
  have hS : SC (1 + (s : ℂ)) = ((Real.sqrt (vReal s ^ 2 - 16) : ℝ) : ℂ) := by
    unfold SC; rw [hv]
    rw [show (vReal s : ℂ) - 4 = ((vReal s - 4 : ℝ) : ℂ) by push_cast; rfl,
      show (vReal s : ℂ) + 4 = ((vReal s + 4 : ℝ) : ℂ) by push_cast; rfl,
      cpow_half_ofReal_pos (by linarith), cpow_half_ofReal_pos (by linarith)]
    norm_cast
    rw [← Real.sqrt_mul (by linarith)]
    congr 1; ring
  unfold BC BReal
  rw [hv, hS, hζ, hz]
  push_cast
  have hv_id := vReal_identities hs
  have hv0 : (vReal s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 : (1 + s : ℂ) = ((vReal s : ℂ) ^ 2 - 8) / (2 * (vReal s : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hv0)]; norm_cast; linarith [hv_id.1]
  have h2 : ((Real.sqrt ((1 + s) ^ 2 + 8) : ℝ) : ℂ) = ((vReal s : ℂ) ^ 2 + 8) / (2 * (vReal s : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hv0)]; norm_cast; linarith [hv_id.2]
  rw [h1, h2]
  have hv8 : (vReal s : ℂ) ^ 2 - 8 ≠ 0 := by
    intro h; have := congr_arg Complex.re h
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.re_ofNat, Complex.zero_re] at this
    nlinarith
  have hv8p : (vReal s : ℂ) ^ 2 + 8 ≠ 0 := by
    intro h; have := congr_arg Complex.re h
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.re_ofNat, Complex.zero_re] at this
    nlinarith
  have hsq0 : ((Real.sqrt (vReal s ^ 2 - 16) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith)).ne'
  field_simp [hv0, hv8, hv8p, hsq0]
  ring

-- ============================================================================
-- Section 2: Uniform Small-|s| and Large-|s| Bounds on BC on Q4_bar \ {0}
-- ============================================================================

-- Large-|s| (and global) bound on BC on Q4_bar \ {0}.
lemma norm_BC_le_global {s : ℂ} (hs : s ∈ Q4_bar) (hne : s ≠ 0) :
    ‖BC s‖ ≤ 480 / (Real.sqrt ‖s‖ * ‖1 + s‖ ^ (5 / 2 : ℝ)) := by
  have hb := Q4_bar_basic hs
  have hU := Q4_bar_sub_zero_subset_U_Q4 hs hne
  set z := 1 + s
  have hz1 : 1 ≤ ‖z‖ := hb.2.2.1
  have hζ3_le : ‖zetaC z + 3‖ ≤ 6 * ‖z‖ := by
    calc ‖zetaC z + 3‖ ≤ ‖zetaC z‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 * ‖z‖ + 3 := by norm_num; linarith [hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      _ ≤ 6 * ‖z‖ := by linarith
  have hv4_ge_z : ‖z‖ ≤ ‖vC z + 4‖ :=
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hζ3_pos : 0 < ‖zetaC z + 3‖ := by
    have hre : 4 < (zetaC z + 3).re := by
      simp only [Complex.add_re, Complex.re_ofNat]; linarith [hb.1, hb.2.2.2.2.2.2.1]
    exact lt_of_lt_of_le (by linarith) (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hv_sub_ge : ‖s‖ / 6 ≤ ‖vC z - 4‖ := by
    rw [vC_sub_four_eq hs, norm_div, norm_mul]
    calc ‖s‖ / 6 = ‖s‖ * ‖z‖ / (6 * ‖z‖) := by field_simp [(by linarith : ‖z‖ ≠ 0)]
      _ ≤ ‖s‖ * ‖vC z + 4‖ / ‖zetaC z + 3‖ :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hv4_ge_z (norm_nonneg _))
            hζ3_pos hζ3_le
  have hS_norm : ‖SC z‖ = Real.sqrt ‖vC z - 4‖ * Real.sqrt ‖vC z + 4‖ := by
    unfold SC
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      norm_cpow_ofReal (slitPlane_ne_zero hU.2.1) (1 / 2),
      norm_cpow_ofReal (slitPlane_ne_zero hU.2.2.1) (1 / 2),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hS_ge : Real.sqrt ‖s‖ / 3 * Real.sqrt ‖z‖ ≤ ‖SC z‖ := by
    rw [hS_norm]
    have h1 : Real.sqrt ‖s‖ / 3 ≤ Real.sqrt ‖vC z - 4‖ := by
      calc Real.sqrt ‖s‖ / 3 = Real.sqrt (‖s‖ / 9) := by
            rw [Real.sqrt_div (norm_nonneg _), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (‖s‖ / 6) := Real.sqrt_le_sqrt (by linarith [norm_nonneg s])
        _ ≤ Real.sqrt ‖vC z - 4‖ := Real.sqrt_le_sqrt hv_sub_ge
    have h2 : Real.sqrt ‖z‖ ≤ Real.sqrt ‖vC z + 4‖ := Real.sqrt_le_sqrt hv4_ge_z
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hnum_le : ‖(2 : ℂ) * (24 - vC z ^ 2)‖ ≤ 80 * ‖z‖ ^ 2 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hv_le : ‖vC z‖ ≤ 4 * ‖z‖ := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h1 : ‖(24 : ℂ) - vC z ^ 2‖ ≤ 24 + ‖vC z‖ ^ 2 := by
      calc ‖(24 : ℂ) - vC z ^ 2‖ ≤ ‖(24 : ℂ)‖ + ‖vC z ^ 2‖ := norm_sub_le _ _
        _ = 24 + ‖vC z‖ ^ 2 := by norm_num
    nlinarith [norm_nonneg (vC z)]
  have hden_ge : (1 / 6 : ℝ) * Real.sqrt ‖s‖ * ‖z‖ ^ (9 / 2 : ℝ) ≤
      ‖SC z * z ^ 3 * zetaC z‖ := by
    rw [norm_mul, norm_mul, norm_pow]
    have hζ_ge : ‖z‖ / 2 ≤ ‖zetaC z‖ := hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpow : Real.sqrt ‖z‖ * ‖z‖ ^ 3 * ‖z‖ = ‖z‖ ^ (9 / 2 : ℝ) := by
      have hzpos : 0 < ‖z‖ := by linarith
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ‖z‖ 3, ← Real.rpow_add hzpos,
        ← Real.rpow_add_one hzpos.ne']
      congr 1; norm_num
    calc (1 / 6 : ℝ) * Real.sqrt ‖s‖ * ‖z‖ ^ (9 / 2 : ℝ)
        = (Real.sqrt ‖s‖ / 3 * Real.sqrt ‖z‖) * ‖z‖ ^ 3 * (‖z‖ / 2) := by rw [← hpow]; ring
      _ ≤ ‖SC z‖ * ‖z‖ ^ 3 * ‖zetaC z‖ := by gcongr
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hne
  have hz_pos : 0 < ‖z‖ := by linarith
  have hpow_sub : ‖z‖ ^ 2 / ‖z‖ ^ (9 / 2 : ℝ) = (‖z‖ ^ (5 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_sub hz_pos, ← Real.rpow_neg hz_pos.le]
    congr 1; norm_num
  unfold BC
  rw [norm_div]
  calc ‖(2 : ℂ) * (24 - vC z ^ 2)‖ / ‖SC z * z ^ 3 * zetaC z‖
      ≤ (80 * ‖z‖ ^ 2) / ((1 / 6 : ℝ) * Real.sqrt ‖s‖ * ‖z‖ ^ (9 / 2 : ℝ)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 480 * (‖z‖ ^ 2 / ‖z‖ ^ (9 / 2 : ℝ)) / Real.sqrt ‖s‖ := by ring
    _ = 480 / (Real.sqrt ‖s‖ * ‖z‖ ^ (5 / 2 : ℝ)) := by rw [hpow_sub]; ring

lemma norm_BC_le_large {s : ℂ} (hs : s ∈ Q4_bar) (hne : s ≠ 0) :
    ‖BC s‖ ≤ 480 / ‖s‖ ^ 3 := by
  have hb := Q4_bar_basic hs
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hne
  have h1 := norm_BC_le_global hs hne
  have hpow : Real.sqrt ‖s‖ * ‖s‖ ^ (5 / 2 : ℝ) = ‖s‖ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs_pos]
    norm_num
  have hden : ‖s‖ ^ 3 ≤ Real.sqrt ‖s‖ * ‖1 + s‖ ^ (5 / 2 : ℝ) := by
    rw [← hpow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs_pos.le hb.2.2.2.1 (by norm_num)) (Real.sqrt_nonneg _)
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)

lemma norm_BC_le_inv_sqrt {s : ℂ} (hs : s ∈ Q4_bar) (hne : s ≠ 0) :
    ‖BC s‖ ≤ 480 / Real.sqrt ‖s‖ := by
  have hb := Q4_bar_basic hs
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hne
  have h1 := norm_BC_le_global hs hne
  have hz1 : 1 ≤ ‖1 + s‖ ^ (5 / 2 : ℝ) := Real.one_le_rpow hb.2.2.1 (by norm_num)
  have hden : Real.sqrt ‖s‖ ≤ Real.sqrt ‖s‖ * ‖1 + s‖ ^ (5 / 2 : ℝ) :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) hz1
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hs_pos) hden)

-- Small-|s| factorization: BC s = s^(-1/2) * GC s on Q4_bar \ {0}.
noncomputable def qC (s : ℂ) : ℂ :=
  (vC (1 + s) + 4) / (zetaC (1 + s) + 3)

noncomputable def GC (s : ℂ) : ℂ :=
  2 * (24 - vC (1 + s) ^ 2) /
    (qC s ^ (1 / 2 : ℂ) * (vC (1 + s) + 4) ^ (1 / 2 : ℂ) * (1 + s) ^ 3 * zetaC (1 + s))

lemma qC_re_pos {s : ℂ} (hs : s ∈ Q4_bar) : 0 < (qC s).re := by
  have hb := Q4_bar_basic hs
  set a := vC (1 + s) + 4
  set b := zetaC (1 + s) + 3
  have hare : 0 < a.re := by simp [a]; linarith [hb.1, hb.2.2.2.2.2.2.2.2.2.1]
  have haim : a.im ≤ 0 := by simp [a]; linarith [hb.2.2.2.2.2.2.2.2.2.2.1]
  have hbre : 0 < b.re := by simp [b]; linarith [hb.1, hb.2.2.2.2.2.2.1]
  have hbim : b.im ≤ 0 := by simp [b]; linarith [hb.2.2.2.2.2.2.2.1]
  have hb0 : b ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  have hnsq : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb0
  unfold qC
  change 0 < (a / b).re
  rw [Complex.div_re]
  have h1 : 0 < a.re * b.re / Complex.normSq b := by positivity
  have h2 : 0 ≤ a.im * b.im / Complex.normSq b := div_nonneg (mul_nonneg_of_nonpos_of_nonpos haim hbim) hnsq.le
  linarith

lemma BC_eq_cpow_mul_GC {s : ℂ} (hs : s ∈ Q4_bar) (hne : s ≠ 0) :
    BC s = s ^ (-(1 / 2 : ℂ)) * GC s := by
  have hb := Q4_bar_basic hs
  have hU := Q4_bar_sub_zero_subset_U_Q4 hs hne
  have hs_slit : s ∈ slitPlane := by
    rcases eq_or_lt_of_le hs.2 with h0 | hlt
    · left
      rcases eq_or_lt_of_le hs.1 with hr0 | hrp
      · exfalso; exact hne (Complex.ext hr0.symm h0)
      · exact hrp
    · right; exact hlt.ne
  have hq_slit : qC s ∈ slitPlane := Or.inl (qC_re_pos hs)
  -- Show (vC (1 + s) - 4)^(1/2) / s^(1/2) = (qC s)^(1/2) by equal squares and Re > 0!
  set a := (vC (1 + s) - 4) ^ (1 / 2 : ℂ)
  set b := s ^ (1 / 2 : ℂ)
  have ha_re : 0 < a.re := cpow_half_re_pos_of_mem_slitPlane hU.2.1
  have hb_re : 0 < b.re := cpow_half_re_pos_of_mem_slitPlane hs_slit
  have ha_im : a.im ≤ 0 := by
    have him := (sq_re_im_norm (cpow_half_sq (slitPlane_ne_zero hU.2.1))).2
    have hv_im : (vC (1 + s) - 4).im ≤ 0 := by simp [hb.2.2.2.2.2.2.2.2.2.2.1]
    nlinarith
  have hb_im : b.im ≤ 0 := by
    have him := (sq_re_im_norm (cpow_half_sq hne)).2
    nlinarith [hs.2]
  have hb0 : b ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  have hab_re : 0 < (a / b).re := by
    rw [Complex.div_re]
    have hnsq : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb0
    have h1 : 0 < a.re * b.re / Complex.normSq b := by positivity
    have h2 : 0 ≤ a.im * b.im / Complex.normSq b :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos ha_im hb_im) hnsq.le
    linarith
  have hab_sq : (a / b) ^ 2 = (qC s ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [div_pow, cpow_half_sq (slitPlane_ne_zero hU.2.1), cpow_half_sq hne,
      cpow_half_sq (slitPlane_ne_zero hq_slit), vC_sub_four_eq hs]
    unfold qC; field_simp [hne]
  have hab_eq : a / b = qC s ^ (1 / 2 : ℂ) :=
    eq_of_sq_eq_of_re_pos hab_sq hab_re (cpow_half_re_pos_of_mem_slitPlane hq_slit)
  have ha_eq : a = b * qC s ^ (1 / 2 : ℂ) := by
    rw [← hab_eq, mul_div_cancel₀ _ hb0]
  unfold BC GC SC
  rw [Complex.cpow_neg]
  change 2 * (24 - vC (1 + s) ^ 2) / (a * (vC (1 + s) + 4) ^ (1 / 2 : ℂ) * (1 + s) ^ 3 * zetaC (1 + s)) =
    b⁻¹ * (2 * (24 - vC (1 + s) ^ 2) /
      (qC s ^ (1 / 2 : ℂ) * (vC (1 + s) + 4) ^ (1 / 2 : ℂ) * (1 + s) ^ 3 * zetaC (1 + s)))
  rw [ha_eq]
  have hden1 : qC s ^ (1 / 2 : ℂ) * (vC (1 + s) + 4) ^ (1 / 2 : ℂ) * (1 + s) ^ 3 * zetaC (1 + s) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 3 hU.2.2.2.1)) hU.2.2.2.2
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hq_slit))
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hU.2.2.1))
  field_simp [hb0, hden1]

lemma GC_zero : GC 0 = ((Real.sqrt (8 / 3) : ℝ) : ℂ) := by
  have hζ0 : zetaC 1 = 3 := by
    unfold zetaC
    rw [show (1 : ℂ) ^ 2 + 8 = ((9 : ℝ) : ℂ) by norm_num, cpow_half_ofReal_pos (by norm_num)]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hv0 : vC 1 = 4 := by unfold vC; rw [hζ0]; norm_num
  have hq0 : qC 0 = ((4 / 3 : ℝ) : ℂ) := by
    unfold qC; rw [add_zero, hv0, hζ0]; norm_num
  have hq_sqrt : qC 0 ^ (1 / 2 : ℂ) = ((Real.sqrt (4 / 3) : ℝ) : ℂ) := by
    rw [hq0, cpow_half_ofReal_pos (by norm_num)]
  have hv4_sqrt : (vC 1 + 4) ^ (1 / 2 : ℂ) = ((Real.sqrt 8 : ℝ) : ℂ) := by
    rw [hv0, show (4 : ℂ) + 4 = ((8 : ℝ) : ℂ) by norm_num, cpow_half_ofReal_pos (by norm_num)]
  unfold GC
  rw [add_zero, hq_sqrt, hv4_sqrt, hv0, hζ0]
  have hnum : (2 : ℂ) * (24 - (4 : ℂ) ^ 2) = ((16 : ℝ) : ℂ) := by norm_num
  have hden : ((Real.sqrt (4 / 3) : ℝ) : ℂ) * ((Real.sqrt 8 : ℝ) : ℂ) * (1 : ℂ) ^ 3 * (3 : ℂ) =
      ((Real.sqrt 96 : ℝ) : ℂ) := by
    have hprod : Real.sqrt (4 / 3) * Real.sqrt 8 * 1 ^ 3 * 3 = Real.sqrt 96 := by
      have hp1 : 0 ≤ Real.sqrt (4 / 3) * Real.sqrt 8 * 1 ^ 3 * 3 := by positivity
      have hp2 : 0 ≤ Real.sqrt 96 := Real.sqrt_nonneg _
      have hsq : (Real.sqrt (4 / 3) * Real.sqrt 8 * 1 ^ 3 * 3) ^ 2 = Real.sqrt 96 ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [sq_nonneg (Real.sqrt (4 / 3) * Real.sqrt 8 * 1 ^ 3 * 3 - Real.sqrt 96)]
    rw [← hprod]; push_cast; ring
  rw [hnum, hden]
  norm_cast
  have hpos1 : 0 ≤ (16 : ℝ) / Real.sqrt 96 := by positivity
  have hpos2 : 0 ≤ Real.sqrt (8 / 3) := Real.sqrt_nonneg _
  have hsq : ((16 : ℝ) / Real.sqrt 96) ^ 2 = Real.sqrt (8 / 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [sq_nonneg ((16 : ℝ) / Real.sqrt 96 - Real.sqrt (8 / 3))]

-- Helper: square-root Lipschitz bound for numbers with Re > 0.
lemma norm_cpow_half_sub_le {w w₀ : ℂ} (hw : w ∈ slitPlane) (hw₀ : w₀ ∈ slitPlane) :
    ‖w ^ (1 / 2 : ℂ) - w₀ ^ (1 / 2 : ℂ)‖ ≤ ‖w - w₀‖ / (w₀ ^ (1 / 2 : ℂ)).re := by
  have h1 : (w ^ (1 / 2 : ℂ) - w₀ ^ (1 / 2 : ℂ)) * (w ^ (1 / 2 : ℂ) + w₀ ^ (1 / 2 : ℂ)) = w - w₀ := by
    have ha := cpow_half_sq (slitPlane_ne_zero hw)
    have hb := cpow_half_sq (slitPlane_ne_zero hw₀)
    linear_combination ha - hb
  have hre_pos : 0 < (w ^ (1 / 2 : ℂ)).re := cpow_half_re_pos_of_mem_slitPlane hw
  have hre0_pos : 0 < (w₀ ^ (1 / 2 : ℂ)).re := cpow_half_re_pos_of_mem_slitPlane hw₀
  have hsum_ge : (w₀ ^ (1 / 2 : ℂ)).re ≤ ‖w ^ (1 / 2 : ℂ) + w₀ ^ (1 / 2 : ℂ)‖ := by
    have hre : (w₀ ^ (1 / 2 : ℂ)).re ≤ (w ^ (1 / 2 : ℂ) + w₀ ^ (1 / 2 : ℂ)).re := by
      simp only [Complex.add_re]; linarith
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hsum_pos : 0 < ‖w ^ (1 / 2 : ℂ) + w₀ ^ (1 / 2 : ℂ)‖ := lt_of_lt_of_le hre0_pos hsum_ge
  rw [le_div_iff₀ hre0_pos]
  calc ‖w ^ (1 / 2 : ℂ) - w₀ ^ (1 / 2 : ℂ)‖ * (w₀ ^ (1 / 2 : ℂ)).re
      ≤ ‖w ^ (1 / 2 : ℂ) - w₀ ^ (1 / 2 : ℂ)‖ * ‖w ^ (1 / 2 : ℂ) + w₀ ^ (1 / 2 : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg _)
    _ = ‖w - w₀‖ := by rw [← norm_mul, h1]

-- Helper 1 for GC Lipschitz: elementary factor differences on {s ∈ Q4_bar | ‖s‖ ≤ 1}.
private lemma GC_small_factor_bounds {s : ℂ} (hs : s ∈ Q4_bar) (hs1 : ‖s‖ ≤ 1) :
    let z := 1 + s
    1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧
    1 < (zetaC z).re ∧ ‖zetaC z‖ ≤ 4 ∧ ‖vC z‖ ≤ 6 ∧
    ‖zetaC z - 3‖ ≤ ‖s‖ ∧ ‖vC z - 4‖ ≤ 2 * ‖s‖ ∧
    ‖qC s ^ (1 / 2 : ℂ) - ((4 / 3 : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ ≤ ‖s‖ ∧
    ‖(vC z + 4) ^ (1 / 2 : ℂ) - (8 : ℂ) ^ (1 / 2 : ℂ)‖ ≤ ‖s‖ := by
  intro z
  have hb := Q4_bar_basic hs
  have hz1 : 1 ≤ ‖z‖ := hb.2.2.1
  have hz2 : ‖z‖ ≤ 2 := by linarith [hb.2.2.2.2.1]
  have hζ_re : 1 < (zetaC z).re := by linarith [hb.1, hb.2.2.2.2.2.2.1]
  have hζ3_ge : 4 ≤ ‖zetaC z + 3‖ := by
    have hre : 4 ≤ (zetaC z + 3).re := by simp only [Complex.add_re, Complex.re_ofNat]; linarith
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hζ_diff : ‖zetaC z - 3‖ ≤ ‖s‖ := by
    have hprod : (zetaC z - 3) * (zetaC z + 3) = s * (2 + s) := by
      have hsq := zetaC_sq hb.2.2.2.2.2.1
      simp only [z] at hsq ⊢; linear_combination hsq
    have h2s : ‖(2 : ℂ) + s‖ ≤ 3 := by
      calc ‖(2 : ℂ) + s‖ ≤ ‖(2 : ℂ)‖ + ‖s‖ := norm_add_le _ _
        _ = 2 + ‖s‖ := by norm_num
        _ ≤ 3 := by linarith
    have hmul : ‖zetaC z - 3‖ * 4 ≤ 3 * ‖s‖ := by
      calc ‖zetaC z - 3‖ * 4 ≤ ‖zetaC z - 3‖ * ‖zetaC z + 3‖ :=
            mul_le_mul_of_nonneg_left hζ3_ge (norm_nonneg _)
        _ = ‖s * (2 + s)‖ := by rw [← norm_mul, hprod]
        _ = ‖s‖ * ‖(2 : ℂ) + s‖ := norm_mul _ _
        _ ≤ ‖s‖ * 3 := mul_le_mul_of_nonneg_left h2s (norm_nonneg _)
        _ = 3 * ‖s‖ := by ring
    linarith [norm_nonneg s]
  have hv_diff : ‖vC z - 4‖ ≤ 2 * ‖s‖ := by
    have h1 : vC z - 4 = s + (zetaC z - 3) := by unfold vC; simp only [z]; ring
    rw [h1]
    exact (norm_add_le _ _).trans (by linarith)
  have hζ_le : ‖zetaC z‖ ≤ 4 := by
    calc ‖zetaC z‖ = ‖(zetaC z - 3) + 3‖ := by ring_nf
      _ ≤ ‖zetaC z - 3‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖s‖ + 3 := by norm_num; linarith
      _ ≤ 4 := by linarith
  have hv_le : ‖vC z‖ ≤ 6 := by
    calc ‖vC z‖ = ‖(vC z - 4) + 4‖ := by ring_nf
      _ ≤ ‖vC z - 4‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * ‖s‖ + 4 := by norm_num; linarith
      _ ≤ 6 := by linarith
  have hq_diff : ‖qC s - ((4 / 3 : ℝ) : ℂ)‖ ≤ ‖s‖ := by
    have hζ3_ne : zetaC z + 3 ≠ 0 := fun h => by rw [h, norm_zero] at hζ3_ge; linarith
    have h1 : qC s - ((4 / 3 : ℝ) : ℂ) = ((vC z - 4) - ((4 / 3 : ℝ) : ℂ) * (zetaC z - 3)) / (zetaC z + 3) := by
      unfold qC; change (vC z + 4) / (zetaC z + 3) - _ = _
      field_simp [hζ3_ne]; push_cast; ring
    rw [h1, norm_div]
    have hnum : ‖(vC z - 4) - ((4 / 3 : ℝ) : ℂ) * (zetaC z - 3)‖ ≤ 4 * ‖s‖ := by
      calc ‖(vC z - 4) - ((4 / 3 : ℝ) : ℂ) * (zetaC z - 3)‖
          ≤ ‖vC z - 4‖ + ‖((4 / 3 : ℝ) : ℂ) * (zetaC z - 3)‖ := norm_sub_le _ _
        _ = ‖vC z - 4‖ + (4 / 3 : ℝ) * ‖zetaC z - 3‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        _ ≤ 2 * ‖s‖ + (4 / 3 : ℝ) * ‖s‖ := by linarith
        _ ≤ 4 * ‖s‖ := by linarith [norm_nonneg s]
    exact (div_le_div₀ (by positivity) hnum (by norm_num) hζ3_ge).trans_eq (by ring)
  have hsq_q_diff : ‖qC s ^ (1 / 2 : ℂ) - ((4 / 3 : ℝ) : ℂ) ^ (1 / 2 : ℂ)‖ ≤ ‖s‖ := by
    have h1 := norm_cpow_half_sub_le (Or.inl (qC_re_pos hs))
      (Or.inl (by norm_num : (0 : ℝ) < (((4 / 3 : ℝ) : ℂ)).re))
    have hre : 1 ≤ (((4 / 3 : ℝ) : ℂ) ^ (1 / 2 : ℂ)).re := by
      rw [cpow_half_ofReal_pos (by norm_num), Complex.ofReal_re]
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact h1.trans ((div_le_self (norm_nonneg _) hre).trans hq_diff)
  have hsq_v4_diff : ‖(vC z + 4) ^ (1 / 2 : ℂ) - (8 : ℂ) ^ (1 / 2 : ℂ)‖ ≤ ‖s‖ := by
    have h1 := norm_cpow_half_sub_le hb.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Or.inl (by norm_num : (0 : ℝ) < (8 : ℂ).re))
    have hre : 2 ≤ ((8 : ℂ) ^ (1 / 2 : ℂ)).re := by
      rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, cpow_half_ofReal_pos (by norm_num), Complex.ofReal_re]
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsub : (vC z + 4) - 8 = vC z - 4 := by ring
    rw [hsub] at h1
    calc ‖(vC z + 4) ^ (1 / 2 : ℂ) - (8 : ℂ) ^ (1 / 2 : ℂ)‖
        ≤ ‖vC z - 4‖ / ((8 : ℂ) ^ (1 / 2 : ℂ)).re := h1
      _ ≤ (2 * ‖s‖) / 2 := div_le_div₀ (by positivity) hv_diff (by norm_num) hre
      _ = ‖s‖ := by ring
  exact ⟨hz1, hz2, hζ_re, hζ_le, hv_le, hζ_diff, hv_diff, hsq_q_diff, hsq_v4_diff⟩

private lemma GC_small_denom_ge {s : ℂ} (hs : s ∈ Q4_bar) (hs1 : ‖s‖ ≤ 1) :
    1 ≤ ‖qC s ^ (1 / 2 : ℂ) * (vC (1 + s) + 4) ^ (1 / 2 : ℂ) * (1 + s) ^ 3 * zetaC (1 + s)‖ ∧
    6 ≤ ‖((4 / 3 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (8 : ℂ) ^ (1 / 2 : ℂ) * (1 : ℂ) * (3 : ℂ)‖ := by
  have hb := Q4_bar_basic hs
  obtain ⟨hz1, _, hζ_re, hζ_le, _, _, _, _, _⟩ := GC_small_factor_bounds hs hs1
  set z := 1 + s
  set a₁ := qC s ^ (1 / 2 : ℂ)
  set b₁ := ((4 / 3 : ℝ) : ℂ) ^ (1 / 2 : ℂ)
  set a₂ := (vC z + 4) ^ (1 / 2 : ℂ)
  set b₂ := (8 : ℂ) ^ (1 / 2 : ℂ)
  set a₃ := z ^ 3
  set a₄ := zetaC z
  have ha1_ge : 1 / 2 ≤ ‖a₁‖ := by
    have hq_ge : 1 / 4 ≤ ‖qC s‖ := by
      unfold qC; rw [norm_div]
      have hv4_ge : 6 ≤ ‖vC z + 4‖ := by
        have hre : 6 ≤ (vC z + 4).re := by simp; linarith [hb.1, hb.2.2.2.2.2.2.2.2.2.1]
        exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hζ3_le : ‖zetaC z + 3‖ ≤ 12 := by
        calc ‖zetaC z + 3‖ ≤ ‖zetaC z‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
          _ ≤ 4 + 3 := by norm_num; linarith
          _ ≤ 12 := by norm_num
      have hζ3_pos : 0 < ‖zetaC z + 3‖ := by
        have hre : 4 ≤ (zetaC z + 3).re := by simp; linarith
        exact lt_of_lt_of_le (by norm_num) (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
      calc (1 / 4 : ℝ) ≤ 6 / 12 := by norm_num
        _ ≤ ‖vC z + 4‖ / ‖zetaC z + 3‖ := div_le_div₀ (by norm_num) hv4_ge hζ3_pos hζ3_le
    have h1 : ‖a₁‖ = Real.sqrt ‖qC s‖ := by
      simp only [a₁, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        norm_cpow_ofReal (slitPlane_ne_zero (Or.inl (qC_re_pos hs))) (1 / 2),
        ← Real.sqrt_eq_rpow]
    rw [h1, show (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have ha2_ge : 2 ≤ ‖a₂‖ := by
    have hv4_ge : 6 ≤ ‖vC z + 4‖ := by
      have hre : 6 ≤ (vC z + 4).re := by simp; linarith [hb.1, hb.2.2.2.2.2.2.2.2.2.1]
      exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have h1 : ‖a₂‖ = Real.sqrt ‖vC z + 4‖ := by
      simp only [a₂, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        norm_cpow_ofReal (slitPlane_ne_zero hb.2.2.2.2.2.2.2.2.2.2.2.2.1) (1 / 2),
        ← Real.sqrt_eq_rpow]
    rw [h1, show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have ha3_ge : 1 ≤ ‖a₃‖ := by simp only [a₃, norm_pow]; exact one_le_pow₀ hz1
  have ha4_ge : 1 ≤ ‖a₄‖ := hζ_re.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hD_ge : 1 ≤ ‖a₁ * a₂ * a₃ * a₄‖ := by
    simp only [norm_mul]
    have h12 : 1 ≤ ‖a₁‖ * ‖a₂‖ := by nlinarith
    have h123 : 1 ≤ ‖a₁‖ * ‖a₂‖ * ‖a₃‖ := by nlinarith
    nlinarith
  have hD0_ge : 6 ≤ ‖b₁ * b₂ * (1 : ℂ) * (3 : ℂ)‖ := by
    have hb1_ge : 1 ≤ ‖b₁‖ := by
      simp only [b₁, cpow_half_ofReal_pos (by norm_num : (0 : ℝ) ≤ 4 / 3),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
    have hb2_ge : 2 ≤ ‖b₂‖ := by
      simp only [b₂, show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num,
        cpow_half_ofReal_pos (by norm_num : (0 : ℝ) ≤ 8),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    simp only [norm_mul, mul_one, show ‖(3 : ℂ)‖ = 3 by norm_num]
    nlinarith
  exact ⟨hD_ge, hD0_ge⟩

-- Explicit Lipschitz bound for GC near s = 0 on {s ∈ Q4_bar | ‖s‖ ≤ 1}.
lemma norm_GC_sub_zero_le {s : ℂ} (hs : s ∈ Q4_bar) (hs1 : ‖s‖ ≤ 1) :
    ‖GC s - GC 0‖ ≤ 5000 * ‖s‖ := by
  obtain ⟨_, hz2, _, hζ_le, hv_le, hζ_diff, hv_diff, hsq_q_diff, hsq_v4_diff⟩ :=
    GC_small_factor_bounds hs hs1
  obtain ⟨hD_ge, hD0_ge⟩ := GC_small_denom_ge hs hs1
  set z := 1 + s
  set N := (2 : ℂ) * (24 - vC z ^ 2)
  set N₀ := (16 : ℂ)
  set a₁ := qC s ^ (1 / 2 : ℂ)
  set b₁ := ((4 / 3 : ℝ) : ℂ) ^ (1 / 2 : ℂ)
  set a₂ := (vC z + 4) ^ (1 / 2 : ℂ)
  set b₂ := (8 : ℂ) ^ (1 / 2 : ℂ)
  set a₃ := z ^ 3
  set b₃ := (1 : ℂ)
  set a₄ := zetaC z
  set b₄ := (3 : ℂ)
  set D := a₁ * a₂ * a₃ * a₄
  set D₀ := b₁ * b₂ * b₃ * b₄
  have hN_diff : ‖N - N₀‖ ≤ 40 * ‖s‖ := by
    have h1 : N - N₀ = -2 * (vC z - 4) * (vC z + 4) := by simp only [N, N₀]; ring
    rw [h1, norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hv4_le : ‖vC z + 4‖ ≤ 10 := by
      calc ‖vC z + 4‖ ≤ ‖vC z‖ + ‖(4 : ℂ)‖ := norm_add_le _ _
        _ ≤ 6 + 4 := by norm_num; linarith
        _ = 10 := by norm_num
    nlinarith [norm_nonneg (vC z - 4), norm_nonneg (vC z + 4)]
  have ha3_diff : ‖a₃ - b₃‖ ≤ 7 * ‖s‖ := by
    have h1 : a₃ - b₃ = s * (z ^ 2 + z + 1) := by simp only [a₃, b₃, z]; ring
    rw [h1, norm_mul]
    have hq : ‖z ^ 2 + z + 1‖ ≤ 7 := by
      have h2 := norm_add_le (z ^ 2) z
      rw [norm_pow] at h2
      calc ‖z ^ 2 + z + 1‖ ≤ ‖z ^ 2 + z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖z‖ ^ 2 + ‖z‖ + 1 := by norm_num; linarith
        _ ≤ 2 ^ 2 + 2 + 1 := by nlinarith [norm_nonneg z]
        _ = 7 := by norm_num
    nlinarith [norm_nonneg s]
  have hb1_le : ‖b₁‖ ≤ 2 := by
    simp only [b₁, cpow_half_ofReal_pos (by norm_num : (0 : ℝ) ≤ 4 / 3),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hb2_le : ‖b₂‖ ≤ 3 := by
    simp only [b₂, show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, cpow_half_ofReal_pos (by norm_num : (0 : ℝ) ≤ 8),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ha2_le : ‖a₂‖ ≤ 4 := by
    calc ‖a₂‖ = ‖(a₂ - b₂) + b₂‖ := by ring_nf
      _ ≤ ‖a₂ - b₂‖ + ‖b₂‖ := norm_add_le _ _
      _ ≤ ‖s‖ + 3 := by linarith
      _ ≤ 4 := by linarith
  have ha3_le : ‖a₃‖ ≤ 8 := by
    simp only [a₃, norm_pow]
    have h2 : ‖z‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz2 3
    linarith
  have hD_diff : ‖D - D₀‖ ≤ 1000 * ‖s‖ := by
    have htelescope : D - D₀ =
        (a₁ - b₁) * (a₂ * a₃ * a₄) +
        b₁ * (a₂ - b₂) * (a₃ * a₄) +
        b₁ * b₂ * (a₃ - b₃) * a₄ +
        b₁ * b₂ * b₃ * (a₄ - b₄) := by simp only [D, D₀]; ring
    rw [htelescope]
    have t1 : ‖(a₁ - b₁) * (a₂ * a₃ * a₄)‖ ≤ 128 * ‖s‖ := by
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖a₁ - b₁‖ * (‖a₂‖ * ‖a₃‖ * ‖a₄‖) ≤ ‖s‖ * (4 * 8 * 4) := by gcongr
        _ = 128 * ‖s‖ := by ring
    have t2 : ‖b₁ * (a₂ - b₂) * (a₃ * a₄)‖ ≤ 64 * ‖s‖ := by
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖b₁‖ * ‖a₂ - b₂‖ * (‖a₃‖ * ‖a₄‖) ≤ 2 * ‖s‖ * (8 * 4) := by gcongr
        _ = 64 * ‖s‖ := by ring
    have t3 : ‖b₁ * b₂ * (a₃ - b₃) * a₄‖ ≤ 168 * ‖s‖ := by
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖b₁‖ * ‖b₂‖ * ‖a₃ - b₃‖ * ‖a₄‖ ≤ 2 * 3 * (7 * ‖s‖) * 4 := by gcongr
        _ = 168 * ‖s‖ := by ring
    have t4 : ‖b₁ * b₂ * b₃ * (a₄ - b₄)‖ ≤ 6 * ‖s‖ := by
      rw [norm_mul, norm_mul, norm_mul, show ‖b₃‖ = 1 by simp [b₃], mul_one]
      calc ‖b₁‖ * ‖b₂‖ * ‖a₄ - b₄‖ ≤ 2 * 3 * ‖s‖ := by gcongr
        _ = 6 * ‖s‖ := by ring
    have hsum := norm_add_le ((a₁ - b₁) * (a₂ * a₃ * a₄) + b₁ * (a₂ - b₂) * (a₃ * a₄) +
      b₁ * b₂ * (a₃ - b₃) * a₄) (b₁ * b₂ * b₃ * (a₄ - b₄))
    have hsum2 := norm_add_le ((a₁ - b₁) * (a₂ * a₃ * a₄) + b₁ * (a₂ - b₂) * (a₃ * a₄))
      (b₁ * b₂ * (a₃ - b₃) * a₄)
    have hsum3 := norm_add_le ((a₁ - b₁) * (a₂ * a₃ * a₄)) (b₁ * (a₂ - b₂) * (a₃ * a₄))
    linarith [norm_nonneg s]
  have hD_ne : D ≠ 0 := fun h => by rw [h, norm_zero] at hD_ge; linarith
  have hD0_ne : D₀ ≠ 0 := fun h => by rw [h, norm_zero] at hD0_ge; linarith
  have hGC_eq : GC s = N / D := rfl
  have hGC0_eq : GC 0 = N₀ / D₀ := by
    unfold GC qC
    have hζ0 : zetaC 1 = 3 := by
      unfold zetaC; rw [show (1 : ℂ) ^ 2 + 8 = ((9 : ℝ) : ℂ) by norm_num,
        cpow_half_ofReal_pos (by norm_num)]
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hv0 : vC 1 = 4 := by unfold vC; rw [hζ0]; norm_num
    simp only [add_zero, hv0, hζ0, N₀, D₀, b₁, b₂, b₃, b₄]
    congr 1 <;> norm_num
  rw [hGC_eq, hGC0_eq]
  have hsub : N / D - N₀ / D₀ = (N - N₀) / D + N₀ * (D₀ - D) / (D * D₀) := by
    field_simp [hD_ne, hD0_ne]; ring
  rw [hsub]
  have ht1 : ‖(N - N₀) / D‖ ≤ 40 * ‖s‖ := by
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hD_ge).trans hN_diff
  have ht2 : ‖N₀ * (D₀ - D) / (D * D₀)‖ ≤ 3000 * ‖s‖ := by
    rw [norm_div, norm_mul, norm_mul, show ‖N₀‖ = 16 by simp [N₀], norm_sub_rev]
    have hDD0 : 6 ≤ ‖D‖ * ‖D₀‖ := by nlinarith
    calc 16 * ‖D - D₀‖ / (‖D‖ * ‖D₀‖)
        ≤ 16 * (1000 * ‖s‖) / 6 := div_le_div₀ (by positivity) (by linarith) (by norm_num) hDD0
      _ ≤ 3000 * ‖s‖ := by linarith [norm_nonneg s]
  exact (norm_add_le _ _).trans (by linarith [norm_nonneg s])

-- Unified Lemma 4(1) asymptotic bound on ALL of Q4_bar \ {0}!
lemma norm_BC_sub_asymp_le {s : ℂ} (hs : s ∈ Q4_bar) (hne : s ≠ 0) :
    ‖BC s - ((Real.sqrt (8 / 3) : ℝ) : ℂ) * s ^ (-(1 / 2 : ℂ))‖ ≤ 5000 * Real.sqrt ‖s‖ := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hne
  have hcp_norm : ‖s ^ (-(1 / 2 : ℂ))‖ = (Real.sqrt ‖s‖)⁻¹ := by
    have hcp := norm_cpow_ofReal hne (-(1 / 2 : ℝ))
    have hcp' : ‖s ^ (-(1 / 2 : ℂ))‖ = ‖s‖ ^ (-(1 / 2 : ℝ)) := by simpa using hcp
    rw [hcp', Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]
  by_cases hs1 : ‖s‖ ≤ 1
  · rw [BC_eq_cpow_mul_GC hs hne, ← GC_zero]
    have h1 : s ^ (-(1 / 2 : ℂ)) * GC s - GC 0 * s ^ (-(1 / 2 : ℂ)) =
        s ^ (-(1 / 2 : ℂ)) * (GC s - GC 0) := by ring
    rw [h1, norm_mul, hcp_norm]
    calc (Real.sqrt ‖s‖)⁻¹ * ‖GC s - GC 0‖
        ≤ (Real.sqrt ‖s‖)⁻¹ * (5000 * ‖s‖) :=
          mul_le_mul_of_nonneg_left (norm_GC_sub_zero_le hs hs1) (by positivity)
      _ = 5000 * (Real.sqrt ‖s‖ * Real.sqrt ‖s‖ / Real.sqrt ‖s‖) := by
          rw [Real.mul_self_sqrt hs_pos.le]; ring
      _ = 5000 * Real.sqrt ‖s‖ := by
          rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hs_pos).ne']
  · push_neg at hs1
    have h1 := norm_BC_le_large hs hne
    have h2 : ‖((Real.sqrt (8 / 3) : ℝ) : ℂ) * s ^ (-(1 / 2 : ℂ))‖ ≤ 2 / Real.sqrt ‖s‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        hcp_norm, ← div_eq_mul_inv]
      have hsq2 : Real.sqrt (8 / 3) ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact div_le_div_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
    have hle1 : 480 / ‖s‖ ^ 3 ≤ 480 * Real.sqrt ‖s‖ := by
      have hpow : 1 ≤ ‖s‖ ^ 3 * Real.sqrt ‖s‖ := by
        have h3 : 1 ≤ ‖s‖ ^ 3 := one_le_pow₀ hs1.le
        have hsq : 1 ≤ Real.sqrt ‖s‖ := by
          rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt hs1.le
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hle2 : 2 / Real.sqrt ‖s‖ ≤ 2 * Real.sqrt ‖s‖ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hs_pos)]
      rw [mul_assoc, Real.mul_self_sqrt hs_pos.le]
      linarith
    exact (norm_sub_le _ _).trans (by linarith [Real.sqrt_nonneg ‖s‖])

-- ============================================================================
-- Section 3: Contour Rotation in Q4 and Uniform Asymptotics on Closed H_R
-- ============================================================================

-- Helper: for any integrable function on (0, ∞), ∫_{1/(n+2)}^{n+2} f → ∫_{Ioi 0} f.
private lemma tendsto_intervalIntegral_inv_to_Ioi {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0) volume) :
    Tendsto (fun n : ℕ => ∫ x in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), f x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
  have hlow : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[Icc (0 : ℝ) 1] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => ⟨by positivity,
        div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)⟩)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hhi : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsplit : ∀ n : ℕ,
      (∫ x in (1 / ((n : ℝ) + 2))..((n : ℝ) + 2), f x) =
      (∫ x in (1 / ((n : ℝ) + 2))..1, f x) + (∫ x in (1 : ℝ)..((n : ℝ) + 2), f x) := fun n => by
    have h1 : IntervalIntegrable f volume (1 / ((n : ℝ) + 2)) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
        (div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity))]
      exact hf.mono_set (fun x hx => lt_trans (by positivity) hx.1)
    have h2 : IntervalIntegrable f volume 1 ((n : ℝ) + 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact hf.mono_set (fun x hx => lt_trans zero_lt_one hx.1)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  simp_rw [hsplit]
  have hIcc : IntegrableOn f (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (hf.mono_set Set.Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm
  have hL1 : Tendsto (fun n : ℕ => ∫ x in (1 / ((n : ℝ) + 2))..1, f x)
      atTop (𝓝 (∫ x in Ioc (0 : ℝ) 1, f x)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left hIcc
    rw [uIcc_of_le zero_le_one] at hc
    have h0 := (hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hlow
    rwa [intervalIntegral.integral_of_le zero_le_one] at h0
  have hL2 : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..((n : ℝ) + 2), f x)
      atTop (𝓝 (∫ x in Ioi (1 : ℝ), f x)) :=
    intervalIntegral_tendsto_integral_Ioi 1 (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one)) hhi
  have hunion : (∫ x in Ioc (0 : ℝ) 1, f x) + (∫ x in Ioi (1 : ℝ), f x) = ∫ x in Ioi (0 : ℝ), f x := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [← hunion]
  exact hL1.add hL2

-- One-shot log-polar contour rotation for ALL t ∈ Q1_bar \ {0} and ALL β ∈ [0, π/2]!
theorem contour_rotate_Q4 {t : ℂ} (ht_re : 0 ≤ t.re) (ht_im : 0 ≤ t.im)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ Real.pi / 2) :
    Complex.exp t * phiZ t =
      ∫ τ in Ioi (0 : ℝ),
        Complex.exp (-t * (Complex.exp (-(β : ℂ) * I) * (τ : ℂ))) *
          (Complex.exp (-(β : ℂ) * I) * BC (Complex.exp (-(β : ℂ) * I) * (τ : ℂ))) := by
  set u : ℂ := Complex.exp (-(β : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hu_re : 0 ≤ u.re := by
    simp only [u, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hβ1⟩
  have hu_im : u.im ≤ 0 := by
    simp only [u, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    linarith [Real.sin_nonneg_of_mem_Icc ⟨hβ0, by linarith [Real.pi_pos]⟩]
  have hexp_Q4 : ∀ (x y : ℝ), -β ≤ y → y ≤ 0 →
      Complex.exp ((x : ℂ) + (y : ℂ) * I) ∈ Q4_bar ∧
      Complex.exp ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
      0 ≤ (t * Complex.exp ((x : ℂ) + (y : ℂ) * I)).re := by
    intro x y hy1 hy2
    have hcos : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hsin : Real.sin y ≤ 0 := by
      have := Real.sin_nonneg_of_mem_Icc ⟨(by linarith : 0 ≤ -y), by linarith [Real.pi_pos]⟩
      rw [Real.sin_neg] at this; linarith
    have hre : (Complex.exp ((x : ℂ) + (y : ℂ) * I)).re = Real.exp x * Real.cos y := by
      rw [Complex.exp_re]; simp
    have him : (Complex.exp ((x : ℂ) + (y : ℂ) * I)).im = Real.exp x * Real.sin y := by
      rw [Complex.exp_im]; simp
    have h1 : 0 ≤ Real.exp x * Real.cos y := by positivity
    have h2 : Real.exp x * Real.sin y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsin
    refine ⟨⟨by rw [hre]; exact h1, by rw [him]; exact h2⟩, Complex.exp_ne_zero _, ?_⟩
    rw [Complex.mul_re, hre, him]
    nlinarith
  let g : ℂ → ℂ := fun w => Complex.exp w * Complex.exp (-t * Complex.exp w) * BC (Complex.exp w)
  have hrect : ∀ (δ M : ℝ), 0 < δ → δ < 1 → 1 < M →
      ‖(∫ s in δ..M, Complex.exp (-t * (s : ℂ)) * (BReal s : ℂ)) -
        (∫ τ in δ..M, Complex.exp (-t * (u * (τ : ℂ))) * (u * BC (u * (τ : ℂ))))‖ ≤
      Real.pi * 240 * Real.sqrt δ + Real.pi * 240 / M ^ 2 := by
    intro δ M hδ0 hδ1 hM1
    have hlog_le : Real.log δ ≤ Real.log M := Real.log_le_log hδ0 (by linarith)
    set w₁ : ℂ := (Real.log δ : ℝ) + (-(β : ℝ) : ℂ) * I
    set w₂ : ℂ := (Real.log M : ℝ) + (0 : ℝ) * I
    have hw1_re : w₁.re = Real.log δ := by simp [w₁]
    have hw1_im : w₁.im = -β := by simp [w₁]
    have hw2_re : w₂.re = Real.log M := by simp [w₂]
    have hw2_im : w₂.im = 0 := by simp [w₂]
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g w₁ w₂ (by
      intro w hw
      have him : w.im ∈ uIcc (-β) 0 := by simpa [hw1_im, hw2_im] using hw.2
      rw [uIcc_of_le (by linarith)] at him
      have hq := hexp_Q4 w.re w.im him.1 him.2
      have hrew : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      rw [hrew] at hq
      have hU : Complex.exp w ∈ U_Q4 := Q4_bar_sub_zero_subset_U_Q4 hq.1 hq.2.1
      have hd1 : DifferentiableAt ℂ (fun z => Complex.exp z * Complex.exp (-t * Complex.exp z)) w := by
        fun_prop
      have hd2 : DifferentiableAt ℂ (fun z => BC (Complex.exp z)) w :=
        (differentiableAt_BC hU).comp w (Complex.differentiableAt_exp)
      exact (hd1.mul hd2).differentiableWithinAt)
    rw [hw1_re, hw1_im, hw2_re, hw2_im] at hcauchy
    simp only [smul_eq_mul] at hcauchy
    have htop : (∫ x in (Real.log δ)..(Real.log M), g ((x : ℂ) + (0 : ℝ) * I)) =
        ∫ s in δ..M, Complex.exp (-t * (s : ℂ)) * (BReal s : ℂ) := by
      rw [intervalIntegral.integral_of_le hlog_le, intervalIntegral.integral_of_le (by linarith : δ ≤ M)]
      have himg : Real.exp '' Ioc (Real.log δ) (Real.log M) = Ioc δ M := by
        ext s; simp only [mem_image, mem_Ioc]
        constructor
        · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
          exact ⟨by rw [← Real.exp_log hδ0]; exact Real.exp_lt_exp.mpr hx1,
            by rw [← Real.exp_log (by linarith : 0 < M)]; exact Real.exp_le_exp.mpr hx2⟩
        · intro ⟨hs1, hs2⟩
          exact ⟨Real.log s, ⟨Real.log_lt_log hδ0 hs1, Real.log_le_log (lt_trans hδ0 hs1) hs2⟩,
            Real.exp_log (lt_trans hδ0 hs1)⟩
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [g, Complex.ofReal_zero, zero_mul, add_zero, abs_of_pos (Real.exp_pos x),
        Complex.real_smul, ← Complex.ofReal_exp, BC_ofReal (Real.exp_pos x)]
      ring
    have hbot : (∫ x in (Real.log δ)..(Real.log M), g ((x : ℂ) + ((-β : ℝ) : ℂ) * I)) =
        ∫ τ in δ..M, Complex.exp (-t * (u * (τ : ℂ))) * (u * BC (u * (τ : ℂ))) := by
      rw [intervalIntegral.integral_of_le hlog_le, intervalIntegral.integral_of_le (by linarith : δ ≤ M)]
      have himg : Real.exp '' Ioc (Real.log δ) (Real.log M) = Ioc δ M := by
        ext s; simp only [mem_image, mem_Ioc]
        constructor
        · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
          exact ⟨by rw [← Real.exp_log hδ0]; exact Real.exp_lt_exp.mpr hx1,
            by rw [← Real.exp_log (by linarith : 0 < M)]; exact Real.exp_le_exp.mpr hx2⟩
        · intro ⟨hs1, hs2⟩
          exact ⟨Real.log s, ⟨Real.log_lt_log hδ0 hs1, Real.log_le_log (lt_trans hδ0 hs1) hs2⟩,
            Real.exp_log (lt_trans hδ0 hs1)⟩
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      have hexp : Complex.exp ((x : ℂ) + ((-β : ℝ) : ℂ) * I) = u * ((Real.exp x : ℝ) : ℂ) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp]; simp only [u]; push_cast; ring
      simp only [g, abs_of_pos (Real.exp_pos x), Complex.real_smul, hexp]
      ring
    have hdiff : (∫ s in δ..M, Complex.exp (-t * (s : ℂ)) * (BReal s : ℂ)) -
        (∫ τ in δ..M, Complex.exp (-t * (u * (τ : ℂ))) * (u * BC (u * (τ : ℂ)))) =
        I * (∫ y in (-β)..0, g ((Real.log M : ℝ) + (y : ℂ) * I)) -
        I * (∫ y in (-β)..0, g ((Real.log δ : ℝ) + (y : ℂ) * I)) := by
      linear_combination -hcauchy - htop + hbot
    rw [hdiff]
    have hright : ‖I * ∫ y in (-β)..0, g ((Real.log M : ℝ) + (y : ℂ) * I)‖ ≤
        Real.pi * 240 / M ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hle : ∀ y ∈ uIoc (-β) 0, ‖g ((Real.log M : ℝ) + (y : ℂ) * I)‖ ≤ 480 / M ^ 2 := by
        intro y hy
        rw [uIoc_of_le (by linarith)] at hy
        have hq := hexp_Q4 (Real.log M) y hy.1.le hy.2
        have hnorm : ‖Complex.exp ((Real.log M : ℝ) + (y : ℂ) * I)‖ = M := by
          rw [Complex.norm_exp]; simp [Real.exp_log (by linarith : 0 < M)]
        have hexp_le : ‖Complex.exp (-t * Complex.exp ((Real.log M : ℝ) + (y : ℂ) * I))‖ ≤ 1 := by
          rw [Complex.norm_exp, neg_mul, Complex.neg_re]
          exact Real.exp_le_one_iff.mpr (by linarith [hq.2.2])
        have hBC_le : ‖BC (Complex.exp ((Real.log M : ℝ) + (y : ℂ) * I))‖ ≤ 480 / M ^ 3 := by
          have h := norm_BC_le_large hq.1 hq.2.1; rwa [hnorm] at h
        simp only [g, norm_mul, hnorm]
        calc M * ‖Complex.exp (-t * Complex.exp ((Real.log M : ℝ) + (y : ℂ) * I))‖ *
              ‖BC (Complex.exp ((Real.log M : ℝ) + (y : ℂ) * I))‖
            ≤ M * 1 * (480 / M ^ 3) := by gcongr
          _ = 480 / M ^ 2 := by field_simp [(by linarith : M ≠ 0)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
      rw [zero_sub, neg_neg, abs_of_nonneg hβ0] at h1
      calc ‖∫ y in (-β)..0, g ((Real.log M : ℝ) + (y : ℂ) * I)‖
          ≤ (480 / M ^ 2) * β := h1
        _ ≤ (480 / M ^ 2) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hβ1 (by positivity)
        _ = Real.pi * 240 / M ^ 2 := by ring
    have hleft : ‖I * ∫ y in (-β)..0, g ((Real.log δ : ℝ) + (y : ℂ) * I)‖ ≤
        Real.pi * 240 * Real.sqrt δ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hle : ∀ y ∈ uIoc (-β) 0, ‖g ((Real.log δ : ℝ) + (y : ℂ) * I)‖ ≤ 480 * Real.sqrt δ := by
        intro y hy
        rw [uIoc_of_le (by linarith)] at hy
        have hq := hexp_Q4 (Real.log δ) y hy.1.le hy.2
        have hnorm : ‖Complex.exp ((Real.log δ : ℝ) + (y : ℂ) * I)‖ = δ := by
          rw [Complex.norm_exp]; simp [Real.exp_log hδ0]
        have hexp_le : ‖Complex.exp (-t * Complex.exp ((Real.log δ : ℝ) + (y : ℂ) * I))‖ ≤ 1 := by
          rw [Complex.norm_exp, neg_mul, Complex.neg_re]
          exact Real.exp_le_one_iff.mpr (by linarith [hq.2.2])
        have hBC_le : ‖BC (Complex.exp ((Real.log δ : ℝ) + (y : ℂ) * I))‖ ≤ 480 / Real.sqrt δ := by
          have h := norm_BC_le_inv_sqrt hq.1 hq.2.1; rwa [hnorm] at h
        simp only [g, norm_mul, hnorm]
        calc δ * ‖Complex.exp (-t * Complex.exp ((Real.log δ : ℝ) + (y : ℂ) * I))‖ *
              ‖BC (Complex.exp ((Real.log δ : ℝ) + (y : ℂ) * I))‖
            ≤ δ * 1 * (480 / Real.sqrt δ) := by gcongr
          _ = 480 * (Real.sqrt δ * Real.sqrt δ / Real.sqrt δ) := by
              rw [Real.mul_self_sqrt hδ0.le]; ring
          _ = 480 * Real.sqrt δ := by
              rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hδ0).ne']
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
      rw [zero_sub, neg_neg, abs_of_nonneg hβ0] at h1
      calc ‖∫ y in (-β)..0, g ((Real.log δ : ℝ) + (y : ℂ) * I)‖
          ≤ (480 * Real.sqrt δ) * β := h1
        _ ≤ (480 * Real.sqrt δ) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hβ1 (by positivity)
        _ = Real.pi * 240 * Real.sqrt δ := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hint_real : IntegrableOn (fun s : ℝ => Complex.exp (-t * (s : ℂ)) * (BReal s : ℂ)) (Ioi 0) volume := by
    refine integrableOn_BReal.norm.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
        ((Complex.continuous_ofReal.comp_continuousOn continuousOn_BReal).aestronglyMeasurable
          measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-t * (s : ℂ)).re = -t.re * s := by simp
      rw [hre]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hs]))
  have hdom_ray : IntegrableOn (fun τ : ℝ => if τ ≤ 1 then 480 / Real.sqrt τ else 480 / τ ^ 3)
      (Ioi 0) volume := by
    have h1 : IntegrableOn (fun τ : ℝ => 480 / Real.sqrt τ) (Ioc (0 : ℝ) 1) volume := by
      have hi : IntervalIntegrable (fun τ : ℝ => 480 * τ ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul 480
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
      refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.rpow_neg hτ.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have h2 : IntegrableOn (fun τ : ℝ => 480 / τ ^ 3) (Ioi (1 : ℝ)) volume := by
      have hi : IntegrableOn (fun τ : ℝ => τ ^ (-(3 : ℝ))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      refine (hi.const_mul 480).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 < τ := lt_trans zero_lt_one (mem_Ioi.mp hτ)
      rw [Real.rpow_neg hτ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ; simp [hτ.2]
    · refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ; simp [not_le.mpr (mem_Ioi.mp hτ)]
  have hint_ray : IntegrableOn
      (fun τ : ℝ => Complex.exp (-t * (u * (τ : ℂ))) * (u * BC (u * (τ : ℂ)))) (Ioi 0) volume := by
    have hcont : ContinuousOn
        (fun τ : ℝ => Complex.exp (-t * (u * (τ : ℂ))) * (u * BC (u * (τ : ℂ)))) (Ioi 0) := by
      intro τ hτ
      have hτ0 : 0 < τ := mem_Ioi.mp hτ
      have hq : u * (τ : ℂ) ∈ Q4_bar :=
        ⟨by simp; exact mul_nonneg hu_re hτ0.le,
         by simp; exact mul_nonpos_of_nonpos_of_nonneg hu_im hτ0.le⟩
      have hne : u * (τ : ℂ) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hτ0.ne')
      have hU : u * (τ : ℂ) ∈ U_Q4 := Q4_bar_sub_zero_subset_U_Q4 hq hne
      have hlin : ContinuousAt (fun x : ℝ => u * (x : ℂ)) τ := by fun_prop
      have hBC_c : ContinuousAt (fun x : ℝ => BC (u * (x : ℂ))) τ :=
        (differentiableAt_BC hU).continuousAt.comp (f := fun x : ℝ => u * (x : ℂ)) hlin
      have hexp_c : ContinuousAt (fun x : ℝ => Complex.exp (-t * (u * (x : ℂ)))) τ := by fun_prop
      exact (hexp_c.mul (continuousAt_const.mul hBC_c)).continuousWithinAt
    refine hdom_ray.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    have hq : u * (τ : ℂ) ∈ Q4_bar :=
      ⟨by simp; exact mul_nonneg hu_re hτ0.le,
       by simp; exact mul_nonpos_of_nonpos_of_nonneg hu_im hτ0.le⟩
    have hne : u * (τ : ℂ) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hτ0.ne')
    have hnorm : ‖u * (τ : ℂ)‖ = τ := by
      rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]
    have hexp_le : ‖Complex.exp (-t * (u * (τ : ℂ)))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (-t * (u * (τ : ℂ))).re = -(t.re * u.re - t.im * u.im) * τ := by
        simp [Complex.mul_re]; ring
      have hpos_c : 0 ≤ t.re * u.re - t.im * u.im := by nlinarith
      rw [hre]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    rw [norm_mul, norm_mul, hu_norm, one_mul]
    split_ifs with hτ1
    · have h1 : ‖BC (u * (τ : ℂ))‖ ≤ 480 / Real.sqrt τ := by
        have h := norm_BC_le_inv_sqrt hq hne; rwa [hnorm] at h
      calc ‖Complex.exp (-t * (u * (τ : ℂ)))‖ * ‖BC (u * (τ : ℂ))‖
          ≤ 1 * (480 / Real.sqrt τ) := mul_le_mul hexp_le h1 (norm_nonneg _) zero_le_one
        _ = 480 / Real.sqrt τ := one_mul _
    · have h1 : ‖BC (u * (τ : ℂ))‖ ≤ 480 / τ ^ 3 := by
        have h := norm_BC_le_large hq hne; rwa [hnorm] at h
      calc ‖Complex.exp (-t * (u * (τ : ℂ)))‖ * ‖BC (u * (τ : ℂ))‖
          ≤ 1 * (480 / τ ^ 3) := mul_le_mul hexp_le h1 (norm_nonneg _) zero_le_one
        _ = 480 / τ ^ 3 := one_mul _
  have hlim_real := tendsto_intervalIntegral_inv_to_Ioi hint_real
  have hlim_ray := tendsto_intervalIntegral_inv_to_Ioi hint_ray
  have hlim_err : Tendsto (fun n : ℕ =>
      Real.pi * 240 * Real.sqrt (1 / ((n : ℝ) + 2)) + Real.pi * 240 / ((n : ℝ) + 2) ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h1 : Tendsto (fun n : ℕ => Real.pi * 240 * Real.sqrt (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.pi * 240)).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp hinv)
    have h2 : Tendsto (fun n : ℕ => Real.pi * 240 / ((n : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.pi * 240)).mul
        (tendsto_inv_atTop_zero.comp hsq)
    simpa using h1.add h2
  have hnorm0 : ‖(∫ s in Ioi (0 : ℝ), Complex.exp (-t * (s : ℂ)) * (BReal s : ℂ)) -
      (∫ τ in Ioi (0 : ℝ), Complex.exp (-t * (u * (τ : ℂ))) * (u * BC (u * (τ : ℂ))))‖ ≤ 0 :=
    le_of_tendsto_of_tendsto (hlim_real.sub hlim_ray).norm hlim_err
      (Eventually.of_forall fun n => hrect (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2)
        (by positivity) (div_lt_one (by positivity) |>.mpr (by linarith)) (by linarith))
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  rw [← heq]
  unfold phiZ
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

-- Gamma-half real integrals on (0, ∞) via Gaussian substitution and IBP.
lemma integral_exp_mul_rpow_neg_half {R : ℝ} (hR : 0 < R) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-R * τ) * τ ^ (-(1 / 2 : ℝ)) = Real.sqrt (Real.pi / R) := by
  have himg : (fun x : ℝ => x ^ 2) '' Ioi 0 = Ioi 0 := by
    ext τ; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; positivity
    · intro hτ; exact ⟨Real.sqrt τ, Real.sqrt_pos.mpr hτ, Real.sq_sqrt hτ.le⟩
  have hinj : InjOn (fun x : ℝ => x ^ 2) (Ioi 0) := by
    intro x hx y hy hxy
    nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (hasDerivAt_pow 2 x).hasDerivWithinAt) hinj]
  have hcongr : ∫ x in Ioi (0 : ℝ), |(2 : ℝ) * x ^ (2 - 1)| •
      (Real.exp (-R * x ^ 2) * (x ^ 2) ^ (-(1 / 2 : ℝ))) =
      2 * ∫ x in Ioi (0 : ℝ), Real.exp (-R * x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    simp only [smul_eq_mul, Nat.reduceSub, pow_one, abs_of_pos (by positivity : 0 < 2 * x)]
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hx0.le]
    field_simp [hx0.ne']
  have h2 : ∫ x in Ioi (0 : ℝ), |(2 : ℝ) * x ^ (2 - 1)| •
      (Real.exp (-R * x ^ 2) * (x ^ 2) ^ (-(1 / 2 : ℝ))) =
      ∫ x in Ioi (0 : ℝ), |(↑(2 : ℕ) : ℝ) * x ^ (2 - 1)| •
      (Real.exp (-R * x ^ 2) * (x ^ 2) ^ (-(1 / 2 : ℝ))) := by norm_num
  rw [← h2, hcongr]
  -- 2 * ∫_{Ioi 0} exp (-R * x^2) = ∫_ℝ exp (-R * x^2) = √(π / R)!
  have heven : ∫ x in Iic (0 : ℝ), Real.exp (-R * x ^ 2) = ∫ x in Ioi (0 : ℝ), Real.exp (-R * x ^ 2) := by
    have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => Real.exp (-R * x ^ 2))
    simpa only [neg_zero, neg_sq] using h1.symm
  have hfull : (∫ x in Iic (0 : ℝ), Real.exp (-R * x ^ 2)) +
      (∫ x in Ioi (0 : ℝ), Real.exp (-R * x ^ 2)) = ∫ x : ℝ, Real.exp (-R * x ^ 2) := by
    have hint : Integrable (fun x : ℝ => Real.exp (-R * x ^ 2)) volume := integrable_exp_neg_mul_sq hR
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  have hgauss : ∫ x : ℝ, Real.exp (-R * x ^ 2) = Real.sqrt (Real.pi / R) := integral_gaussian R
  linarith

lemma integrableOn_exp_mul_rpow_neg_half {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun τ : ℝ => Real.exp (-R * τ) * τ ^ (-(1 / 2 : ℝ))) (Ioi 0) volume := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))
    refine h1.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id fun τ hτ => Or.inl (mem_Ioc.mp hτ).1.ne')).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ0 : 0 < τ := hτ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
  · have h2 : IntegrableOn (fun τ : ℝ => Real.exp (-R * τ)) (Ioi 1) volume :=
      integrableOn_exp_mul_Ioi (by linarith : -R < 0) 1
    refine h2.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id fun τ hτ =>
          Or.inl (lt_trans zero_lt_one (mem_Ioi.mp hτ)).ne')).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ1 : 1 < τ := mem_Ioi.mp hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hrp : τ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hτ1.le (by norm_num))
      exact mul_le_of_le_one_right (Real.exp_pos _).le hrp

lemma integrableOn_exp_mul_sqrt {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun τ : ℝ => Real.exp (-R * τ) * Real.sqrt τ) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun τ : ℝ => Real.exp (-(R / 2) * τ) * (1 + 2 / R)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(R / 2) < 0) 0).mul_const (1 + 2 / R)
  refine h1.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (by fun_prop)).mul Real.continuous_sqrt).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq : Real.sqrt τ ≤ 1 + τ := by
      have : Real.sqrt τ ^ 2 ≤ (1 + τ) ^ 2 := by rw [Real.sq_sqrt hτ0.le]; nlinarith
      nlinarith [Real.sqrt_nonneg τ]
    have hexp_split : Real.exp (-R * τ) = Real.exp (-(R / 2) * τ) * Real.exp (-(R / 2) * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp1 : Real.exp (-(R / 2) * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp2 : Real.exp (-(R / 2) * τ) * τ ≤ 2 / R := by
      have hmul : (R / 2) * τ ≤ Real.exp ((R / 2) * τ) := by
        linarith [Real.add_one_le_exp ((R / 2) * τ)]
      have hinv : Real.exp (-(R / 2) * τ) = (Real.exp ((R / 2) * τ))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hinv, inv_mul_le_iff₀ (Real.exp_pos _)]
      calc τ = (2 / R) * ((R / 2) * τ) := by field_simp [hR.ne']
        _ ≤ (2 / R) * Real.exp ((R / 2) * τ) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = Real.exp ((R / 2) * τ) * (2 / R) := by ring
    calc Real.exp (-R * τ) * Real.sqrt τ
        ≤ Real.exp (-R * τ) * (1 + τ) := mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = Real.exp (-(R / 2) * τ) * (Real.exp (-(R / 2) * τ) + Real.exp (-(R / 2) * τ) * τ) := by
          rw [hexp_split]; ring
      _ ≤ Real.exp (-(R / 2) * τ) * (1 + 2 / R) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

lemma integral_exp_mul_sqrt {R : ℝ} (hR : 0 < R) :
    ∫ τ in Ioi (0 : ℝ), Real.exp (-R * τ) * Real.sqrt τ =
      Real.sqrt Real.pi / (2 * R ^ (3 / 2 : ℝ)) := by
  let F : ℝ → ℝ := fun τ => -(1 / R) * Real.exp (-R * τ) * Real.sqrt τ
  let F' : ℝ → ℝ := fun τ => Real.exp (-R * τ) * Real.sqrt τ -
    (1 / (2 * R)) * (Real.exp (-R * τ) * τ ^ (-(1 / 2 : ℝ)))
  have hderiv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt F (F' τ) τ := by
    intro τ hτ
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    have h1 : HasDerivAt (fun x => Real.exp (-R * x)) (-R * Real.exp (-R * τ)) τ := by
      have ha : HasDerivAt (fun x => -R * x) (-R) τ := by simpa using (hasDerivAt_id τ).const_mul (-R)
      simpa [mul_comm] using (Real.hasDerivAt_exp _).comp τ ha
    have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt τ)) τ := Real.hasDerivAt_sqrt hτ0.ne'
    have h3 := (h1.const_mul (-(1 / R))).mul h2
    convert h3 using 1
    simp only [F']
    rw [Real.rpow_neg hτ0.le, ← Real.sqrt_eq_rpow]
    field_simp [hR.ne', (Real.sqrt_pos.mpr hτ0).ne']
    ring
  have hcont : ContinuousOn F' (Ioi 0) := by
    refine ((Real.continuous_exp.comp (by fun_prop)).mul Real.continuous_sqrt).continuousOn.sub ?_
    refine continuousOn_const.mul ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun τ hτ => Or.inl (mem_Ioi.mp hτ).ne'))
  have hint : IntegrableOn F' (Ioi 0) volume :=
    (integrableOn_exp_mul_sqrt hR).sub ((integrableOn_exp_mul_rpow_neg_half hR).const_mul _)
  have h0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt F 0 := by unfold F; fun_prop
    simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto F atTop (𝓝 0) := by
    have hbd : ∀ τ : ℝ, 1 ≤ τ → |F τ| ≤ (1 / R) * (Real.exp (-R * τ) * τ) := by
      intro τ hτ
      have hsq : Real.sqrt τ ≤ τ := by
        have : Real.sqrt τ ^ 2 ≤ τ ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
        nlinarith [Real.sqrt_nonneg τ]
      simp only [F, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / R),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]
      calc (1 / R) * Real.exp (-R * τ) * Real.sqrt τ
          ≤ (1 / R) * Real.exp (-R * τ) * τ := by gcongr
        _ = (1 / R) * (Real.exp (-R * τ) * τ) := by ring
    have hlim : Tendsto (fun τ : ℝ => (1 / R) * (Real.exp (-R * τ) * τ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      have h2 := h1.comp (tendsto_id.const_mul_atTop hR)
      have h3 : Tendsto (fun τ : ℝ => (1 / R ^ 2) * ((R * τ) * Real.exp (-(R * τ)))) atTop (𝓝 0) := by
        convert (tendsto_const_nhds (x := 1 / R ^ 2)).mul h2 using 1
        simp
      refine h3.congr fun τ => ?_
      field_simp [hR.ne']
    exact squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun τ hτ => by rw [Real.norm_eq_abs]; exact hbd τ hτ⟩) hlim
  have hzero := integral_Ioi_zero_of_hasDerivAt_of_tendsto_real hderiv hcont hint h0 hinf
  simp only [sub_self, F'] at hzero
  rw [integral_sub (integrableOn_exp_mul_sqrt hR)
    ((integrableOn_exp_mul_rpow_neg_half hR).const_mul _),
    integral_const_mul, integral_exp_mul_rpow_neg_half hR] at hzero
  have heq : ∫ τ in Ioi (0 : ℝ), Real.exp (-R * τ) * Real.sqrt τ =
      (1 / (2 * R)) * Real.sqrt (Real.pi / R) := by linarith
  rw [heq, Real.sqrt_div Real.pi_pos.le]
  have hpow : R * Real.sqrt R = R ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hR.le (by norm_num)]
    congr 1; norm_num
  rw [← hpow]
  field_simp [hR.ne', (Real.sqrt_pos.mpr hR).ne']

-- Lemma 4(3): Uniform large-|t| asymptotic on closed right half-plane {Re t ≥ 0} \ {0}!
noncomputable def C2_const : ℝ :=
  2500 * Real.sqrt Real.pi

lemma C2_const_pos : 0 < C2_const := by
  unfold C2_const; positivity

private lemma exp_neg_I_mul_cpow_neg_half {α τ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2)
    (hτ : 0 < τ) :
    Complex.exp (-(α : ℂ) * I) * (Complex.exp (-(α : ℂ) * I) * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) =
      Complex.exp (-(α / 2 : ℝ) * I) * (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
  set u : ℂ := Complex.exp (-(α : ℂ) * I)
  have hu_norm : ‖u‖ = 1 := by simp only [u, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have huτ_ne : u * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hτ.ne')
  have huτ_norm : ‖u * (τ : ℂ)‖ = τ := by
    rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have huτ_arg : (u * (τ : ℂ)).arg = -α := by
    have hrew : u * (τ : ℂ) =
        (τ : ℂ) * (Complex.cos ((-α : ℝ) : ℂ) + Complex.sin ((-α : ℝ) : ℂ) * I) := by
      rw [show u = Complex.exp (((-α : ℝ) : ℂ) * I) by simp only [u, Complex.ofReal_neg],
        Complex.exp_mul_I]
      ring
    rw [hrew]
    exact Complex.arg_mul_cos_add_sin_mul_I hτ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog : Complex.log (u * (τ : ℂ)) = ((Real.log τ : ℝ) : ℂ) + (-(α : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [Complex.log_re, huτ_norm]; simp
    · rw [Complex.log_im, huτ_arg]; simp
  have hτ_exp : (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) = Complex.exp (((Real.log τ * -(1 / 2 : ℝ) : ℝ) : ℂ)) := by
    rw [Real.rpow_def_of_pos hτ, Complex.ofReal_exp]
  rw [Complex.cpow_def_of_ne_zero huτ_ne, hlog, hτ_exp]
  change Complex.exp (-(α : ℂ) * I) * _ = _
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma norm_exp_mul_phiZ_sub_asymp_le_Q1 {w : ℂ} (hw_re : 0 ≤ w.re) (hw_im : 0 ≤ w.im)
    (hw_ne : w ≠ 0) :
    ‖Complex.exp w * phiZ w - ((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * w ^ (-(1 / 2 : ℂ))‖ ≤
      C2_const / ‖w‖ ^ (3 / 2 : ℝ) := by
  set R : ℝ := ‖w‖
  have hR : 0 < R := norm_pos_iff.mpr hw_ne
  set α : ℝ := w.arg
  have hα0 : 0 ≤ α := Complex.arg_nonneg_iff.mpr hw_im
  have hα1 : α ≤ Real.pi / 2 := by
    have harg_le := (Complex.arg_mem_Ioc w).2
    by_contra hgt
    push_neg at hgt
    have hcos : Real.cos α < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
    have hre : w.re = R * Real.cos α := by
      have h := congr_arg Complex.re (Complex.norm_mul_exp_arg_mul_I w)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero] at h
      exact h.symm
    nlinarith
  have hw_polar : w = (R : ℂ) * Complex.exp ((α : ℂ) * I) :=
    (Complex.norm_mul_exp_arg_mul_I w).symm
  set u : ℂ := Complex.exp (-(α : ℂ) * I)
  have hwu : w * u = (R : ℂ) := by
    rw [hw_polar, mul_assoc, ← Complex.exp_add]
    have : (α : ℂ) * I + -(α : ℂ) * I = 0 := by ring
    rw [this, Complex.exp_zero, mul_one]
  have hu_norm : ‖u‖ = 1 := by simp only [u, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hu_re : 0 ≤ u.re := by
    simp only [u, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα1⟩
  have hu_im : u.im ≤ 0 := by
    simp only [u, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    linarith [Real.sin_nonneg_of_mem_Icc ⟨hα0, by linarith [Real.pi_pos]⟩]
  have hrot := contour_rotate_Q4 hw_re hw_im hα0 hα1
  have hrot' : Complex.exp w * phiZ w =
      ∫ τ in Ioi (0 : ℝ), Complex.exp (-((R * τ : ℝ) : ℂ)) * (u * BC (u * (τ : ℂ))) := by
    rw [hrot]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    have h1 : -w * (u * (τ : ℂ)) = -((R * τ : ℝ) : ℂ) := by
      calc -w * (u * (τ : ℂ)) = -(w * u) * (τ : ℂ) := by ring
        _ = -((R : ℂ) * (τ : ℂ)) := by rw [hwu]; ring
        _ = -((R * τ : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
  have hu_cpow : ∀ τ : ℝ, 0 < τ →
      u * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ)) =
        Complex.exp (-(α / 2 : ℝ) * I) * (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) :=
    fun τ hτ => exp_neg_I_mul_cpow_neg_half hα0 hα1 hτ
  have hw_cpow : w ^ (-(1 / 2 : ℂ)) =
      ((R ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(α / 2 : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne]
    have hlog : Complex.log w = ((Real.log R : ℝ) : ℂ) + (α : ℂ) * I := by
      apply Complex.ext
      · rw [Complex.log_re]; simp [R]
      · rw [Complex.log_im]; simp [α]
    rw [hlog]
    have hR_exp : ((R ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = Complex.exp (((Real.log R * -(1 / 2 : ℝ) : ℝ) : ℂ)) := by
      rw [Real.rpow_def_of_pos hR, Complex.ofReal_exp]
    rw [hR_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hlead_int :
      ∫ τ in Ioi (0 : ℝ), Complex.exp (-((R * τ : ℝ) : ℂ)) *
        (u * (((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ)))) =
      ((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * w ^ (-(1 / 2 : ℂ)) := by
    have hcongr : ∫ τ in Ioi (0 : ℝ), Complex.exp (-((R * τ : ℝ) : ℂ)) *
          (u * (((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ)))) =
        (((Real.sqrt (8 / 3) : ℝ) : ℂ) * Complex.exp (-(α / 2 : ℝ) * I)) *
          ∫ τ in Ioi (0 : ℝ), ((Real.exp (-R * τ) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      have hτ0 : 0 < τ := mem_Ioi.mp hτ
      have h1 := hu_cpow τ hτ0
      have hexp_r : Complex.exp (-((R * τ : ℝ) : ℂ)) = ((Real.exp (-R * τ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp_r]
      calc ((Real.exp (-R * τ) : ℝ) : ℂ) *
            (u * (((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ))))
          = ((Real.exp (-R * τ) : ℝ) : ℂ) * ((Real.sqrt (8 / 3) : ℝ) : ℂ) *
              (u * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by ring
        _ = ((Real.exp (-R * τ) : ℝ) : ℂ) * ((Real.sqrt (8 / 3) : ℝ) : ℂ) *
              (Complex.exp (-(α / 2 : ℝ) * I) * (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by rw [h1]
        _ = _ := by push_cast; ring
    rw [hcongr]
    have hreal : ∫ τ in Ioi (0 : ℝ), ((Real.exp (-R * τ) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt (Real.pi / R) : ℝ) : ℂ) := by
      change ∫ τ in Ioi (0 : ℝ), Complex.ofRealCLM (Real.exp (-R * τ) * τ ^ (-(1 / 2 : ℝ))) = _
      rw [Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_mul_rpow_neg_half hR),
        integral_exp_mul_rpow_neg_half hR]
      rfl
    rw [hreal, hw_cpow]
    have hsq : Real.sqrt (8 / 3) * Real.sqrt (Real.pi / R) =
        Real.sqrt (8 * Real.pi / 3) * R ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hR.le, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le,
        ← div_eq_mul_inv, ← mul_div_assoc, ← Real.sqrt_mul (by norm_num)]
      congr 2; ring
    calc (((Real.sqrt (8 / 3) : ℝ) : ℂ) * Complex.exp (-(α / 2 : ℝ) * I)) *
          ((Real.sqrt (Real.pi / R) : ℝ) : ℂ)
        = (((Real.sqrt (8 / 3) * Real.sqrt (Real.pi / R) : ℝ) : ℂ)) *
            Complex.exp (-(α / 2 : ℝ) * I) := by push_cast; ring
      _ = (((Real.sqrt (8 * Real.pi / 3) * R ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            Complex.exp (-(α / 2 : ℝ) * I) := by rw [hsq]
      _ = _ := by push_cast; ring
  have hint1 : IntegrableOn
      (fun τ : ℝ => Complex.exp (-((R * τ : ℝ) : ℂ)) * (u * BC (u * (τ : ℂ)))) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun τ : ℝ => Real.exp (-R * τ) * (480 * τ ^ (-(1 / 2 : ℝ)))) (Ioi 0) volume := by
      simpa [mul_assoc, mul_left_comm] using (integrableOn_exp_mul_rpow_neg_half hR).const_mul 480
    have hcont : ContinuousOn
        (fun τ : ℝ => Complex.exp (-((R * τ : ℝ) : ℂ)) * (u * BC (u * (τ : ℂ)))) (Ioi 0) := by
      intro τ hτ
      have hτ0 : 0 < τ := mem_Ioi.mp hτ
      have hq : u * (τ : ℂ) ∈ Q4_bar :=
        ⟨by simp; exact mul_nonneg hu_re hτ0.le,
         by simp; exact mul_nonpos_of_nonpos_of_nonneg hu_im hτ0.le⟩
      have hU : u * (τ : ℂ) ∈ U_Q4 :=
        Q4_bar_sub_zero_subset_U_Q4 hq (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hτ0.ne'))
      have hlin : ContinuousAt (fun x : ℝ => u * (x : ℂ)) τ := by fun_prop
      have hBC_c : ContinuousAt (fun x : ℝ => BC (u * (x : ℂ))) τ :=
        (differentiableAt_BC hU).continuousAt.comp (f := fun x : ℝ => u * (x : ℂ)) hlin
      exact ((by fun_prop : ContinuousAt (fun x : ℝ => Complex.exp (-((R * x : ℝ) : ℂ))) τ).mul
        (continuousAt_const.mul hBC_c)).continuousWithinAt
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    have hq : u * (τ : ℂ) ∈ Q4_bar :=
      ⟨by simp; exact mul_nonneg hu_re hτ0.le,
       by simp; exact mul_nonpos_of_nonpos_of_nonneg hu_im hτ0.le⟩
    have hne : u * (τ : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hτ0.ne')
    have hnorm : ‖u * (τ : ℂ)‖ = τ := by
      rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]
    rw [norm_mul, norm_mul, hu_norm, one_mul, Complex.norm_exp]
    have hre : (-((R * τ : ℝ) : ℂ)).re = -R * τ := by simp
    rw [hre, Real.rpow_neg hτ0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h := norm_BC_le_inv_sqrt hq hne; rwa [hnorm] at h
  have hint2 : IntegrableOn
      (fun τ : ℝ => Complex.exp (-((R * τ : ℝ) : ℂ)) *
        (u * (((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ))))) (Ioi 0) volume := by
    have h1 := Complex.ofRealCLM.integrable_comp (integrableOn_exp_mul_rpow_neg_half hR)
    have h2 := h1.const_mul (((Real.sqrt (8 / 3) : ℝ) : ℂ) * Complex.exp (-(α / 2 : ℝ) * I))
    refine h2.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    have hc := hu_cpow τ hτ0
    have hexp_r : Complex.exp (-((R * τ : ℝ) : ℂ)) = ((Real.exp (-R * τ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    dsimp only [Complex.ofRealCLM_apply]
    rw [hexp_r]
    calc (((Real.sqrt (8 / 3) : ℝ) : ℂ) * Complex.exp (-(α / 2 : ℝ) * I)) *
          ((Real.exp (-R * τ) * τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        = ((Real.exp (-R * τ) : ℝ) : ℂ) * ((Real.sqrt (8 / 3) : ℝ) : ℂ) *
            (Complex.exp (-(α / 2 : ℝ) * I) * (((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by push_cast; ring
      _ = ((Real.exp (-R * τ) : ℝ) : ℂ) * ((Real.sqrt (8 / 3) : ℝ) : ℂ) *
            (u * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ))) := by rw [hc]
      _ = _ := by ring
  rw [hrot', ← hlead_int, ← integral_sub hint1 hint2]
  have hdiff_int : IntegrableOn
      (fun τ : ℝ => Complex.exp (-((R * τ : ℝ) : ℂ)) *
        (u * (BC (u * (τ : ℂ)) - ((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ)))))
      (Ioi 0) volume :=
    (hint1.sub hint2).congr (by filter_upwards with τ; dsimp; ring)
  have hsub_eq : (∫ τ in Ioi (0 : ℝ),
      (Complex.exp (-((R * τ : ℝ) : ℂ)) * (u * BC (u * (τ : ℂ))) -
       Complex.exp (-((R * τ : ℝ) : ℂ)) *
        (u * (((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ)))))) =
    ∫ τ in Ioi (0 : ℝ), Complex.exp (-((R * τ : ℝ) : ℂ)) *
      (u * (BC (u * (τ : ℂ)) - ((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ)))) :=
    setIntegral_congr_fun measurableSet_Ioi fun τ _ => by ring
  rw [hsub_eq]
  calc ‖∫ τ in Ioi (0 : ℝ), Complex.exp (-((R * τ : ℝ) : ℂ)) *
          (u * (BC (u * (τ : ℂ)) - ((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ))))‖
      ≤ ∫ τ in Ioi (0 : ℝ), ‖Complex.exp (-((R * τ : ℝ) : ℂ)) *
          (u * (BC (u * (τ : ℂ)) - ((Real.sqrt (8 / 3) : ℝ) : ℂ) * (u * (τ : ℂ)) ^ (-(1 / 2 : ℂ))))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Ioi (0 : ℝ), 5000 * (Real.exp (-R * τ) * Real.sqrt τ) := by
        refine setIntegral_mono_on hdiff_int.norm ((integrableOn_exp_mul_sqrt hR).const_mul 5000)
          measurableSet_Ioi fun τ hτ => ?_
        have hτ0 : 0 < τ := mem_Ioi.mp hτ
        have hq : u * (τ : ℂ) ∈ Q4_bar :=
          ⟨by simp; exact mul_nonneg hu_re hτ0.le,
           by simp; exact mul_nonpos_of_nonpos_of_nonneg hu_im hτ0.le⟩
        have hne : u * (τ : ℂ) ≠ 0 :=
          mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hτ0.ne')
        have hnorm : ‖u * (τ : ℂ)‖ = τ := by
          rw [norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ0]
        rw [norm_mul, norm_mul, hu_norm, one_mul, Complex.norm_exp]
        have hre : (-((R * τ : ℝ) : ℂ)).re = -R * τ := by simp
        rw [hre]
        have hbd := norm_BC_sub_asymp_le hq hne
        rw [hnorm] at hbd
        have := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (-R * τ)).le
        linarith
    _ = 5000 * ∫ τ in Ioi (0 : ℝ), Real.exp (-R * τ) * Real.sqrt τ := integral_const_mul _ _
    _ = 5000 * (Real.sqrt Real.pi / (2 * R ^ (3 / 2 : ℝ))) := by rw [integral_exp_mul_sqrt hR]
    _ = C2_const / R ^ (3 / 2 : ℝ) := by unfold C2_const; ring

lemma norm_exp_mul_phiZ_sub_asymp_le {t : ℂ} (ht : 0 ≤ t.re) (hne : t ≠ 0) :
    ‖Complex.exp t * phiZ t - ((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * t ^ (-(1 / 2 : ℂ))‖ ≤
      C2_const / ‖t‖ ^ (3 / 2 : ℝ) := by
  by_cases him : 0 ≤ t.im
  · exact norm_exp_mul_phiZ_sub_asymp_le_Q1 ht him hne
  · push_neg at him
    have hconj_re : 0 ≤ (conj t).re := by simpa using ht
    have hconj_im : 0 ≤ (conj t).im := by simp; linarith
    have hconj_ne : conj t ≠ 0 := by simpa using hne
    have h1 := norm_exp_mul_phiZ_sub_asymp_le_Q1 hconj_re hconj_im hconj_ne
    have ht_slit : t ∈ slitPlane := Or.inr him.ne
    have hcp_conj : (conj t) ^ (-(1 / 2 : ℂ)) = conj (t ^ (-(1 / 2 : ℂ))) := by
      simpa using cpow_conj ht_slit (-(1 / 2 : ℝ))
    have heq : Complex.exp (conj t) * phiZ (conj t) -
        ((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * (conj t) ^ (-(1 / 2 : ℂ)) =
        conj (Complex.exp t * phiZ t -
          ((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * t ^ (-(1 / 2 : ℂ))) := by
      rw [Complex.exp_conj, phiZ_conj, hcp_conj]
      simp [map_sub, map_mul, Complex.conj_ofReal]
    rw [heq, Complex.norm_conj, Complex.norm_conj] at h1
    exact h1

-- ============================================================================
-- Section 4: Imaginary-Axis Laplace Representation W, Phi, Psi, and phiZUpper
-- ============================================================================

noncomputable def W (τ : ℝ) : ℂ :=
  -I * BC (-(τ : ℂ) * I)

noncomputable def Phi (τ : ℝ) : ℂ :=
  PC (-(τ : ℂ) * I)

noncomputable def Psi (y : ℝ) : ℂ :=
  Complex.exp ((y : ℂ) * I) * phiZ ((y : ℂ) * I)

noncomputable def phiZUpper (t : ℂ) : ℂ :=
  Complex.exp (-t) * ∫ τ in Ioi (0 : ℝ), Complex.exp (I * t * (τ : ℂ)) * W τ

lemma neg_I_mul_mem_U_Q4 {τ : ℝ} (hτ : 0 < τ) : (-(τ : ℂ) * I) ∈ U_Q4 := by
  refine Q4_bar_sub_zero_subset_U_Q4 ⟨by simp, by simp; linarith⟩ ?_
  intro h; have := congr_arg Complex.im h; simp at this; linarith

lemma norm_W_le_inv_sqrt {τ : ℝ} (hτ : 0 < τ) : ‖W τ‖ ≤ 480 / Real.sqrt τ := by
  unfold W
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hq : (-(τ : ℂ) * I) ∈ Q4_bar := ⟨by simp, by simp; linarith⟩
  have hne : -(τ : ℂ) * I ≠ 0 := by intro h; have := congr_arg Complex.im h; simp at this; linarith
  have hnorm : ‖-(τ : ℂ) * I‖ = τ := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have h := norm_BC_le_inv_sqrt hq hne
  rwa [hnorm] at h

lemma norm_W_le_large {τ : ℝ} (hτ : 0 < τ) : ‖W τ‖ ≤ 480 / τ ^ 3 := by
  unfold W
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hq : (-(τ : ℂ) * I) ∈ Q4_bar := ⟨by simp, by simp; linarith⟩
  have hne : -(τ : ℂ) * I ≠ 0 := by intro h; have := congr_arg Complex.im h; simp at this; linarith
  have hnorm : ‖-(τ : ℂ) * I‖ = τ := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
  have h := norm_BC_le_large hq hne
  rwa [hnorm] at h

lemma continuousOn_W : ContinuousOn W (Ioi 0) := by
  intro τ hτ
  have hU := neg_I_mul_mem_U_Q4 (mem_Ioi.mp hτ)
  have hlin : ContinuousAt (fun x : ℝ => -(x : ℂ) * I) τ := by fun_prop
  have hBC := (differentiableAt_BC hU).continuousAt.comp (f := fun x : ℝ => -(x : ℂ) * I) hlin
  exact (continuousAt_const.mul hBC).continuousWithinAt

lemma integrableOn_W : IntegrableOn W (Ioi 0) volume := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun τ : ℝ => 480 / Real.sqrt τ) (Ioc 0 1) volume := by
      have hi : IntervalIntegrable (fun τ : ℝ => 480 * τ ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul 480
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
      refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.rpow_neg hτ.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    refine hdom.mono' ((continuousOn_W.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact norm_W_le_inv_sqrt hτ.1
  · have hdom : IntegrableOn (fun τ : ℝ => 480 / τ ^ 3) (Ioi 1) volume := by
      have hi : IntegrableOn (fun τ : ℝ => τ ^ (-(3 : ℝ))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      refine (hi.const_mul 480).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 < τ := lt_trans zero_lt_one (mem_Ioi.mp hτ)
      rw [Real.rpow_neg hτ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    refine hdom.mono'
      ((continuousOn_W.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    exact norm_W_le_large (lt_trans zero_lt_one (mem_Ioi.mp hτ))

lemma hasDerivAt_Phi {τ : ℝ} (hτ : 0 < τ) : HasDerivAt Phi (-W τ) τ := by
  have hU := neg_I_mul_mem_U_Q4 hτ
  have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * I) (-I) τ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).neg).mul_const I
  have h2 := hasDerivAt_comp_real_complex (g := PC) (h := fun x : ℝ => -(x : ℂ) * I)
    (hasDerivAt_PC hU) h1
  convert h2 using 1
  unfold W; ring

lemma tendsto_Phi_atZero : Tendsto Phi (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hζ : Tendsto (fun τ : ℝ => zetaC (1 + -(τ : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 3) := by
    have hmem : (9 : ℂ) ∈ slitPlane := Or.inl (by norm_num)
    have hval : (9 : ℂ) ^ (1 / 2 : ℂ) = 3 := by
      rw [show (9 : ℂ) = ((9 : ℝ) : ℂ) by norm_num, cpow_half_ofReal_pos (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    rw [← hval]
    have hlin : Tendsto (fun τ : ℝ => (1 + -(τ : ℂ) * I) ^ 2 + 8) (𝓝[>] (0 : ℝ)) (𝓝 9) := by
      have hc : ContinuousAt (fun τ : ℝ => (1 + -(τ : ℂ) * I) ^ 2 + 8) 0 := by fun_prop
      convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) using 2; norm_num
    exact (continuousAt_cpow_const_of_slitPlane hmem (1 / 2 : ℂ)).tendsto.comp hlin
  have hv : Tendsto (fun τ : ℝ => vC (1 + -(τ : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 4) := by
    have hlin : Tendsto (fun τ : ℝ => 1 + -(τ : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousAt (fun τ : ℝ => 1 + -(τ : ℂ) * I) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [vC, (by norm_num : (1 : ℂ) + 3 = 4)] using hlin.add hζ
  have hS : Tendsto (fun τ : ℝ => SC (1 + -(τ : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnorm : Tendsto (fun τ : ℝ => ‖SC (1 + -(τ : ℂ) * I)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ => Real.sqrt ‖vC (1 + -(τ : ℂ) * I) - 4‖ *
          Real.sqrt ‖vC (1 + -(τ : ℂ) * I) + 4‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have ha : Tendsto (fun τ : ℝ => Real.sqrt ‖vC (1 + -(τ : ℂ) * I) - 4‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using Real.continuous_sqrt.continuousAt.tendsto.comp
            ((hv.sub (tendsto_const_nhds (x := (4 : ℂ)))).norm)
        have hb : Tendsto (fun τ : ℝ => Real.sqrt ‖vC (1 + -(τ : ℂ) * I) + 4‖) (𝓝[>] (0 : ℝ))
            (𝓝 (Real.sqrt ‖(8 : ℂ)‖)) := by
          simpa [show (4 : ℂ) + 4 = 8 by norm_num] using
            Real.continuous_sqrt.continuousAt.tendsto.comp
              ((hv.add (tendsto_const_nhds (x := (4 : ℂ)))).norm)
        simpa using ha.mul hb
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hU := neg_I_mul_mem_U_Q4 (mem_Ioi.mp hτ)
      unfold SC
      rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        norm_cpow_ofReal (slitPlane_ne_zero hU.2.1) (1 / 2),
        norm_cpow_ofReal (slitPlane_ne_zero hU.2.2.1) (1 / 2),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hden : Tendsto (fun τ : ℝ => 4 * (1 + -(τ : ℂ) * I) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 4) := by
    have hc : ContinuousAt (fun τ : ℝ => 4 * (1 + -(τ : ℂ) * I) ^ 2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hdiv := (hv.mul hS).div hden (by norm_num)
  have hsub := (tendsto_const_nhds (x := (1 : ℂ))).sub hdiv
  have hlim : Tendsto (fun x : ℝ => 1 - vC (1 + -(x : ℂ) * I) * SC (1 + -(x : ℂ) * I) /
      (4 * (1 + -(x : ℂ) * I) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    convert hsub using 2; norm_num
  exact hlim

private lemma tendsto_z_div_neg_I :
    Tendsto (fun τ : ℝ => (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun τ : ℝ => ((τ : ℂ))⁻¹) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr
      fun τ => by simp
  have h1 : Tendsto (fun τ : ℝ => (1 : ℂ) + I * ((τ : ℂ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add ((tendsto_const_nhds (x := I)).mul hinv)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  field_simp [hτC, Complex.I_ne_zero]
  linear_combination Complex.I_sq

private lemma tendsto_zetaC_div_neg_I :
    Tendsto (fun τ : ℝ => zetaC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) atTop (𝓝 1) := by
  have hinv2 : Tendsto (fun τ : ℝ => (8 : ℂ) / ((τ : ℂ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => (8 / τ ^ 2 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (8 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun τ => ?_
    dsimp only [Function.comp_apply]; push_cast; rfl
  have hsq_lim : Tendsto (fun τ : ℝ =>
      ((1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 - (8 : ℂ) / ((τ : ℂ) ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_z_div_neg_I.pow 2).sub hinv2
  have hroot_lim : Tendsto (fun τ : ℝ =>
      (((1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 - (8 : ℂ) / ((τ : ℂ) ^ 2)) ^ (1 / 2 : ℂ))
      atTop (𝓝 1) := by
    simpa using (continuousAt_cpow_const_of_slitPlane (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))
      (1 / 2 : ℂ)).tendsto.comp hsq_lim
  have hre_ev : ∀ᶠ τ : ℝ in atTop,
      0 < (((1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 - (8 : ℂ) / ((τ : ℂ) ^ 2)).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hsq_lim).eventually
      (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))
  refine hroot_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hre_ev] with τ hτ0 hw_re
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0.ne'
  have hU := neg_I_mul_mem_U_Q4 hτ0
  have hb := Q4_bar_signs (s := -(τ : ℂ) * I) ⟨by simp, by simp; linarith⟩
  have hζ_im : (zetaC (1 + -(τ : ℂ) * I)).im < 0 :=
    hb.2.2.2.2.2.2.2.2.1 (by simp; linarith)
  have hw_eq : (zetaC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 =
      ((1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 - (8 : ℂ) / ((τ : ℂ) ^ 2) := by
    rw [div_pow, zetaC_sq hU.1]
    have hI2 : (-(τ : ℂ) * I) ^ 2 = -((τ : ℂ) ^ 2) := by
      linear_combination (τ : ℂ) ^ 2 * Complex.I_sq
    rw [div_pow, hI2]
    field_simp [hτC]; ring
  have hLHS_re : 0 < (zetaC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)).re := by
    have h1 : zetaC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I) =
        I * zetaC (1 + -(τ : ℂ) * I) / (τ : ℂ) := by
      rw [div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hτC) Complex.I_ne_zero) hτC]
      linear_combination zetaC (1 + -(τ : ℂ) * I) * (τ : ℂ) * Complex.I_sq
    rw [h1, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub]
    exact div_pos (by linarith) hτ0
  exact (eq_of_sq_eq_of_re_pos (hw_eq.trans (cpow_half_sq (slitPlane_ne_zero (Or.inl hw_re))).symm)
    hLHS_re (cpow_half_re_pos_of_mem_slitPlane (Or.inl hw_re))).symm

private lemma SC_im_neg_on_neg_I {τ : ℝ} (hτ0 : 0 < τ) :
    (SC (1 + -(τ : ℂ) * I)).im < 0 := by
  have hU := neg_I_mul_mem_U_Q4 hτ0
  have hb := Q4_bar_signs (s := -(τ : ℂ) * I) ⟨by simp, by simp; linarith⟩
  have hv_im : (vC (1 + -(τ : ℂ) * I)).im < 0 :=
    hb.2.2.2.2.2.2.2.2.2.2.2.1 (by simp; linarith)
  set a := (vC (1 + -(τ : ℂ) * I) - 4) ^ (1 / 2 : ℂ)
  set b := (vC (1 + -(τ : ℂ) * I) + 4) ^ (1 / 2 : ℂ)
  have ha_re : 0 < a.re := cpow_half_re_pos_of_mem_slitPlane hU.2.1
  have hb_re : 0 < b.re := cpow_half_re_pos_of_mem_slitPlane hU.2.2.1
  have ha_im : a.im < 0 := by
    have him := (sq_re_im_norm (cpow_half_sq (slitPlane_ne_zero hU.2.1))).2
    have hsub_im : (vC (1 + -(τ : ℂ) * I) - 4).im < 0 := by
      simp only [Complex.sub_im, Complex.im_ofNat, sub_zero]; exact hv_im
    nlinarith
  have hb_im : b.im < 0 := by
    have him := (sq_re_im_norm (cpow_half_sq (slitPlane_ne_zero hU.2.2.1))).2
    have hadd_im : (vC (1 + -(τ : ℂ) * I) + 4).im < 0 := by
      simp only [Complex.add_im, Complex.im_ofNat, add_zero]; exact hv_im
    nlinarith
  change (a * b).im < 0
  rw [Complex.mul_im]; nlinarith

private lemma tendsto_SC_div_neg_I :
    Tendsto (fun τ : ℝ => SC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) atTop (𝓝 2) := by
  have hv_lim : Tendsto (fun τ : ℝ => vC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) atTop (𝓝 2) := by
    have h := tendsto_z_div_neg_I.add tendsto_zetaC_div_neg_I
    rw [show (1 : ℂ) + 1 = 2 by norm_num] at h
    refine h.congr fun τ => by unfold vC; rw [← add_div]
  have hinv2 : Tendsto (fun τ : ℝ => (16 : ℂ) / ((τ : ℂ) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => (16 / τ ^ 2 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (16 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun τ => ?_
    dsimp only [Function.comp_apply]; push_cast; rfl
  have hsq_lim : Tendsto (fun τ : ℝ =>
      (vC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 + (16 : ℂ) / ((τ : ℂ) ^ 2)) atTop (𝓝 4) := by
    rw [show (4 : ℂ) = 2 ^ 2 + 0 by norm_num]
    exact (hv_lim.pow 2).add hinv2
  have h4 : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    have h1 := cpow_half_ofReal_pos (x := (4 : ℝ)) (by norm_num)
    have h2 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2] at h1
    simpa using h1
  have hroot_lim : Tendsto (fun τ : ℝ =>
      ((vC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 + (16 : ℂ) / ((τ : ℂ) ^ 2)) ^ (1 / 2 : ℂ))
      atTop (𝓝 2) := by
    have hcomp := (continuousAt_cpow_const_of_slitPlane
      (Or.inl (by norm_num : (0 : ℝ) < (4 : ℂ).re)) (1 / 2 : ℂ)).tendsto.comp hsq_lim
    rw [h4] at hcomp
    exact hcomp
  have hre_ev : ∀ᶠ τ : ℝ in atTop,
      0 < ((vC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 + (16 : ℂ) / ((τ : ℂ) ^ 2)).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hsq_lim).eventually
      (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < (4 : ℂ).re))
  refine hroot_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hre_ev] with τ hτ0 hw_re
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0.ne'
  have hU := neg_I_mul_mem_U_Q4 hτ0
  have hS_im : (SC (1 + -(τ : ℂ) * I)).im < 0 := SC_im_neg_on_neg_I hτ0
  have hLHS_re : 0 < (SC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)).re := by
    have h1 : SC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I) =
        I * SC (1 + -(τ : ℂ) * I) / (τ : ℂ) := by
      rw [div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hτC) Complex.I_ne_zero) hτC]
      linear_combination SC (1 + -(τ : ℂ) * I) * (τ : ℂ) * Complex.I_sq
    rw [h1, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub]
    exact div_pos (by linarith) hτ0
  have hw_eq : (SC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 =
      (vC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2 + (16 : ℂ) / ((τ : ℂ) ^ 2) := by
    rw [div_pow, div_pow, SC_sq hU.2.1 hU.2.2.1]
    have hI2 : (-(τ : ℂ) * I) ^ 2 = -((τ : ℂ) ^ 2) := by
      linear_combination (τ : ℂ) ^ 2 * Complex.I_sq
    rw [hI2]
    field_simp [hτC]; ring
  exact (eq_of_sq_eq_of_re_pos (hw_eq.trans (cpow_half_sq (slitPlane_ne_zero (Or.inl hw_re))).symm)
    hLHS_re (cpow_half_re_pos_of_mem_slitPlane (Or.inl hw_re))).symm

lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 0) := by
  have hv_lim : Tendsto (fun τ : ℝ => vC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) atTop (𝓝 2) := by
    have h := tendsto_z_div_neg_I.add tendsto_zetaC_div_neg_I
    rw [show (1 : ℂ) + 1 = 2 by norm_num] at h
    refine h.congr fun τ => by unfold vC; rw [← add_div]
  have hlim : Tendsto (fun τ : ℝ =>
      1 - (vC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) * (SC (1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) /
        (4 * ((1 + -(τ : ℂ) * I) / (-(τ : ℂ) * I)) ^ 2)) atTop (𝓝 0) := by
    have h1 := (hv_lim.mul tendsto_SC_div_neg_I).div
      ((tendsto_const_nhds (x := (4 : ℂ))).mul (tendsto_z_div_neg_I.pow 2)) (by norm_num)
    have h2 := (tendsto_const_nhds (x := (1 : ℂ))).sub h1
    rw [show (0 : ℂ) = 1 - 2 * 2 / (4 * 1 ^ 2) by norm_num]
    exact h2
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hz0 : 1 + -(τ : ℂ) * I ≠ 0 := (neg_I_mul_mem_U_Q4 hτ).2.2.2.1
  unfold Phi PC
  field_simp [hτC, Complex.I_ne_zero, hz0]

lemma Phi_eq_integral_Ioi_W {τ : ℝ} (hτ : 0 < τ) :
    Phi τ = ∫ σ in Ioi τ, W σ := by
  have himg : (fun u : ℝ => τ + u) '' Ioi 0 = Ioi τ := by
    ext σ; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; linarith
    · intro hσ; exact ⟨σ - τ, by linarith, by ring⟩
  have hshift : ∫ σ in Ioi τ, W σ = ∫ u in Ioi (0 : ℝ), W (τ + u) := by
    have hd_shift : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => τ + x) 1 (Ioi 0) u :=
      fun u _ => ((hasDerivAt_id u).const_add τ).hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hd_shift (add_right_injective τ).injOn]
    simp
  rw [hshift]
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -Phi (τ + x)) (W (τ + u)) u := by
    intro u hu
    have h2 : HasDerivAt (fun x : ℝ => Phi (τ + x)) (-W (τ + u)) u :=
      (hasDerivAt_Phi (τ := τ + u) (by linarith [mem_Ioi.mp hu])).comp_const_add τ u
    simpa using h2.neg
  have hcont : ContinuousOn (fun u : ℝ => W (τ + u)) (Ioi 0) :=
    continuousOn_W.comp (continuousOn_const.add continuousOn_id) fun u hu => by
      simp only [mem_Ioi] at hu ⊢; linarith
  have hint : IntegrableOn (fun u : ℝ => W (τ + u)) (Ioi 0) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine (integrableOn_const (C := 480 / τ ^ 3) (hs := measure_Ioc_lt_top.ne)).mono'
        ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h1 := norm_W_le_large (τ := τ + u) (by linarith [hu.1])
      calc ‖W (τ + u)‖ ≤ 480 / (τ + u) ^ 3 := h1
        _ ≤ 480 / τ ^ 3 := by
          gcongr; linarith [hu.1]
    · have hint1 : IntegrableOn (fun u : ℝ => (480 : ℝ) * u ^ (-3 : ℝ)) (Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul 480
      refine hint1.mono' ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu
      have h1 := norm_W_le_large (τ := τ + u) (by linarith)
      calc ‖W (τ + u)‖ ≤ 480 / (τ + u) ^ 3 := h1
        _ ≤ 480 / u ^ 3 := by gcongr; linarith
        _ = 480 * u ^ (-3 : ℝ) := by
          rw [Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            div_eq_mul_inv]
  have h0 : Tendsto (fun u : ℝ => -Phi (τ + u)) (𝓝[>] (0 : ℝ)) (𝓝 (-Phi τ)) := by
    have h1 : ContinuousAt Phi (τ + 0) := by
      rw [add_zero]; exact (hasDerivAt_Phi hτ).continuousAt
    have hlin : ContinuousAt (fun u : ℝ => τ + u) 0 := continuousAt_const.add continuousAt_id
    have hcontP : ContinuousAt (fun u : ℝ => -Phi (τ + u)) 0 := (h1.comp hlin).neg
    have hlim0 := hcontP.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [add_zero] using hlim0
  have hinf : Tendsto (fun u : ℝ => -Phi (τ + u)) atTop (𝓝 0) := by
    simpa using (tendsto_Phi_atTop.comp (tendsto_atTop_add_const_left atTop τ tendsto_id)).neg
  have h := integral_Ioi_zero_of_hasDerivAt_of_tendsto hd hcont hint h0 hinf
  simpa using h.symm

lemma integral_W_eq_one : ∫ τ in Ioi (0 : ℝ), W τ = 1 := by
  have hd : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (fun x => -Phi x) (W τ) τ := fun τ hτ => by
    simpa using (hasDerivAt_Phi (mem_Ioi.mp hτ)).neg
  have h := integral_Ioi_zero_of_hasDerivAt_of_tendsto hd continuousOn_W integrableOn_W
    tendsto_Phi_atZero.neg (by simpa using tendsto_Phi_atTop.neg)
  simpa using h

-- Lemma 4(4): Laplace representation on imaginary axis and holomorphic continuation to {Im t > 0}!
lemma Psi_eq_laplace_W {y : ℝ} (hy : 0 ≤ y) :
    Psi y = ∫ τ in Ioi (0 : ℝ), Complex.exp (-((y * τ : ℝ) : ℂ)) * W τ := by
  unfold Psi
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [phiZ_zero, integral_W_eq_one]
  · have hrot := contour_rotate_Q4 (t := (y : ℂ) * I) (by simp) (by simp [hy])
      (by positivity : 0 ≤ Real.pi / 2) le_rfl
    have hexp_neg_half_pi : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * I) = -I := by
      rw [← Complex.ofReal_neg, Complex.exp_mul_I]
      simp
    rw [hrot]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [hexp_neg_half_pi]
    have h1 : -((y : ℂ) * I) * (-I * (τ : ℂ)) = -((y * τ : ℝ) : ℂ) := by
      push_cast; linear_combination (y : ℂ) * (τ : ℂ) * Complex.I_sq
    rw [h1]
    unfold W
    rw [show -I * (τ : ℂ) = -(τ : ℂ) * I by ring]

lemma phiZ_eq_phiZUpper {t : ℂ} (ht_re : 0 ≤ t.re) (ht_im : 0 ≤ t.im) :
    phiZ t = phiZUpper t := by
  have hrot := contour_rotate_Q4 ht_re ht_im (by positivity : 0 ≤ Real.pi / 2) le_rfl
  have hexp_neg_half_pi : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * I) = -I := by
    rw [← Complex.ofReal_neg, Complex.exp_mul_I]
    simp
  unfold phiZUpper
  have h1 : Complex.exp t * phiZ t = ∫ τ in Ioi (0 : ℝ), Complex.exp (I * t * (τ : ℂ)) * W τ := by
    rw [hrot]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [hexp_neg_half_pi]
    have ha : -t * (-I * (τ : ℂ)) = I * t * (τ : ℂ) := by ring
    rw [ha]; unfold W; rw [show -I * (τ : ℂ) = -(τ : ℂ) * I by ring]
  calc phiZ t = Complex.exp (-t) * (Complex.exp t * phiZ t) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (-t) * ∫ τ in Ioi (0 : ℝ), Complex.exp (I * t * (τ : ℂ)) * W τ := by rw [h1]

lemma integrableOn_tau_mul_norm_W : IntegrableOn (fun τ : ℝ => τ * ‖W τ‖) (Ioi 0) volume := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (480 : ℝ))).mono' ?_ ?_
    · exact (continuousOn_id.mul (continuousOn_W.norm.mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hτ.1.le (norm_nonneg _))]
      have h1 := norm_W_le_inv_sqrt hτ.1
      have h2 : τ * (480 / Real.sqrt τ) = 480 * Real.sqrt τ := by
        calc τ * (480 / Real.sqrt τ) = 480 * (Real.sqrt τ * Real.sqrt τ / Real.sqrt τ) := by
              rw [Real.mul_self_sqrt hτ.1.le]; ring
          _ = 480 * Real.sqrt τ := by rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hτ.1).ne']
      have hsq1 : Real.sqrt τ ≤ 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt hτ.2
      calc τ * ‖W τ‖ ≤ τ * (480 / Real.sqrt τ) := mul_le_mul_of_nonneg_left h1 hτ.1.le
        _ = 480 * Real.sqrt τ := h2
        _ ≤ 480 := by linarith
  · have hdom : IntegrableOn (fun τ : ℝ => 480 / τ ^ 2) (Ioi 1) volume := by
      have hi : IntegrableOn (fun τ : ℝ => τ ^ (-(2 : ℝ))) (Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      refine (hi.const_mul 480).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτ0 : 0 < τ := lt_trans zero_lt_one (mem_Ioi.mp hτ)
      rw [Real.rpow_neg hτ0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    refine hdom.mono'
      ((continuousOn_id.mul (continuousOn_W.norm.mono (Set.Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := lt_trans zero_lt_one (mem_Ioi.mp hτ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hτ0.le (norm_nonneg _))]
    calc τ * ‖W τ‖ ≤ τ * (480 / τ ^ 3) := mul_le_mul_of_nonneg_left (norm_W_le_large hτ0) hτ0.le
      _ = 480 / τ ^ 2 := by field_simp [hτ0.ne']

lemma differentiableOn_phiZUpper : DifferentiableOn ℂ phiZUpper {t : ℂ | 0 < t.im} := by
  intro t₀ ht₀
  have ht₀' : 0 < t₀.im := mem_setOf.mp ht₀
  have hW_meas : AEStronglyMeasurable W (volume.restrict (Ioi 0)) :=
    continuousOn_W.aestronglyMeasurable measurableSet_Ioi
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable
      (fun τ : ℝ => Complex.exp (I * t * (τ : ℂ)) * W τ) (volume.restrict (Ioi 0)) := fun t =>
    ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hW_meas
  have hF_int : IntegrableOn
      (fun τ : ℝ => Complex.exp (I * t₀ * (τ : ℂ)) * W τ) (Ioi 0) volume := by
    refine integrableOn_W.norm.mono' (hF_meas t₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [norm_mul, Complex.norm_exp]
    have hre : (I * t₀ * (τ : ℂ)).re = -t₀.im * τ := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ]))
  have hF'_meas : AEStronglyMeasurable
      (fun τ : ℝ => (I * (τ : ℂ)) * Complex.exp (I * t₀ * (τ : ℂ)) * W τ) (volume.restrict (Ioi 0)) := by
    have hc : Continuous (fun τ : ℝ => (I * (τ : ℂ)) * Complex.exp (I * t₀ * (τ : ℂ))) := by fun_prop
    exact hc.aestronglyMeasurable.mul hW_meas
  have hhd : HasDerivAt (fun t : ℂ => ∫ τ in Ioi (0 : ℝ), Complex.exp (I * t * (τ : ℂ)) * W τ)
      (∫ τ in Ioi (0 : ℝ), (I * (τ : ℂ)) * Complex.exp (I * t₀ * (τ : ℂ)) * W τ) t₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := t₀.im / 2)
      (F := fun t τ => Complex.exp (I * t * (τ : ℂ)) * W τ)
      (F' := fun t τ => (I * (τ : ℂ)) * Complex.exp (I * t * (τ : ℂ)) * W τ)
      (bound := fun τ => τ * ‖W τ‖)
      (half_pos ht₀') (Eventually.of_forall hF_meas) hF_int hF'_meas ?_
      integrableOn_tau_mul_norm_W ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ t ht
      have htim : 0 < t.im := by
        have hd : ‖t - t₀‖ < t₀.im / 2 := Metric.mem_ball.mp ht
        have h1 : |t.im - t₀.im| ≤ ‖t - t₀‖ := by simpa using Complex.abs_im_le_norm (t - t₀)
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 hd)).1]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (mem_Ioi.mp hτ), Complex.norm_exp]
      have hre : (I * t * (τ : ℂ)).re = -t.im * τ := by simp [Complex.mul_re]
      rw [hre]
      have hexp : Real.exp (-t.im * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
      have hτ0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
      calc τ * Real.exp (-t.im * τ) * ‖W τ‖ ≤ τ * 1 * ‖W τ‖ := by gcongr
        _ = τ * ‖W τ‖ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ t _
      have h1 : HasDerivAt (fun w : ℂ => I * w * (τ : ℂ)) (I * (τ : ℂ)) t := by
        have := ((hasDerivAt_id t).const_mul I).mul_const (τ : ℂ)
        simpa using this
      have h2 := ((Complex.hasDerivAt_exp _).comp t h1).mul_const (W τ)
      convert h2 using 1; ring
  have hexp_d : DifferentiableAt ℂ (fun t : ℂ => Complex.exp (-t)) t₀ := by fun_prop
  exact (hexp_d.mul hhd.differentiableAt).differentiableWithinAt

end FrontierRL.TsallisFTPL344

end Stage2B_Rotation

-- =============================================================================
-- Stage 3: Exact Single-Interval Integer Bernstein Certificates (C1)-(C5) and Phase Bounds
-- =============================================================================
section Stage3_BernsteinCertificates

open Complex MeasureTheory Filter Set Topology

namespace FrontierRL.TsallisFTPL344

-- =========================================================================
-- Part 1: Computable Integer Polynomial, Bivariate Curve, and Bernstein Engine
-- =========================================================================

def evalP : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * evalP p x

def trimP : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    match trimP p with
    | [] => if a == 0 then [] else [a]
    | q => a :: q

def addP : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

def scaleP (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: scaleP c p

def mulP : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => addP (scaleP a q) (0 :: mulP p q)

def powP (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulP p (powP p n)

def derivPAux (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (k * a) :: derivPAux (k + 1) p

def derivP : List ℤ → List ℤ
  | [] => []
  | _ :: p => derivPAux 1 p

def addCons (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys => (x + y) :: ys

def mulLin (a b : ℤ) (p : List ℤ) : List ℤ :=
  addP (scaleP a p) (0 :: scaleP b p)

def powZ (q : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => q * powZ q n

def substAffine (a b q : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => addCons (c * powZ q p.length) (mulLin a b (substAffine a b q p))

def shiftP : ℕ → List ℤ → List ℤ
  | 0, p => p
  | n + 1, p => 0 :: shiftP n p

def evalBernAux (k d : ℕ) : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) * t ^ k * (1 - t) ^ (d - k) + evalBernAux (k + 1) d cs t

def bernToPolyAux (k d : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
    addP (scaleP c (shiftP k (powP [1, -1] (d - k))))
      (bernToPolyAux (k + 1) d cs)

lemma evalP_trimP (p : List ℤ) (x : ℝ) : evalP (trimP p) x = evalP p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trimP]
    cases h : trimP p with
    | nil =>
      rw [h] at ih
      by_cases ha : a = 0
      · subst ha; simp [evalP, ← ih]
      · have hbeq : (a == 0) = false := beq_false_of_ne ha
        simp [hbeq, evalP, ← ih]
    | cons b q =>
      rw [h] at ih
      rw [evalP, ih, evalP]

lemma evalP_addP (p q : List ℤ) (x : ℝ) : evalP (addP p q) x = evalP p x + evalP q x := by
  induction p generalizing q with
  | nil => simp [addP, evalP]
  | cons a p ih =>
    cases q with
    | nil => simp [addP, evalP]
    | cons b q =>
      simp only [addP, evalP, Int.cast_add, ih]
      ring

lemma evalP_scaleP (c : ℤ) (p : List ℤ) (x : ℝ) : evalP (scaleP c p) x = (c : ℝ) * evalP p x := by
  induction p with
  | nil => simp [scaleP, evalP]
  | cons a p ih =>
    simp only [scaleP, evalP, Int.cast_mul, ih]
    ring

lemma evalP_mulP (p q : List ℤ) (x : ℝ) : evalP (mulP p q) x = evalP p x * evalP q x := by
  induction p with
  | nil => simp [mulP, evalP]
  | cons a p ih =>
    simp only [mulP, evalP_addP, evalP_scaleP, evalP, Int.cast_zero, zero_add, ih]
    ring

lemma evalP_powP (p : List ℤ) (n : ℕ) (x : ℝ) : evalP (powP p n) x = (evalP p x) ^ n := by
  induction n with
  | zero => simp [powP, evalP]
  | succ n ih =>
    simp only [powP, evalP_mulP, ih, pow_succ']

lemma evalP_derivPAux_succ (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalP (derivPAux (k + 1) p) x = evalP p x + evalP (derivPAux k p) x := by
  induction p generalizing k with
  | nil => simp [derivPAux, evalP]
  | cons a p ih =>
    simp only [derivPAux, evalP, ih, Int.cast_add, Int.cast_one, Int.cast_mul]; ring

lemma hasDerivAt_evalP (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun u => evalP p u) (evalP (derivP p) x) x := by
  induction p with
  | nil => simpa [evalP, derivP] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    have h1 := (hasDerivAt_const x (a : ℝ)).add ((hasDerivAt_id x).mul ih)
    convert h1 using 1
    cases p with
    | nil => simp [derivP, derivPAux, evalP]
    | cons b q =>
      simp only [derivP, derivPAux, evalP, evalP_derivPAux_succ, id_eq, one_mul]
      ring

lemma evalP_addCons (a : ℤ) (p : List ℤ) (t : ℝ) :
    evalP (addCons a p) t = (a : ℝ) + evalP p t := by
  cases p <;> simp [addCons, evalP]; ring

lemma evalP_mulLin (a b : ℤ) (p : List ℤ) (t : ℝ) :
    evalP (mulLin a b p) t = ((a : ℝ) + (b : ℝ) * t) * evalP p t := by
  simp only [mulLin, evalP_addP, evalP_scaleP, evalP, Int.cast_zero, zero_add]; ring

lemma evalP_shiftP (k : ℕ) (p : List ℤ) (t : ℝ) :
    evalP (shiftP k p) t = t ^ k * evalP p t := by
  induction k with
  | zero => simp [shiftP]
  | succ k ih => simp only [shiftP, evalP, Int.cast_zero, zero_add, ih, pow_succ']; ring

lemma powZ_cast (q : ℤ) (n : ℕ) : ((powZ q n : ℤ) : ℝ) = (q : ℝ) ^ n := by
  induction n with
  | zero => simp [powZ]
  | succ n ih => simp only [powZ, Int.cast_mul, ih, pow_succ']

lemma evalP_substAffine (a b q : ℤ) (hq : (q : ℝ) ≠ 0) (p : List ℤ) (hp : p ≠ []) (t : ℝ) :
    evalP (substAffine a b q p) t =
      (q : ℝ) ^ (p.length - 1) * evalP p (((a : ℝ) + (b : ℝ) * t) / (q : ℝ)) := by
  induction p with
  | nil => exact absurd rfl hp
  | cons c p ih =>
    cases p with
    | nil =>
      simp [substAffine, powZ, evalP_addCons, evalP_mulLin, evalP]
    | cons c' p' =>
      have hp' : c' :: p' ≠ [] := List.cons_ne_nil _ _
      specialize ih hp'
      simp only [substAffine, evalP_addCons, evalP_mulLin, evalP, Int.cast_mul, powZ_cast,
        List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih]
      have hpow : (q : ℝ) ^ (p'.length + 1) = (q : ℝ) * (q : ℝ) ^ p'.length := pow_succ' _ _
      rw [hpow]
      field_simp [hq]

lemma evalP_bernToPolyAux (k d : ℕ) (cs : List ℤ) (t : ℝ) :
    evalP (bernToPolyAux k d cs) t = evalBernAux k d cs t := by
  induction cs generalizing k with
  | nil => simp [bernToPolyAux, evalBernAux, evalP]
  | cons c cs ih =>
    simp only [bernToPolyAux, evalBernAux, evalP_addP, evalP_scaleP, evalP_shiftP, evalP_powP,
      evalP, ih, Int.cast_one, Int.cast_neg, mul_zero, add_zero]
    ring

lemma evalBernAux_nonneg (k d : ℕ) (cs : List ℤ) (hcs : ∀ c ∈ cs, 0 < c) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ evalBernAux k d cs t := by
  induction cs generalizing k with
  | nil => simp [evalBernAux]
  | cons c cs ih =>
    simp only [evalBernAux]
    have hc : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr (hcs c (List.mem_cons_self ..))
    have hrest : 0 ≤ evalBernAux (k + 1) d cs t :=
      ih (k + 1) (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    have h1 : 0 ≤ (c : ℝ) * t ^ k * (1 - t) ^ (d - k) := by
      have : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      positivity
    linarith

lemma evalBernAux_at_one (k d : ℕ) (cs : List ℤ) (hle : k ≤ d) (hlen : k + cs.length = d + 1)
    (hcs : ∀ c ∈ cs, 0 < c) : 0 < evalBernAux k d cs 1 := by
  induction cs generalizing k with
  | nil => simp only [List.length_nil, add_zero] at hlen; omega
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      have hkd : k = d := by omega
      subst hkd
      have hc : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr (hcs c (List.mem_cons_self ..))
      simp [evalBernAux, hc]
    | cons c' cs' =>
      rw [evalBernAux]
      have hlt : k < d := by simp only [List.length_cons] at hlen; omega
      have hsub : d - k ≠ 0 := by omega
      rw [sub_self, zero_pow hsub, mul_zero, zero_add]
      exact ih (k + 1) (by omega) (by simp only [List.length_cons] at hlen ⊢; omega)
        (fun x hx => hcs x (List.mem_cons_of_mem c hx))

lemma evalBernAux_pos (cs : List ℤ) (hne : cs ≠ []) (hcs : ∀ c ∈ cs, 0 < c)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < evalBernAux 0 (cs.length - 1) cs t := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · exact evalBernAux_at_one 0 (cs.length - 1) cs (Nat.zero_le _) (by
      have : 1 ≤ cs.length := List.length_pos_of_ne_nil hne; omega) hcs
  · cases cs with
    | nil => exact absurd rfl hne
    | cons c cs' =>
      simp only [evalBernAux, pow_zero, mul_one, Nat.sub_zero]
      have hc : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr (hcs c (List.mem_cons_self ..))
      have hterm : 0 < (c : ℝ) * (1 - t) ^ ((c :: cs').length - 1) :=
        mul_pos hc (pow_pos (sub_pos.mpr ht_lt) _)
      have hrest : 0 ≤ evalBernAux 1 ((c :: cs').length - 1) cs' t :=
        evalBernAux_nonneg 1 _ cs' (fun x hx => hcs x (List.mem_cons_of_mem c hx)) ht0 ht1
      linarith

lemma cert_poly_pos (p cs : List ℤ) (a b q scale : ℤ)
    (hq : 0 < q) (hb : 0 < b) (hscale : 0 < scale) (hp : p ≠ []) (hcs_ne : cs ≠ [])
    (hpos : cs.all (fun c => decide (0 < c)) = true)
    (heq : (trimP (substAffine a b q p) == trimP (scaleP scale (bernToPolyAux 0 (cs.length - 1) cs))) = true)
    {u : ℝ} (hu1 : (a : ℝ) / (q : ℝ) ≤ u) (hu2 : u ≤ ((a : ℝ) + (b : ℝ)) / (q : ℝ)) :
    0 < evalP p u := by
  have hqR : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hsR : (0 : ℝ) < (scale : ℝ) := Int.cast_pos.mpr hscale
  set t : ℝ := ((q : ℝ) * u - (a : ℝ)) / (b : ℝ)
  have ht0 : 0 ≤ t := by
    apply div_nonneg _ hbR.le
    have := (div_le_iff₀ hqR).mp hu1
    linarith
  have ht1 : t ≤ 1 := by
    rw [div_le_one hbR]
    have := (le_div_iff₀ hqR).mp hu2
    linarith
  have hu_eq : ((a : ℝ) + (b : ℝ) * t) / (q : ℝ) = u := by
    simp only [t]; field_simp [hbR.ne', hqR.ne']; ring
  have hcs_pos : ∀ c ∈ cs, 0 < c := fun c hc => by
    have := List.all_eq_true.mp hpos c hc
    exact of_decide_eq_true this
  have hbern_pos : 0 < evalBernAux 0 (cs.length - 1) cs t :=
    evalBernAux_pos cs hcs_ne hcs_pos ht0 ht1
  have hpoly_eq : trimP (substAffine a b q p) =
      trimP (scaleP scale (bernToPolyAux 0 (cs.length - 1) cs)) := eq_of_beq heq
  have heval_eq : (q : ℝ) ^ (p.length - 1) * evalP p u =
      (scale : ℝ) * evalBernAux 0 (cs.length - 1) cs t := by
    rw [← hu_eq, ← evalP_substAffine a b q hqR.ne' p hp t, ← evalP_trimP, hpoly_eq,
      evalP_trimP, evalP_scaleP, evalP_bernToPolyAux]
  have hrhs : 0 < (scale : ℝ) * evalBernAux 0 (cs.length - 1) cs t := mul_pos hsR hbern_pos
  have hqpow : 0 < (q : ℝ) ^ (p.length - 1) := pow_pos hqR _
  nlinarith

-- Bivariate real polynomials in y with List Z u-polynomial coefficients.
abbrev PolyUY := List (List ℤ)

def evalUY : PolyUY → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p :: ps, u, y => evalP p u + y * evalUY ps u y

def addUY : PolyUY → PolyUY → PolyUY
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addP a b :: addUY p q

def negUY : PolyUY → PolyUY
  | [] => []
  | a :: p => scaleP (-1) a :: negUY p

def subUY (p q : PolyUY) : PolyUY := addUY p (negUY q)

def scaleUY (c : List ℤ) : PolyUY → PolyUY
  | [] => []
  | a :: p => mulP c a :: scaleUY c p

def mulUY : PolyUY → PolyUY → PolyUY
  | [], _ => []
  | a :: p, q => addUY (scaleUY a q) ([] :: mulUY p q)

def isEvenY : ℕ → PolyUY → Bool
  | _, [] => true
  | 0, [_] => true
  | 0, _ :: _ :: _ => false
  | _ + 1, [_] => true
  | m + 1, _ :: q :: ps => (trimP q == []) && isEvenY m ps

def reduceEvenY : ℕ → PolyUY → List ℤ
  | _, [] => []
  | 0, p :: _ => p
  | m + 1, [p] => mulP (powP [-1, 0, 1] (m + 1)) p
  | m + 1, p :: _ :: ps =>
    addP (mulP (powP [-1, 0, 1] (m + 1)) p) (mulP [9, 0, -1] (reduceEvenY m ps))

lemma evalUY_addUY (p q : PolyUY) (u y : ℝ) :
    evalUY (addUY p q) u y = evalUY p u y + evalUY q u y := by
  induction p generalizing q with
  | nil => simp [addUY, evalUY]
  | cons a p ih =>
    cases q with
    | nil => simp [addUY, evalUY]
    | cons b q =>
      simp only [addUY, evalUY, evalP_addP, ih]; ring

lemma evalUY_negUY (p : PolyUY) (u y : ℝ) : evalUY (negUY p) u y = -evalUY p u y := by
  induction p with
  | nil => simp [negUY, evalUY]
  | cons a p ih =>
    simp only [negUY, evalUY, evalP_scaleP, ih, Int.cast_neg, Int.cast_one]; ring

lemma evalUY_subUY (p q : PolyUY) (u y : ℝ) :
    evalUY (subUY p q) u y = evalUY p u y - evalUY q u y := by
  simp only [subUY, evalUY_addUY, evalUY_negUY, sub_eq_add_neg]

lemma evalUY_scaleUY (c : List ℤ) (p : PolyUY) (u y : ℝ) :
    evalUY (scaleUY c p) u y = evalP c u * evalUY p u y := by
  induction p with
  | nil => simp [scaleUY, evalUY]
  | cons a p ih =>
    simp only [scaleUY, evalUY, evalP_mulP, ih]; ring

lemma evalUY_mulUY (p q : PolyUY) (u y : ℝ) :
    evalUY (mulUY p q) u y = evalUY p u y * evalUY q u y := by
  induction p with
  | nil => simp [mulUY, evalUY]
  | cons a p ih =>
    simp only [mulUY, evalUY_addUY, evalUY_scaleUY, evalUY, evalP, zero_add, ih]; ring

lemma evalP_reduceEvenY (m : ℕ) (ps : PolyUY) (heven : isEvenY m ps = true)
    {u y : ℝ} (hcurve : (u ^ 2 - 1) * y ^ 2 = 9 - u ^ 2) :
    (u ^ 2 - 1) ^ m * evalUY ps u y = evalP (reduceEvenY m ps) u := by
  induction m generalizing ps with
  | zero =>
    cases ps with
    | nil => simp [reduceEvenY, evalUY, evalP]
    | cons p rest =>
      cases rest with
      | nil => simp [reduceEvenY, evalUY]
      | cons _ _ => simp [isEvenY] at heven
  | succ m ih =>
    cases ps with
    | nil => simp [reduceEvenY, evalUY, evalP]
    | cons p rest =>
      cases rest with
      | nil =>
        have hp1 : evalP [-1, 0, 1] u = u ^ 2 - 1 := by simp [evalP]; ring
        simp only [reduceEvenY, evalUY, evalP_mulP, evalP_powP, hp1, mul_zero, add_zero]
      | cons q ps' =>
        simp only [isEvenY, Bool.and_eq_true] at heven
        have hq0 : evalP q u = 0 := by
          rw [← evalP_trimP, eq_of_beq heven.1]; rfl
        have hrec := ih ps' heven.2
        have hp1 : evalP [-1, 0, 1] u = u ^ 2 - 1 := by simp [evalP]; ring
        have hp2 : evalP [9, 0, -1] u = 9 - u ^ 2 := by simp [evalP]; ring
        simp only [reduceEvenY, evalUY, hq0, zero_add, evalP_addP, evalP_mulP, evalP_powP, hp1, hp2]
        rw [← hrec]
        calc (u ^ 2 - 1) ^ (m + 1) * (evalP p u + y * (y * evalUY ps' u y))
            = (u ^ 2 - 1) ^ (m + 1) * evalP p u +
              ((u ^ 2 - 1) * y ^ 2) * ((u ^ 2 - 1) ^ m * evalUY ps' u y) := by ring
          _ = (u ^ 2 - 1) ^ (m + 1) * evalP p u +
              (9 - u ^ 2) * ((u ^ 2 - 1) ^ m * evalUY ps' u y) := by rw [hcurve]

-- Complex bivariate polynomials in (u, y).
abbrev CPolyUY := PolyUY × PolyUY

def evalCUY (c : CPolyUY) (u y : ℝ) : ℂ :=
  (evalUY c.1 u y : ℂ) + (evalUY c.2 u y : ℂ) * I

def constCUY (k : ℤ) : CPolyUY := ([[k]], [])
def ICUY : CPolyUY := ([], [[1]])

def addCUY (a b : CPolyUY) : CPolyUY := (addUY a.1 b.1, addUY a.2 b.2)
def subCUY (a b : CPolyUY) : CPolyUY := (subUY a.1 b.1, subUY a.2 b.2)
def conjCUY (a : CPolyUY) : CPolyUY := (a.1, negUY a.2)
def mulCUY (a b : CPolyUY) : CPolyUY :=
  (subUY (mulUY a.1 b.1) (mulUY a.2 b.2), addUY (mulUY a.1 b.2) (mulUY a.2 b.1))

def powCUY (a : CPolyUY) : ℕ → CPolyUY
  | 0 => constCUY 1
  | n + 1 => mulCUY a (powCUY a n)

lemma evalCUY_const (k : ℤ) (u y : ℝ) : evalCUY (constCUY k) u y = (k : ℂ) := by
  simp [evalCUY, constCUY, evalUY, evalP]

lemma evalCUY_I (u y : ℝ) : evalCUY ICUY u y = I := by
  simp [evalCUY, ICUY, evalUY, evalP]

lemma evalCUY_add (a b : CPolyUY) (u y : ℝ) :
    evalCUY (addCUY a b) u y = evalCUY a u y + evalCUY b u y := by
  simp only [evalCUY, addCUY, evalUY_addUY, Complex.ofReal_add]; ring

lemma evalCUY_sub (a b : CPolyUY) (u y : ℝ) :
    evalCUY (subCUY a b) u y = evalCUY a u y - evalCUY b u y := by
  simp only [evalCUY, subCUY, evalUY_subUY, Complex.ofReal_sub]; ring

lemma evalCUY_conj (a : CPolyUY) (u y : ℝ) :
    evalCUY (conjCUY a) u y = starRingEnd ℂ (evalCUY a u y) := by
  simp only [evalCUY, conjCUY, evalUY_negUY, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg]; ring

lemma evalCUY_mul (a b : CPolyUY) (u y : ℝ) :
    evalCUY (mulCUY a b) u y = evalCUY a u y * evalCUY b u y := by
  simp only [evalCUY, mulCUY, evalUY_subUY, evalUY_addUY, evalUY_mulUY,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination -(evalUY a.2 u y : ℂ) * (evalUY b.2 u y : ℂ) * Complex.I_sq

lemma evalCUY_pow (a : CPolyUY) (n : ℕ) (u y : ℝ) :
    evalCUY (powCUY a n) u y = (evalCUY a u y) ^ n := by
  induction n with
  | zero => simp [powCUY, evalCUY_const]
  | succ n ih => simp only [powCUY, evalCUY_mul, ih, pow_succ']

lemma evalCUY_im (a : CPolyUY) (u y : ℝ) : (evalCUY a u y).im = evalUY a.2 u y := by
  simp [evalCUY]

-- =========================================================================
-- Part 2: Exact Polynomials Q16, P10, P28 and Certificates (C1)-(C5)
-- =========================================================================

def Q16_poly : List ℤ :=
  [45, 1716, -14038, 26242, 1172, -29648, -4338, 36006, -10862, -12860,
   2694, 2318, -276, -232, 2, 10, 1]

def P10_poly : List ℤ :=
  [1, 22, -75, 512, -646, -324, 234, 48, -27, -2, 1]

def P28_poly : List ℤ :=
  [-144, 1194, -172241, 655846, -4290259, 13216108, -4837390, -28962108, 26789358,
   8490030, -3719131, -18732046, 12543943, 7983560, -5593268, -3894632, 1803972,
   1659750, -636663, -386454, 150763, 49164, -20318, -3484, 1534, 130, -61, -2, 1]

def C1_coeffs : List ℤ :=
  [2048, 75776, 1239040, 12105728, 79964160, 380073984, 1341995008, 3571968000,
   7201949696, 10996119552, 12684081152, 11029948416, 7209072640, 3481348096,
   1154050048, 206862336, 6082560]

def C2_coeffs : List ℤ :=
  [268435456, 5033164800, 39384514560, 168971730944, 436694286336,
   700845981696, 693054509056, 404917400064, 129224947200, 20220095776, 1079205423]

def C3_coeffs : List ℤ :=
  [84335170113041, 3424204568130640, 26982534587841600, 102705110327744000,
   233348063825920000, 344105725440000000, 339948500992000000, 224528138240000000,
   95502336000000000, 23724032000000000, 2621440000000000]

def C4_coeffs : List ℤ :=
  [151115727451828646838272, 7470783775899778728067072, 173456062690664220932964352,
   2523385314500998104531075072, 25881617720494992549612617728, 199608909594666435813409030144,
   1205234082080268613530435977216, 5855321412438072012756062568448,
   23338817503370048639898031751168, 77420044017663851495185696423936,
   216009079370961014498701613203456, 510892216311494854453085268344832,
   1030039307411972084577144976441344, 1776784379460560415617619870089216,
   2627026570635068424555118614020096, 3329003030024641585790328206524416,
   3607948723816515171721434250608640, 3329544479602726064803705243303936,
   2598212568828291032588414798004224, 1698027017061156400364173561692160,
   917891425614619016247529481175040, 404168483194837898235616800276480,
   142318034541005837724197136171008, 39187593368780151940617318219776,
   8194555096068126004341212389376, 1246389180780415372433506944128,
   128347936761449691933126053616, 7835566923800320158813016504,
   209366071602313274108337385]

def C5_coeffs : List ℤ :=
  [525084169564382434897010274231433868408203125,
   14424935662305245556900424258410930633544921875,
   190470021807608258378167515504062175750732421875,
   1609333919322996225930650619057476520538330078125,
   9772537734137914302297675136501669883728027343750,
   45410478354451554881414284965147080421447753906250,
   167866646186239587251552902704974926948547363281250,
   506670985944863471170815833010221676445007324218750,
   1271623536125768131826833664989249977169036865234375,
   2688764866866686336254077449288027027683258056640625,
   4835325813744223804643664233758786993656158447265625,
   7445811339915692588981557060034398187457122802734375,
   9862927045129892538904537349014995747996704101562500,
   11269599143746759781762184177168280080733569335937500,
   11120187159241201935540653150748134963062377929687500,
   9471834681397765449152225269200760096230918945312500,
   6950382308741578713070806112479840899700722607421875,
   4377582757342903579753487105069605270012740439453125,
   2353256941846482632027375725857307785960938408203125,
   1071166112527354633312944151414217081710552654296875,
   408362742831244376164947058510529765229534593593750,
   128453614492704286208283920883211697554249583656250,
   32657940170004649013205478208682214044081738531250,
   6516857400713886815161176887014345947908850008750,
   977114406213393334057685110527859918479050400625,
   102632830300081632291790814005016778605808133975,
   6643030519753685775468613188707634634494516575,
   194618303651010589799880296230287219771994337]

def Q16 (u : ℝ) : ℝ := evalP Q16_poly u
def P10 (u : ℝ) : ℝ := evalP P10_poly u
def P28 (u : ℝ) : ℝ := evalP P28_poly u
def dP28 (u : ℝ) : ℝ := evalP (derivP P28_poly) u

lemma hasDerivAt_P28 (u : ℝ) : HasDerivAt P28 (dP28 u) u :=
  hasDerivAt_evalP P28_poly u

-- Certificate (C1): Q16(u) < 0 on [1, 3].
lemma cert_C1 {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 3) : Q16 u < 0 := by
  have h := cert_poly_pos (scaleP (-1) Q16_poly) C1_coeffs 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (u := u) (by norm_num; linarith) (by norm_num; linarith)
  rw [evalP_scaleP] at h
  simp only [Q16, Int.cast_neg, Int.cast_one] at h ⊢
  linarith

-- Certificate (C2): P10(u) < 0 on [1, 11/4].
lemma cert_C2 {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 11 / 4) : P10 u < 0 := by
  have h := cert_poly_pos (scaleP (-1) P10_poly) C2_coeffs 4 7 4 1
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (u := u) (by norm_num; linarith) (by norm_num; linarith)
  rw [evalP_scaleP] at h
  simp only [P10, Int.cast_neg, Int.cast_one] at h ⊢
  linarith

-- Certificate (C3): P10(u) > 0 on [59/20, 3].
lemma cert_C3 {u : ℝ} (hu1 : 59 / 20 ≤ u) (hu2 : u ≤ 3) : 0 < P10 u :=
  cert_poly_pos P10_poly C3_coeffs 59 1 20 1
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (u := u) (by norm_num; linarith) (by norm_num; linarith)

-- Certificate (C4): P28(u) > 0 on [1, 11/4].
lemma cert_C4 {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 11 / 4) : 0 < P28 u :=
  cert_poly_pos P28_poly C4_coeffs 4 7 4 1
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (u := u) (by norm_num; linarith) (by norm_num; linarith)

-- Certificate (C5): P28'(u) < 0 on [11/4, 59/20].
lemma cert_C5 {u : ℝ} (hu1 : 11 / 4 ≤ u) (hu2 : u ≤ 59 / 20) : dP28 u < 0 := by
  have h := cert_poly_pos (scaleP (-1) (derivP P28_poly)) C5_coeffs 55 4 20 4
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (u := u) (by norm_num; linarith) (by norm_num; linarith)
  rw [evalP_scaleP] at h
  simp only [dP28, Int.cast_neg, Int.cast_one] at h ⊢
  linarith

-- Bivariate polynomial objects for Lemma 5(2) identities.
def zCUY : CPolyUY := ([[1]], [[], [0, -1]])
def zetaCUY : CPolyUY := ([[0, 1]], [[], [-1]])
def vCUY : CPolyUY := ([[1, 1]], [[], [-1, -1]])
def v2CUY : CPolyUY := mulCUY vCUY vCUY
def v4CUY : CPolyUY := mulCUY v2CUY v2CUY
def v6CUY : CPolyUY := mulCUY v4CUY v2CUY
def v8CUY : CPolyUY := mulCUY v4CUY v4CUY

def NW_CUY : CPolyUY :=
  mulCUY (mulCUY ([], [[6]]) vCUY)
    (addCUY (addCUY (addCUY (addCUY v8CUY (mulCUY (constCUY (-40)) v6CUY))
      (mulCUY (constCUY 192) v4CUY)) (mulCUY (constCUY 512) v2CUY)) (constCUY 32768))

def DW_CUY : CPolyUY :=
  mulCUY (mulCUY (mulCUY (subCUY v2CUY (constCUY 16)) (subCUY v2CUY (constCUY 24)))
    (subCUY v2CUY (constCUY 8))) (powCUY (addCUY v2CUY (constCUY 8)) 2)

def imW_polyUY : PolyUY := (mulCUY NW_CUY (conjCUY DW_CUY)).2

def imPhi_polyUY : PolyUY :=
  (mulCUY (mulCUY v2CUY (subCUY v2CUY (constCUY 16))) (powCUY (conjCUY zCUY) 4)).2

def NK_CUY : CPolyUY :=
  mulCUY ICUY (addCUY (mulCUY (constCUY 8) (subCUY v2CUY (constCUY 24)))
    (mulCUY (mulCUY (mulCUY vCUY zCUY) zetaCUY) (subCUY v2CUY (constCUY 16))))

def DK_CUY : CPolyUY := mulCUY (mulCUY (constCUY 4) (powCUY zCUY 3)) zetaCUY

def imK_polyUY : PolyUY :=
  (mulCUY (mulCUY (powCUY NK_CUY 2) (conjCUY (subCUY v2CUY (constCUY 16))))
    (powCUY (conjCUY DK_CUY) 2)).2

def trimUY : PolyUY → PolyUY
  | [] => []
  | p :: ps =>
    match trimUY ps with
    | [] => if trimP p == [] then [] else [trimP p]
    | qs => trimP p :: qs

lemma evalUY_trimUY (ps : PolyUY) (u y : ℝ) : evalUY (trimUY ps) u y = evalUY ps u y := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [trimUY]
    cases h : trimUY ps with
    | nil =>
      rw [h] at ih
      by_cases hp : trimP p = []
      · have hbeq : (trimP p == []) = true := beq_iff_eq.mpr hp
        have hp0 : evalP p u = 0 := by rw [← evalP_trimP, hp]; rfl
        simp [hbeq, evalUY, hp0, ← ih]
      · have hbeq : (trimP p == []) = false := beq_false_of_ne hp
        simp [hbeq, evalUY, evalP_trimP, ← ih]
    | cons q qs =>
      rw [h] at ih
      rw [evalUY, evalP_trimP, ih, evalUY]

lemma evalCUY_z (u y : ℝ) : evalCUY zCUY u y = (1 : ℂ) - ((u * y : ℝ) : ℂ) * I := by
  simp [evalCUY, zCUY, evalUY, evalP]; ring

lemma evalCUY_zeta (u y : ℝ) : evalCUY zetaCUY u y = (u : ℂ) - (y : ℂ) * I := by
  simp [evalCUY, zetaCUY, evalUY, evalP]; ring

lemma evalCUY_v (u y : ℝ) : evalCUY vCUY u y = ((u + 1 : ℝ) : ℂ) * (1 - (y : ℂ) * I) := by
  simp [evalCUY, vCUY, evalUY, evalP]; ring

lemma Q16_curve_poly_id {u y : ℝ} (hcurve : (u ^ 2 - 1) * y ^ 2 = 9 - u ^ 2) :
    (u ^ 2 - 1) ^ 9 * evalUY imW_polyUY u y =
      100663296 * (u - 3) * (u + 1) ^ 10 * Q16 u := by
  have hev : isEvenY 9 (trimUY imW_polyUY) = true := by decide
  have hred : (trimP (reduceEvenY 9 (trimUY imW_polyUY)) ==
      trimP (scaleP 100663296 (mulP [-3, 1] (mulP (powP [1, 1] 10) Q16_poly)))) = true := by
    decide
  rw [← evalUY_trimUY, evalP_reduceEvenY 9 (trimUY imW_polyUY) hev hcurve, ← evalP_trimP,
    eq_of_beq hred, evalP_trimP, evalP_scaleP, evalP_mulP, evalP_mulP, evalP_powP]
  simp only [Q16, evalP, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  ring

lemma P10_curve_poly_id {u y : ℝ} (hcurve : (u ^ 2 - 1) * y ^ 2 = 9 - u ^ 2) :
    (u ^ 2 - 1) ^ 3 * evalUY imPhi_polyUY u y =
      -8 * y * (u - 1) * (u + 1) ^ 3 * P10 u := by
  set ps := trimUY imPhi_polyUY
  have hhead : (match ps with | [] => false | p0 :: _ => trimP p0 == []) = true := by decide
  have hev : isEvenY 3 ps.tail = true := by decide
  have hred : (trimP (reduceEvenY 3 ps.tail) ==
      trimP (scaleP (-8) (mulP [-1, 1] (mulP (powP [1, 1] 3) P10_poly)))) = true := by
    decide
  cases hps : ps with
  | nil => simp [hps] at hhead
  | cons p0 rest =>
    rw [hps] at hhead hev hred
    simp only [List.tail_cons] at hev hred
    have hp0 : evalP p0 u = 0 := by rw [← evalP_trimP, eq_of_beq hhead]; rfl
    have hsplit : evalUY imPhi_polyUY u y = y * evalUY rest u y := by
      rw [← evalUY_trimUY, show trimUY imPhi_polyUY = p0 :: rest from hps]
      simp [evalUY, hp0]
    rw [hsplit]
    have h1 := evalP_reduceEvenY 3 rest hev hcurve
    rw [← evalP_trimP, eq_of_beq hred, evalP_trimP, evalP_scaleP, evalP_mulP, evalP_mulP,
      evalP_powP] at h1
    calc (u ^ 2 - 1) ^ 3 * (y * evalUY rest u y)
        = y * ((u ^ 2 - 1) ^ 3 * evalUY rest u y) := by ring
      _ = y * ((-8 : ℤ) * (evalP [-1, 1] u * (evalP [1, 1] u ^ 3 * evalP P10_poly u))) := by rw [h1]
      _ = -8 * y * (u - 1) * (u + 1) ^ 3 * P10 u := by
          simp only [P10, evalP, Int.cast_neg, Int.cast_ofNat, Int.cast_one]; ring

lemma P28_curve_poly_id {u y : ℝ} (hcurve : (u ^ 2 - 1) * y ^ 2 = 9 - u ^ 2) :
    (u ^ 2 - 1) ^ 9 * evalUY imK_polyUY u y =
      -8192 * y * (u - 1) ^ 2 * (u + 1) ^ 6 * P28 u := by
  set ps := trimUY imK_polyUY
  have hhead : (match ps with | [] => false | p0 :: _ => trimP p0 == []) = true := by decide
  have hev : isEvenY 9 ps.tail = true := by decide
  have hred : (trimP (reduceEvenY 9 ps.tail) ==
      trimP (scaleP (-8192) (mulP (powP [-1, 1] 2) (mulP (powP [1, 1] 6) P28_poly)))) = true := by
    decide
  cases hps : ps with
  | nil => simp [hps] at hhead
  | cons p0 rest =>
    rw [hps] at hhead hev hred
    simp only [List.tail_cons] at hev hred
    have hp0 : evalP p0 u = 0 := by rw [← evalP_trimP, eq_of_beq hhead]; rfl
    have hsplit : evalUY imK_polyUY u y = y * evalUY rest u y := by
      rw [← evalUY_trimUY, show trimUY imK_polyUY = p0 :: rest from hps]
      simp [evalUY, hp0]
    rw [hsplit]
    have h1 := evalP_reduceEvenY 9 rest hev hcurve
    rw [← evalP_trimP, eq_of_beq hred, evalP_trimP, evalP_scaleP, evalP_mulP, evalP_mulP,
      evalP_powP, evalP_powP] at h1
    calc (u ^ 2 - 1) ^ 9 * (y * evalUY rest u y)
        = y * ((u ^ 2 - 1) ^ 9 * evalUY rest u y) := by ring
      _ = y * ((-8192 : ℤ) * (evalP [-1, 1] u ^ 2 * (evalP [1, 1] u ^ 6 * evalP P28_poly u))) := by
          rw [h1]
      _ = -8192 * y * (u - 1) ^ 2 * (u + 1) ^ 6 * P28 u := by
          simp only [P28, evalP, Int.cast_neg, Int.cast_ofNat, Int.cast_one]; ring

-- =========================================================================
-- Part 3: Curve Parameterization u in (1, 3) <-> tau in (0, infinity) (Lemma 5(1)-(2))
-- =========================================================================

noncomputable def yCurve (u : ℝ) : ℝ := Real.sqrt ((9 - u ^ 2) / (u ^ 2 - 1))
noncomputable def tauCurve (u : ℝ) : ℝ := u * yCurve u
noncomputable def alphaCurve (u : ℝ) : ℝ := -2 * (3 - u) * (u ^ 2 + 4 * u - 1) / (u - 1)
noncomputable def betaCurve (u : ℝ) : ℝ := 2 * (u + 1) ^ 2 * yCurve u

lemma yCurve_pos {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) : 0 < yCurve u := by
  apply Real.sqrt_pos.mpr
  apply div_pos <;> nlinarith [hu.1, hu.2]

lemma tauCurve_pos {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) : 0 < tauCurve u :=
  mul_pos (by linarith [hu.1]) (yCurve_pos hu)

lemma yCurve_sq {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    (yCurve u) ^ 2 = (9 - u ^ 2) / (u ^ 2 - 1) := by
  unfold yCurve
  exact Real.sq_sqrt (div_nonneg (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2]))

lemma yCurve_sq_mul {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    (u ^ 2 - 1) * (yCurve u) ^ 2 = 9 - u ^ 2 := by
  rw [yCurve_sq hu]
  have hne : u ^ 2 - 1 ≠ 0 := by nlinarith [hu.1]
  field_simp [hne]

lemma alphaCurve_neg {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) : alphaCurve u < 0 := by
  unfold alphaCurve
  have h1 : 0 < 3 - u := by linarith [hu.2]
  have h2 : 0 < u ^ 2 + 4 * u - 1 := by nlinarith [hu.1]
  have h3 : 0 < u - 1 := by linarith [hu.1]
  exact div_neg_of_neg_of_pos (by nlinarith) h3

lemma betaCurve_pos {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) : 0 < betaCurve u := by
  unfold betaCurve
  have hy := yCurve_pos hu
  have h1 : 0 < u + 1 := by linarith [hu.1]
  positivity

lemma tauCurve_strictAntiOn : StrictAntiOn tauCurve (Ioo 1 3) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hsq : ∀ u ∈ Ioo (1 : ℝ) 3, tauCurve u ^ 2 = -(u ^ 2 - 1) + 7 + 8 / (u ^ 2 - 1) := by
    intro u hu
    unfold tauCurve
    rw [mul_pow, yCurve_sq hu]
    have hne : u ^ 2 - 1 ≠ 0 := by nlinarith [hu.1]
    field_simp [hne]; ring
  have hd1 : 0 < u₁ ^ 2 - 1 := by nlinarith [hu₁.1]
  have hd2 : 0 < u₂ ^ 2 - 1 := by nlinarith [hu₂.1]
  have hdlt : u₁ ^ 2 - 1 < u₂ ^ 2 - 1 := by nlinarith [hu₁.1, hu₂.1]
  have hdiv : 8 / (u₂ ^ 2 - 1) < 8 / (u₁ ^ 2 - 1) := by gcongr
  have hsq_lt : tauCurve u₂ ^ 2 < tauCurve u₁ ^ 2 := by
    rw [hsq u₁ hu₁, hsq u₂ hu₂]; linarith
  have hp1 := tauCurve_pos hu₁
  have hp2 := tauCurve_pos hu₂
  nlinarith

lemma continuousOn_yCurve : ContinuousOn yCurve (Ioo 1 3) := by
  unfold yCurve
  refine ContinuousOn.sqrt ?_
  refine ContinuousOn.div (continuousOn_const.sub (continuousOn_id.pow 2))
    ((continuousOn_id.pow 2).sub continuousOn_const) ?_
  intro u hu; nlinarith [hu.1]

lemma continuousOn_tauCurve : ContinuousOn tauCurve (Ioo 1 3) :=
  continuousOn_id.mul continuousOn_yCurve

lemma tendsto_tauCurve_three : Tendsto tauCurve (𝓝[<] (3 : ℝ)) (𝓝 0) := by
  have h1 : ContinuousAt (fun u : ℝ => u * Real.sqrt ((9 - u ^ 2) / (u ^ 2 - 1))) 3 := by
    refine continuousAt_id.mul (ContinuousAt.sqrt ?_)
    exact (continuousAt_const.sub (continuousAt_id.pow 2)).div
      ((continuousAt_id.pow 2).sub continuousAt_const) (by norm_num)
  have hval : (3 : ℝ) * Real.sqrt ((9 - 3 ^ 2) / (3 ^ 2 - 1)) = 0 := by norm_num
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (3 : ℝ)))
  rw [hval] at h2
  exact h2

lemma tendsto_tauCurve_one : Tendsto tauCurve (𝓝[>] (1 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set R : ℝ := max M 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hδ : 0 < min (1 : ℝ) (1 / (R ^ 2 + 1)) := lt_min zero_lt_one (by positivity)
  filter_upwards [Ioo_mem_nhdsGT_of_mem ⟨le_rfl, (by linarith : (1 : ℝ) < 1 + min 1 (1 / (R ^ 2 + 1)))⟩]
    with u hu
  have hu1 : 1 < u := hu.1
  have hu2 : u < 2 := by linarith [hu.2, min_le_left (1 : ℝ) (1 / (R ^ 2 + 1))]
  have hdu : u - 1 < 1 / (R ^ 2 + 1) := by
    linarith [hu.2, min_le_right (1 : ℝ) (1 / (R ^ 2 + 1))]
  have hden_le : u ^ 2 - 1 < 3 / (R ^ 2 + 1) := by
    have h1 : 0 < u - 1 := by linarith
    have h2 : u + 1 < 3 := by linarith
    have h3 : 0 < u + 1 := by linarith
    have h4 : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
    calc u ^ 2 - 1 = (u - 1) * (u + 1) := h4
      _ < (1 / (R ^ 2 + 1)) * 3 := mul_lt_mul'' hdu h2 h1.le h3.le
      _ = 3 / (R ^ 2 + 1) := by ring
  have hnum_ge : 5 < 9 - u ^ 2 := by nlinarith
  have hden_pos : 0 < u ^ 2 - 1 := by nlinarith
  have hfrac : R ^ 2 < (9 - u ^ 2) / (u ^ 2 - 1) := by
    rw [lt_div_iff₀ hden_pos]
    have h1 : R ^ 2 * (3 / (R ^ 2 + 1)) < 3 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hy_gt : R < yCurve u := by
    unfold yCurve
    rw [← Real.sqrt_sq hR.le]
    exact Real.sqrt_lt_sqrt (by positivity) hfrac
  have hτ_gt : R < tauCurve u := by
    unfold tauCurve; nlinarith [yCurve_pos ⟨hu1, by linarith⟩]
  exact le_trans (le_max_left M 1) hτ_gt.le

lemma tauCurve_surj {τ : ℝ} (hτ : 0 < τ) : ∃ u ∈ Ioo (1 : ℝ) 3, tauCurve u = τ := by
  have h1 : ∀ᶠ u in 𝓝[>] (1 : ℝ), τ < tauCurve u :=
    tendsto_tauCurve_one.eventually (eventually_gt_atTop τ)
  have h3 : ∀ᶠ u in 𝓝[<] (3 : ℝ), tauCurve u < τ :=
    tendsto_tauCurve_three.eventually (Iio_mem_nhds hτ)
  obtain ⟨u₁, hu₁_gt, hu₁_lt, hτ₁⟩ : ∃ u₁, 1 < u₁ ∧ u₁ < 2 ∧ τ < tauCurve u₁ := by
    have hev := (h1.and (Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2))).exists
    obtain ⟨u₁, hgt, hmem⟩ := hev
    exact ⟨u₁, hmem.1, hmem.2, hgt⟩
  obtain ⟨u₂, hu₂_gt, hu₂_lt, hτ₂⟩ : ∃ u₂, 2 < u₂ ∧ u₂ < 3 ∧ tauCurve u₂ < τ := by
    have hev := (h3.and (Ioo_mem_nhdsLT (by norm_num : (2 : ℝ) < 3))).exists
    obtain ⟨u₂, hlt, hmem⟩ := hev
    exact ⟨u₂, hmem.1, hmem.2, hlt⟩
  have hsub : Icc u₁ u₂ ⊆ Ioo 1 3 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hivt := intermediate_value_Icc' (by linarith : u₁ ≤ u₂) (continuousOn_tauCurve.mono hsub)
    ⟨hτ₂.le, hτ₁.le⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := hivt
  exact ⟨u, hsub hu_mem, hu_eq⟩

-- Exact curve formulas at z = 1 - i * tauCurve u.
lemma curve_zeta_v_S {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    let z : ℂ := 1 + -(tauCurve u : ℂ) * I
    zetaC z = (u : ℂ) - (yCurve u : ℂ) * I ∧
    vC z = ((u + 1 : ℝ) : ℂ) * (1 - (yCurve u : ℂ) * I) ∧
    vC z ^ 2 - 16 = (alphaCurve u : ℂ) - (betaCurve u : ℂ) * I ∧
    0 < (SC z).re ∧ (SC z).im < 0 := by
  intro z
  have hτ : 0 < tauCurve u := tauCurve_pos hu
  have hy : 0 < yCurve u := yCurve_pos hu
  have hU := neg_I_mul_mem_U_Q4 hτ
  have hcurve := yCurve_sq_mul hu
  have hζ_sq : ((u : ℂ) - (yCurve u : ℂ) * I) ^ 2 = z ^ 2 + 8 := by
    simp only [z, tauCurve, Complex.ofReal_mul]
    have hcurveC : (((u ^ 2 - 1) * (yCurve u) ^ 2 : ℝ) : ℂ) = (((9 - u ^ 2 : ℝ) : ℂ)) :=
      congrArg ((↑) : ℝ → ℂ) hcurve
    push_cast at hcurveC
    linear_combination hcurveC + ((yCurve u : ℂ) ^ 2 - (u : ℂ) ^ 2 * (yCurve u : ℂ) ^ 2) * Complex.I_sq
  have hζ_re1 : 0 < (zetaC z).re := cpow_half_re_pos_of_mem_slitPlane hU.1
  have hζ_re2 : 0 < ((u : ℂ) - (yCurve u : ℂ) * I).re := by simp; linarith [hu.1]
  have hζ : zetaC z = (u : ℂ) - (yCurve u : ℂ) * I :=
    eq_of_sq_eq_of_re_pos ((zetaC_sq hU.1).trans hζ_sq.symm) hζ_re1 hζ_re2
  have hv : vC z = ((u + 1 : ℝ) : ℂ) * (1 - (yCurve u : ℂ) * I) := by
    unfold vC
    rw [hζ]
    simp only [z, tauCurve, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hv2_16 : vC z ^ 2 - 16 = (alphaCurve u : ℂ) - (betaCurve u : ℂ) * I := by
    rw [hv]
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat]
      have hre : (u + 1) ^ 2 * (1 - yCurve u ^ 2) - 16 = alphaCurve u := by
        rw [yCurve_sq hu]
        unfold alphaCurve
        have hne1 : u - 1 ≠ 0 := by linarith [hu.1]
        have hne2 : u ^ 2 - 1 ≠ 0 := by nlinarith [hu.1]
        field_simp [hne1, hne2]; ring
      linarith [hre]
    · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.im_ofNat, betaCurve]
      ring
  have hS_im : (SC z).im < 0 := by
    have hv_im : (vC z).im < 0 := by
      rw [hv]; simp; nlinarith [hu.1]
    set a := (vC z - 4) ^ (1 / 2 : ℂ)
    set b := (vC z + 4) ^ (1 / 2 : ℂ)
    have ha_re : 0 < a.re := cpow_half_re_pos_of_mem_slitPlane hU.2.1
    have hb_re : 0 < b.re := cpow_half_re_pos_of_mem_slitPlane hU.2.2.1
    have ha_im : a.im < 0 := by
      have him := (sq_re_im_norm (cpow_half_sq (slitPlane_ne_zero hU.2.1))).2
      have : (vC z - 4).im < 0 := by simp [hv_im]
      nlinarith
    have hb_im : b.im < 0 := by
      have him := (sq_re_im_norm (cpow_half_sq (slitPlane_ne_zero hU.2.2.1))).2
      have : (vC z + 4).im < 0 := by simp [hv_im]
      nlinarith
    change (a * b).im < 0
    rw [Complex.mul_im]; nlinarith
  have hS_re : 0 < (SC z).re := by
    have hsq := SC_sq hU.2.1 hU.2.2.1
    rw [hv2_16] at hsq
    have him := (sq_re_im_norm hsq).2
    simp only [Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero, zero_sub] at him
    have hβ := betaCurve_pos hu
    nlinarith
  exact ⟨hζ, hv, hv2_16, hS_re, hS_im⟩

lemma W_ne_zero {τ : ℝ} (hτ : 0 < τ) : W τ ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := tauCurve_surj hτ
  have hU := neg_I_mul_mem_U_Q4 hτ
  have hS0 : SC (1 + -(tauCurve u : ℂ) * I) ≠ 0 := SC_ne_zero hU.2.1 hU.2.2.1
  have ⟨_, _, hv2_16, _, _⟩ := curve_zeta_v_S hu
  have hv24_ne : vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24 ≠ 0 := by
    intro h0
    have him : (vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24).im = 0 := by rw [h0]; simp
    have h1 : vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24 =
        (vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 16) - 8 := by ring
    rw [h1, hv2_16] at him
    simp at him
    linarith [betaCurve_pos hu]
  have hW_eq : W (tauCurve u) = 2 * I * (vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24) /
      (SC (1 + -(tauCurve u : ℂ) * I) * (1 + -(tauCurve u : ℂ) * I) ^ 3 *
        zetaC (1 + -(tauCurve u : ℂ) * I)) := by
    unfold W BC; ring
  rw [hW_eq]
  refine div_ne_zero ?_ ?_
  · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hv24_ne
  · exact mul_ne_zero (mul_ne_zero hS0 (pow_ne_zero 3 hU.2.2.2.1)) hU.2.2.2.2

-- Explicit logarithmic derivative numerator/denominator for W.
noncomputable def NW_val (v : ℂ) : ℂ :=
  6 * I * v * (v ^ 8 - 40 * v ^ 6 + 192 * v ^ 4 + 512 * v ^ 2 + 32768)

noncomputable def DW_val (v : ℂ) : ℂ :=
  (v ^ 2 - 16) * (v ^ 2 - 24) * (v ^ 2 - 8) * (v ^ 2 + 8) ^ 2

lemma DW_val_ne_zero {τ : ℝ} (hτ : 0 < τ) :
    DW_val (vC (1 + -(τ : ℂ) * I)) ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := tauCurve_surj hτ
  have hU := neg_I_mul_mem_U_Q4 hτ
  have ⟨_, hv, hv2_16, _, _⟩ := curve_zeta_v_S hu
  have hvid := vC_identities hU.1
  set v := vC (1 + -(tauCurve u : ℂ) * I)
  have h16 : v ^ 2 - 16 ≠ 0 := by
    rw [← SC_sq hU.2.1 hU.2.2.1]; exact pow_ne_zero 2 (SC_ne_zero hU.2.1 hU.2.2.1)
  have h24 : v ^ 2 - 24 ≠ 0 := by
    intro h0
    have him : (v ^ 2 - 24).im = 0 := by rw [h0]; simp
    have : v ^ 2 - 24 = (v ^ 2 - 16) - 8 := by ring
    rw [this, hv2_16] at him; simp at him; linarith [betaCurve_pos hu]
  have hv0 : v ≠ 0 := by
    intro h0; rw [hv] at h0
    have : ((u + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
    have : (1 : ℂ) - (yCurve u : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this
    exact mul_ne_zero ‹_› ‹_› h0
  have h8 : v ^ 2 - 8 ≠ 0 := by rw [hvid.1]; exact mul_ne_zero (mul_ne_zero (by norm_num) hv0) hU.2.2.2.1
  have h8p : v ^ 2 + 8 ≠ 0 := by rw [hvid.2]; exact mul_ne_zero (mul_ne_zero (by norm_num) hv0) hU.2.2.2.2
  unfold DW_val
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 h24) h8) (pow_ne_zero 2 h8p)

-- Continuous argument omegaW of W on (0, infinity) with NO branch jumps.
noncomputable def omegaW (τ : ℝ) : ℝ :=
  Real.pi / 2 + (vC (1 + -(τ : ℂ) * I) ^ 2 - 24).arg - (SC (1 + -(τ : ℂ) * I)).arg -
    3 * (1 + -(τ : ℂ) * I).arg - (zetaC (1 + -(τ : ℂ) * I)).arg

lemma W_eq_norm_mul_exp_omegaW {τ : ℝ} (hτ : 0 < τ) :
    W τ = ((‖W τ‖ : ℝ) : ℂ) * Complex.exp ((omegaW τ : ℂ) * I) := by
  have hU := neg_I_mul_mem_U_Q4 hτ
  set z : ℂ := 1 + -(τ : ℂ) * I
  set v : ℂ := vC z
  set ζ : ℂ := zetaC z
  set S : ℂ := SC z
  have hW_ne := W_ne_zero hτ
  have hW_eq : W τ = (2 * I) * (v ^ 2 - 24) / (S * z ^ 3 * ζ) := by unfold W BC; ring
  have h2I : (2 * I : ℂ) = ((2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I]; simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hv24 := Complex.norm_mul_exp_arg_mul_I (v ^ 2 - 24)
  have hS := Complex.norm_mul_exp_arg_mul_I S
  have hz := Complex.norm_mul_exp_arg_mul_I z
  have hζ := Complex.norm_mul_exp_arg_mul_I ζ
  have hz3 : z ^ 3 = ((‖z‖ ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * z.arg : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← hz]
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  have hnorm : ‖W τ‖ = 2 * ‖v ^ 2 - 24‖ / (‖S‖ * ‖z‖ ^ 3 * ‖ζ‖) := by
    rw [hW_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hS_pos : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (SC_ne_zero hU.2.1 hU.2.2.1)).ne'
  have hz_pos : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hU.2.2.2.1).ne'
  have hζ_pos : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hU.2.2.2.2).ne'
  rw [hnorm]
  conv_lhs => rw [hW_eq, h2I, ← hv24, ← hS, hz3, ← hζ]
  have hexp_eq : Complex.exp ((omegaW τ : ℂ) * I) =
      Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) * Complex.exp ((v ^ 2 - 24).arg * I) /
      (Complex.exp (S.arg * I) * Complex.exp (((3 * z.arg : ℝ) : ℂ) * I) *
        Complex.exp (ζ.arg * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
    unfold omegaW; congr 1; push_cast; ring
  rw [hexp_eq]
  push_cast
  field_simp [hS_pos, hz_pos, hζ_pos, Complex.exp_ne_zero]

lemma W_re_im_omegaW {τ : ℝ} (hτ : 0 < τ) :
    (W τ).re = ‖W τ‖ * Real.cos (omegaW τ) ∧ (W τ).im = ‖W τ‖ * Real.sin (omegaW τ) := by
  have h := W_eq_norm_mul_exp_omegaW hτ
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  constructor
  · conv_lhs => rw [h]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  · conv_lhs => rw [h]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_re, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
      mul_one]

lemma hasDerivAt_omegaW {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt omegaW ((NW_val (vC (1 + -(τ : ℂ) * I)) / DW_val (vC (1 + -(τ : ℂ) * I))).im) τ := by
  obtain ⟨u, hu, rfl⟩ := tauCurve_surj hτ
  have hU := neg_I_mul_mem_U_Q4 hτ
  have ⟨hζ_eq, hv_eq, hv2_16, _, hS_im⟩ := curve_zeta_v_S hu
  set t0 : ℝ := tauCurve u
  set z0 : ℂ := 1 + -(t0 : ℂ) * I
  set v0 : ℂ := vC z0
  set ζ0 : ℂ := zetaC z0
  set S0 : ℂ := SC z0
  have hd_s : HasDerivAt (fun t : ℝ => -(t : ℂ) * I) (-I) t0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t0 := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.neg).mul_const I
  have hd_z : HasDerivAt (fun t : ℝ => (1 : ℂ) + -(t : ℂ) * I) (-I) t0 := by
    convert (hasDerivAt_const t0 (1 : ℂ)).add hd_s using 1; ring
  have hd_ζ : HasDerivAt (fun t : ℝ => zetaC (1 + -(t : ℂ) * I)) (-I * (z0 / ζ0)) t0 := by
    have h := hasDerivAt_comp_real_complex (h := fun t : ℝ => -(t : ℂ) * I)
      (hasDerivAt_zetaC_shift hU) hd_s
    convert h using 1; ring
  have hd_v : HasDerivAt (fun t : ℝ => vC (1 + -(t : ℂ) * I)) (-I * (v0 / ζ0)) t0 := by
    have h := hasDerivAt_comp_real_complex (h := fun t : ℝ => -(t : ℂ) * I)
      (hasDerivAt_vC_shift hU) hd_s
    convert h using 1; ring
  have hd_S : HasDerivAt (fun t : ℝ => SC (1 + -(t : ℂ) * I)) (-I * (v0 ^ 2 / (S0 * ζ0))) t0 := by
    have h := hasDerivAt_comp_real_complex (h := fun t : ℝ => -(t : ℂ) * I)
      (hasDerivAt_SC_shift hU) hd_s
    convert h using 1; ring
  have hd_v24 : HasDerivAt (fun t : ℝ => vC (1 + -(t : ℂ) * I) ^ 2 - 24)
      (2 * v0 * (-I * (v0 / ζ0))) t0 := by
    convert (hd_v.pow 2).sub_const 24 using 1; simp only [v0, z0]; ring
  -- All four factors have strictly negative imaginary part, hence lie in slitPlane!
  have hz_slit : z0 ∈ slitPlane := Or.inr (by simp [z0, t0]; linarith)
  have hζ_slit : ζ0 ∈ slitPlane := Or.inr (by rw [show ζ0 = (u : ℂ) - (yCurve u : ℂ) * I from hζ_eq]; simp; linarith [yCurve_pos hu])
  have hS_slit : S0 ∈ slitPlane := Or.inr (ne_of_lt hS_im)
  have hv24_slit : v0 ^ 2 - 24 ∈ slitPlane := Or.inr (by
    have h1 : v0 ^ 2 - 24 = (v0 ^ 2 - 16) - 8 := by ring
    rw [h1, hv2_16]; simp; linarith [betaCurve_pos hu])
  have hlog_im : ∀ {g : ℝ → ℂ} {g' : ℂ}, HasDerivAt g g' t0 → g t0 ∈ slitPlane →
      HasDerivAt (fun t : ℝ => (g t).arg) (g' / g t0).im t0 := by
    intro g g' hg hslit
    have h1 := hasDerivAt_comp_real_complex (Complex.hasDerivAt_log hslit) hg
    have h2 : HasDerivAt (fun t : ℝ => (Complex.log (g t)).im) (((g t0)⁻¹ * g').im) t0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t0 h1
    rw [show (g t0)⁻¹ * g' = g' / g t0 by ring] at h2
    simpa only [Complex.log_im] using h2
  have hA := hlog_im hd_v24 hv24_slit
  have hB := hlog_im hd_S hS_slit
  have hC := hlog_im hd_z hz_slit
  have hD := hlog_im hd_ζ hζ_slit
  have hsum : HasDerivAt omegaW
      (0 + (2 * v0 * (-I * (v0 / ζ0)) / (v0 ^ 2 - 24)).im -
        (-I * (v0 ^ 2 / (S0 * ζ0)) / S0).im - 3 * (-I / z0).im - (-I * (z0 / ζ0) / ζ0).im) t0 :=
    ((((hasDerivAt_const t0 (Real.pi / 2)).add hA).sub hB).sub (hC.const_mul 3)).sub hD
  convert hsum using 1
  -- Pure complex algebra: 2*v*v'/(v^2-24) - S'/S - 3*z'/z - ζ'/ζ = NW_val v0 / DW_val v0.
  have hrat : 2 * v0 * (-I * (v0 / ζ0)) / (v0 ^ 2 - 24) -
      (-I * (v0 ^ 2 / (S0 * ζ0)) / S0) - 3 * (-I / z0) - (-I * (z0 / ζ0) / ζ0) =
      NW_val v0 / DW_val v0 := by
    have hvid := vC_identities hU.1
    have hS2 : S0 ^ 2 = v0 ^ 2 - 16 := SC_sq hU.2.1 hU.2.2.1
    have hv0 : v0 ≠ 0 := by
      intro h0; rw [show v0 = ((u + 1 : ℝ) : ℂ) * (1 - (yCurve u : ℂ) * I) from hv_eq] at h0
      have h1 : ((u + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
      have h2 : (1 : ℂ) - (yCurve u : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      exact mul_ne_zero h1 h2 h0
    have hz_eq' : z0 = (v0 ^ 2 - 8) / (2 * v0) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) hv0)]; linear_combination -hvid.1
    have hζ_eq' : ζ0 = (v0 ^ 2 + 8) / (2 * v0) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) hv0)]; linear_combination -hvid.2
    have hDW := DW_val_ne_zero hτ
    have h16 : v0 ^ 2 - 16 ≠ 0 := by rw [← hS2]; exact pow_ne_zero 2 (SC_ne_zero hU.2.1 hU.2.2.1)
    have h24 : v0 ^ 2 - 24 ≠ 0 := slitPlane_ne_zero hv24_slit
    have h8 : v0 ^ 2 - 8 ≠ 0 := by rw [hvid.1]; exact mul_ne_zero (mul_ne_zero (by norm_num) hv0) hU.2.2.2.1
    have h8p : v0 ^ 2 + 8 ≠ 0 := by rw [hvid.2]; exact mul_ne_zero (mul_ne_zero (by norm_num) hv0) hU.2.2.2.2
    have hS0 : S0 ≠ 0 := SC_ne_zero hU.2.1 hU.2.2.1
    have hS_term : -I * (v0 ^ 2 / (S0 * ζ0)) / S0 = -I * v0 ^ 2 / ((v0 ^ 2 - 16) * ζ0) := by
      rw [← hS2]; field_simp [hS0, hU.2.2.2.2]
    rw [hS_term, hz_eq', hζ_eq']
    unfold NW_val DW_val
    field_simp [hv0, h16, h24, h8, h8p]
    ring
  rw [← hrat]
  simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
    zero_add]

-- Lemma 5(2a): Exact sign formula for Im(NW/DW) = omegaW' in terms of Q16.
lemma omegaW_deriv_eq_Q16 {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    (NW_val (vC (1 + -(tauCurve u : ℂ) * I)) / DW_val (vC (1 + -(tauCurve u : ℂ) * I))).im =
      100663296 * (3 - u) * (u + 1) * (-Q16 u) /
        ((u - 1) ^ 9 * ‖DW_val (vC (1 + -(tauCurve u : ℂ) * I))‖ ^ 2) := by
  have ⟨_, hv, _, _, _⟩ := curve_zeta_v_S hu
  set v := vC (1 + -(tauCurve u : ℂ) * I)
  set y := yCurve u
  have hDW : DW_val v ≠ 0 := DW_val_ne_zero (tauCurve_pos hu)
  have hdiv : (NW_val v / DW_val v).im =
      (NW_val v * starRingEnd ℂ (DW_val v)).im / ‖DW_val v‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
    have hcomm : NW_val v * starRingEnd ℂ (DW_val v) * (((Complex.normSq (DW_val v))⁻¹ : ℝ) : ℂ) =
        (((Complex.normSq (DW_val v))⁻¹ : ℝ) : ℂ) * (NW_val v * starRingEnd ℂ (DW_val v)) :=
      mul_comm _ _
    rw [hcomm, Complex.im_ofReal_mul, Complex.sq_norm, div_eq_inv_mul]
  rw [hdiv]
  have hv_cuy : evalCUY vCUY u y = v := by rw [evalCUY_v, hv]
  have hNW_cuy : evalCUY NW_CUY u y = NW_val v := by
    unfold NW_CUY NW_val v8CUY v6CUY v4CUY v2CUY
    simp only [evalCUY_add, evalCUY_mul, evalCUY_const, hv_cuy]
    have h6I : evalCUY ([], [[6]]) u y = 6 * I := by simp [evalCUY, evalUY, evalP]
    rw [h6I]; push_cast; ring
  have hDW_cuy : evalCUY DW_CUY u y = DW_val v := by
    unfold DW_CUY DW_val v2CUY
    simp only [evalCUY_add, evalCUY_sub, evalCUY_mul, evalCUY_pow, evalCUY_const, hv_cuy]
    push_cast; ring
  have him_cuy : (NW_val v * starRingEnd ℂ (DW_val v)).im = evalUY imW_polyUY u y := by
    rw [← hNW_cuy, ← hDW_cuy, ← evalCUY_conj, ← evalCUY_mul, evalCUY_im]; rfl
  rw [him_cuy]
  have hpoly := Q16_curve_poly_id (yCurve_sq_mul hu)
  have hu1 : u - 1 ≠ 0 := by linarith [hu.1]
  have hup1 : u + 1 ≠ 0 := by linarith [hu.1]
  have hnorm_ne : ‖DW_val v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hDW)
  have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
  have him_val : evalUY imW_polyUY u y = 100663296 * (3 - u) * (u + 1) * (-Q16 u) / (u - 1) ^ 9 := by
    rw [eq_div_iff (pow_ne_zero 9 hu1)]
    have hmul : (u + 1) ^ 9 * (evalUY imW_polyUY u y * (u - 1) ^ 9) =
        (u + 1) ^ 9 * (100663296 * (3 - u) * (u + 1) * (-Q16 u)) := by
      calc (u + 1) ^ 9 * (evalUY imW_polyUY u y * (u - 1) ^ 9)
          = (u ^ 2 - 1) ^ 9 * evalUY imW_polyUY u y := by rw [hfac]; ring
        _ = 100663296 * (u - 3) * (u + 1) ^ 10 * Q16 u := hpoly
        _ = (u + 1) ^ 9 * (100663296 * (3 - u) * (u + 1) * (-Q16 u)) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 9 hup1) hmul
  rw [him_val, div_div]

lemma omegaW_deriv_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < (NW_val (vC (1 + -(τ : ℂ) * I)) / DW_val (vC (1 + -(τ : ℂ) * I))).im := by
  obtain ⟨u, hu, rfl⟩ := tauCurve_surj hτ
  rw [omegaW_deriv_eq_Q16 hu]
  have hQ := cert_C1 hu.1.le hu.2.le
  have hDW : 0 < ‖DW_val (vC (1 + -(tauCurve u : ℂ) * I))‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (DW_val_ne_zero hτ)) 2
  have h3u : 0 < 3 - u := by linarith [hu.2]
  have hu1 : 0 < u - 1 := by linarith [hu.1]
  have hup1 : 0 < u + 1 := by linarith [hu.1]
  have hnegQ : 0 < -Q16 u := by linarith
  positivity

lemma strictMonoOn_omegaW : StrictMonoOn omegaW (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun τ hτ => (hasDerivAt_omegaW (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
  · intro τ hτ
    rw [interior_Ioi] at hτ
    rw [(hasDerivAt_omegaW (mem_Ioi.mp hτ)).deriv]
    exact omegaW_deriv_pos (mem_Ioi.mp hτ)

-- Lemma 5(2b): Exact sign formula for Im((1 - Phi)^2) in terms of P10.
lemma im_one_sub_Phi_sq_eq_P10 {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    ((1 - Phi (tauCurve u)) ^ 2).im =
      -yCurve u * P10 u / (2 * (u - 1) ^ 2 * ‖(1 : ℂ) + -(tauCurve u : ℂ) * I‖ ^ 8) := by
  have hτ := tauCurve_pos hu
  have hU := neg_I_mul_mem_U_Q4 hτ
  have ⟨_, hv, _, _, _⟩ := curve_zeta_v_S hu
  set z : ℂ := 1 + -(tauCurve u : ℂ) * I
  set v : ℂ := vC z
  set y : ℝ := yCurve u
  have h1 : 1 - Phi (tauCurve u) = v * SC z / (4 * z ^ 2) := by
    unfold Phi PC; ring
  have hsq : (1 - Phi (tauCurve u)) ^ 2 =
      v ^ 2 * (v ^ 2 - 16) * (starRingEnd ℂ z) ^ 4 / ((16 * ‖z‖ ^ 8 : ℝ) : ℂ) := by
    have h4z : (4 * z ^ 2) ^ 2 = 16 * z ^ 4 := by ring
    rw [h1, div_pow, mul_pow, SC_sq hU.2.1 hU.2.2.1, h4z]
    have hz_conj : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    have hz_ne : z ≠ 0 := hU.2.2.2.1
    have hden1 : (16 : ℂ) * z ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz_ne)
    have hden2 : ((16 * ‖z‖ ^ 8 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 8 (norm_ne_zero_iff.mpr hz_ne)))
    rw [div_eq_div_iff hden1 hden2]
    have hz4 : z ^ 4 * (starRingEnd ℂ z) ^ 4 = ((‖z‖ ^ 8 : ℝ) : ℂ) := by
      calc z ^ 4 * (starRingEnd ℂ z) ^ 4 = (z * starRingEnd ℂ z) ^ 4 := by ring
        _ = (((‖z‖ ^ 2 : ℝ) : ℂ)) ^ 4 := by rw [hz_conj]
        _ = ((‖z‖ ^ 8 : ℝ) : ℂ) := by push_cast; ring
    calc v ^ 2 * (v ^ 2 - 16) * ((16 * ‖z‖ ^ 8 : ℝ) : ℂ)
        = 16 * v ^ 2 * (v ^ 2 - 16) * (z ^ 4 * (starRingEnd ℂ z) ^ 4) := by
          rw [hz4]; push_cast; ring
      _ = v ^ 2 * (v ^ 2 - 16) * (starRingEnd ℂ z) ^ 4 * (16 * z ^ 4) := by ring
  rw [hsq, Complex.div_ofReal_im]
  have hz_cuy : evalCUY zCUY u y = z := by
    rw [evalCUY_z]; simp only [z, tauCurve, Complex.ofReal_mul]; ring
  have hv_cuy : evalCUY vCUY u y = v := by rw [evalCUY_v, hv]
  have him_cuy : (v ^ 2 * (v ^ 2 - 16) * (starRingEnd ℂ z) ^ 4).im = evalUY imPhi_polyUY u y := by
    have h : evalCUY (mulCUY (mulCUY v2CUY (subCUY v2CUY (constCUY 16)))
        (powCUY (conjCUY zCUY) 4)) u y = v ^ 2 * (v ^ 2 - 16) * (starRingEnd ℂ z) ^ 4 := by
      unfold v2CUY
      simp only [evalCUY_mul, evalCUY_sub, evalCUY_pow, evalCUY_conj, evalCUY_const, hv_cuy, hz_cuy]
      push_cast; ring
    rw [← h, evalCUY_im]; rfl
  rw [him_cuy]
  have hpoly := P10_curve_poly_id (yCurve_sq_mul hu)
  have hu1 : u - 1 ≠ 0 := by linarith [hu.1]
  have hup1 : u + 1 ≠ 0 := by linarith [hu.1]
  have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
  have him_val : evalUY imPhi_polyUY u y = -8 * y * P10 u / (u - 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hu1)]
    have hmul : (u - 1) * (u + 1) ^ 3 * (evalUY imPhi_polyUY u y * (u - 1) ^ 2) =
        (u - 1) * (u + 1) ^ 3 * (-8 * y * P10 u) := by
      calc (u - 1) * (u + 1) ^ 3 * (evalUY imPhi_polyUY u y * (u - 1) ^ 2)
          = (u ^ 2 - 1) ^ 3 * evalUY imPhi_polyUY u y := by rw [hfac]; ring
        _ = -8 * y * (u - 1) * (u + 1) ^ 3 * P10 u := hpoly
        _ = (u - 1) * (u + 1) ^ 3 * (-8 * y * P10 u) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hu1 (pow_ne_zero 3 hup1)) hmul
  rw [him_val]
  have hnorm_ne : ‖z‖ ^ 8 ≠ 0 := pow_ne_zero 8 (norm_ne_zero_iff.mpr hU.2.2.2.1)
  field_simp [hu1, hnorm_ne]; ring

-- Lemma 5(2c): K(tau) := W(tau) + i * (1 - Phi(tau)) and exact Im(K^2) in terms of P28.
noncomputable def Kfunc (τ : ℝ) : ℂ := W τ + I * (1 - Phi τ)

lemma im_Kfunc_sq_eq_P28 {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    (Kfunc (tauCurve u) ^ 2).im =
      -8192 * yCurve u * P28 u /
        ((u - 1) ^ 7 * (u + 1) ^ 3 * ‖vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 16‖ ^ 2 *
          ‖4 * (1 + -(tauCurve u : ℂ) * I) ^ 3 * zetaC (1 + -(tauCurve u : ℂ) * I)‖ ^ 4) := by
  have hτ := tauCurve_pos hu
  have hU := neg_I_mul_mem_U_Q4 hτ
  have ⟨hζ, hv, _, _, _⟩ := curve_zeta_v_S hu
  set z : ℂ := 1 + -(tauCurve u : ℂ) * I
  set v : ℂ := vC z
  set ζ : ℂ := zetaC z
  set S : ℂ := SC z
  set y : ℝ := yCurve u
  set NK : ℂ := I * (8 * (v ^ 2 - 24) + v * z * ζ * (v ^ 2 - 16))
  set DK : ℂ := 4 * z ^ 3 * ζ
  have hS0 : S ≠ 0 := SC_ne_zero hU.2.1 hU.2.2.1
  have hz0 : z ≠ 0 := hU.2.2.2.1
  have hζ0 : ζ ≠ 0 := hU.2.2.2.2
  have hDK0 : DK ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hz0)) hζ0
  have hS2 : S ^ 2 = v ^ 2 - 16 := SC_sq hU.2.1 hU.2.2.1
  have hv16_0 : v ^ 2 - 16 ≠ 0 := by rw [← hS2]; exact pow_ne_zero 2 hS0
  have hK_eq : Kfunc (tauCurve u) = NK / (S * DK) := by
    have hW_eq : W (tauCurve u) = 2 * I * (v ^ 2 - 24) / (S * z ^ 3 * ζ) := by
      unfold W BC; ring
    have h1Phi_eq : 1 - Phi (tauCurve u) = v * S / (4 * z ^ 2) := by
      unfold Phi PC; ring
    calc Kfunc (tauCurve u)
        = 2 * I * (v ^ 2 - 24) / (S * z ^ 3 * ζ) + I * (v * S / (4 * z ^ 2)) := by
          rw [Kfunc, hW_eq, h1Phi_eq]
      _ = I * (8 * (v ^ 2 - 24) + v * z * ζ * S ^ 2) / (S * (4 * z ^ 3 * ζ)) := by
          field_simp [hS0, hz0, hζ0]; ring
      _ = NK / (S * DK) := by rw [hS2]
  have hK2 : Kfunc (tauCurve u) ^ 2 =
      NK ^ 2 * starRingEnd ℂ (v ^ 2 - 16) * (starRingEnd ℂ DK) ^ 2 /
        ((‖v ^ 2 - 16‖ ^ 2 * ‖DK‖ ^ 4 : ℝ) : ℂ) := by
    rw [hK_eq, div_pow, mul_pow S DK 2, hS2]
    have h1 : (v ^ 2 - 16) * starRingEnd ℂ (v ^ 2 - 16) = ((‖v ^ 2 - 16‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    have h2 : DK ^ 2 * (starRingEnd ℂ DK) ^ 2 = ((‖DK‖ ^ 4 : ℝ) : ℂ) := by
      calc DK ^ 2 * (starRingEnd ℂ DK) ^ 2 = (DK * starRingEnd ℂ DK) ^ 2 := by ring
        _ = (((‖DK‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [Complex.mul_conj, Complex.sq_norm]
        _ = ((‖DK‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
    have hden_ne : ((‖v ^ 2 - 16‖ ^ 2 * ‖DK‖ ^ 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv16_0))
        (pow_ne_zero 4 (norm_ne_zero_iff.mpr hDK0)))
    rw [div_eq_div_iff (mul_ne_zero hv16_0 (pow_ne_zero 2 hDK0)) hden_ne]
    push_cast
    calc NK ^ 2 * (↑‖v ^ 2 - 16‖ ^ 2 * ↑‖DK‖ ^ 4)
        = NK ^ 2 * (((v ^ 2 - 16) * starRingEnd ℂ (v ^ 2 - 16)) * (DK ^ 2 * (starRingEnd ℂ DK) ^ 2)) := by
          rw [h1, h2]; push_cast; rfl
      _ = NK ^ 2 * starRingEnd ℂ (v ^ 2 - 16) * (starRingEnd ℂ DK) ^ 2 * ((v ^ 2 - 16) * DK ^ 2) := by
          ring
  rw [hK2, Complex.div_ofReal_im]
  have hz_cuy : evalCUY zCUY u y = z := by
    rw [evalCUY_z]; simp only [z, tauCurve, Complex.ofReal_mul]; ring
  have hζ_cuy : evalCUY zetaCUY u y = ζ := by rw [evalCUY_zeta, hζ]
  have hv_cuy : evalCUY vCUY u y = v := by rw [evalCUY_v, hv]
  have hNK_cuy : evalCUY NK_CUY u y = NK := by
    unfold NK_CUY v2CUY
    simp only [evalCUY_mul, evalCUY_add, evalCUY_sub, evalCUY_I, evalCUY_const, hv_cuy, hz_cuy,
      hζ_cuy, NK]
    push_cast; ring
  have hDK_cuy : evalCUY DK_CUY u y = DK := by
    unfold DK_CUY
    simp only [evalCUY_mul, evalCUY_pow, evalCUY_const, hz_cuy, hζ_cuy, DK]
    push_cast; ring
  have him_cuy : (NK ^ 2 * starRingEnd ℂ (v ^ 2 - 16) * (starRingEnd ℂ DK) ^ 2).im =
      evalUY imK_polyUY u y := by
    have h : evalCUY (mulCUY (mulCUY (powCUY NK_CUY 2) (conjCUY (subCUY v2CUY (constCUY 16))))
        (powCUY (conjCUY DK_CUY) 2)) u y =
        NK ^ 2 * starRingEnd ℂ (v ^ 2 - 16) * (starRingEnd ℂ DK) ^ 2 := by
      unfold v2CUY
      simp only [evalCUY_mul, evalCUY_pow, evalCUY_conj, evalCUY_sub, evalCUY_const,
        hNK_cuy, hDK_cuy, hv_cuy]
      simp only [← sq]
      push_cast; rfl
    rw [← h, evalCUY_im]; rfl
  rw [him_cuy]
  have hpoly := P28_curve_poly_id (yCurve_sq_mul hu)
  have hu1 : u - 1 ≠ 0 := by linarith [hu.1]
  have hup1 : u + 1 ≠ 0 := by linarith [hu.1]
  have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
  have him_val : evalUY imK_polyUY u y = -8192 * y * P28 u / ((u - 1) ^ 7 * (u + 1) ^ 3) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 7 hu1) (pow_ne_zero 3 hup1))]
    have hmul : (u - 1) ^ 2 * (u + 1) ^ 6 *
        (evalUY imK_polyUY u y * ((u - 1) ^ 7 * (u + 1) ^ 3)) =
        (u - 1) ^ 2 * (u + 1) ^ 6 * (-8192 * y * P28 u) := by
      calc (u - 1) ^ 2 * (u + 1) ^ 6 * (evalUY imK_polyUY u y * ((u - 1) ^ 7 * (u + 1) ^ 3))
          = (u ^ 2 - 1) ^ 9 * evalUY imK_polyUY u y := by rw [hfac]; ring
        _ = -8192 * y * (u - 1) ^ 2 * (u + 1) ^ 6 * P28 u := hpoly
        _ = (u - 1) ^ 2 * (u + 1) ^ 6 * (-8192 * y * P28 u) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu1) (pow_ne_zero 6 hup1)) hmul
  rw [him_val, div_div]
  ring

-- =========================================================================
-- Part 4: Exact Rational Point Signs at u = 11/4 and u = 59/20 (Lemma 5(4))
-- =========================================================================

-- Reusable sign-comparison helper for X * aS + Y * bS where 2*aS^2 = M + alpha, 2*bS^2 = M - alpha.
private lemma S_ab_relations {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    let z : ℂ := 1 + -(tauCurve u : ℂ) * I
    let aS : ℝ := (SC z).re
    let bS : ℝ := -(SC z).im
    let M : ℝ := Real.sqrt (alphaCurve u ^ 2 + betaCurve u ^ 2)
    0 < aS ∧ 0 < bS ∧ 0 < M ∧
    M ^ 2 = alphaCurve u ^ 2 + betaCurve u ^ 2 ∧
    2 * aS ^ 2 = M + alphaCurve u ∧ 2 * bS ^ 2 = M - alphaCurve u := by
  intro z aS bS M
  have hτ := tauCurve_pos hu
  have hU := neg_I_mul_mem_U_Q4 hτ
  have ⟨_, _, hv2_16, hS_re, hS_im⟩ := curve_zeta_v_S hu
  have haS : 0 < aS := hS_re
  have hbS : 0 < bS := by simp only [bS]; linarith
  have hsq : SC z ^ 2 = (alphaCurve u : ℂ) - (betaCurve u : ℂ) * I :=
    (SC_sq hU.2.1 hU.2.2.1).trans hv2_16
  have ⟨hre, him⟩ := sq_re_im_norm hsq
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, zero_sub] at hre him
  have hnorm_eq : ‖(alphaCurve u : ℂ) - (betaCurve u : ℂ) * I‖ = M := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [M, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_sub]
    congr 1; ring
  have h2a : 2 * aS ^ 2 = M + alphaCurve u := by
    rw [← hnorm_eq]; exact hre
  have hprod : 2 * aS * bS = betaCurve u := by simp only [aS, bS]; linarith
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by nlinarith [betaCurve_pos hu])
  have hM2 : M ^ 2 = alphaCurve u ^ 2 + betaCurve u ^ 2 := Real.sq_sqrt (by positivity)
  have h2b : 2 * bS ^ 2 = M - alphaCurve u := by
    have hmul : (2 * aS ^ 2) * (2 * bS ^ 2) = (2 * aS ^ 2) * (M - alphaCurve u) := by
      calc (2 * aS ^ 2) * (2 * bS ^ 2) = (2 * aS * bS) ^ 2 := by ring
        _ = betaCurve u ^ 2 := by rw [hprod]
        _ = M ^ 2 - alphaCurve u ^ 2 := by linarith [hM2]
        _ = (M + alphaCurve u) * (M - alphaCurve u) := by ring
        _ = (2 * aS ^ 2) * (M - alphaCurve u) := by rw [h2a]
    exact mul_left_cancel₀ (by positivity : 2 * aS ^ 2 ≠ 0) hmul
  exact ⟨haS, hbS, hM_pos, hM2, h2a, h2b⟩

private lemma lincomb_pos_of_disc_pos {aS bS M α β X Y : ℝ}
    (haS : 0 < aS) (hbS : 0 < bS) (hM : 0 < M) (hα : α < 0)
    (hM2 : M ^ 2 = α ^ 2 + β ^ 2) (h2a : 2 * aS ^ 2 = M + α) (h2b : 2 * bS ^ 2 = M - α)
    (hX : 0 < X) (hC1 : 0 < X ^ 2 - Y ^ 2)
    (hD : 0 < (X ^ 2 - Y ^ 2) ^ 2 * (α ^ 2 + β ^ 2) - ((X ^ 2 + Y ^ 2) * α) ^ 2) :
    0 < X * aS + Y * bS := by
  by_cases hY : 0 ≤ Y
  · nlinarith
  · have hC1M : 0 < (X ^ 2 - Y ^ 2) * M := mul_pos hC1 hM
    have hC2_neg : (X ^ 2 + Y ^ 2) * α < 0 := mul_neg_of_pos_of_neg (by nlinarith) hα
    have hdiff_pos : 0 < (X ^ 2 - Y ^ 2) * M + (X ^ 2 + Y ^ 2) * α := by
      have hsq : ((X ^ 2 + Y ^ 2) * α) ^ 2 < ((X ^ 2 - Y ^ 2) * M) ^ 2 := by
        rw [mul_pow (X ^ 2 - Y ^ 2) M 2, hM2]; linarith
      nlinarith
    have hsq_lt : (Y * bS) ^ 2 < (X * aS) ^ 2 := by
      have : 2 * ((X * aS) ^ 2 - (Y * bS) ^ 2) = (X ^ 2 - Y ^ 2) * M + (X ^ 2 + Y ^ 2) * α := by
        linear_combination X ^ 2 * h2a - Y ^ 2 * h2b
      linarith
    have hXa : 0 < X * aS := mul_pos hX haS
    have hYb : Y * bS < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hY) hbS
    nlinarith

private lemma lincomb_neg_of_disc_pos {aS bS M α β X Y : ℝ}
    (haS : 0 < aS) (hbS : 0 < bS) (hM : 0 < M) (hα : α < 0)
    (hM2 : M ^ 2 = α ^ 2 + β ^ 2) (h2a : 2 * aS ^ 2 = M + α) (h2b : 2 * bS ^ 2 = M - α)
    (hX : X < 0) (hC1 : 0 < X ^ 2 - Y ^ 2)
    (hD : 0 < (X ^ 2 - Y ^ 2) ^ 2 * (α ^ 2 + β ^ 2) - ((X ^ 2 + Y ^ 2) * α) ^ 2) :
    X * aS + Y * bS < 0 := by
  have h := lincomb_pos_of_disc_pos haS hbS hM hα hM2 h2a h2b (X := -X) (Y := -Y)
    (by linarith) (by simpa using hC1) (by simpa using hD)
  linarith

private lemma lincomb_pos_of_disc_neg {aS bS M α β X Y : ℝ}
    (haS : 0 < aS) (hbS : 0 < bS) (hM : 0 < M) (hα : α < 0)
    (hM2 : M ^ 2 = α ^ 2 + β ^ 2) (h2a : 2 * aS ^ 2 = M + α) (h2b : 2 * bS ^ 2 = M - α)
    (hY : 0 < Y) (hC1 : 0 < X ^ 2 - Y ^ 2)
    (hD : (X ^ 2 - Y ^ 2) ^ 2 * (α ^ 2 + β ^ 2) - ((X ^ 2 + Y ^ 2) * α) ^ 2 < 0) :
    0 < X * aS + Y * bS := by
  by_cases hX : 0 ≤ X
  · nlinarith
  · have hC1M : 0 < (X ^ 2 - Y ^ 2) * M := mul_pos hC1 hM
    have hC2_neg : (X ^ 2 + Y ^ 2) * α < 0 := mul_neg_of_pos_of_neg (by nlinarith) hα
    have hdiff_neg : (X ^ 2 - Y ^ 2) * M + (X ^ 2 + Y ^ 2) * α < 0 := by
      have hsq : ((X ^ 2 - Y ^ 2) * M) ^ 2 < ((X ^ 2 + Y ^ 2) * α) ^ 2 := by
        rw [mul_pow (X ^ 2 - Y ^ 2) M 2, hM2]; linarith
      nlinarith
    have hsq_lt : (X * aS) ^ 2 < (Y * bS) ^ 2 := by
      have : 2 * ((X * aS) ^ 2 - (Y * bS) ^ 2) = (X ^ 2 - Y ^ 2) * M + (X ^ 2 + Y ^ 2) * α := by
        linear_combination X ^ 2 * h2a - Y ^ 2 * h2b
      linarith
    have hXa : X * aS < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hX) haS
    have hYb : 0 < Y * bS := mul_pos hY hbS
    nlinarith

-- Explicit positive-denominator real/imaginary parts of 1 - Phi and W at any u in (1, 3).
private lemma Phi_W_re_im_lincomb {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 3) :
    let z : ℂ := 1 + -(tauCurve u : ℂ) * I
    let v : ℂ := vC z
    let ζ : ℂ := zetaC z
    let aS : ℝ := (SC z).re
    let bS : ℝ := -(SC z).im
    let Aphi : ℂ := v * (starRingEnd ℂ z) ^ 2
    let AW : ℂ := 2 * I * (v ^ 2 - 24) * (starRingEnd ℂ z) ^ 3 * starRingEnd ℂ ζ
    (1 - Phi (tauCurve u)).re * (4 * ‖z‖ ^ 4) = Aphi.re * aS + Aphi.im * bS ∧
    (Phi (tauCurve u)).im * (4 * ‖z‖ ^ 4) = -Aphi.im * aS + Aphi.re * bS ∧
    (W (tauCurve u)).re * (‖SC z‖ ^ 2 * ‖z‖ ^ 6 * ‖ζ‖ ^ 2) = AW.re * aS - AW.im * bS ∧
    (W (tauCurve u)).im * (‖SC z‖ ^ 2 * ‖z‖ ^ 6 * ‖ζ‖ ^ 2) = AW.im * aS + AW.re * bS := by
  intro z v ζ aS bS Aphi AW
  have hτ := tauCurve_pos hu
  have hU := neg_I_mul_mem_U_Q4 hτ
  have hS0 : SC z ≠ 0 := SC_ne_zero hU.2.1 hU.2.2.1
  have hz0 : z ≠ 0 := hU.2.2.2.1
  have hζ0 : ζ ≠ 0 := hU.2.2.2.2
  have h1Phi : 1 - Phi (tauCurve u) = Aphi * SC z / ((4 * ‖z‖ ^ 4 : ℝ) : ℂ) := by
    have h1 : 1 - Phi (tauCurve u) = v * SC z / (4 * z ^ 2) := by unfold Phi PC; ring
    rw [h1]
    have hz2 : z ^ 2 * (starRingEnd ℂ z) ^ 2 = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
      calc z ^ 2 * (starRingEnd ℂ z) ^ 2 = (z * starRingEnd ℂ z) ^ 2 := by ring
        _ = (((‖z‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [Complex.mul_conj, Complex.sq_norm]
        _ = ((‖z‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
    have hden : ((4 * ‖z‖ ^ 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 4 (norm_ne_zero_iff.mpr hz0)))
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)) hden]
    simp only [Aphi]
    calc v * SC z * ((4 * ‖z‖ ^ 4 : ℝ) : ℂ)
        = 4 * v * SC z * (z ^ 2 * (starRingEnd ℂ z) ^ 2) := by rw [hz2]; push_cast; ring
      _ = v * (starRingEnd ℂ z) ^ 2 * SC z * (4 * z ^ 2) := by ring
  have hW : W (tauCurve u) = AW * starRingEnd ℂ (SC z) /
      ((‖SC z‖ ^ 2 * ‖z‖ ^ 6 * ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : W (tauCurve u) = 2 * I * (v ^ 2 - 24) / (SC z * z ^ 3 * ζ) := by
      unfold W BC; ring
    rw [h1]
    have hcS : SC z * starRingEnd ℂ (SC z) = ((‖SC z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    have hcζ : ζ * starRingEnd ℂ ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    have hcz : z ^ 3 * (starRingEnd ℂ z) ^ 3 = ((‖z‖ ^ 6 : ℝ) : ℂ) := by
      calc z ^ 3 * (starRingEnd ℂ z) ^ 3 = (z * starRingEnd ℂ z) ^ 3 := by ring
        _ = (((‖z‖ ^ 2 : ℝ) : ℂ)) ^ 3 := by rw [Complex.mul_conj, Complex.sq_norm]
        _ = ((‖z‖ ^ 6 : ℝ) : ℂ) := by push_cast; ring
    have hden : ((‖SC z‖ ^ 2 * ‖z‖ ^ 6 * ‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hS0))
        (pow_ne_zero 6 (norm_ne_zero_iff.mpr hz0)))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ0)))
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hS0 (pow_ne_zero 3 hz0)) hζ0) hden]
    simp only [AW]; push_cast
    calc 2 * I * (v ^ 2 - 24) * (↑‖SC z‖ ^ 2 * ↑‖z‖ ^ 6 * ↑‖ζ‖ ^ 2)
        = 2 * I * (v ^ 2 - 24) *
          ((SC z * starRingEnd ℂ (SC z)) * (z ^ 3 * (starRingEnd ℂ z) ^ 3) *
            (ζ * starRingEnd ℂ ζ)) := by rw [hcS, hcz, hcζ]; push_cast; rfl
      _ = 2 * I * (v ^ 2 - 24) * (starRingEnd ℂ z) ^ 3 * starRingEnd ℂ ζ * starRingEnd ℂ (SC z) *
          (SC z * z ^ 3 * ζ) := by ring
  have h4z : 4 * ‖z‖ ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 (norm_ne_zero_iff.mpr hz0))
  have hdenW : ‖SC z‖ ^ 2 * ‖z‖ ^ 6 * ‖ζ‖ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hS0))
      (pow_ne_zero 6 (norm_ne_zero_iff.mpr hz0))) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ0))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1Phi, Complex.div_ofReal_re, div_mul_cancel₀ _ h4z, Complex.mul_re]
    simp only [aS, bS]; ring
  · have : (Phi (tauCurve u)).im = -(1 - Phi (tauCurve u)).im := by simp
    rw [this, h1Phi, Complex.div_ofReal_im, neg_mul, div_mul_cancel₀ _ h4z, Complex.mul_im]
    simp only [aS, bS]; ring
  · rw [hW, Complex.div_ofReal_re, div_mul_cancel₀ _ hdenW, Complex.mul_re]
    simp only [Complex.conj_re, Complex.conj_im, aS, bS]
  · rw [hW, Complex.div_ofReal_im, div_mul_cancel₀ _ hdenW, Complex.mul_im]
    simp only [Complex.conj_re, Complex.conj_im, aS, bS]; ring

-- Fast kernel-decidable integer discriminant helpers for large rational comparisons.
private lemma rat_sub_pos (nx dx ny dy : ℤ) (hdx : 0 < dx) (hdy : 0 < dy)
    (hcert : decide (ny * dx < nx * dy) = true) :
    0 < ((nx : ℝ) / (dx : ℝ)) - ((ny : ℝ) / (dy : ℝ)) := by
  have hdxR : (0 : ℝ) < (dx : ℝ) := Int.cast_pos.mpr hdx
  have hdyR : (0 : ℝ) < (dy : ℝ) := Int.cast_pos.mpr hdy
  have hlt : ((ny * dx : ℤ) : ℝ) < ((nx * dy : ℤ) : ℝ) :=
    Int.cast_lt.mpr (of_decide_eq_true hcert)
  push_cast at hlt
  rw [sub_pos, div_lt_div_iff₀ hdyR hdxR]; exact hlt

private lemma rat_disc_pos (nx dx ny dy nα dα nαβ dαβ : ℤ)
    (hdx : 0 < dx) (hdy : 0 < dy) (hdα : 0 < dα) (hdαβ : 0 < dαβ)
    (hcert : decide ((nx * dy + ny * dx) ^ 2 * nα ^ 2 * dαβ <
      (nx * dy - ny * dx) ^ 2 * nαβ * dα ^ 2) = true) :
    0 < (((nx : ℝ) / (dx : ℝ)) - ((ny : ℝ) / (dy : ℝ))) ^ 2 * ((nαβ : ℝ) / (dαβ : ℝ)) -
      ((((nx : ℝ) / (dx : ℝ)) + ((ny : ℝ) / (dy : ℝ))) * ((nα : ℝ) / (dα : ℝ))) ^ 2 := by
  have hdxR : (0 : ℝ) < (dx : ℝ) := Int.cast_pos.mpr hdx
  have hdyR : (0 : ℝ) < (dy : ℝ) := Int.cast_pos.mpr hdy
  have hdαR : (0 : ℝ) < (dα : ℝ) := Int.cast_pos.mpr hdα
  have hdαβR : (0 : ℝ) < (dαβ : ℝ) := Int.cast_pos.mpr hdαβ
  have hlt : (((nx * dy + ny * dx) ^ 2 * nα ^ 2 * dαβ : ℤ) : ℝ) <
      (((nx * dy - ny * dx) ^ 2 * nαβ * dα ^ 2 : ℤ) : ℝ) :=
    Int.cast_lt.mpr (of_decide_eq_true hcert)
  push_cast at hlt
  have hden : (0 : ℝ) < (dx : ℝ) ^ 2 * (dy : ℝ) ^ 2 * (dα : ℝ) ^ 2 * (dαβ : ℝ) := by positivity
  have hrew : (((nx : ℝ) / (dx : ℝ)) - ((ny : ℝ) / (dy : ℝ))) ^ 2 * ((nαβ : ℝ) / (dαβ : ℝ)) -
      ((((nx : ℝ) / (dx : ℝ)) + ((ny : ℝ) / (dy : ℝ))) * ((nα : ℝ) / (dα : ℝ))) ^ 2 =
      (((nx : ℝ) * (dy : ℝ) - (ny : ℝ) * (dx : ℝ)) ^ 2 * (nαβ : ℝ) * (dα : ℝ) ^ 2 -
        ((nx : ℝ) * (dy : ℝ) + (ny : ℝ) * (dx : ℝ)) ^ 2 * (nα : ℝ) ^ 2 * (dαβ : ℝ)) /
      ((dx : ℝ) ^ 2 * (dy : ℝ) ^ 2 * (dα : ℝ) ^ 2 * (dαβ : ℝ)) := by
    field_simp [hdxR.ne', hdyR.ne', hdαR.ne', hdαβR.ne']
  rw [hrew]
  exact div_pos (by linarith) hden

private lemma rat_disc_neg (nx dx ny dy nα dα nαβ dαβ : ℤ)
    (hdx : 0 < dx) (hdy : 0 < dy) (hdα : 0 < dα) (hdαβ : 0 < dαβ)
    (hcert : decide ((nx * dy - ny * dx) ^ 2 * nαβ * dα ^ 2 <
      (nx * dy + ny * dx) ^ 2 * nα ^ 2 * dαβ) = true) :
    (((nx : ℝ) / (dx : ℝ)) - ((ny : ℝ) / (dy : ℝ))) ^ 2 * ((nαβ : ℝ) / (dαβ : ℝ)) -
      ((((nx : ℝ) / (dx : ℝ)) + ((ny : ℝ) / (dy : ℝ))) * ((nα : ℝ) / (dα : ℝ))) ^ 2 < 0 := by
  have hdxR : (0 : ℝ) < (dx : ℝ) := Int.cast_pos.mpr hdx
  have hdyR : (0 : ℝ) < (dy : ℝ) := Int.cast_pos.mpr hdy
  have hdαR : (0 : ℝ) < (dα : ℝ) := Int.cast_pos.mpr hdα
  have hdαβR : (0 : ℝ) < (dαβ : ℝ) := Int.cast_pos.mpr hdαβ
  have hlt : (((nx * dy - ny * dx) ^ 2 * nαβ * dα ^ 2 : ℤ) : ℝ) <
      (((nx * dy + ny * dx) ^ 2 * nα ^ 2 * dαβ : ℤ) : ℝ) :=
    Int.cast_lt.mpr (of_decide_eq_true hcert)
  push_cast at hlt
  have hden : (0 : ℝ) < (dx : ℝ) ^ 2 * (dy : ℝ) ^ 2 * (dα : ℝ) ^ 2 * (dαβ : ℝ) := by positivity
  have hrew : (((nx : ℝ) / (dx : ℝ)) - ((ny : ℝ) / (dy : ℝ))) ^ 2 * ((nαβ : ℝ) / (dαβ : ℝ)) -
      ((((nx : ℝ) / (dx : ℝ)) + ((ny : ℝ) / (dy : ℝ))) * ((nα : ℝ) / (dα : ℝ))) ^ 2 =
      (((nx : ℝ) * (dy : ℝ) - (ny : ℝ) * (dx : ℝ)) ^ 2 * (nαβ : ℝ) * (dα : ℝ) ^ 2 -
        ((nx : ℝ) * (dy : ℝ) + (ny : ℝ) * (dx : ℝ)) ^ 2 * (nα : ℝ) ^ 2 * (dαβ : ℝ)) /
      ((dx : ℝ) ^ 2 * (dy : ℝ) ^ 2 * (dα : ℝ) ^ 2 * (dαβ : ℝ)) := by
    field_simp [hdxR.ne', hdyR.ne', hdαR.ne', hdαβR.ne']
  rw [hrew]
  exact div_neg_of_neg_of_pos (by linarith) hden

-- Exact rational point values of Aphi and AW at u = 11/4 and u = 59/20.
lemma point_signs_11_4 :
    let τ := tauCurve (11 / 4)
    (W τ).re < 0 ∧ 0 < (W τ).im ∧ 0 < (1 - Phi τ).re ∧ (Phi τ).im < 0 := by
  have hu : (11 / 4 : ℝ) ∈ Ioo (1 : ℝ) 3 := by constructor <;> norm_num
  have hy2 : yCurve (11 / 4) ^ 2 = 23 / 105 := by rw [yCurve_sq hu]; norm_num
  have hy : 0 < yCurve (11 / 4) := yCurve_pos hu
  have hα : alphaCurve (11 / 4) = -281 / 56 := by unfold alphaCurve; norm_num
  have hβ_eq : betaCurve (11 / 4) = (225 / 8) * yCurve (11 / 4) := by unfold betaCurve; ring
  have hβ2 : betaCurve (11 / 4) ^ 2 = 77625 / 448 := by
    unfold betaCurve; rw [mul_pow, hy2]; norm_num
  have hαβ : alphaCurve (11 / 4) ^ 2 + betaCurve (11 / 4) ^ 2 = 9724 / 49 := by
    rw [hα, hβ2]; norm_num
  have ⟨hζ, hv, hv2_16, _, _⟩ := curve_zeta_v_S hu
  have ⟨haS, hbS, hM, hM2, h2a, h2b⟩ := S_ab_relations hu
  have ⟨h1Phi_re, hPhi_im, hW_re, hW_im⟩ := Phi_W_re_im_lincomb hu
  set z : ℂ := 1 + -(tauCurve (11 / 4) : ℂ) * I
  set y : ℝ := yCurve (11 / 4)
  set Aphi : ℂ := vC z * (starRingEnd ℂ z) ^ 2
  set AW : ℂ := 2 * I * (vC z ^ 2 - 24) * (starRingEnd ℂ z) ^ 3 * starRingEnd ℂ (zetaC z)
  have hz_bar : starRingEnd ℂ z = (1 : ℂ) + ((11 / 4 * y : ℝ) : ℂ) * I := by
    simp only [z, tauCurve, map_add, map_one, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hζ_bar : starRingEnd ℂ (zetaC z) = ((11 / 4 : ℝ) : ℂ) + (y : ℂ) * I := by
    rw [hζ]; simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hzb2_re : ((starRingEnd ℂ z) ^ 2).re = 1 - (121 / 16) * (23 / 105) := by
    rw [hz_bar, sq, Complex.mul_re]; simp; linear_combination -(121 / 16) * hy2.symm
  have hzb2_im : ((starRingEnd ℂ z) ^ 2).im = (11 / 2) * y := by
    rw [hz_bar, sq, Complex.mul_im]; simp; ring
  have hv_re : (vC z).re = 15 / 4 := by rw [hv]; simp; norm_num
  have hv_im : (vC z).im = -(15 / 4) * y := by
    rw [hv]; simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]; ring
  have hAphi_re : Aphi.re = 921 / 448 := by
    simp only [Aphi, Complex.mul_re, hv_re, hv_im, hzb2_re, hzb2_im]
    linear_combination (165 / 8) * hy2
  have hAphi_im : Aphi.im = (10343 / 448) * y := by
    simp only [Aphi, Complex.mul_im, hv_re, hv_im, hzb2_re, hzb2_im]
    ring
  have hw1_re : (vC z ^ 2 - 24).re = -729 / 56 := by
    rw [show vC z ^ 2 - 24 = (vC z ^ 2 - 16) - 8 by ring, hv2_16]
    simp [hα]; norm_num
  have hw1_im : (vC z ^ 2 - 24).im = -(225 / 8) * y := by
    rw [show vC z ^ 2 - 24 = (vC z ^ 2 - 16) - 8 by ring, hv2_16]
    simp [hβ_eq]
  set w2 : ℂ := (starRingEnd ℂ z) ^ 2 * (starRingEnd ℂ z * starRingEnd ℂ (zetaC z))
  have hzz_re : (starRingEnd ℂ z * starRingEnd ℂ (zetaC z)).re = 11 / 4 - (11 / 4) * (23 / 105) := by
    rw [hz_bar, hζ_bar, Complex.mul_re]; simp; linear_combination -(11 / 4) * hy2.symm
  have hzz_im : (starRingEnd ℂ z * starRingEnd ℂ (zetaC z)).im = (137 / 16) * y := by
    rw [hz_bar, hζ_bar, Complex.mul_im]; simp; ring
  have hw2_re : w2.re = -2068429 / 176400 := by
    simp only [w2, Complex.mul_re, hzb2_re, hzb2_im, hzz_re, hzz_im]
    linear_combination -(1507 / 32) * hy2
  have hw2_im : w2.im = (166393 / 26880) * y := by
    simp only [w2, Complex.mul_im, hzb2_re, hzb2_im, hzz_re, hzz_im]
    ring
  have hAW_fac : AW = 2 * I * ((vC z ^ 2 - 24) * w2) := by simp only [AW, w2]; ring
  have hAW_re : AW.re = (-125040821 / 250880) * y := by
    rw [hAW_fac, Complex.mul_re, Complex.mul_re, Complex.mul_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, hw1_re, hw1_im, hw2_re, hw2_im]
    ring
  have hAW_im : AW.im = 3350415809 / 8780800 := by
    rw [hAW_fac, Complex.mul_im, Complex.mul_re, Complex.mul_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, hw1_re, hw1_im, hw2_re, hw2_im]
    have hmul : (-(225 / 8) * y) * (166393 / 26880 * y) = -(225 / 8) * (166393 / 26880) * y ^ 2 := by ring
    rw [hmul, hy2]; norm_num
  have hτ := tauCurve_pos hu
  have hU := neg_I_mul_mem_U_Q4 hτ
  have hdenPhi : 0 < 4 * ‖z‖ ^ 4 := mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hU.2.2.2.1) 4)
  have hdenW : 0 < ‖SC z‖ ^ 2 * ‖z‖ ^ 6 * ‖zetaC z‖ ^ 2 :=
    mul_pos (mul_pos (pow_pos (norm_pos_iff.mpr (SC_ne_zero hU.2.1 hU.2.2.1)) 2)
      (pow_pos (norm_pos_iff.mpr hU.2.2.2.1) 6)) (pow_pos (norm_pos_iff.mpr hU.2.2.2.2) 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hneg : AW.re * (SC z).re - AW.im * (-(SC z).im) < 0 := by
      rw [hAW_re, hAW_im]
      have h1 : (-125040821 / 250880 * y) * (SC z).re < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hy) haS
      have h2 : 0 < (3350415809 / 8780800 : ℝ) * (-(SC z).im) := mul_pos (by norm_num) hbS
      linarith
    exact neg_pos.mp ((mul_pos_iff_of_pos_right hdenW).mp (by rw [neg_mul, hW_re]; linarith))
  · have hpos : 0 < AW.im * (SC z).re + AW.re * (-(SC z).im) := by
      have hX2 : AW.im ^ 2 = ((3350415809 ^ 2 : ℤ) : ℝ) / ((8780800 ^ 2 : ℤ) : ℝ) := by
        rw [hAW_im]; norm_num
      have hY2 : AW.re ^ 2 = ((125040821 ^ 2 * 23 : ℤ) : ℝ) / ((250880 ^ 2 * 105 : ℤ) : ℝ) := by
        rw [hAW_re, mul_pow, hy2]; norm_num
      apply lincomb_pos_of_disc_pos haS hbS hM (alphaCurve_neg hu) hM2 h2a h2b
      · rw [hAW_im]; norm_num
      · rw [hX2, hY2]
        exact rat_sub_pos (3350415809 ^ 2) (8780800 ^ 2) (125040821 ^ 2 * 23) (250880 ^ 2 * 105)
          (by norm_num) (by norm_num) (by decide)
      · rw [hX2, hY2, hαβ, hα]
        simpa only [Int.cast_neg, Int.cast_ofNat] using
          rat_disc_pos (3350415809 ^ 2) (8780800 ^ 2) (125040821 ^ 2 * 23) (250880 ^ 2 * 105)
            (-281) 56 9724 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    exact (mul_pos_iff_of_pos_right hdenW).mp (hW_im.symm ▸ hpos)
  · have hpos : 0 < Aphi.re * (SC z).re + Aphi.im * (-(SC z).im) := by
      rw [hAphi_re, hAphi_im]
      have h1 : 0 < (921 / 448 : ℝ) * (SC z).re := mul_pos (by norm_num) haS
      have h2 : 0 < (10343 / 448 * y) * (-(SC z).im) := mul_pos (mul_pos (by norm_num) hy) hbS
      linarith
    exact (mul_pos_iff_of_pos_right hdenPhi).mp (h1Phi_re.symm ▸ hpos)
  · have hneg : -Aphi.im * (SC z).re + Aphi.re * (-(SC z).im) < 0 := by
      have hX2 : (-Aphi.im) ^ 2 = ((10343 ^ 2 * 23 : ℤ) : ℝ) / ((448 ^ 2 * 105 : ℤ) : ℝ) := by
        rw [neg_sq, hAphi_im, mul_pow, hy2]; norm_num
      have hY2 : Aphi.re ^ 2 = ((921 ^ 2 : ℤ) : ℝ) / ((448 ^ 2 : ℤ) : ℝ) := by
        rw [hAphi_re]; norm_num
      apply lincomb_neg_of_disc_pos haS hbS hM (alphaCurve_neg hu) hM2 h2a h2b
      · rw [hAphi_im]; exact neg_lt_zero.mpr (mul_pos (by norm_num) hy)
      · rw [hX2, hY2]
        exact rat_sub_pos (10343 ^ 2 * 23) (448 ^ 2 * 105) (921 ^ 2) (448 ^ 2)
          (by norm_num) (by norm_num) (by decide)
      · rw [hX2, hY2, hαβ, hα]
        simpa only [Int.cast_neg, Int.cast_ofNat] using
          rat_disc_pos (10343 ^ 2 * 23) (448 ^ 2 * 105) (921 ^ 2) (448 ^ 2)
            (-281) 56 9724 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    exact neg_pos.mp ((mul_pos_iff_of_pos_right hdenPhi).mp (by rw [neg_mul, hPhi_im]; linarith))

lemma point_signs_59_20 :
    let τ := tauCurve (59 / 20)
    0 < (W τ).re ∧ 0 < (W τ).im ∧ 0 < (1 - Phi τ).re ∧ 0 < (Phi τ).im := by
  have hu : (59 / 20 : ℝ) ∈ Ioo (1 : ℝ) 3 := by constructor <;> norm_num
  have hy2 : yCurve (59 / 20) ^ 2 = 119 / 3081 := by rw [yCurve_sq hu]; norm_num
  have hy : 0 < yCurve (59 / 20) := yCurve_pos hu
  have hα : alphaCurve (59 / 20) = -7801 / 7800 := by unfold alphaCurve; norm_num
  have hβ_eq : betaCurve (59 / 20) = (6241 / 200) * yCurve (59 / 20) := by unfold betaCurve; ring
  have hβ2 : betaCurve (59 / 20) ^ 2 = 58671641 / 1560000 := by
    unfold betaCurve; rw [mul_pow, hy2]; norm_num
  have hαβ : alphaCurve (59 / 20) ^ 2 + betaCurve (59 / 20) ^ 2 = 1468156 / 38025 := by
    rw [hα, hβ2]; norm_num
  have ⟨hζ, hv, hv2_16, _, _⟩ := curve_zeta_v_S hu
  have ⟨haS, hbS, hM, hM2, h2a, h2b⟩ := S_ab_relations hu
  have ⟨h1Phi_re, hPhi_im, hW_re, hW_im⟩ := Phi_W_re_im_lincomb hu
  set z : ℂ := 1 + -(tauCurve (59 / 20) : ℂ) * I
  set y : ℝ := yCurve (59 / 20)
  set Aphi : ℂ := vC z * (starRingEnd ℂ z) ^ 2
  set AW : ℂ := 2 * I * (vC z ^ 2 - 24) * (starRingEnd ℂ z) ^ 3 * starRingEnd ℂ (zetaC z)
  have hz_bar : starRingEnd ℂ z = (1 : ℂ) + ((59 / 20 * y : ℝ) : ℂ) * I := by
    simp only [z, tauCurve, map_add, map_one, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hζ_bar : starRingEnd ℂ (zetaC z) = ((59 / 20 : ℝ) : ℂ) + (y : ℂ) * I := by
    rw [hζ]; simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hzb2_re : ((starRingEnd ℂ z) ^ 2).re = 1 - (3481 / 400) * (119 / 3081) := by
    rw [hz_bar, sq, Complex.mul_re]; simp; linear_combination -(3481 / 400) * hy2.symm
  have hzb2_im : ((starRingEnd ℂ z) ^ 2).im = (59 / 10) * y := by
    rw [hz_bar, sq, Complex.mul_im]; simp; ring
  have hv_re : (vC z).re = 79 / 20 := by rw [hv]; simp; norm_num
  have hv_im : (vC z).im = -(79 / 20) * y := by
    rw [hv]; simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]; ring
  have hAphi_re : Aphi.re = 1099001 / 312000 := by
    simp only [Aphi, Complex.mul_re, hv_re, hv_im, hzb2_re, hzb2_im]
    linear_combination (4661 / 200) * hy2
  have hAphi_im : Aphi.im = (6452999 / 312000) * y := by
    simp only [Aphi, Complex.mul_im, hv_re, hv_im, hzb2_re, hzb2_im]
    ring
  have hw1_re : (vC z ^ 2 - 24).re = -70201 / 7800 := by
    rw [show vC z ^ 2 - 24 = (vC z ^ 2 - 16) - 8 by ring, hv2_16]
    simp [hα]; norm_num
  have hw1_im : (vC z ^ 2 - 24).im = -(6241 / 200) * y := by
    rw [show vC z ^ 2 - 24 = (vC z ^ 2 - 16) - 8 by ring, hv2_16]
    simp [hβ_eq]
  set w2 : ℂ := (starRingEnd ℂ z) ^ 2 * (starRingEnd ℂ z * starRingEnd ℂ (zetaC z))
  have hzz_re : (starRingEnd ℂ z * starRingEnd ℂ (zetaC z)).re = 59 / 20 - (59 / 20) * (119 / 3081) := by
    rw [hz_bar, hζ_bar, Complex.mul_re]; simp; linear_combination -(59 / 20) * hy2.symm
  have hzz_im : (starRingEnd ℂ z * starRingEnd ℂ (zetaC z)).im = (3881 / 400) * y := by
    rw [hz_bar, hζ_bar, Complex.mul_im]; simp; ring
  have hw2_re : w2.re = -6231270781 / 18985122000 := by
    simp only [w2, Complex.mul_re, hzb2_re, hzb2_im, hzz_re, hzz_im]
    linear_combination -(228979 / 4000) * hy2
  have hw2_im : w2.im = (11423860441 / 492960000) * y := by
    simp only [w2, Complex.mul_im, hzb2_re, hzb2_im, hzz_re, hzz_im]
    ring
  have hAW_fac : AW = 2 * I * ((vC z ^ 2 - 24) * w2) := by simp only [AW, w2]; ring
  have hAW_re : AW.re = (762584795482721 / 1922544000000) * y := by
    rw [hAW_fac, Complex.mul_re, Complex.mul_re, Complex.mul_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, hw1_re, hw1_im, hw2_re, hw2_im]
    ring
  have hAW_im : AW.im = 365881503897754601 / 5923358064000000 := by
    rw [hAW_fac, Complex.mul_im, Complex.mul_re, Complex.mul_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, hw1_re, hw1_im, hw2_re, hw2_im]
    have hmul : (-(6241 / 200) * y) * (11423860441 / 492960000 * y) =
        -(6241 / 200) * (11423860441 / 492960000) * y ^ 2 := by ring
    rw [hmul, hy2]; norm_num
  have hτ := tauCurve_pos hu
  have hU := neg_I_mul_mem_U_Q4 hτ
  have hdenPhi : 0 < 4 * ‖z‖ ^ 4 := mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hU.2.2.2.1) 4)
  have hdenW : 0 < ‖SC z‖ ^ 2 * ‖z‖ ^ 6 * ‖zetaC z‖ ^ 2 :=
    mul_pos (mul_pos (pow_pos (norm_pos_iff.mpr (SC_ne_zero hU.2.1 hU.2.2.1)) 2)
      (pow_pos (norm_pos_iff.mpr hU.2.2.2.1) 6)) (pow_pos (norm_pos_iff.mpr hU.2.2.2.2) 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : 0 < AW.re * (SC z).re + (-AW.im) * (-(SC z).im) := by
      have hX2 : AW.re ^ 2 = ((762584795482721 ^ 2 * 119 : ℤ) : ℝ) / ((1922544000000 ^ 2 * 3081 : ℤ) : ℝ) := by
        rw [hAW_re, mul_pow, hy2]; norm_num
      have hY2 : (-AW.im) ^ 2 = ((365881503897754601 ^ 2 : ℤ) : ℝ) / ((5923358064000000 ^ 2 : ℤ) : ℝ) := by
        rw [neg_sq, hAW_im]; norm_num
      apply lincomb_pos_of_disc_pos haS hbS hM (alphaCurve_neg hu) hM2 h2a h2b
      · rw [hAW_re]; exact mul_pos (by norm_num) hy
      · rw [hX2, hY2]
        exact rat_sub_pos (762584795482721 ^ 2 * 119) (1922544000000 ^ 2 * 3081)
          (365881503897754601 ^ 2) (5923358064000000 ^ 2)
          (by norm_num) (by norm_num) (by decide)
      · rw [hX2, hY2, hαβ, hα]
        simpa only [Int.cast_neg, Int.cast_ofNat] using
          rat_disc_pos (762584795482721 ^ 2 * 119) (1922544000000 ^ 2 * 3081)
            (365881503897754601 ^ 2) (5923358064000000 ^ 2)
            (-7801) 7800 1468156 38025 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by decide)
    have hrew : AW.re * (SC z).re - AW.im * (-(SC z).im) =
        AW.re * (SC z).re + (-AW.im) * (-(SC z).im) := by ring
    exact (mul_pos_iff_of_pos_right hdenW).mp (hW_re.symm ▸ hrew.symm ▸ hpos)
  · have hpos : 0 < AW.im * (SC z).re + AW.re * (-(SC z).im) := by
      rw [hAW_im, hAW_re]
      have h1 : 0 < (365881503897754601 / 5923358064000000 : ℝ) * (SC z).re := mul_pos (by norm_num) haS
      have h2 : 0 < (762584795482721 / 1922544000000 * y) * (-(SC z).im) :=
        mul_pos (mul_pos (by norm_num) hy) hbS
      linarith
    exact (mul_pos_iff_of_pos_right hdenW).mp (hW_im.symm ▸ hpos)
  · have hpos : 0 < Aphi.re * (SC z).re + Aphi.im * (-(SC z).im) := by
      rw [hAphi_re, hAphi_im]
      have h1 : 0 < (1099001 / 312000 : ℝ) * (SC z).re := mul_pos (by norm_num) haS
      have h2 : 0 < (6452999 / 312000 * y) * (-(SC z).im) := mul_pos (mul_pos (by norm_num) hy) hbS
      linarith
    exact (mul_pos_iff_of_pos_right hdenPhi).mp (h1Phi_re.symm ▸ hpos)
  · have hpos : 0 < -Aphi.im * (SC z).re + Aphi.re * (-(SC z).im) := by
      have hX2 : (-Aphi.im) ^ 2 = ((6452999 ^ 2 * 119 : ℤ) : ℝ) / ((312000 ^ 2 * 3081 : ℤ) : ℝ) := by
        rw [neg_sq, hAphi_im, mul_pow, hy2]; norm_num
      have hY2 : Aphi.re ^ 2 = ((1099001 ^ 2 : ℤ) : ℝ) / ((312000 ^ 2 : ℤ) : ℝ) := by
        rw [hAphi_re]; norm_num
      apply lincomb_pos_of_disc_neg haS hbS hM (alphaCurve_neg hu) hM2 h2a h2b
      · rw [hAphi_re]; norm_num
      · rw [hX2, hY2]
        exact rat_sub_pos (6452999 ^ 2 * 119) (312000 ^ 2 * 3081) (1099001 ^ 2) (312000 ^ 2)
          (by norm_num) (by norm_num) (by decide)
      · rw [hX2, hY2, hαβ, hα]
        simpa only [Int.cast_neg, Int.cast_ofNat] using
          rat_disc_neg (6452999 ^ 2 * 119) (312000 ^ 2 * 3081) (1099001 ^ 2) (312000 ^ 2)
            (-7801) 7800 1468156 38025 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by decide)
    exact (mul_pos_iff_of_pos_right hdenPhi).mp (hPhi_im.symm ▸ hpos)

-- =========================================================================
-- Part 5: Lemma 6 (Positivity of Re(Psi), y*Re(Psi) - Im(Psi), and theta(y))
-- =========================================================================

-- Helper: arg of w in open third quadrant equals (-w).arg - pi.
private lemma arg_of_re_neg_im_neg {w : ℂ} (hre : w.re < 0) (him : w.im < 0) :
    w.arg = (-w).arg - Real.pi := by
  have hneg_re : 0 < (-w).re := by simp; linarith
  have hneg_im : 0 < (-w).im := by simp; linarith
  have harg_pos : 0 < (-w).arg := arg_pos_of_im_pos hneg_im
  have harg_lt : (-w).arg < Real.pi / 2 := (arg_mem_Ioo_of_re_pos hneg_re).2
  have hw0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hrew : w = (‖w‖ : ℂ) * (Complex.cos ((((-w).arg - Real.pi : ℝ) : ℂ)) +
      Complex.sin ((((-w).arg - Real.pi : ℝ) : ℂ)) * I) := by
    rw [show (((-w).arg - Real.pi : ℝ) : ℂ) = ((-w).arg : ℂ) - (Real.pi : ℂ) by push_cast; ring,
      Complex.cos_sub_pi, Complex.sin_sub_pi]
    have h1 := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg, Complex.exp_mul_I] at h1
    linear_combination h1
  conv_lhs => rw [hrew]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hw0)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

-- Limits of omegaW at 0+ and atTop.
lemma tendsto_omegaW_atZero : Tendsto omegaW (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi / 4))) := by
  have hz_lim : Tendsto (fun τ : ℝ => (1 : ℂ) + -(τ : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : ContinuousAt (fun τ : ℝ => (1 : ℂ) + -(τ : ℂ) * I) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hζ_lim : Tendsto (fun τ : ℝ => zetaC (1 + -(τ : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 3) := by
    have hsq : Tendsto (fun τ : ℝ => (1 + -(τ : ℂ) * I) ^ 2 + 8) (𝓝[>] (0 : ℝ)) (𝓝 9) := by
      have h1 := (hz_lim.pow 2).add (tendsto_const_nhds (x := (8 : ℂ)))
      rwa [show (1 : ℂ) ^ 2 + 8 = 9 by norm_num] at h1
    have h9 : (9 : ℂ) ^ (1 / 2 : ℂ) = 3 := by
      have h := cpow_half_ofReal_pos (x := (9 : ℝ)) (by norm_num)
      have hsq9 : Real.sqrt (9 : ℝ) = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq9] at h; simpa using h
    have hcomp := (continuousAt_cpow_const_of_slitPlane
      (Or.inl (by norm_num : (0 : ℝ) < (9 : ℂ).re)) (1 / 2 : ℂ)).tendsto.comp hsq
    rwa [h9] at hcomp
  have hv_lim : Tendsto (fun τ : ℝ => vC (1 + -(τ : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 4) := by
    have h := hz_lim.add hζ_lim
    rwa [show (1 : ℂ) + 3 = 4 by norm_num] at h
  have harg_z : Tendsto (fun τ : ℝ => ((1 : ℂ) + -(τ : ℂ) * I).arg) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Complex.continuousAt_arg (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))).tendsto.comp hz_lim
    simpa [Complex.arg_one] using h
  have harg_ζ : Tendsto (fun τ : ℝ => (zetaC (1 + -(τ : ℂ) * I)).arg) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Complex.continuousAt_arg (Or.inl (by norm_num : (0 : ℝ) < (3 : ℂ).re))).tendsto.comp hζ_lim
    have h3 : (3 : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
    simpa [h3] using h
  have harg_v24 : Tendsto (fun τ : ℝ => (vC (1 + -(τ : ℂ) * I) ^ 2 - 24).arg)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi)) := by
    have hneg_lim : Tendsto (fun τ : ℝ => -(vC (1 + -(τ : ℂ) * I) ^ 2 - 24)) (𝓝[>] (0 : ℝ)) (𝓝 8) := by
      have h := ((hv_lim.pow 2).sub (tendsto_const_nhds (x := (24 : ℂ)))).neg
      rwa [show -((4 : ℂ) ^ 2 - 24) = 8 by norm_num] at h
    have h8_arg : (8 : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
    have harg_neg : Tendsto (fun τ : ℝ => (-(vC (1 + -(τ : ℂ) * I) ^ 2 - 24)).arg - Real.pi)
        (𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi)) := by
      have h := ((Complex.continuousAt_arg
        (Or.inl (by norm_num : (0 : ℝ) < (8 : ℂ).re))).tendsto.comp hneg_lim).sub
        (tendsto_const_nhds (x := Real.pi))
      simpa [h8_arg] using h
    refine harg_neg.congr' ?_
    have hre_ev : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), (vC (1 + -(τ : ℂ) * I) ^ 2 - 24).re < 0 := by
      have h := ((hv_lim.pow 2).sub (tendsto_const_nhds (x := (24 : ℂ))))
      have hre := Complex.continuous_re.continuousAt.tendsto.comp h
      exact hre.eventually (isOpen_Iio.mem_nhds (by simp; norm_num : ((4 : ℂ) ^ 2 - 24).re < (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin, hre_ev] with τ hτ hre
    obtain ⟨u, hu, rfl⟩ := tauCurve_surj (mem_Ioi.mp hτ)
    have ⟨_, _, hv2_16, _, _⟩ := curve_zeta_v_S hu
    have him : (vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24).im < 0 := by
      have : vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24 =
          (vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 16) - 8 := by ring
      rw [this, hv2_16]; simp; linarith [betaCurve_pos hu]
    exact (arg_of_re_neg_im_neg hre him).symm
  have harg_S : Tendsto (fun τ : ℝ => (SC (1 + -(τ : ℂ) * I)).arg)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi / 4))) := by
    -- SC(1 - i*tau)^2 / tau = (v^2 - 16)/tau = (-i)*(v + 4)^2 / (zeta + 3) -> -i * 64 / 6 = -32/3 * i.
    have hq_lim : Tendsto (fun τ : ℝ =>
        (-I) * (vC (1 + -(τ : ℂ) * I) + 4) ^ 2 / (zetaC (1 + -(τ : ℂ) * I) + 3))
        (𝓝[>] (0 : ℝ)) (𝓝 (-(32 / 3 : ℂ) * I)) := by
      have h1 := ((tendsto_const_nhds (x := -I)).mul
        ((hv_lim.add (tendsto_const_nhds (x := (4 : ℂ)))).pow 2)).div
        (hζ_lim.add (tendsto_const_nhds (x := (3 : ℂ)))) (by norm_num)
      convert h1 using 2; ring
    have htarget_arg : (-(32 / 3 : ℂ) * I).arg = -(Real.pi / 2) := by
      have hrew : -(32 / 3 : ℂ) * I = ((32 / 3 : ℝ) : ℂ) * (-I) := by push_cast; ring
      rw [hrew, Complex.arg_real_mul _ (by norm_num), Complex.arg_neg_I]
    have harg_sq : Tendsto (fun τ : ℝ =>
        ((-I) * (vC (1 + -(τ : ℂ) * I) + 4) ^ 2 / (zetaC (1 + -(τ : ℂ) * I) + 3)).arg / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (-(Real.pi / 4))) := by
      have h := ((Complex.continuousAt_arg (Or.inr (by simp : (-(32 / 3 : ℂ) * I).im ≠ 0))).tendsto.comp
        hq_lim).div_const 2
      rw [htarget_arg] at h
      convert h using 2; ring
    refine harg_sq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : 0 < τ := mem_Ioi.mp hτ
    obtain ⟨u, hu, rfl⟩ := tauCurve_surj hτ0
    have hU := neg_I_mul_mem_U_Q4 hτ0
    have ⟨_, _, hv2_16, hS_re, hS_im⟩ := curve_zeta_v_S hu
    have hS_arg_lo : -(Real.pi / 2) < (SC (1 + -(tauCurve u : ℂ) * I)).arg :=
      (arg_mem_Ioo_of_re_pos hS_re).1
    have hS_arg_hi : (SC (1 + -(tauCurve u : ℂ) * I)).arg < 0 := by
      rw [Complex.arg_neg_iff]; exact hS_im
    have h2arg : (SC (1 + -(tauCurve u : ℂ) * I) ^ 2).arg =
        2 * (SC (1 + -(tauCurve u : ℂ) * I)).arg := by
      set S := SC (1 + -(tauCurve u : ℂ) * I)
      have hS0 : S ≠ 0 := SC_ne_zero hU.2.1 hU.2.2.1
      have hrew : S ^ 2 = ((‖S‖ ^ 2 : ℝ) : ℂ) *
          (Complex.cos (((2 * S.arg : ℝ) : ℂ)) + Complex.sin (((2 * S.arg : ℝ) : ℂ)) * I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I S]
        rw [mul_pow, ← Complex.exp_nat_mul,
          show ((2 : ℕ) : ℂ) * ((S.arg : ℂ) * I) = (((2 * S.arg : ℝ) : ℂ)) * I by push_cast; ring,
          Complex.exp_mul_I]
        push_cast; rfl
      rw [hrew]
      exact Complex.arg_mul_cos_add_sin_mul_I (pow_pos (norm_pos_iff.mpr hS0) 2)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hv4_eq := vC_sub_four_eq (s := -(tauCurve u : ℂ) * I) ⟨by simp, by simp; linarith⟩
    have hdiv_eq : SC (1 + -(tauCurve u : ℂ) * I) ^ 2 =
        ((tauCurve u : ℝ) : ℂ) * ((-I) * (vC (1 + -(tauCurve u : ℂ) * I) + 4) ^ 2 /
          (zetaC (1 + -(tauCurve u : ℂ) * I) + 3)) := by
      rw [SC_sq hU.2.1 hU.2.2.1]
      have h1 : vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 16 =
          (vC (1 + -(tauCurve u : ℂ) * I) - 4) * (vC (1 + -(tauCurve u : ℂ) * I) + 4) := by ring
      rw [h1, hv4_eq]; ring
    rw [hdiv_eq, Complex.arg_real_mul _ hτ0] at h2arg
    linarith
  have htot := (((tendsto_const_nhds (x := Real.pi / 2)).add harg_v24).sub harg_S).sub
    ((harg_z.const_mul 3).add harg_ζ)
  convert htot using 1
  · ext τ; unfold omegaW; ring
  · congr 1; ring

lemma tendsto_omegaW_atTop : Tendsto omegaW atTop (𝓝 (2 * Real.pi)) := by
  have hz_div : Tendsto (fun τ : ℝ => (1 + -(τ : ℂ) * I) / (τ : ℂ)) atTop (𝓝 (-I)) := by
    have hinv : Tendsto (fun τ : ℝ => ((τ : ℂ))⁻¹) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr
        fun τ => by simp
    have h1 := hinv.sub (tendsto_const_nhds (x := I))
    rw [zero_sub] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    field_simp [hτC]; ring
  have hζ_div : Tendsto (fun τ : ℝ => zetaC (1 + -(τ : ℂ) * I) / (τ : ℂ)) atTop (𝓝 (-I)) := by
    -- Along u in (1, 3), zeta/tau = (u - i*y)/(u*y) = 1/y - i/u -> -i as u -> 1+ (tau -> infty).
    -- Directly: (zeta/tau)^2 = (z/tau)^2 + 8/tau^2 -> -1, and Im(zeta/tau) < 0, Re(zeta/tau) > 0.
    have hinv2 : Tendsto (fun τ : ℝ => (8 : ℂ) / ((τ : ℂ) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ => (8 / τ ^ 2 : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (8 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun τ => ?_
      dsimp only [Function.comp_apply]; push_cast; rfl
    have hI_mul : Tendsto (fun τ : ℝ =>
        (((1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 + (8 : ℂ) / ((τ : ℂ) ^ 2))) atTop (𝓝 (-1)) := by
      have h := (hz_div.pow 2).add hinv2
      rwa [show (-I : ℂ) ^ 2 + 0 = -1 by simp] at h
    have hneg_sq : Tendsto (fun τ : ℝ =>
        -(((1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 + (8 : ℂ) / ((τ : ℂ) ^ 2))) atTop (𝓝 1) := by
      simpa using hI_mul.neg
    have hroot := (continuousAt_cpow_const_of_slitPlane
      (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re)) (1 / 2 : ℂ)).tendsto.comp hneg_sq
    have hlim : Tendsto (fun τ : ℝ =>
        (-I) * (-(((1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 + (8 : ℂ) / ((τ : ℂ) ^ 2))) ^ (1 / 2 : ℂ))
        atTop (𝓝 (-I)) := by
      simpa using (tendsto_const_nhds (x := (-I : ℂ))).mul hroot
    have hre_ev : ∀ᶠ τ : ℝ in atTop,
        0 < (-(((1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 + (8 : ℂ) / ((τ : ℂ) ^ 2))).re :=
      (Complex.continuous_re.continuousAt.tendsto.comp hneg_sq).eventually
        (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hre_ev] with τ hτ hre
    have hU := neg_I_mul_mem_U_Q4 hτ
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    set w := (-(((1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 + (8 : ℂ) / ((τ : ℂ) ^ 2))) ^ (1 / 2 : ℂ)
    have hsq : (I * (zetaC (1 + -(τ : ℂ) * I) / (τ : ℂ))) ^ 2 = w ^ 2 := by
      rw [mul_pow, Complex.I_sq, div_pow, zetaC_sq hU.1,
        cpow_half_sq (slitPlane_ne_zero (Or.inl hre))]
      field_simp [hτC]
    have hζ_im : (zetaC (1 + -(τ : ℂ) * I)).im < 0 :=
      (Q4_bar_signs (s := -(τ : ℂ) * I) ⟨by simp, by simp; linarith⟩).2.2.2.2.2.2.2.2.1
        (by simp; linarith)
    have hre1 : 0 < (I * (zetaC (1 + -(τ : ℂ) * I) / (τ : ℂ))).re := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.div_ofReal_im]
      exact neg_pos.mpr (div_neg_of_neg_of_pos hζ_im hτ)
    have hre2 : 0 < w.re := cpow_half_re_pos_of_mem_slitPlane (Or.inl hre)
    have heq := eq_of_sq_eq_of_re_pos hsq hre1 hre2
    calc (-I) * w = (-I) * (I * (zetaC (1 + -(τ : ℂ) * I) / (τ : ℂ))) := by rw [heq]
      _ = zetaC (1 + -(τ : ℂ) * I) / (τ : ℂ) := by
          linear_combination -(zetaC (1 + -(τ : ℂ) * I) / (τ : ℂ)) * Complex.I_sq
  have hv_div : Tendsto (fun τ : ℝ => vC (1 + -(τ : ℂ) * I) / (τ : ℂ)) atTop (𝓝 (-2 * I)) := by
    have h := hz_div.add hζ_div
    rw [show (-I : ℂ) + -I = -2 * I by ring] at h
    exact h.congr fun τ => by unfold vC; rw [← add_div]
  have hS_div : Tendsto (fun τ : ℝ => SC (1 + -(τ : ℂ) * I) / (τ : ℂ)) atTop (𝓝 (-2 * I)) := by
    have hinv2 : Tendsto (fun τ : ℝ => (16 : ℂ) / ((τ : ℂ) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ => (16 / τ ^ 2 : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (16 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun τ => ?_
      dsimp only [Function.comp_apply]; push_cast; rfl
    have hneg_sq : Tendsto (fun τ : ℝ =>
        -((vC (1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 - (16 : ℂ) / ((τ : ℂ) ^ 2))) atTop (𝓝 4) := by
      have h := ((hv_div.pow 2).sub hinv2).neg
      rwa [show -((-2 * I : ℂ) ^ 2 - 0) = 4 by linear_combination -4 * Complex.I_sq] at h
    have h4 : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
      have h := cpow_half_ofReal_pos (x := (4 : ℝ)) (by norm_num)
      have h2 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2] at h; simpa using h
    have hroot : Tendsto (fun τ : ℝ =>
        (-((vC (1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 - (16 : ℂ) / ((τ : ℂ) ^ 2))) ^ (1 / 2 : ℂ))
        atTop (𝓝 2) := by
      have h := (continuousAt_cpow_const_of_slitPlane
        (Or.inl (by norm_num : (0 : ℝ) < (4 : ℂ).re)) (1 / 2 : ℂ)).tendsto.comp hneg_sq
      rwa [h4] at h
    have hlim : Tendsto (fun τ : ℝ =>
        (-I) * (-((vC (1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 - (16 : ℂ) / ((τ : ℂ) ^ 2))) ^ (1 / 2 : ℂ))
        atTop (𝓝 (-2 * I)) := by
      have h := (tendsto_const_nhds (x := (-I : ℂ))).mul hroot
      rwa [show (-I : ℂ) * 2 = -2 * I by ring] at h
    have hre_ev : ∀ᶠ τ : ℝ in atTop,
        0 < (-((vC (1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 - (16 : ℂ) / ((τ : ℂ) ^ 2))).re :=
      (Complex.continuous_re.continuousAt.tendsto.comp hneg_sq).eventually
        (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < (4 : ℂ).re))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hre_ev] with τ hτ hre
    obtain ⟨u, hu, rfl⟩ := tauCurve_surj hτ
    have hU := neg_I_mul_mem_U_Q4 hτ
    have hτC : (tauCurve u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have ⟨_, _, _, _, hS_im⟩ := curve_zeta_v_S hu
    set w := (-((vC (1 + -(tauCurve u : ℂ) * I) / (tauCurve u : ℂ)) ^ 2 -
      (16 : ℂ) / ((tauCurve u : ℂ) ^ 2))) ^ (1 / 2 : ℂ)
    have hsq : (I * (SC (1 + -(tauCurve u : ℂ) * I) / (tauCurve u : ℂ))) ^ 2 = w ^ 2 := by
      rw [mul_pow, Complex.I_sq, div_pow, SC_sq hU.2.1 hU.2.2.1,
        cpow_half_sq (slitPlane_ne_zero (Or.inl hre))]
      field_simp [hτC]
    have hre1 : 0 < (I * (SC (1 + -(tauCurve u : ℂ) * I) / (tauCurve u : ℂ))).re := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.div_ofReal_im]
      exact neg_pos.mpr (div_neg_of_neg_of_pos hS_im hτ)
    have heq := eq_of_sq_eq_of_re_pos hsq hre1 (cpow_half_re_pos_of_mem_slitPlane (Or.inl hre))
    calc (-I) * w = (-I) * (I * (SC (1 + -(tauCurve u : ℂ) * I) / (tauCurve u : ℂ))) := by rw [heq]
      _ = SC (1 + -(tauCurve u : ℂ) * I) / (tauCurve u : ℂ) := by
          linear_combination -(SC (1 + -(tauCurve u : ℂ) * I) / (tauCurve u : ℂ)) * Complex.I_sq
  have harg_div : ∀ {f : ℝ → ℂ} {L : ℂ}, Tendsto (fun τ => f τ / (τ : ℂ)) atTop (𝓝 L) →
      L ∈ slitPlane → Tendsto (fun τ => (f τ).arg) atTop (𝓝 L.arg) := by
    intro f L hlim hslit
    have h := (Complex.continuousAt_arg hslit).tendsto.comp hlim
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hrew : f τ = (τ : ℂ) * (f τ / (τ : ℂ)) := by
      field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']
    conv_rhs => rw [hrew]
    exact (Complex.arg_real_mul _ hτ).symm
  have harg_z : Tendsto (fun τ : ℝ => (1 + -(τ : ℂ) * I).arg) atTop (𝓝 (-(Real.pi / 2))) := by
    simpa [Complex.arg_neg_I] using harg_div hz_div (Or.inr (by simp : (-I : ℂ).im ≠ 0))
  have harg_ζ : Tendsto (fun τ : ℝ => (zetaC (1 + -(τ : ℂ) * I)).arg) atTop (𝓝 (-(Real.pi / 2))) := by
    simpa [Complex.arg_neg_I] using harg_div hζ_div (Or.inr (by simp : (-I : ℂ).im ≠ 0))
  have harg_S : Tendsto (fun τ : ℝ => (SC (1 + -(τ : ℂ) * I)).arg) atTop (𝓝 (-(Real.pi / 2))) := by
    have h2I_arg : (-2 * I : ℂ).arg = -(Real.pi / 2) := by
      rw [show (-2 * I : ℂ) = ((2 : ℝ) : ℂ) * (-I) by push_cast; ring,
        Complex.arg_real_mul _ (by norm_num), Complex.arg_neg_I]
    have h := harg_div hS_div (Or.inr (by simp : (-2 * I : ℂ).im ≠ 0))
    rwa [h2I_arg] at h
  have harg_v24 : Tendsto (fun τ : ℝ => (vC (1 + -(τ : ℂ) * I) ^ 2 - 24).arg)
      atTop (𝓝 (-Real.pi)) := by
    have hinv2 : Tendsto (fun τ : ℝ => (24 : ℂ) / ((τ : ℂ) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ => (24 / τ ^ 2 : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (24 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun τ => ?_
      dsimp only [Function.comp_apply]; push_cast; rfl
    have hneg_lim : Tendsto (fun τ : ℝ =>
        -((vC (1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 - (24 : ℂ) / ((τ : ℂ) ^ 2))) atTop (𝓝 4) := by
      have h := ((hv_div.pow 2).sub hinv2).neg
      rwa [show -((-2 * I : ℂ) ^ 2 - 0) = 4 by linear_combination -4 * Complex.I_sq] at h
    have h4_arg : (4 : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg (by norm_num)
    have harg_neg : Tendsto (fun τ : ℝ =>
        (-((vC (1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 - (24 : ℂ) / ((τ : ℂ) ^ 2))).arg - Real.pi)
        atTop (𝓝 (-Real.pi)) := by
      have h := ((Complex.continuousAt_arg
        (Or.inl (by norm_num : (0 : ℝ) < (4 : ℂ).re))).tendsto.comp hneg_lim).sub
        (tendsto_const_nhds (x := Real.pi))
      simpa [h4_arg] using h
    refine harg_neg.congr' ?_
    have hre_ev : ∀ᶠ τ : ℝ in atTop,
        0 < (-((vC (1 + -(τ : ℂ) * I) / (τ : ℂ)) ^ 2 - (24 : ℂ) / ((τ : ℂ) ^ 2))).re :=
      (Complex.continuous_re.continuousAt.tendsto.comp hneg_lim).eventually
        (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < (4 : ℂ).re))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hre_ev] with τ hτ hre_neg
    obtain ⟨u, hu, rfl⟩ := tauCurve_surj hτ
    have ⟨_, _, hv2_16, _, _⟩ := curve_zeta_v_S hu
    have hτC : (tauCurve u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have hrew : -(vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24) =
        ((tauCurve u ^ 2 : ℝ) : ℂ) *
          (-((vC (1 + -(tauCurve u : ℂ) * I) / (tauCurve u : ℂ)) ^ 2 -
            (24 : ℂ) / ((tauCurve u : ℂ) ^ 2))) := by
      push_cast; field_simp [hτC]
    have hre : (vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24).re < 0 := by
      have h1 : (-(vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24)).re > 0 := by
        rw [hrew, Complex.re_ofReal_mul]; exact mul_pos (pow_pos hτ 2) hre_neg
      simp only [Complex.neg_re] at h1; linarith
    have him : (vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24).im < 0 := by
      have : vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 24 =
          (vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 16) - 8 := by ring
      rw [this, hv2_16]; simp; linarith [betaCurve_pos hu]
    rw [arg_of_re_neg_im_neg hre him, hrew, Complex.arg_real_mul _ (pow_pos hτ 2)]
  have htot := (((tendsto_const_nhds (x := Real.pi / 2)).add harg_v24).sub harg_S).sub
    ((harg_z.const_mul 3).add harg_ζ)
  convert htot using 1
  · ext τ; unfold omegaW; ring
  · congr 1; ring

lemma omegaW_bounds {τ : ℝ} (hτ : 0 < τ) :
    -(Real.pi / 4) < omegaW τ ∧ omegaW τ < 2 * Real.pi := by
  constructor
  · have hlt2 : omegaW (τ / 2) < omegaW τ :=
      strictMonoOn_omegaW (mem_Ioi.mpr (half_pos hτ)) (mem_Ioi.mpr hτ) (half_lt_self hτ)
    have hge : -(Real.pi / 4) ≤ omegaW (τ / 2) := by
      apply le_of_tendsto tendsto_omegaW_atZero
      filter_upwards [Ioo_mem_nhdsGT (half_pos hτ)] with x hx
      exact (strictMonoOn_omegaW (mem_Ioi.mpr hx.1) (mem_Ioi.mpr (half_pos hτ)) hx.2).le
    linarith
  · have hlt2 : omegaW τ < omegaW (τ + 1) :=
      strictMonoOn_omegaW (mem_Ioi.mpr hτ) (mem_Ioi.mpr (by linarith)) (by linarith)
    have hle2 : omegaW (τ + 1) ≤ 2 * Real.pi := by
      apply ge_of_tendsto tendsto_omegaW_atTop
      filter_upwards [eventually_gt_atTop (τ + 1)] with x hx
      exact (strictMonoOn_omegaW (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) hx).le
    linarith

private lemma Psi_re_eq_laplace_W {y : ℝ} (hy : 0 ≤ y) :
    (Psi y).re = ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (W τ).re := by
  rw [Psi_eq_laplace_W hy]
  have hint : IntegrableOn (fun τ : ℝ => Complex.exp (-((y * τ : ℝ) : ℂ)) * W τ) (Ioi 0) volume := by
    refine integrableOn_W.norm.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (by fun_prop)).continuousOn.mul continuousOn_W).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [norm_mul, Complex.norm_exp]
      have hle : Real.exp (-(y * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
      simp only [Complex.neg_re, Complex.ofReal_re]
      nlinarith [norm_nonneg (W τ)]
  have hre := Complex.reCLM.integral_comp_comm hint
  change Complex.reCLM (∫ τ in Ioi (0 : ℝ), Complex.exp (-((y * τ : ℝ) : ℂ)) * W τ) = _
  rw [← hre]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
  rw [show -((y * τ : ℝ) : ℂ) = (((-(y * τ) : ℝ) : ℂ)) by push_cast; ring,
    ← Complex.ofReal_exp]
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul, neg_mul]

-- Lemma 6(1): Re(Psi y) > 0 for all y >= 0.
lemma Psi_re_pos {y : ℝ} (hy : 0 ≤ y) : 0 < (Psi y).re := by
  -- Find unique 0 < a < b with omegaW a = pi/2 and omegaW b = 3*pi/2.
  have hcont : ContinuousOn omegaW (Ioi 0) :=
    fun τ hτ => (hasDerivAt_omegaW (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
  have hval : ∀ θ ∈ Ioo (-(Real.pi / 4)) (2 * Real.pi), ∃ τ ∈ Ioi (0 : ℝ), omegaW τ = θ := by
    intro θ hθ
    obtain ⟨τ₁, hτ₁_pos, hτ₁_lt⟩ : ∃ τ₁ > 0, omegaW τ₁ < θ := by
      have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
      have hev := (h1.and (tendsto_omegaW_atZero.eventually (Iio_mem_nhds hθ.1))).exists
      obtain ⟨τ₁, h1', h2'⟩ := hev; exact ⟨τ₁, mem_Ioi.mp h1', h2'⟩
    obtain ⟨τ₂, hτ₂_gt, hτ₂_gtθ⟩ : ∃ τ₂ > τ₁, θ < omegaW τ₂ := by
      have hev := ((eventually_gt_atTop τ₁).and (tendsto_omegaW_atTop.eventually (Ioi_mem_nhds hθ.2))).exists
      obtain ⟨τ₂, h1, h2⟩ := hev; exact ⟨τ₂, h1, h2⟩
    have hsub : Icc τ₁ τ₂ ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hτ₁_pos hx.1
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc hτ₂_gt.le (hcont.mono hsub)
      ⟨hτ₁_lt.le, hτ₂_gtθ.le⟩
    exact ⟨τ, hsub hτ_mem, hτ_eq⟩
  obtain ⟨a, ha0, hωa⟩ := hval (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨b, hb0, hωb⟩ := hval (3 * Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hab : a < b := by
    by_contra hle; push_neg at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [Real.pi_pos]
    · have := strictMonoOn_omegaW hb0 ha0 hlt; linarith [Real.pi_pos]
  -- Locate tau(11/4) in (a, b) via point_signs_11_4.
  have hu11 : (11 / 4 : ℝ) ∈ Ioo (1 : ℝ) 3 := by constructor <;> norm_num
  have hτ11 : 0 < tauCurve (11 / 4) := tauCurve_pos hu11
  have hω11_mem : Real.pi / 2 < omegaW (tauCurve (11 / 4)) ∧
      omegaW (tauCurve (11 / 4)) < 3 * Real.pi / 2 := by
    have ⟨hWre, hWim, _, _⟩ := point_signs_11_4
    have ⟨hre_eq, him_eq⟩ := W_re_im_omegaW hτ11
    have hW_norm : 0 < ‖W (tauCurve (11 / 4))‖ := norm_pos_iff.mpr (W_ne_zero hτ11)
    have hcos_neg : Real.cos (omegaW (tauCurve (11 / 4))) < 0 := by nlinarith
    have hsin_pos : 0 < Real.sin (omegaW (tauCurve (11 / 4))) := by nlinarith
    have ⟨hlo, hhi⟩ := omegaW_bounds hτ11
    constructor
    · by_contra hle; push_neg at hle
      have : 0 ≤ Real.cos (omegaW (tauCurve (11 / 4))) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
      linarith
    · by_contra hge; push_neg at hge
      have hsin_nonpos : Real.sin (omegaW (tauCurve (11 / 4))) ≤ 0 := by
        have h1 : Real.sin (omegaW (tauCurve (11 / 4))) =
            -Real.sin (omegaW (tauCurve (11 / 4)) - Real.pi) := by
          rw [Real.sin_sub_pi]; ring
        rw [h1]
        have : 0 ≤ Real.sin (omegaW (tauCurve (11 / 4)) - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        linarith
      linarith
  have hτ11_lt_b : tauCurve (11 / 4) < b := by
    by_contra hle; push_neg at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h, hωb] at hω11_mem; linarith [Real.pi_pos]
    · have := strictMonoOn_omegaW hb0 (mem_Ioi.mpr hτ11) h; linarith
  obtain ⟨ub, hub_mem, hub_eq⟩ := tauCurve_surj (mem_Ioi.mp hb0)
  have hub_lt : ub < 11 / 4 := by
    by_contra hge; push_neg at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith
    · have := tauCurve_strictAntiOn hu11 hub_mem hlt; linarith
  -- By certificate (C2), Re(1 - Phi) > 0 on (1, 11/4], hence 1 - Re(Phi b) > 0.
  have h1Phi_b_pos : 0 < 1 - (Phi b).re := by
    have hcont_re : ContinuousOn (fun u => (1 - Phi (tauCurve u)).re) (Icc ub (11 / 4)) := by
      have hsub : Icc ub (11 / 4) ⊆ Ioo 1 3 := fun u hu => ⟨by linarith [hu.1, hub_mem.1], by linarith [hu.2]⟩
      have hPhi_c : ContinuousOn Phi (Ioi 0) :=
        fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
      have hcomp := hPhi_c.comp (continuousOn_tauCurve.mono hsub) (fun u hu => tauCurve_pos (hsub hu))
      exact Complex.continuous_re.comp_continuousOn (continuousOn_const.sub hcomp)
    have hne : ∀ u ∈ Icc ub (11 / 4), (1 - Phi (tauCurve u)).re ≠ 0 := by
      intro u hu h0
      have hu_oo : u ∈ Ioo (1 : ℝ) 3 := ⟨by linarith [hu.1, hub_mem.1], by linarith [hu.2]⟩
      have him0 : ((1 - Phi (tauCurve u)) ^ 2).im = 0 := by
        rw [sq, Complex.mul_im, h0]; ring
      rw [im_one_sub_Phi_sq_eq_P10 hu_oo] at him0
      have hP10 := cert_C2 hu_oo.1.le hu.2
      have hpos : 0 < -yCurve u * P10 u /
          (2 * (u - 1) ^ 2 * ‖(1 : ℂ) + -(tauCurve u : ℂ) * I‖ ^ 8) := by
        have h1 : 0 < -yCurve u * P10 u := by nlinarith [yCurve_pos hu_oo]
        have h2 : 0 < 2 * (u - 1) ^ 2 * ‖(1 : ℂ) + -(tauCurve u : ℂ) * I‖ ^ 8 := by
          have hz0 : (1 : ℂ) + -(tauCurve u : ℂ) * I ≠ 0 := (neg_I_mul_mem_U_Q4 (tauCurve_pos hu_oo)).2.2.2.1
          have := norm_pos_iff.mpr hz0
          have : 0 < u - 1 := by linarith [hu_oo.1]
          positivity
        exact div_pos h1 h2
      linarith
    have h11_pos : 0 < (1 - Phi (tauCurve (11 / 4))).re := point_signs_11_4.2.2.1
    by_contra hle; push_neg at hle
    have hub_le : (1 - Phi (tauCurve ub)).re ≤ 0 := by
      rw [hub_eq]; simp only [Complex.sub_re, Complex.one_re]; exact hle
    obtain ⟨u0, hu0_mem, hu0_eq⟩ := intermediate_value_Icc hub_lt.le hcont_re ⟨hub_le, h11_pos.le⟩
    exact hne u0 hu0_mem hu0_eq
  -- Sign of (W tau).re on (0, a), (a, b), (b, infinity).
  have hWre_pos1 : ∀ τ ∈ Ioo 0 a, 0 < (W τ).re := fun τ hτ => by
    have ⟨hre, _⟩ := W_re_im_omegaW hτ.1
    have hω_lt : omegaW τ < Real.pi / 2 := hωa ▸ strictMonoOn_omegaW (mem_Ioi.mpr hτ.1) ha0 hτ.2
    have hω_gt := (omegaW_bounds hτ.1).1
    have hcos : 0 < Real.cos (omegaW τ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω_lt⟩
    rw [hre]; exact mul_pos (norm_pos_iff.mpr (W_ne_zero hτ.1)) hcos
  have hWre_neg : ∀ τ ∈ Ioo a b, (W τ).re < 0 := fun τ hτ => by
    have hτ0 : 0 < τ := lt_trans (mem_Ioi.mp ha0) hτ.1
    have ⟨hre, _⟩ := W_re_im_omegaW hτ0
    have hω_gt : Real.pi / 2 < omegaW τ := hωa ▸ strictMonoOn_omegaW ha0 (mem_Ioi.mpr hτ0) hτ.1
    have hω_lt : omegaW τ < 3 * Real.pi / 2 := hωb ▸ strictMonoOn_omegaW (mem_Ioi.mpr hτ0) hb0 hτ.2
    have hcos : Real.cos (omegaW τ) < 0 := by
      have : Real.cos (omegaW τ) = -Real.cos (omegaW τ - Real.pi) := by rw [Real.cos_sub_pi]; ring
      rw [this]
      have := Real.cos_pos_of_mem_Ioo ⟨(by linarith [Real.pi_pos] : -(Real.pi / 2) < omegaW τ - Real.pi),
        by linarith [Real.pi_pos]⟩
      linarith
    rw [hre]; exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr (W_ne_zero hτ0)) hcos
  have hWre_pos2 : ∀ τ ∈ Ioi b, 0 < (W τ).re := fun τ hτ => by
    have hτ0 : 0 < τ := lt_trans (mem_Ioi.mp hb0) hτ
    have ⟨hre, _⟩ := W_re_im_omegaW hτ0
    have hω_gt : 3 * Real.pi / 2 < omegaW τ := hωb ▸ strictMonoOn_omegaW hb0 (mem_Ioi.mpr hτ0) hτ
    have hω_lt := (omegaW_bounds hτ0).2
    have hcos : 0 < Real.cos (omegaW τ) := by
      have : Real.cos (omegaW τ) = Real.cos (omegaW τ - 2 * Real.pi) := by
        rw [Real.cos_sub_two_pi]
      rw [this]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hre]; exact mul_pos (norm_pos_iff.mpr (W_ne_zero hτ0)) hcos
  -- Main estimate: Re(Psi y) >= exp(-y*a) * (1 - Re(Phi b)) > 0.
  rw [Psi_re_eq_laplace_W hy]
  have hint_Wre : IntegrableOn (fun τ : ℝ => (W τ).re) (Ioi 0) volume :=
    Complex.reCLM.integrable_comp integrableOn_W
  have hint_expW : IntegrableOn (fun τ : ℝ => Real.exp (-y * τ) * (W τ).re) (Ioi 0) volume := by
    refine integrableOn_W.norm.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (Complex.continuous_re.comp_continuousOn continuousOn_W)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-y * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
      calc Real.exp (-y * τ) * |(W τ).re| ≤ 1 * ‖W τ‖ :=
            mul_le_mul hle (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖W τ‖ := one_mul _
  have hsplit1 : Ioi (0 : ℝ) = Ioc 0 b ∪ Ioi b := (Set.Ioc_union_Ioi_eq_Ioi (mem_Ioi.mp hb0).le).symm
  have hdisj1 : Disjoint (Ioc (0 : ℝ) b) (Ioi b) := Set.Ioc_disjoint_Ioi_same
  have hge_Ioc : Real.exp (-y * a) * ∫ τ in Ioc 0 b, (W τ).re ≤
      ∫ τ in Ioc 0 b, Real.exp (-y * τ) * (W τ).re := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint_Wre.mono_set Set.Ioc_subset_Ioi_self).const_mul _)
      (hint_expW.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun τ hτ => ?_
    rcases lt_trichotomy τ a with hlt | rfl | hgt
    · have hpos := (hWre_pos1 τ ⟨hτ.1, hlt⟩).le
      have hexp : Real.exp (-y * a) ≤ Real.exp (-y * τ) := Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right hexp hpos
    · exact le_rfl
    · rcases eq_or_lt_of_le hτ.2 with hτb | hlt_b
      · have hW0 : (W τ).re = 0 := by
          rw [hτb, (W_re_im_omegaW (mem_Ioi.mp hb0)).1, hωb]
          have : Real.cos (3 * Real.pi / 2) = 0 := by
            rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
              Real.cos_pi_div_two, neg_zero]
          rw [this, mul_zero]
        rw [hW0]; simp
      · have hneg := (hWre_neg τ ⟨hgt, hlt_b⟩).le
        have hexp : Real.exp (-y * τ) ≤ Real.exp (-y * a) := Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonpos_right hexp hneg
  have hnonneg_tail : 0 ≤ ∫ τ in Ioi b, Real.exp (-y * τ) * (W τ).re :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ =>
      mul_nonneg (Real.exp_pos _).le (hWre_pos2 τ hτ).le
  have hint_b : ∫ τ in Ioc 0 b, (W τ).re = 1 - (Phi b).re := by
    have h1 : ∫ τ in Ioi (0 : ℝ), (W τ).re = 1 := by
      have h := Complex.reCLM.integral_comp_comm integrableOn_W
      simpa [integral_W_eq_one] using h
    have h2 : ∫ τ in Ioi b, (W τ).re = (Phi b).re := by
      have h := Complex.reCLM.integral_comp_comm (integrableOn_W.mono_set (Set.Ioi_subset_Ioi (mem_Ioi.mp hb0).le))
      simpa [Phi_eq_integral_Ioi_W (mem_Ioi.mp hb0)] using h
    have hadd := setIntegral_union hdisj1 measurableSet_Ioi
      (hint_Wre.mono_set Set.Ioc_subset_Ioi_self)
      (hint_Wre.mono_set (Set.Ioi_subset_Ioi (mem_Ioi.mp hb0).le))
    rw [← hsplit1, h1, h2] at hadd
    linarith
  have htot_eq := setIntegral_union hdisj1 measurableSet_Ioi
    (hint_expW.mono_set Set.Ioc_subset_Ioi_self)
    (hint_expW.mono_set (Set.Ioi_subset_Ioi (mem_Ioi.mp hb0).le))
  rw [← hsplit1] at htot_eq
  rw [hint_b] at hge_Ioc
  have hmain_pos : 0 < Real.exp (-y * a) * (1 - (Phi b).re) :=
    mul_pos (Real.exp_pos _) h1Phi_b_pos
  linarith [htot_eq, hge_Ioc, hnonneg_tail, hmain_pos]

-- Integrability of Phi on (0, infinity) for Lemma 6(2).
lemma integrableOn_Phi : IntegrableOn Phi (Ioi 0) volume := by
  have hcont : ContinuousOn Phi (Ioi 0) :=
    fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  refine ⟨?_, ?_⟩
  · set C : ℝ := ∫ σ in Ioi (0 : ℝ), ‖W σ‖
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [Phi_eq_integral_Ioi_W hτ.1]
    calc ‖∫ σ in Ioi τ, W σ‖ ≤ ∫ σ in Ioi τ, ‖W σ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ σ in Ioi (0 : ℝ), ‖W σ‖ :=
          setIntegral_mono_set integrableOn_W.norm
            (Eventually.of_forall fun σ => norm_nonneg _)
            (Eventually.of_forall (Set.Ioi_subset_Ioi hτ.1.le))
  · have hint_dom : IntegrableOn (fun τ : ℝ => (240 : ℝ) * τ ^ (-2 : ℝ)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 240
    refine hint_dom.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := lt_trans zero_lt_one hτ
    rw [Phi_eq_integral_Ioi_W hτ0]
    have hint3 : IntegrableOn (fun σ : ℝ => (480 : ℝ) * σ ^ (-3 : ℝ)) (Ioi τ) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hτ0).const_mul 480
    have hval3 : ∫ σ in Ioi τ, (480 : ℝ) * σ ^ (-3 : ℝ) = 240 * τ ^ (-2 : ℝ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hτ0]
      norm_num; ring
    calc ‖∫ σ in Ioi τ, W σ‖ ≤ ∫ σ in Ioi τ, ‖W σ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ σ in Ioi τ, (480 : ℝ) * σ ^ (-3 : ℝ) := by
          refine setIntegral_mono_on ((integrableOn_W.mono_set (Set.Ioi_subset_Ioi hτ0.le)).norm)
            hint3 measurableSet_Ioi fun σ hσ => ?_
          have hσ0 : 0 < σ := lt_trans hτ0 hσ
          have h1 := norm_W_le_large hσ0
          rwa [show 480 / σ ^ 3 = 480 * σ ^ (-3 : ℝ) by
            rw [Real.rpow_neg hσ0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, div_eq_mul_inv]] at h1
      _ = 240 * τ ^ (-2 : ℝ) := hval3

-- Integration by parts: Im(Psi y) = -y * int_0^inf exp(-y*tau) * Im(Phi tau) dtau.
lemma Psi_im_eq_ibp {y : ℝ} (hy : 0 < y) :
    (Psi y).im = -y * ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (Phi τ).im := by
  have hPsi_im : (Psi y).im = ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (W τ).im := by
    rw [Psi_eq_laplace_W hy.le]
    have hint : IntegrableOn (fun τ : ℝ => Complex.exp (-((y * τ : ℝ) : ℂ)) * W τ) (Ioi 0) volume := by
      refine integrableOn_W.norm.mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp (by fun_prop)).continuousOn.mul continuousOn_W).aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        rw [norm_mul, Complex.norm_exp]
        have hle : Real.exp (-(y * τ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
        simp only [Complex.neg_re, Complex.ofReal_re]
        nlinarith [norm_nonneg (W τ)]
    have him := Complex.imCLM.integral_comp_comm hint
    change Complex.imCLM (∫ τ in Ioi (0 : ℝ), Complex.exp (-((y * τ : ℝ) : ℂ)) * W τ) = _
    rw [← him]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [show -((y * τ : ℝ) : ℂ) = (((-(y * τ) : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_exp]
    simp only [Complex.imCLM_apply, Complex.im_ofReal_mul, neg_mul]
  have hd : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -Real.exp (-y * t) * (Phi t).im)
      (y * (Real.exp (-y * τ) * (Phi τ).im) + Real.exp (-y * τ) * (W τ).im) τ := by
    intro τ hτ
    have hd_exp : HasDerivAt (fun t : ℝ => -Real.exp (-y * t)) (y * Real.exp (-y * τ)) τ := by
      have h1 : HasDerivAt (fun t : ℝ => -y * t) (-y) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-y)
      simpa [mul_comm] using (h1.exp).neg
    have hd_G : HasDerivAt (fun t : ℝ => (Phi t).im) (-(W τ).im) τ := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_Phi (mem_Ioi.mp hτ))
      simpa [Function.comp] using h
    convert hd_exp.mul hd_G using 1; ring
  have hcont_Phi : ContinuousOn Phi (Ioi 0) :=
    fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun τ : ℝ =>
      y * (Real.exp (-y * τ) * (Phi τ).im) + Real.exp (-y * τ) * (W τ).im) (Ioi 0) := by
    have he : ContinuousOn (fun τ : ℝ => Real.exp (-y * τ)) (Ioi 0) := by fun_prop
    exact ((continuousOn_const.mul (he.mul (Complex.continuous_im.comp_continuousOn hcont_Phi))).add
      (he.mul (Complex.continuous_im.comp_continuousOn continuousOn_W)))
  have hint_G : IntegrableOn (fun τ : ℝ => Real.exp (-y * τ) * (Phi τ).im) (Ioi 0) volume := by
    refine integrableOn_Phi.norm.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (Complex.continuous_im.comp_continuousOn hcont_Phi)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-y * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
      calc Real.exp (-y * τ) * |(Phi τ).im| ≤ 1 * ‖Phi τ‖ :=
            mul_le_mul hle (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖Phi τ‖ := one_mul _
  have hint_W : IntegrableOn (fun τ : ℝ => Real.exp (-y * τ) * (W τ).im) (Ioi 0) volume := by
    refine integrableOn_W.norm.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (Complex.continuous_im.comp_continuousOn continuousOn_W)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-y * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
      calc Real.exp (-y * τ) * |(W τ).im| ≤ 1 * ‖W τ‖ :=
            mul_le_mul hle (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖W τ‖ := one_mul _
  have h0 : Tendsto (fun t : ℝ => -Real.exp (-y * t) * (Phi t).im) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -Real.exp (-y * t)) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      have hc : ContinuousAt (fun t : ℝ => -Real.exp (-y * t)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h2 : Tendsto (fun t : ℝ => (Phi t).im) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using Complex.continuous_im.continuousAt.tendsto.comp tendsto_Phi_atZero
    simpa using h1.mul h2
  have hinf : Tendsto (fun t : ℝ => -Real.exp (-y * t) * (Phi t).im) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -Real.exp (-y * t)) atTop (𝓝 0) := by
      have ha : Tendsto (fun t : ℝ => -y * t) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hy) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ha).neg
    have h2 : Tendsto (fun t : ℝ => (Phi t).im) atTop (𝓝 0) := by
      simpa using Complex.continuous_im.continuousAt.tendsto.comp tendsto_Phi_atTop
    simpa using h1.mul h2
  have hibp := integral_Ioi_zero_of_hasDerivAt_of_tendsto_real hd hcont
    ((hint_G.const_mul y).add hint_W) h0 hinf
  rw [integral_add (hint_G.const_mul y) hint_W, integral_const_mul] at hibp
  rw [hPsi_im]; linarith

-- Exact zero-mean property of k(tau) := (Kfunc tau).re = (W tau).re + (Phi tau).im.
lemma integral_Kfunc_re_eq_zero : ∫ τ in Ioi (0 : ℝ), (Kfunc τ).re = 0 := by
  have hK_re : ∀ τ, (Kfunc τ).re = (W τ).re + (Phi τ).im := fun τ => by
    unfold Kfunc; simp [Complex.add_re, Complex.mul_re]
  have hint_K : IntegrableOn (fun τ : ℝ => (Kfunc τ).re) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun τ : ℝ => (W τ).re) (Ioi 0) volume :=
      Complex.reCLM.integrable_comp integrableOn_W
    have h2 : IntegrableOn (fun τ : ℝ => (Phi τ).im) (Ioi 0) volume :=
      Complex.imCLM.integrable_comp integrableOn_Phi
    exact (h1.add h2).congr (Eventually.of_forall fun τ => (hK_re τ).symm)
  -- Limit 1: int exp(-y*tau) * (Kfunc tau).re -> int (Kfunc tau).re as y -> 0+.
  have hLHS : Tendsto (fun y : ℝ => ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (Kfunc τ).re)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ τ in Ioi (0 : ℝ), (Kfunc τ).re)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun τ => ‖(Kfunc τ).re‖)
      ?_ ?_ hint_K.norm ?_
    · refine Eventually.of_forall fun y => ?_
      have hcontK : ContinuousOn (fun τ : ℝ => (Kfunc τ).re) (Ioi 0) := by
        have hcontP : ContinuousOn Phi (Ioi 0) :=
          fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
        exact (Complex.continuous_re.comp_continuousOn continuousOn_W |>.add
          (Complex.continuous_im.comp_continuousOn hcontP)).congr fun τ _ => hK_re τ
      exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul hcontK).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      have hle : Real.exp (-y * τ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hy, mem_Ioi.mp hτ])
      nlinarith [abs_nonneg ((Kfunc τ).re)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
      have hc : ContinuousAt (fun y : ℝ => Real.exp (-y * τ) * (Kfunc τ).re) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  -- Limit 2: For y > 0, the integral equals (Psi y).re - (Psi y).im / y -> 1 - 1 = 0.
  have hPsi_re_lim : Tendsto (fun y : ℝ => (Psi y).re) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousOn (fun y : ℝ => Psi y) (Ici 0) := by
      unfold Psi
      refine (Complex.continuous_exp.comp (by fun_prop)).continuousOn.mul ?_
      exact continuousOn_phiZ.comp (by fun_prop) fun y _ => by simp
    have h0 : Psi 0 = 1 := by unfold Psi; simp [phiZ_zero]
    have h1 := (Complex.continuous_re.comp_continuousOn hc).continuousWithinAt (left_mem_Ici)
    simp only [ContinuousWithinAt, Function.comp_apply, h0, Complex.one_re] at h1
    exact h1.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hPsi_im_div : Tendsto (fun y : ℝ => (Psi y).im / y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hphi_re_lim : Tendsto (fun y : ℝ => (phiZ ((y : ℂ) * I)).re) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : ContinuousOn (fun y : ℝ => phiZ ((y : ℂ) * I)) (Ici 0) :=
        continuousOn_phiZ.comp (by fun_prop) fun y _ => by simp
      have h1 := (Complex.continuous_re.comp_continuousOn hc).continuousWithinAt left_mem_Ici
      have h0 : phiZ ((0 : ℝ) * I) = 1 := by simp [phiZ_zero]
      simp only [ContinuousWithinAt, Function.comp_apply, h0, Complex.one_re] at h1
      exact h1.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hsin_div : Tendsto (fun y : ℝ => Real.sin y / y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
      rw [Real.cos_zero] at hd
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y _
      simp [div_eq_inv_mul]
    have hcos_lim : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hphi_im_div : Tendsto (fun y : ℝ => (phiZ ((y : ℂ) * I)).im / y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hdom : Tendsto (fun y : ℝ => ∫ s in Ioi (0 : ℝ), (-Real.sin (y * (1 + s)) / y) * BReal s)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioi (0 : ℝ), (-(1 + s)) * BReal s)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun s => (1 + s) * ‖BReal s‖) ?_ ?_ ?_ ?_
        · refine Eventually.of_forall fun y => ?_
          exact ((ContinuousOn.div_const (Real.continuous_sin.comp (by fun_prop)).continuousOn.neg y).mul
            continuousOn_BReal).aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [self_mem_nhdsWithin] with y hy
          have hy0 : 0 < y := mem_Ioi.mp hy
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs0 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos hy0, Real.norm_eq_abs]
          have hsin : |Real.sin (y * (1 + s))| ≤ y * (1 + s) := by
            calc |Real.sin (y * (1 + s))| ≤ |y * (1 + s)| := Real.abs_sin_le_abs
              _ = y * (1 + s) := abs_of_pos (mul_pos hy0 hs0)
          have hdiv_le : |Real.sin (y * (1 + s))| / y ≤ 1 + s := by
            rw [div_le_iff₀ hy0]; linarith
          exact mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _)
        · exact integrableOn_one_add_mul_abs_BReal
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs0 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
          have hd : HasDerivAt (fun y : ℝ => -Real.sin (y * (1 + s))) (-(1 + s)) 0 := by
            have h1 : HasDerivAt (fun y : ℝ => y * (1 + s)) (1 + s) 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).mul_const (1 + s)
            simpa using (h1.sin).neg
          have hlim := (hd.tendsto_slope_zero_right).mul_const (BReal s)
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y _
          simp [div_eq_inv_mul]
      have hzero : ∫ s in Ioi (0 : ℝ), (-(1 + s)) * BReal s = 0 := by
        have h : (fun s : ℝ => (-(1 + s)) * BReal s) = fun s => -((1 + s) * BReal s) := by
          ext s; ring
        rw [h, integral_neg, integral_one_add_mul_BReal, neg_zero]
      rw [hzero] at hdom
      refine hdom.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : 0 < y := mem_Ioi.mp hy
      have hphi_im : (phiZ ((y : ℂ) * I)).im =
          ∫ s in Ioi (0 : ℝ), (-Real.sin (y * (1 + s))) * BReal s := by
        unfold phiZ
        have hint : IntegrableOn (fun s : ℝ =>
            Complex.exp (-((y : ℂ) * I) * (((1 + s : ℝ) : ℂ))) * (BReal s : ℂ)) (Ioi 0) volume := by
          refine integrableOn_BReal.norm.mono' ?_ ?_
          · exact ((Complex.continuous_exp.comp (by fun_prop)).continuousOn.mul
              (Complex.continuous_ofReal.comp_continuousOn continuousOn_BReal)).aestronglyMeasurable
              measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
            rw [norm_mul, Complex.norm_exp, Complex.norm_real]
            have hre : (-((y : ℂ) * I) * (((1 + s : ℝ) : ℂ))).re = 0 := by simp
            rw [hre, Real.exp_zero, one_mul]
        have h := Complex.imCLM.integral_comp_comm hint
        change Complex.imCLM (∫ s in Ioi (0 : ℝ),
            Complex.exp (-((y : ℂ) * I) * (((1 + s : ℝ) : ℂ))) * (BReal s : ℂ)) = _
        rw [← h]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have hexp : -((y : ℂ) * I) * (((1 + s : ℝ) : ℂ)) = ((-(y * (1 + s)) : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_neg]
        simp only [Complex.imCLM_apply, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add]
      rw [hphi_im, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
    have hprod := (hsin_div.mul hphi_re_lim).add (hcos_lim.mul hphi_im_div)
    rw [mul_one, mul_zero, add_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    unfold Psi
    have hexp : Complex.exp ((y : ℂ) * I) = (Real.cos y : ℂ) + (Real.sin y : ℂ) * I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp, Complex.mul_im]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    field_simp [hy0.ne']; ring
  have hRHS : Tendsto (fun y : ℝ => (Psi y).re - (Psi y).im / y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hPsi_re_lim.sub hPsi_im_div
  have hEq : (fun y : ℝ => ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (Kfunc τ).re) =ᶠ[𝓝[>] (0 : ℝ)]
      fun y : ℝ => (Psi y).re - (Psi y).im / y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hPsi_re := Psi_re_eq_laplace_W hy0.le
    have hPsi_im := Psi_im_eq_ibp hy0
    have hint1 : IntegrableOn (fun τ : ℝ => Real.exp (-y * τ) * (W τ).re) (Ioi 0) volume := by
      refine integrableOn_W.norm.mono' ?_ ?_
      · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
          (Complex.continuous_re.comp_continuousOn continuousOn_W)).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hle : Real.exp (-y * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
        calc Real.exp (-y * τ) * |(W τ).re| ≤ 1 * ‖W τ‖ :=
              mul_le_mul hle (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
          _ = ‖W τ‖ := one_mul _
    have hint2 : IntegrableOn (fun τ : ℝ => Real.exp (-y * τ) * (Phi τ).im) (Ioi 0) volume := by
      have hcontP : ContinuousOn Phi (Ioi 0) :=
        fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
      refine integrableOn_Phi.norm.mono' ?_ ?_
      · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
          (Complex.continuous_im.comp_continuousOn hcontP)).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hle : Real.exp (-y * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
        calc Real.exp (-y * τ) * |(Phi τ).im| ≤ 1 * ‖Phi τ‖ :=
              mul_le_mul hle (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
          _ = ‖Phi τ‖ := one_mul _
    have hsplit : ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (Kfunc τ).re =
        (∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (W τ).re) +
          ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (Phi τ).im := by
      rw [← integral_add hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => by rw [hK_re]; ring
    rw [hsplit, ← hPsi_re, hPsi_im]
    field_simp [hy0.ne']; ring
  exact tendsto_nhds_unique hLHS (hRHS.congr' hEq.symm)

-- Lemma 6(2): y * Re(Psi y) - Im(Psi y) > 0 for all y > 0.
lemma y_mul_Psi_re_sub_im_pos {y : ℝ} (hy : 0 < y) :
    0 < y * (Psi y).re - (Psi y).im := by
  have hK_re : ∀ τ, (Kfunc τ).re = (W τ).re + (Phi τ).im := fun τ => by
    unfold Kfunc; simp [Complex.add_re, Complex.mul_re]
  have hcont_K : ContinuousOn (fun u => (Kfunc (tauCurve u)).re) (Ioo 1 3) := by
    have hPhi_c : ContinuousOn Phi (Ioi 0) :=
      fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
    have hW_u := continuousOn_W.comp continuousOn_tauCurve (fun u hu => tauCurve_pos hu)
    have hPhi_u := hPhi_c.comp continuousOn_tauCurve (fun u hu => tauCurve_pos hu)
    exact ((Complex.continuous_re.comp_continuousOn hW_u).add
      (Complex.continuous_im.comp_continuousOn hPhi_u)).congr fun u _ => hK_re _
  -- Sign on (1, 11/4]: k(tau(u)) < 0 using (C4) + point_signs_11_4.
  have hk_neg_left : ∀ u ∈ Ioc (1 : ℝ) (11 / 4), (Kfunc (tauCurve u)).re < 0 := by
    intro u hu
    have hu_oo : u ∈ Ioo (1 : ℝ) 3 := ⟨hu.1, by linarith [hu.2]⟩
    have h11_neg : (Kfunc (tauCurve (11 / 4))).re < 0 := by
      rw [hK_re]; linarith [point_signs_11_4.1, point_signs_11_4.2.2.2]
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · exact h11_neg
    · by_contra hge; push_neg at hge
      have hsub : Icc u (11 / 4) ⊆ Ioo 1 3 := fun x hx => ⟨by linarith [hx.1, hu.1], by linarith [hx.2]⟩
      obtain ⟨u0, hu0, hu0_eq⟩ := intermediate_value_Icc' hlt.le (hcont_K.mono hsub) ⟨h11_neg.le, hge⟩
      dsimp only at hu0_eq
      have hu0_oo := hsub hu0
      have him0 : (Kfunc (tauCurve u0) ^ 2).im = 0 := by
        rw [sq, Complex.mul_im, hu0_eq]; ring
      rw [im_Kfunc_sq_eq_P28 hu0_oo] at him0
      have hP28 := cert_C4 hu0_oo.1.le hu0.2
      have hU := neg_I_mul_mem_U_Q4 (tauCurve_pos hu0_oo)
      have hv16 : vC (1 + -(tauCurve u0 : ℂ) * I) ^ 2 - 16 ≠ 0 := by
        rw [← SC_sq hU.2.1 hU.2.2.1]; exact pow_ne_zero 2 (SC_ne_zero hU.2.1 hU.2.2.1)
      have hDK : 4 * (1 + -(tauCurve u0 : ℂ) * I) ^ 3 * zetaC (1 + -(tauCurve u0 : ℂ) * I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hU.2.2.2.1)) hU.2.2.2.2
      have hden_pos : 0 < (u0 - 1) ^ 7 * (u0 + 1) ^ 3 *
          ‖vC (1 + -(tauCurve u0 : ℂ) * I) ^ 2 - 16‖ ^ 2 *
          ‖4 * (1 + -(tauCurve u0 : ℂ) * I) ^ 3 * zetaC (1 + -(tauCurve u0 : ℂ) * I)‖ ^ 4 := by
        have h1 : 0 < u0 - 1 := by linarith [hu0_oo.1]
        have h2 : 0 < u0 + 1 := by linarith [hu0_oo.1]
        have h3 := norm_pos_iff.mpr hv16
        have h4 := norm_pos_iff.mpr hDK
        positivity
      have hneg : -8192 * yCurve u0 * P28 u0 / _ < 0 :=
        div_neg_of_neg_of_pos (by nlinarith [yCurve_pos hu0_oo]) hden_pos
      linarith
  -- Sign on [59/20, 3): k(tau(u)) > 0 using omegaW + (C3) + point_signs_59_20.
  have hk_pos_right : ∀ u ∈ Ico (59 / 20 : ℝ) 3, 0 < (Kfunc (tauCurve u)).re := by
    intro u hu
    have hu_oo : u ∈ Ioo (1 : ℝ) 3 := ⟨by linarith [hu.1], hu.2⟩
    have hu59 : (59 / 20 : ℝ) ∈ Ioo (1 : ℝ) 3 := by constructor <;> norm_num
    have hτ59 := tauCurve_pos hu59
    have hω59_lt : omegaW (tauCurve (59 / 20)) < Real.pi / 2 := by
      have ⟨hWre, hWim, _, _⟩ := point_signs_59_20
      have ⟨hre_eq, him_eq⟩ := W_re_im_omegaW hτ59
      have hW_norm := norm_pos_iff.mpr (W_ne_zero hτ59)
      have hcos_pos : 0 < Real.cos (omegaW (tauCurve (59 / 20))) := by nlinarith
      have hsin_pos : 0 < Real.sin (omegaW (tauCurve (59 / 20))) := by nlinarith
      have ⟨_, hhi⟩ := omegaW_bounds hτ59
      by_contra hge; push_neg at hge
      rcases lt_or_ge (omegaW (tauCurve (59 / 20))) (3 * Real.pi / 2) with hlt | hge2
      · have hcos_le : Real.cos (omegaW (tauCurve (59 / 20))) ≤ 0 := by
          have : Real.cos (omegaW (tauCurve (59 / 20))) = -Real.cos (omegaW (tauCurve (59 / 20)) - Real.pi) := by
            rw [Real.cos_sub_pi]; ring
          rw [this]
          have := Real.cos_nonneg_of_mem_Icc ⟨(by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ omegaW (tauCurve (59 / 20)) - Real.pi),
            by linarith [Real.pi_pos]⟩
          linarith
        linarith
      · have hsin_le : Real.sin (omegaW (tauCurve (59 / 20))) ≤ 0 := by
          have h1 : Real.sin (omegaW (tauCurve (59 / 20))) = -Real.sin (omegaW (tauCurve (59 / 20)) - Real.pi) := by
            rw [Real.sin_sub_pi]; ring
          have h2 : 0 ≤ Real.sin (omegaW (tauCurve (59 / 20)) - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
          linarith
        linarith
    have hWre_pos : 0 < (W (tauCurve u)).re := by
      have hτu := tauCurve_pos hu_oo
      have hτ_le : tauCurve u ≤ tauCurve (59 / 20) := by
        rcases eq_or_lt_of_le hu.1 with rfl | hlt
        · exact le_rfl
        · exact (tauCurve_strictAntiOn hu59 hu_oo hlt).le
      have hω_le : omegaW (tauCurve u) ≤ omegaW (tauCurve (59 / 20)) := by
        rcases eq_or_lt_of_le hτ_le with h | h
        · rw [h]
        · exact (strictMonoOn_omegaW (mem_Ioi.mpr hτu) (mem_Ioi.mpr hτ59) h).le
      have hcos : 0 < Real.cos (omegaW (tauCurve u)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(omegaW_bounds hτu).1, Real.pi_pos], by linarith⟩
      rw [(W_re_im_omegaW hτu).1]
      exact mul_pos (norm_pos_iff.mpr (W_ne_zero hτu)) hcos
    have hPhi_im_pos : 0 < (Phi (tauCurve u)).im := by
      have h59_pos : 0 < (Phi (tauCurve (59 / 20))).im := point_signs_59_20.2.2.2
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · exact h59_pos
      · by_contra hle; push_neg at hle
        have hsub : Icc (59 / 20 : ℝ) u ⊆ Ioo 1 3 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hu.2]⟩
        have hcontP : ContinuousOn (fun x => (Phi (tauCurve x)).im) (Icc (59 / 20) u) := by
          have hP : ContinuousOn Phi (Ioi 0) :=
            fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
          exact Complex.continuous_im.comp_continuousOn
            (hP.comp (continuousOn_tauCurve.mono hsub) fun x hx => tauCurve_pos (hsub hx))
        obtain ⟨u0, hu0, hu0_eq⟩ := intermediate_value_Icc' hlt.le hcontP ⟨hle, h59_pos.le⟩
        have hu0_oo := hsub hu0
        have him0 : ((1 - Phi (tauCurve u0)) ^ 2).im = 0 := by
          have h1 : (1 - Phi (tauCurve u0)).im = 0 := by simp [hu0_eq]
          rw [sq, Complex.mul_im, h1]; ring
        rw [im_one_sub_Phi_sq_eq_P10 hu0_oo] at him0
        have hP10 := cert_C3 hu0.1 hu0_oo.2.le
        have hden : 0 < 2 * (u0 - 1) ^ 2 * ‖(1 : ℂ) + -(tauCurve u0 : ℂ) * I‖ ^ 8 := by
          have hz0 := (neg_I_mul_mem_U_Q4 (tauCurve_pos hu0_oo)).2.2.2.1
          have := norm_pos_iff.mpr hz0
          have : 0 < u0 - 1 := by linarith [hu0_oo.1]
          positivity
        have hneg : -yCurve u0 * P10 u0 / (2 * (u0 - 1) ^ 2 * ‖(1 : ℂ) + -(tauCurve u0 : ℂ) * I‖ ^ 8) < 0 :=
          div_neg_of_neg_of_pos (by nlinarith [yCurve_pos hu0_oo]) hden
        linarith
    rw [hK_re]; linarith
  -- Unique zero uc in (11/4, 59/20) via IVT + (C5) (P28 strictly decreasing on [11/4, 59/20]).
  have hsub_mid : Icc (11 / 4 : ℝ) (59 / 20) ⊆ Ioo 1 3 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hneg11 : (Kfunc (tauCurve (11 / 4))).re < 0 := hk_neg_left (11 / 4) ⟨by norm_num, le_rfl⟩
  have hpos59 : 0 < (Kfunc (tauCurve (59 / 20))).re := hk_pos_right (59 / 20) ⟨le_rfl, by norm_num⟩
  obtain ⟨uc, huc_mem, huc_eq⟩ := intermediate_value_Icc (by norm_num : (11 / 4 : ℝ) ≤ 59 / 20)
    (hcont_K.mono hsub_mid) ⟨hneg11.le, hpos59.le⟩
  have hP28_anti : StrictAntiOn P28 (Icc (11 / 4) (59 / 20)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun u _ => (hasDerivAt_P28 u).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hasDerivAt_P28 u).deriv]
      exact cert_C5 hu.1.le hu.2.le
  have hzero_imp_P28 : ∀ u ∈ Ioo (1 : ℝ) 3, (Kfunc (tauCurve u)).re = 0 → P28 u = 0 := by
    intro u hu h0
    have him0 : (Kfunc (tauCurve u) ^ 2).im = 0 := by rw [sq, Complex.mul_im, h0]; ring
    rw [im_Kfunc_sq_eq_P28 hu] at him0
    have hU := neg_I_mul_mem_U_Q4 (tauCurve_pos hu)
    have hv16 : vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 16 ≠ 0 := by
      rw [← SC_sq hU.2.1 hU.2.2.1]; exact pow_ne_zero 2 (SC_ne_zero hU.2.1 hU.2.2.1)
    have hDK : 4 * (1 + -(tauCurve u : ℂ) * I) ^ 3 * zetaC (1 + -(tauCurve u : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hU.2.2.2.1)) hU.2.2.2.2
    have hden_ne : (u - 1) ^ 7 * (u + 1) ^ 3 *
        ‖vC (1 + -(tauCurve u : ℂ) * I) ^ 2 - 16‖ ^ 2 *
        ‖4 * (1 + -(tauCurve u : ℂ) * I) ^ 3 * zetaC (1 + -(tauCurve u : ℂ) * I)‖ ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 7 (by linarith [hu.1]))
        (pow_ne_zero 3 (by linarith [hu.1]))) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv16)))
        (pow_ne_zero 4 (norm_ne_zero_iff.mpr hDK))
    have hnum0 : -8192 * yCurve u * P28 u = 0 := (div_eq_zero_iff.mp him0).resolve_right hden_ne
    have hy0 : -8192 * yCurve u ≠ 0 := by nlinarith [yCurve_pos hu]
    exact (mul_eq_zero.mp hnum0).resolve_left hy0
  have hP28_uc : P28 uc = 0 := hzero_imp_P28 uc (hsub_mid huc_mem) huc_eq
  have huc_unique : ∀ u ∈ Icc (11 / 4 : ℝ) (59 / 20), (Kfunc (tauCurve u)).re = 0 → u = uc := by
    intro u hu h0
    have hPu := hzero_imp_P28 u (hsub_mid hu) h0
    rcases lt_trichotomy u uc with hlt | rfl | hgt
    · exact absurd (hPu.trans hP28_uc.symm) (hP28_anti hu huc_mem hlt).ne'
    · rfl
    · exact absurd (hPu.trans hP28_uc.symm) (hP28_anti huc_mem hu hgt).ne
  have hk_neg_all : ∀ u ∈ Ioo (1 : ℝ) uc, (Kfunc (tauCurve u)).re < 0 := by
    intro u hu
    rcases le_or_gt u (11 / 4) with hle | hgt
    · exact hk_neg_left u ⟨hu.1, hle⟩
    · by_contra hge; push_neg at hge
      have hsub : Icc (11 / 4 : ℝ) u ⊆ Icc (11 / 4) (59 / 20) :=
        fun x hx => ⟨hx.1, by linarith [hx.2, hu.2, huc_mem.2]⟩
      obtain ⟨u0, hu0, hu0_eq⟩ := intermediate_value_Icc hgt.le (hcont_K.mono (hsub.trans hsub_mid))
        ⟨hneg11.le, hge⟩
      have := huc_unique u0 (hsub hu0) hu0_eq
      linarith [hu0.2, hu.2]
  have hk_pos_all : ∀ u ∈ Ioo uc 3, 0 < (Kfunc (tauCurve u)).re := by
    intro u hu
    rcases le_or_gt (59 / 20) u with hge | hlt
    · exact hk_pos_right u ⟨hge, hu.2⟩
    · by_contra hle; push_neg at hle
      have hsub : Icc u (59 / 20 : ℝ) ⊆ Icc (11 / 4) (59 / 20) :=
        fun x hx => ⟨by linarith [hx.1, hu.1, huc_mem.1], hx.2⟩
      obtain ⟨u0, hu0, hu0_eq⟩ := intermediate_value_Icc hlt.le (hcont_K.mono (hsub.trans hsub_mid))
        ⟨hle, hpos59.le⟩
      have := huc_unique u0 (hsub hu0) hu0_eq
      linarith [hu0.1, hu.1]
  -- Translate to c := tauCurve uc > 0: k(tau) > 0 on (0, c) and k(tau) < 0 on (c, infinity).
  set c : ℝ := tauCurve uc
  have hc0 : 0 < c := tauCurve_pos (hsub_mid huc_mem)
  have hk_sign : ∀ τ > 0, (τ < c → 0 < (Kfunc τ).re) ∧ (c < τ → (Kfunc τ).re < 0) := by
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := tauCurve_surj hτ
    constructor
    · intro hlt
      have hgt : uc < u := by
        by_contra hle; push_neg at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact lt_irrefl _ hlt
        · have := tauCurve_strictAntiOn hu (hsub_mid huc_mem) hlt'; linarith
      exact hk_pos_all u ⟨hgt, hu.2⟩
    · intro hgt
      have hlt : u < uc := by
        by_contra hge; push_neg at hge
        rcases eq_or_lt_of_le hge with rfl | hgt'
        · exact lt_irrefl _ hgt
        · have := tauCurve_strictAntiOn (hsub_mid huc_mem) hu hgt'; linarith
      exact hk_neg_all u ⟨hu.1, hlt⟩
  -- Rewrite (y*Re(Psi y) - Im(Psi y))/y = int_0^inf (exp(-y*tau) - exp(-y*c)) * k(tau) dtau > 0.
  have hPsi_re := Psi_re_eq_laplace_W hy.le
  have hint_W : IntegrableOn (fun τ : ℝ => (W τ).re) (Ioi 0) volume :=
    Complex.reCLM.integrable_comp integrableOn_W
  have hint_P : IntegrableOn (fun τ : ℝ => (Phi τ).im) (Ioi 0) volume :=
    Complex.imCLM.integrable_comp integrableOn_Phi
  have hint_K : IntegrableOn (fun τ : ℝ => (Kfunc τ).re) (Ioi 0) volume :=
    (hint_W.add hint_P).congr (Eventually.of_forall fun τ => (hK_re τ).symm)
  have hint_eW : IntegrableOn (fun τ : ℝ => Real.exp (-y * τ) * (W τ).re) (Ioi 0) volume := by
    refine integrableOn_W.norm.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (Complex.continuous_re.comp_continuousOn continuousOn_W)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-y * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
      calc Real.exp (-y * τ) * |(W τ).re| ≤ 1 * ‖W τ‖ :=
            mul_le_mul hle (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖W τ‖ := one_mul _
  have hint_eP : IntegrableOn (fun τ : ℝ => Real.exp (-y * τ) * (Phi τ).im) (Ioi 0) volume := by
    have hcontP : ContinuousOn Phi (Ioi 0) :=
      fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
    refine integrableOn_Phi.norm.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (Complex.continuous_im.comp_continuousOn hcontP)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (-y * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hτ])
      calc Real.exp (-y * τ) * |(Phi τ).im| ≤ 1 * ‖Phi τ‖ :=
            mul_le_mul hle (Complex.abs_im_le_norm _) (abs_nonneg _) zero_le_one
        _ = ‖Phi τ‖ := one_mul _
  have hint_eK : IntegrableOn (fun τ : ℝ => Real.exp (-y * τ) * (Kfunc τ).re) (Ioi 0) volume :=
    (hint_eW.add hint_eP).congr (Eventually.of_forall fun τ => by dsimp only [Pi.add_apply]; rw [hK_re]; ring)
  have hint_diff : IntegrableOn (fun τ : ℝ => (Real.exp (-y * τ) - Real.exp (-y * c)) * (Kfunc τ).re)
      (Ioi 0) volume :=
    (hint_eK.sub (hint_K.const_mul (Real.exp (-y * c)))).congr (Eventually.of_forall fun τ => by
      dsimp only [Pi.sub_apply]; ring)
  have hval : (y * (Psi y).re - (Psi y).im) / y =
      ∫ τ in Ioi (0 : ℝ), (Real.exp (-y * τ) - Real.exp (-y * c)) * (Kfunc τ).re := by
    have h1 : ∫ τ in Ioi (0 : ℝ), (Real.exp (-y * τ) - Real.exp (-y * c)) * (Kfunc τ).re =
        (∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (Kfunc τ).re) -
          Real.exp (-y * c) * ∫ τ in Ioi (0 : ℝ), (Kfunc τ).re := by
      rw [← integral_const_mul, ← integral_sub hint_eK (hint_K.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => by ring
    rw [h1, integral_Kfunc_re_eq_zero, mul_zero, sub_zero]
    have h2 : ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (Kfunc τ).re =
        (∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (W τ).re) +
          ∫ τ in Ioi (0 : ℝ), Real.exp (-y * τ) * (Phi τ).im := by
      rw [← integral_add hint_eW hint_eP]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => by rw [hK_re]; ring
    rw [h2, ← hPsi_re, Psi_im_eq_ibp hy]
    field_simp [hy.ne']; ring
  -- Nonnegativity everywhere on (0, infinity) and strict positivity on (0, c) => integral > 0!
  have hnonneg : ∀ τ ∈ Ioi (0 : ℝ),
      0 ≤ (Real.exp (-y * τ) - Real.exp (-y * c)) * (Kfunc τ).re := by
    intro τ hτ
    rcases lt_trichotomy τ c with hlt | rfl | hgt
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
        ((hk_sign τ hτ).1 hlt).le
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
        ((hk_sign τ hτ).2 hgt).le
  -- Strictly positive on [c/4, c/2] subset (0, c), where integrand is continuous and > 0!
  have hsub_pos : Icc (c / 4) (c / 2) ⊆ Ioi 0 := fun τ hτ => mem_Ioi.mpr (by linarith [hτ.1])
  have hcont_diff : ContinuousOn (fun τ : ℝ => (Real.exp (-y * τ) - Real.exp (-y * c)) * (Kfunc τ).re)
      (Icc (c / 4) (c / 2)) := by
    have hcontP : ContinuousOn Phi (Ioi 0) :=
      fun τ hτ => (hasDerivAt_Phi (mem_Ioi.mp hτ)).continuousAt.continuousWithinAt
    have hcontK : ContinuousOn (fun τ : ℝ => (Kfunc τ).re) (Ioi 0) :=
      ((Complex.continuous_re.comp_continuousOn continuousOn_W).add
        (Complex.continuous_im.comp_continuousOn hcontP)).congr fun τ _ => hK_re τ
    exact (((Real.continuous_exp.comp (by fun_prop)).continuousOn.sub continuousOn_const).mul
      (hcontK.mono hsub_pos))
  obtain ⟨τm, hτm_mem, hτm_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨c / 4, le_rfl, by linarith⟩ hcont_diff
  have hmin_pos : 0 < (Real.exp (-y * τm) - Real.exp (-y * c)) * (Kfunc τm).re := by
    have h1 : 0 < Real.exp (-y * τm) - Real.exp (-y * c) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [hτm_mem.2]))
    have h2 : 0 < (Kfunc τm).re := (hk_sign τm (hsub_pos hτm_mem)).1 (by linarith [hτm_mem.2])
    exact mul_pos h1 h2
  set m := (Real.exp (-y * τm) - Real.exp (-y * c)) * (Kfunc τm).re
  have hge_sub : m * (c / 4) ≤
      ∫ τ in Icc (c / 4) (c / 2), (Real.exp (-y * τ) - Real.exp (-y * c)) * (Kfunc τ).re := by
    have hconst : ∫ _ in Icc (c / 4) (c / 2), m = m * (c / 4) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint_diff.mono_set hsub_pos) measurableSet_Icc fun τ hτ => hτm_min hτ
  have hle_tot : ∫ τ in Icc (c / 4) (c / 2), (Real.exp (-y * τ) - Real.exp (-y * c)) * (Kfunc τ).re ≤
      ∫ τ in Ioi (0 : ℝ), (Real.exp (-y * τ) - Real.exp (-y * c)) * (Kfunc τ).re :=
    setIntegral_mono_set hint_diff
      (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg) (Eventually.of_forall hsub_pos)
  have hquot_pos : 0 < (y * (Psi y).re - (Psi y).im) / y := by
    rw [hval]
    have : 0 < m * (c / 4) := by positivity
    linarith
  exact (div_pos_iff_of_pos_right hy).mp hquot_pos

-- Lemma 6(3): theta(y) := y - arctan(Im(Psi y) / Re(Psi y)) and polar form of phiZ(iy).
noncomputable def theta (y : ℝ) : ℝ :=
  y - Real.arctan ((Psi y).im / (Psi y).re)

lemma phiZ_I_mul_ne_zero {y : ℝ} (hy : 0 ≤ y) : phiZ ((y : ℂ) * I) ≠ 0 := by
  intro h0
  have hPsi0 : Psi y = 0 := by unfold Psi; rw [h0, mul_zero]
  have hre := Psi_re_pos hy
  rw [hPsi0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

lemma theta_zero : theta 0 = 0 := by
  unfold theta Psi
  simp [phiZ_zero]

lemma continuousOn_theta : ContinuousOn theta (Ici 0) := by
  unfold theta
  refine continuousOn_id.sub (Real.continuous_arctan.comp_continuousOn ?_)
  have hcPsi : ContinuousOn Psi (Ici 0) := by
    unfold Psi
    refine (Complex.continuous_exp.comp (by fun_prop)).continuousOn.mul ?_
    exact continuousOn_phiZ.comp (by fun_prop) fun y _ => by simp
  exact (Complex.continuous_im.comp_continuousOn hcPsi).div
    (Complex.continuous_re.comp_continuousOn hcPsi) fun y hy => (Psi_re_pos hy).ne'

lemma abs_theta_sub_lt_pi_div_two {y : ℝ} (_hy : 0 ≤ y) :
    |theta y - y| < Real.pi / 2 := by
  unfold theta
  rw [show y - Real.arctan ((Psi y).im / (Psi y).re) - y =
      -Real.arctan ((Psi y).im / (Psi y).re) by ring, abs_neg, abs_lt]
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

lemma arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  have hmono : StrictMonoOn (fun t : ℝ => t - Real.arctan t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun u : ℝ => u - Real.arctan u) (1 - 1 / (1 + t ^ 2)) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
      rw [hd.deriv]
      have h1 : 1 / (1 + t ^ 2) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith [mem_Ioi.mp ht]
      linarith
  have h := hmono left_mem_Ici (le_of_lt hx) hx
  simp only [Real.arctan_zero, sub_zero] at h
  linarith

lemma theta_pos {y : ℝ} (hy : 0 < y) : 0 < theta y := by
  unfold theta
  have hre : 0 < (Psi y).re := Psi_re_pos hy.le
  have hlt : (Psi y).im / (Psi y).re < y := by
    rw [div_lt_iff₀ hre]; linarith [y_mul_Psi_re_sub_im_pos hy]
  set r := (Psi y).im / (Psi y).re
  by_cases hr : 0 < r
  · linarith [arctan_lt_self_of_pos hr]
  · push_neg at hr
    have : Real.arctan r ≤ 0 := by
      calc Real.arctan r ≤ Real.arctan 0 := Real.arctan_le_arctan hr
        _ = 0 := Real.arctan_zero
    linarith

lemma arg_eq_arctan_of_re_pos {w : ℂ} (hre : 0 < w.re) :
    w.arg = Real.arctan (w.im / w.re) := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hnorm : ‖w‖ = w.re * Real.sqrt (1 + (w.im / w.re) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    conv_rhs => rw [show w.re * Real.sqrt (1 + (w.im / w.re) ^ 2) =
      Real.sqrt (w.re ^ 2) * Real.sqrt (1 + (w.im / w.re) ^ 2) by rw [Real.sqrt_sq hre.le],
      ← Real.sqrt_mul (sq_nonneg w.re)]
    congr 1; field_simp [hre.ne']
  set θ := Real.arctan (w.im / w.re)
  have hcos : Real.cos θ = w.re / ‖w‖ := by
    rw [Real.cos_arctan, hnorm]; field_simp [hre.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (w.im / w.re) ^ 2)).ne']
  have hsin : Real.sin θ = w.im / ‖w‖ := by
    rw [Real.sin_arctan, hnorm]; field_simp [hre.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (w.im / w.re) ^ 2)).ne']
  have hrew : w = (‖w‖ : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
  conv_lhs => rw [hrew]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hw0)
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (w.im / w.re), Real.pi_pos],
     by linarith [Real.arctan_lt_pi_div_two (w.im / w.re), Real.pi_pos]⟩

lemma phiZ_I_mul_eq_norm_mul_exp_neg_I_theta {y : ℝ} (hy : 0 ≤ y) :
    phiZ ((y : ℂ) * I) = ((‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) * Complex.exp (-((theta y : ℂ) * I)) := by
  have harg : (Psi y).arg = Real.arctan ((Psi y).im / (Psi y).re) :=
    arg_eq_arctan_of_re_pos (Psi_re_pos hy)
  have hPsi_polar := Complex.norm_mul_exp_arg_mul_I (Psi y)
  have hnorm_eq : ‖Psi y‖ = ‖phiZ ((y : ℂ) * I)‖ := by
    unfold Psi; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hphi_eq : phiZ ((y : ℂ) * I) = Complex.exp (-((y : ℂ) * I)) * Psi y := by
    unfold Psi; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  conv_lhs => rw [hphi_eq, ← hPsi_polar, hnorm_eq, harg]
  have : Complex.exp (-((y : ℂ) * I)) * (((‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) *
      Complex.exp ((Real.arctan ((Psi y).im / (Psi y).re) : ℂ) * I)) =
      ((‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) *
        (Complex.exp (-((y : ℂ) * I)) * Complex.exp ((Real.arctan ((Psi y).im / (Psi y).re) : ℂ) * I)) := by
    ring
  rw [this, ← Complex.exp_add]
  congr 1; congr 1; unfold theta; push_cast; ring

end FrontierRL.TsallisFTPL344

end Stage3_BernsteinCertificates

-- =============================================================================
-- Stage 4A: Argument Principle Zero-Freeness and Complete Bernstein Representation of h(s)
-- =============================================================================
section Stage4A_Lemma7

open Complex MeasureTheory Filter Set Topology

namespace FrontierRL.TsallisFTPL344

-- =========================================================================
-- Part 1: Holomorphic Extension to {Re > 0} union {Im > 0} and Argument Principle
-- =========================================================================

noncomputable def phiZExt (z : ℂ) : ℂ :=
  if 0 < z.re then phiZ z else phiZUpper z

lemma phiZExt_eq_phiZ {z : ℂ} (hre : 0 ≤ z.re) (hpos : 0 < z.re ∨ 0 < z.im) :
    phiZExt z = phiZ z := by
  unfold phiZExt
  by_cases h : 0 < z.re
  · rw [if_pos h]
  · rw [if_neg h]
    rcases hpos with h' | him
    · exact absurd h' h
    · exact (phiZ_eq_phiZUpper hre him.le).symm

lemma phiZExt_eq_phiZUpper {z : ℂ} (him : 0 < z.im) : phiZExt z = phiZUpper z := by
  unfold phiZExt
  by_cases h : 0 < z.re
  · rw [if_pos h]; exact phiZ_eq_phiZUpper h.le him.le
  · rw [if_neg h]

lemma differentiableOn_phiZExt : DifferentiableOn ℂ phiZExt {z : ℂ | 0 < z.re ∨ 0 < z.im} := by
  intro z hz
  rcases hz with hre | him
  · have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : phiZExt =ᶠ[𝓝 z] phiZ := by
      filter_upwards [hopen.mem_nhds hre] with w hw
      exact phiZExt_eq_phiZ (le_of_lt hw) (Or.inl hw)
    exact ((differentiableOn_phiZ.differentiableAt (hopen.mem_nhds hre)).congr_of_eventuallyEq
      hev).differentiableWithinAt
  · have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hev : phiZExt =ᶠ[𝓝 z] phiZUpper := by
      filter_upwards [hopen.mem_nhds him] with w hw
      exact phiZExt_eq_phiZUpper hw
    exact ((differentiableOn_phiZUpper.differentiableAt (hopen.mem_nhds him)).congr_of_eventuallyEq
      hev).differentiableWithinAt

def S_strip : Set ℂ := {w : ℂ | -(Real.pi / 2) < w.im ∧ w.im < Real.pi}

lemma isOpen_S_strip : IsOpen S_strip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

lemma convex_S_strip : Convex ℝ S_strip := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  simp only [S_strip, mem_setOf_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hw₁ hw₂ ⊢
  constructor
  · rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  · rcases ha.eq_or_lt with rfl | ha' <;> nlinarith

lemma exp_mem_U_Q1_of_S_strip {w : ℂ} (hw : w ∈ S_strip) :
    0 < (Complex.exp w).re ∨ 0 < (Complex.exp w).im := by
  rw [Complex.exp_re, Complex.exp_im]
  by_cases h : w.im < Real.pi / 2
  · left
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨hw.1, h⟩)
  · right
    push_neg at h
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hw.2)

noncomputable def Flog (w : ℂ) : ℂ := phiZExt (Complex.exp w)

lemma differentiableOn_Flog : DifferentiableOn ℂ Flog S_strip := by
  intro w hw
  have h1 : DifferentiableAt ℂ phiZExt (Complex.exp w) :=
    differentiableOn_phiZExt.differentiableAt
      (((isOpen_lt continuous_const Complex.continuous_re).union
        (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds (exp_mem_U_Q1_of_S_strip hw))
  exact (h1.comp w (Complex.differentiableAt_exp)).differentiableWithinAt

lemma Flog_eq_phiZ {w : ℂ} (h0 : 0 ≤ w.im) (h1 : w.im ≤ Real.pi / 2) :
    Flog w = phiZ (Complex.exp w) := by
  have hw : w ∈ S_strip := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hre : 0 ≤ (Complex.exp w).re := by
    rw [Complex.exp_re]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩)
  exact phiZExt_eq_phiZ hre (exp_mem_U_Q1_of_S_strip hw)

-- Oriented rectangle boundary integral.
noncomputable def rectBdryInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * I)) -
  (∫ x in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * I)) +
  I * (∫ y in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * I)) -
  I * (∫ y in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * I))

lemma rectBdryInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf : DifferentiableOn ℂ f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectBdryInt f x₁ x₂ y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) ?_
  · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add] at h
    unfold rectBdryInt
    have h1 : ∀ x : ℝ, (x : ℂ) + (y₁ : ℂ) * I = (x : ℂ) + (y₁ : ℂ) * I := fun _ => rfl
    simpa [smul_eq_mul, add_sub_assoc] using h
  · convert hf using 1
    ext z; simp [Complex.reProdIm]

lemma rectBdryInt_add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₁ : ℂ) * I)) volume x₁ x₂)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)) volume x₁ x₂)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₂ : ℂ) * I)) volume x₁ x₂)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₂ : ℂ) * I)) volume x₁ x₂)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((x₂ : ℂ) + (y : ℂ) * I)) volume y₁ y₂)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((x₂ : ℂ) + (y : ℂ) * I)) volume y₁ y₂)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((x₁ : ℂ) + (y : ℂ) * I)) volume y₁ y₂)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((x₁ : ℂ) + (y : ℂ) * I)) volume y₁ y₂) :
    rectBdryInt (fun z => f z + g z) x₁ x₂ y₁ y₂ =
      rectBdryInt f x₁ x₂ y₁ y₂ + rectBdryInt g x₁ x₂ y₁ y₂ := by
  unfold rectBdryInt
  rw [intervalIntegral.integral_add hf1 hg1, intervalIntegral.integral_add hf2 hg2,
    intervalIntegral.integral_add hf3 hg3, intervalIntegral.integral_add hf4 hg4]
  ring

lemma rectBdryInt_const_mul (c : ℂ) (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectBdryInt (fun z => c * f z) x₁ x₂ y₁ y₂ = c * rectBdryInt f x₁ x₂ y₁ y₂ := by
  unfold rectBdryInt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma arg_of_re_neg_im_pos {w : ℂ} (hre : w.re < 0) (him : 0 < w.im) :
    w.arg = (-w).arg + Real.pi := by
  have hneg_re : 0 < (-w).re := by simp; linarith
  have hneg_im : (-w).im < 0 := by simp; linarith
  have harg_lo : -(Real.pi / 2) < (-w).arg := (arg_mem_Ioo_of_re_pos hneg_re).1
  have harg_neg : (-w).arg < 0 := Complex.arg_neg_iff.mpr hneg_im
  have hw0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hrew : w = (‖w‖ : ℂ) * (Complex.cos ((((-w).arg + Real.pi : ℝ) : ℂ)) +
      Complex.sin ((((-w).arg + Real.pi : ℝ) : ℂ)) * I) := by
    rw [show (((-w).arg + Real.pi : ℝ) : ℂ) = ((-w).arg : ℂ) + (Real.pi : ℂ) by push_cast; ring,
      Complex.cos_add_pi, Complex.sin_add_pi]
    have h1 := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg, Complex.exp_mul_I] at h1
    linear_combination h1
  conv_lhs => rw [hrew]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hw0)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma arg_of_re_neg_im_neg' {w : ℂ} (hre : w.re < 0) (him : w.im < 0) :
    w.arg = (-w).arg - Real.pi := by
  have hneg_re : 0 < (-w).re := by simp; linarith
  have hneg_im : 0 < (-w).im := by simp; linarith
  have harg_pos : 0 < (-w).arg := arg_pos_of_im_pos hneg_im
  have harg_lt : (-w).arg < Real.pi / 2 := (arg_mem_Ioo_of_re_pos hneg_re).2
  have hw0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hrew : w = (‖w‖ : ℂ) * (Complex.cos ((((-w).arg - Real.pi : ℝ) : ℂ)) +
      Complex.sin ((((-w).arg - Real.pi : ℝ) : ℂ)) * I) := by
    rw [show (((-w).arg - Real.pi : ℝ) : ℂ) = ((-w).arg : ℂ) - (Real.pi : ℂ) by push_cast; ring,
      Complex.cos_sub_pi, Complex.sin_sub_pi]
    have h1 := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg, Complex.exp_mul_I] at h1
    linear_combination h1
  conv_lhs => rw [hrew]
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hw0)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

-- Fundamental Cauchy residue on any rectangle around an interior point w0.
lemma rectBdryInt_inv_sub {x₁ x₂ y₁ y₂ : ℝ} {w₀ : ℂ}
    (hx₁ : x₁ < w₀.re) (hx₂ : w₀.re < x₂) (hy₁ : y₁ < w₀.im) (hy₂ : w₀.im < y₂) :
    rectBdryInt (fun w => (w - w₀)⁻¹) x₁ x₂ y₁ y₂ = 2 * (Real.pi : ℂ) * I := by
  -- Evaluate each of the 4 sides by FTC with Complex.log primitives.
  have hbot : ∫ x in x₁..x₂, ((x : ℂ) + (y₁ : ℂ) * I - w₀)⁻¹ =
      Complex.log ((x₂ : ℂ) + (y₁ : ℂ) * I - w₀) - Complex.log ((x₁ : ℂ) + (y₁ : ℂ) * I - w₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Complex.log ((x : ℂ) + (y₁ : ℂ) * I - w₀)) (fun x _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y₁ : ℂ) * I - w₀) 1 x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₁ : ℂ) * I)).sub_const w₀
      have hslit : (x : ℂ) + (y₁ : ℂ) * I - w₀ ∈ slitPlane :=
        Or.inr (by simp; linarith)
      simpa using hasDerivAt_comp_real_complex (g := Complex.log)
        (h := fun t : ℝ => (t : ℂ) + (y₁ : ℂ) * I - w₀) (Complex.hasDerivAt_log hslit) h1
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.inv₀ (by fun_prop) fun x _ => ?_
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have htop : ∫ x in x₁..x₂, ((x : ℂ) + (y₂ : ℂ) * I - w₀)⁻¹ =
      Complex.log ((x₂ : ℂ) + (y₂ : ℂ) * I - w₀) - Complex.log ((x₁ : ℂ) + (y₂ : ℂ) * I - w₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => Complex.log ((x : ℂ) + (y₂ : ℂ) * I - w₀)) (fun x _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (y₂ : ℂ) * I - w₀) 1 x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₂ : ℂ) * I)).sub_const w₀
      have hslit : (x : ℂ) + (y₂ : ℂ) * I - w₀ ∈ slitPlane :=
        Or.inr (by simp; linarith)
      simpa using hasDerivAt_comp_real_complex (g := Complex.log)
        (h := fun t : ℝ => (t : ℂ) + (y₂ : ℂ) * I - w₀) (Complex.hasDerivAt_log hslit) h1
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.inv₀ (by fun_prop) fun x _ => ?_
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have hright : I * ∫ y in y₁..y₂, ((x₂ : ℂ) + (y : ℂ) * I - w₀)⁻¹ =
      Complex.log ((x₂ : ℂ) + (y₂ : ℂ) * I - w₀) - Complex.log ((x₂ : ℂ) + (y₁ : ℂ) * I - w₀) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => Complex.log ((x₂ : ℂ) + (y : ℂ) * I - w₀)) (fun y _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => (x₂ : ℂ) + (t : ℂ) * I - w₀) I y := by
        have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa using (ht.const_add (x₂ : ℂ)).sub_const w₀
      have hslit : (x₂ : ℂ) + (y : ℂ) * I - w₀ ∈ slitPlane :=
        Or.inl (by simp; linarith)
      convert hasDerivAt_comp_real_complex (g := Complex.log)
        (h := fun t : ℝ => (x₂ : ℂ) + (t : ℂ) * I - w₀) (Complex.hasDerivAt_log hslit) h1 using 1; ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ => ?_)
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hleft : I * ∫ y in y₁..y₂, ((x₁ : ℂ) + (y : ℂ) * I - w₀)⁻¹ =
      Complex.log (w₀ - ((x₁ : ℂ) + (y₂ : ℂ) * I)) - Complex.log (w₀ - ((x₁ : ℂ) + (y₁ : ℂ) * I)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => Complex.log (w₀ - ((x₁ : ℂ) + (y : ℂ) * I))) (fun y _ => ?_) ?_
    · have h1 : HasDerivAt (fun t : ℝ => w₀ - ((x₁ : ℂ) + (t : ℂ) * I)) (-I) y := by
        have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa using (ht.const_add (x₁ : ℂ)).const_sub w₀
      have hslit : w₀ - ((x₁ : ℂ) + (y : ℂ) * I) ∈ slitPlane :=
        Or.inl (by simp; linarith)
      have hcomp := hasDerivAt_comp_real_complex (g := Complex.log)
        (h := fun t : ℝ => w₀ - ((x₁ : ℂ) + (t : ℂ) * I)) (Complex.hasDerivAt_log hslit) h1
      convert hcomp using 1
      have hne : (x₁ : ℂ) + (y : ℂ) * I - w₀ ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      dsimp only
      rw [show w₀ - ((x₁ : ℂ) + (y : ℂ) * I) = -((x₁ : ℂ) + (y : ℂ) * I - w₀) by ring, inv_neg]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ => ?_)
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
  set TL : ℂ := (x₁ : ℂ) + (y₂ : ℂ) * I - w₀
  set BL : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * I - w₀
  have hTL_neg : w₀ - ((x₁ : ℂ) + (y₂ : ℂ) * I) = -TL := by simp only [TL]; ring
  have hBL_neg : w₀ - ((x₁ : ℂ) + (y₁ : ℂ) * I) = -BL := by simp only [BL]; ring
  have hdiff_TL : Complex.log TL - Complex.log (-TL) = (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re, norm_neg]
    · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      have harg := arg_of_re_neg_im_pos (w := TL) (by simp [TL]; linarith) (by simp [TL]; linarith)
      linarith
  have hdiff_BL : Complex.log (-BL) - Complex.log BL = (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re, norm_neg]
    · simp only [Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      have harg := arg_of_re_neg_im_neg' (w := BL) (by simp [BL]; linarith) (by simp [BL]; linarith)
      linarith
  unfold rectBdryInt
  rw [hbot, htop, hright, hleft, hTL_neg, hBL_neg]
  linear_combination hdiff_TL + hdiff_BL

-- Holomorphicity of dslope on an open set (from Cauchy analyticity + fslope power series).
private lemma differentiableOn_dslope_open {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {c : ℂ}
    (hc : c ∈ U) (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (dslope f c) U := by
  intro z hz
  by_cases hzc : z = c
  · subst hzc
    obtain ⟨p, hp⟩ := hf.analyticOnNhd hU z hz
    exact (AnalyticAt.differentiableAt ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩).differentiableWithinAt
  · have hd : DifferentiableAt ℂ (fun w => (f w - f c) / (w - c)) z :=
      ((hf.differentiableAt (hU.mem_nhds hz)).sub_const (f c)).div
        (differentiableAt_id.sub_const c) (sub_ne_zero.mpr hzc)
    have hev : dslope f c =ᶠ[𝓝 z] fun w => (f w - f c) / (w - c) := by
      filter_upwards [isOpen_ne.mem_nhds hzc] with w hw
      rw [dslope_of_ne f hw, slope_def_field]
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

-- Factoring out a single zero via iterated dslope.
private lemma iterate_dslope_factor_aux {U : Set ℂ} (hU : IsOpen U) {c : ℂ} (hc : c ∈ U) :
    ∀ k : ℕ, ∀ {H g : ℂ → ℂ}, DifferentiableOn ℂ H U →
      AnalyticAt ℂ g c → g c ≠ 0 → (∀ᶠ w in 𝓝 c, H w = (w - c) ^ k * g w) →
      ∃ H₁ : ℂ → ℂ, DifferentiableOn ℂ H₁ U ∧ H₁ c ≠ 0 ∧ ∀ w ∈ U, H w = (w - c) ^ k * H₁ w := by
  intro k
  induction k with
  | zero =>
    intro H g hH _ hg0 hev
    refine ⟨H, hH, ?_, fun w _ => by simp⟩
    have hHc : H c = g c := by simpa using hev.self_of_nhds
    rwa [hHc]
  | succ k ih =>
    intro H g hH hg hg0 hev
    have hHc : H c = 0 := by simpa using hev.self_of_nhds
    have hdH : DifferentiableOn ℂ (dslope H c) U :=
      differentiableOn_dslope_open hU hc hH
    have hev_dslope : ∀ᶠ w in 𝓝 c, dslope H c w = (w - c) ^ k * g w := by
      have hne : ∀ᶠ w in 𝓝[≠] c, dslope H c w = (w - c) ^ k * g w := by
        filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hwc
        have hsub : w - c ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hwc)
        rw [dslope_of_ne _ (mem_compl_singleton_iff.mp hwc), slope_def_field, hHc, sub_zero, hw,
          pow_succ', mul_assoc, mul_div_cancel_left₀ _ hsub]
      have hcont1 : ContinuousAt (dslope H c) c :=
        (hdH.differentiableAt (hU.mem_nhds hc)).continuousAt
      have hcont2 : ContinuousAt (fun w => (w - c) ^ k * g w) c :=
        ((continuousAt_id.sub continuousAt_const).pow k).mul hg.continuousAt
      have heq_c : dslope H c c = (c - c) ^ k * g c :=
        tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
          ((hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' (hne.mono fun _ h => h.symm))
      rw [eventually_nhdsWithin_iff] at hne
      filter_upwards [hne] with w hw
      by_cases hwc : w = c
      · subst hwc; exact heq_c
      · exact hw hwc
    obtain ⟨H₁, hH₁, hH₁0, hfac⟩ := ih hdH hg hg0 hev_dslope
    refine ⟨H₁, hH₁, hH₁0, fun w hw => ?_⟩
    have h1 : (w - c) * dslope H c w = H w := by
      have := sub_smul_dslope H c w
      simpa [hHc, smul_eq_mul] using this
    rw [← h1, hfac w hw, pow_succ', mul_assoc]

-- Factoring out any finite set of points from a non-identically-zero holomorphic function.
private lemma factor_zeros_finset {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U) :
    ∀ S : Finset ℂ, (↑S : Set ℂ) ⊆ U →
      ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F U → (∃ z₀ ∈ U, F z₀ ≠ 0) →
      ∃ (m : ℂ → ℕ) (H : ℂ → ℂ),
        DifferentiableOn ℂ H U ∧
        (∀ w ∈ U, F w = (∏ z ∈ S, (w - z) ^ m z) * H w) ∧
        (∀ z ∈ S, H z ≠ 0) ∧
        (∀ w ∈ U, w ∉ S → (H w = 0 ↔ F w = 0)) ∧
        (∀ z ∈ S, F z = 0 → 1 ≤ m z) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ F hF _
    exact ⟨fun _ => 0, F, hF, fun _ _ => by simp, fun _ hz => by simp at hz,
      fun _ _ _ => Iff.rfl, fun _ hz => by simp at hz⟩
  | @insert c S hcS ih =>
    intro hSU F hF ⟨z₀, hz₀U, hFz₀⟩
    have hcU : c ∈ U := hSU (Finset.mem_coe.mpr (Finset.mem_insert_self c S))
    have hS_sub : (↑S : Set ℂ) ⊆ U := fun z hz =>
      hSU (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hz)))
    obtain ⟨m, H, hH, hfac, hH_ne, hH_iff, hm_pos⟩ := ih hS_sub hF ⟨z₀, hz₀U, hFz₀⟩
    have hHan : AnalyticOnNhd ℂ H U := hH.analyticOnNhd hU
    have hH_not_ev0 : ¬(∀ᶠ w in 𝓝 c, H w = 0) := by
      intro hev0
      have hzero : EqOn H 0 U := hHan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hcU hev0
      have hHz₀ : H z₀ = 0 := hzero hz₀U
      have hFz₀' := hfac z₀ hz₀U
      rw [hHz₀, mul_zero] at hFz₀'
      exact hFz₀ hFz₀'
    obtain ⟨k, g, hg, hg0, hev⟩ :=
      (hHan c hcU).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hH_not_ev0
    obtain ⟨H₁, hH₁, hH₁0, hfac1⟩ :=
      iterate_dslope_factor_aux hU hcU k hH hg hg0 (by simpa [smul_eq_mul] using hev)
    refine ⟨Function.update m c k, H₁, hH₁, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.prod_insert hcS, Function.update_self]
      have hprod : ∏ z ∈ S, (w - z) ^ Function.update m c k z = ∏ z ∈ S, (w - z) ^ m z :=
        Finset.prod_congr rfl fun z hz => by
          have hne : z ≠ c := fun h => hcS (h ▸ hz)
          rw [Function.update_of_ne hne]
      rw [hprod, hfac w hw, hfac1 w hw]; ring
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact hH₁0
      · intro h0
        have h1 := hfac1 z (hS_sub (Finset.mem_coe.mpr hzS))
        rw [h0, mul_zero] at h1
        exact hH_ne z hzS h1
    · intro w hw hw_not
      have hwc : w ≠ c := fun h => hw_not (h ▸ Finset.mem_insert_self c S)
      have hwS : w ∉ S := fun h => hw_not (Finset.mem_insert_of_mem h)
      rw [← hH_iff w hw hwS, hfac1 w hw, mul_eq_zero, or_iff_right (pow_ne_zero k (sub_ne_zero.mpr hwc))]
    · intro z hz hFz
      rcases Finset.mem_insert.mp hz with hzc | hzS
      · subst hzc
        rw [Function.update_self]
        have hHc0 : H z = 0 := (hH_iff z hcU hcS).mpr hFz
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · have := hfac1 z hcU; simp [hHc0] at this; exact absurd this.symm hH₁0
        · exact hpos
      · have hne : z ≠ c := fun h => hcS (h ▸ hzS)
        rw [Function.update_of_ne hne]
        exact hm_pos z hzS hFz

-- Helper: small perturbation argument bound |arg(1 + w)| < 1/3 when ‖w‖ < 1/4.
private lemma abs_arg_one_add_lt_third {w : ℂ} (hw : ‖w‖ < 1 / 4) :
    |(1 + w).arg| < 1 / 3 := by
  have hre : 3 / 4 < (1 + w).re := by
    have := abs_le.mp (Complex.abs_re_le_norm w)
    simp only [Complex.add_re, Complex.one_re]; linarith
  have him : |(1 + w).im| < 1 / 4 := by
    have := Complex.abs_im_le_norm w
    simp only [Complex.add_im, Complex.one_im, zero_add]; linarith
  rw [arg_eq_arctan_of_re_pos (by linarith)]
  have hratio : |(1 + w).im / (1 + w).re| < 1 / 3 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < (1 + w).re), div_lt_iff₀ (by linarith)]
    linarith
  have harc : ∀ r : ℝ, |Real.arctan r| ≤ |r| := fun r => by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [abs_of_neg hr, abs_of_neg (Real.arctan_lt_zero.mpr hr), ← Real.arctan_neg]
      exact (arctan_lt_self_of_pos (neg_pos.mpr hr)).le
    · simp
    · rw [abs_of_pos hr, abs_of_pos (Real.arctan_pos.mpr hr)]
      exact (arctan_lt_self_of_pos hr).le
  linarith [harc ((1 + w).im / (1 + w).re)]

-- Argument Principle for Flog on any log-polar rectangle [x1, x2] x [0, pi/2] with nonvanishing boundary.
private lemma argument_principle_Flog_rect {x₁ x₂ : ℝ} (hx₁₂ : x₁ < x₂)
    (hbot_pos : 0 < (Flog (x₁ : ℂ)).re)
    (hF_bdry_ne : ∀ w ∈ uIcc x₁ x₂ ×ℂ uIcc (0 : ℝ) (Real.pi / 2),
      (w.re = x₁ ∨ w.re = x₂ ∨ w.im = 0 ∨ w.im = Real.pi / 2) → Flog w ≠ 0) :
    ∃ (Zfin : Finset ℂ) (m : ℂ → ℕ),
      (∀ w ∈ uIcc x₁ x₂ ×ℂ uIcc (0 : ℝ) (Real.pi / 2), Flog w = 0 → w ∈ Zfin ∧ 1 ≤ m w) ∧
      rectBdryInt (fun w => deriv Flog w / Flog w) x₁ x₂ 0 (Real.pi / 2) =
        ((∑ z ∈ Zfin, m z : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
  set Q : Set ℂ := uIcc x₁ x₂ ×ℂ uIcc (0 : ℝ) (Real.pi / 2)
  have hQ_sub : Q ⊆ S_strip := by
    intro w hw
    simp only [Q, Complex.mem_reProdIm, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hw
    exact ⟨by linarith [hw.2.1, Real.pi_pos], by linarith [hw.2.2, Real.pi_pos]⟩
  set Zset : Set ℂ := {w ∈ Q | Flog w = 0}
  have hZ_fin : Zset.Finite := by
    by_contra hinf
    have hQcomp : IsCompact Q := isCompact_uIcc.reProdIm isCompact_uIcc
    obtain ⟨zstar, hzstarQ, hacc⟩ :=
      (Set.Infinite.exists_accPt_of_subset_isCompact hinf hQcomp (fun _ h => h.1))
    have hfreq : ∃ᶠ w in 𝓝[≠] zstar, Flog w = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ h => h.2
    have hzero : EqOn Flog 0 S_strip :=
      (differentiableOn_Flog.analyticOnNhd isOpen_S_strip).eqOn_zero_of_preconnected_of_frequently_eq_zero
        convex_S_strip.isPreconnected (hQ_sub hzstarQ) hfreq
    have hx₁_mem : (x₁ : ℂ) ∈ S_strip := ⟨by simp; positivity, by simp; positivity⟩
    have h0 : Flog (x₁ : ℂ) = 0 := hzero hx₁_mem
    have hpos := hbot_pos
    rw [h0, Complex.zero_re] at hpos; linarith
  set Zfin : Finset ℂ := hZ_fin.toFinset
  have hZfin_sub : (↑Zfin : Set ℂ) ⊆ S_strip := fun z hz =>
    hQ_sub (hZ_fin.mem_toFinset.mp (Finset.mem_coe.mp hz)).1
  have hF_nonempty : ∃ z ∈ S_strip, Flog z ≠ 0 := by
    refine ⟨(x₁ : ℂ), ⟨by simp; positivity, by simp; positivity⟩, ?_⟩
    intro h0; have := hbot_pos; rw [h0, Complex.zero_re] at this; linarith
  obtain ⟨m, H, hH, hfac, hH_ne_Z, hH_iff, hm_pos⟩ :=
    factor_zeros_finset isOpen_S_strip convex_S_strip.isPreconnected Zfin hZfin_sub
      differentiableOn_Flog hF_nonempty
  have hH_ne_Q : ∀ w ∈ Q, H w ≠ 0 := by
    intro w hw
    by_cases hwZ : w ∈ Zfin
    · exact hH_ne_Z w hwZ
    · intro h0
      have hF0 : Flog w = 0 := (hH_iff w (hQ_sub hw) hwZ).mp h0
      exact hwZ (hZ_fin.mem_toFinset.mpr ⟨hw, hF0⟩)
  have hH_bdry0 : rectBdryInt (fun w => deriv H w / H w) x₁ x₂ 0 (Real.pi / 2) = 0 := by
    refine rectBdryInt_eq_zero_of_differentiableOn ?_
    intro w hw
    have hwS := hQ_sub hw
    have hH_diff : DifferentiableAt ℂ H w := hH.differentiableAt (isOpen_S_strip.mem_nhds hwS)
    have hdH_diff : DifferentiableAt ℂ (deriv H) w :=
      ((hH.analyticOnNhd isOpen_S_strip).deriv w hwS).differentiableAt
    exact (hdH_diff.div hH_diff (hH_ne_Q w hw)).differentiableWithinAt
  have hlogderiv_eq : ∀ w ∈ Q, Flog w ≠ 0 →
      deriv Flog w / Flog w = (∑ z ∈ Zfin, (m z : ℂ) * (w - z)⁻¹) + deriv H w / H w := by
    intro w hw hFw
    have hwS := hQ_sub hw
    have hprod_ev : Flog =ᶠ[𝓝 w] fun u => (∏ z ∈ Zfin, (u - z) ^ m z) * H u := by
      filter_upwards [isOpen_S_strip.mem_nhds hwS] with u hu
      exact hfac u hu
    have hP_ne : ∏ z ∈ Zfin, (w - z) ^ m z ≠ 0 := by
      intro h0; rw [hfac w hwS, h0, zero_mul] at hFw; exact hFw rfl
    have hH_ne : H w ≠ 0 := hH_ne_Q w hw
    have hdP : HasDerivAt (fun u => ∏ z ∈ Zfin, (u - z) ^ m z)
        ((∏ z ∈ Zfin, (w - z) ^ m z) * ∑ z ∈ Zfin, (m z : ℂ) * (w - z)⁻¹) w := by
      have h1 := HasDerivAt.finset_prod (u := Zfin) (f := fun z u => (u - z) ^ m z)
        (f' := fun z => (m z : ℂ) * (w - z) ^ (m z - 1)) fun z _ => by
          have hd := ((hasDerivAt_id w).sub_const z).pow (m z)
          simpa using hd
      convert h1 using 1
      · ext u; simp [Finset.prod_apply]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hwz : w - z ≠ 0 := by
          intro h0
          have hwz_eq : w = z := sub_eq_zero.mp h0
          have hFz : Flog z = 0 := (hZ_fin.mem_toFinset.mp hz).2
          exact hFw (hwz_eq ▸ hFz)
        rw [← Finset.mul_prod_erase Zfin (fun j => (w - j) ^ m j) hz]
        cases hm : m z with
        | zero => simp [hm]
        | succ k =>
          dsimp only
          rw [hm, Nat.add_sub_cancel, pow_succ, smul_eq_mul]
          field_simp [hwz]
    have hdH := (hH.differentiableAt (isOpen_S_strip.mem_nhds hwS)).hasDerivAt
    have hdF : HasDerivAt Flog
        (((∏ z ∈ Zfin, (w - z) ^ m z) * ∑ z ∈ Zfin, (m z : ℂ) * (w - z)⁻¹) * H w +
          (∏ z ∈ Zfin, (w - z) ^ m z) * deriv H w) w :=
      (hdP.mul hdH).congr_of_eventuallyEq hprod_ev
    rw [hdF.deriv, hfac w hwS]
    field_simp [hP_ne, hH_ne]
  have hZ_int : ∀ z ∈ Zfin, x₁ < z.re ∧ z.re < x₂ ∧ 0 < z.im ∧ z.im < Real.pi / 2 := by
    intro z hz
    have ⟨hzQ, hFz⟩ := hZ_fin.mem_toFinset.mp hz
    have hmem := hzQ
    simp only [Q, Complex.mem_reProdIm, Set.uIcc_of_le hx₁₂.le,
      Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hmem
    refine ⟨lt_of_le_of_ne hmem.1.1 (fun h => hF_bdry_ne z hzQ (Or.inl h.symm) hFz),
      lt_of_le_of_ne hmem.1.2 (fun h => hF_bdry_ne z hzQ (Or.inr (Or.inl h)) hFz),
      lt_of_le_of_ne hmem.2.1 (fun h => hF_bdry_ne z hzQ (Or.inr (Or.inr (Or.inl h.symm))) hFz),
      lt_of_le_of_ne hmem.2.2 (fun h => hF_bdry_ne z hzQ (Or.inr (Or.inr (Or.inr h))) hFz)⟩
  refine ⟨Zfin, m, fun w hw hFw => ⟨hZ_fin.mem_toFinset.mpr ⟨hw, hFw⟩,
      hm_pos w (hZ_fin.mem_toFinset.mpr ⟨hw, hFw⟩) hFw⟩, ?_⟩
  have hcongr : rectBdryInt (fun w => deriv Flog w / Flog w) x₁ x₂ 0 (Real.pi / 2) =
      rectBdryInt (fun w => (∑ z ∈ Zfin, (m z : ℂ) * (w - z)⁻¹) + deriv H w / H w)
        x₁ x₂ 0 (Real.pi / 2) := by
    unfold rectBdryInt
    have h1 : ∀ x ∈ uIcc x₁ x₂,
        deriv Flog ((x : ℂ) + (0 : ℝ) * I) / Flog ((x : ℂ) + (0 : ℝ) * I) =
        (∑ z ∈ Zfin, (m z : ℂ) * ((x : ℂ) + (0 : ℝ) * I - z)⁻¹) +
          deriv H ((x : ℂ) + (0 : ℝ) * I) / H ((x : ℂ) + (0 : ℝ) * I) := fun x hx =>
      hlogderiv_eq _ ⟨by simpa using hx, by simp⟩
        (hF_bdry_ne _ ⟨by simpa using hx, by simp⟩ (Or.inr (Or.inr (Or.inl (by simp)))))
    have h2 : ∀ x ∈ uIcc x₁ x₂,
        deriv Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) / Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) =
        (∑ z ∈ Zfin, (m z : ℂ) * ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I - z)⁻¹) +
          deriv H ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) / H ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) := fun x hx =>
      hlogderiv_eq _ ⟨by simpa using hx, by simp [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]; positivity⟩
        (hF_bdry_ne _ ⟨by simpa using hx, by simp [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]; positivity⟩
          (Or.inr (Or.inr (Or.inr (by simp)))))
    have h3 : ∀ y ∈ uIcc (0 : ℝ) (Real.pi / 2),
        deriv Flog ((x₂ : ℂ) + (y : ℂ) * I) / Flog ((x₂ : ℂ) + (y : ℂ) * I) =
        (∑ z ∈ Zfin, (m z : ℂ) * ((x₂ : ℂ) + (y : ℂ) * I - z)⁻¹) +
          deriv H ((x₂ : ℂ) + (y : ℂ) * I) / H ((x₂ : ℂ) + (y : ℂ) * I) := fun y hy =>
      hlogderiv_eq _ ⟨by simp [hx₁₂.le], by simpa using hy⟩
        (hF_bdry_ne _ ⟨by simp [hx₁₂.le], by simpa using hy⟩ (Or.inr (Or.inl (by simp))))
    have h4 : ∀ y ∈ uIcc (0 : ℝ) (Real.pi / 2),
        deriv Flog ((x₁ : ℂ) + (y : ℂ) * I) / Flog ((x₁ : ℂ) + (y : ℂ) * I) =
        (∑ z ∈ Zfin, (m z : ℂ) * ((x₁ : ℂ) + (y : ℂ) * I - z)⁻¹) +
          deriv H ((x₁ : ℂ) + (y : ℂ) * I) / H ((x₁ : ℂ) + (y : ℂ) * I) := fun y hy =>
      hlogderiv_eq _ ⟨by simp [hx₁₂.le], by simpa using hy⟩
        (hF_bdry_ne _ ⟨by simp [hx₁₂.le], by simpa using hy⟩ (Or.inl (by simp)))
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
      intervalIntegral.integral_congr h3, intervalIntegral.integral_congr h4]
  rw [hcongr]
  have hH_cont : ContinuousOn (fun w => deriv H w / H w) Q := by
    refine ContinuousOn.div ?_ (hH.continuousOn.mono hQ_sub) hH_ne_Q
    exact ((hH.analyticOnNhd isOpen_S_strip).deriv.continuousOn).mono hQ_sub
  have hterm_cont : ∀ z ∈ Zfin,
      ContinuousOn (fun x : ℝ => (m z : ℂ) * ((x : ℂ) + (0 : ℝ) * I - z)⁻¹) (uIcc x₁ x₂) ∧
      ContinuousOn (fun x : ℝ => (m z : ℂ) * ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I - z)⁻¹) (uIcc x₁ x₂) ∧
      ContinuousOn (fun y : ℝ => (m z : ℂ) * ((x₂ : ℂ) + (y : ℂ) * I - z)⁻¹) (uIcc 0 (Real.pi / 2)) ∧
      ContinuousOn (fun y : ℝ => (m z : ℂ) * ((x₁ : ℂ) + (y : ℂ) * I - z)⁻¹) (uIcc 0 (Real.pi / 2)) := by
    intro z hz
    have ⟨h1, h2, h3, h4⟩ := hZ_int z hz
    refine ⟨continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith),
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ h0 => by
        have := congrArg Complex.im h0; simp at this; linarith),
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ h0 => by
        have := congrArg Complex.re h0; simp at this; linarith),
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y _ h0 => by
        have := congrArg Complex.re h0; simp at this; linarith)⟩
  have hsum_int1 : IntervalIntegrable (fun x : ℝ => ∑ z ∈ Zfin, (m z : ℂ) * ((x : ℂ) + (0 : ℝ) * I - z)⁻¹)
      volume x₁ x₂ := by
    have h := IntervalIntegrable.sum Zfin (fun z hz => (hterm_cont z hz).1.intervalIntegrable (μ := volume))
    exact h.congr fun x _ => Finset.sum_apply x Zfin _
  have hsum_int2 : IntervalIntegrable (fun x : ℝ => ∑ z ∈ Zfin, (m z : ℂ) * ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I - z)⁻¹)
      volume x₁ x₂ := by
    have h := IntervalIntegrable.sum Zfin (fun z hz => (hterm_cont z hz).2.1.intervalIntegrable (μ := volume))
    exact h.congr fun x _ => Finset.sum_apply x Zfin _
  have hsum_int3 : IntervalIntegrable (fun y : ℝ => ∑ z ∈ Zfin, (m z : ℂ) * ((x₂ : ℂ) + (y : ℂ) * I - z)⁻¹)
      volume 0 (Real.pi / 2) := by
    have h := IntervalIntegrable.sum Zfin (fun z hz => (hterm_cont z hz).2.2.1.intervalIntegrable (μ := volume))
    exact h.congr fun y _ => Finset.sum_apply y Zfin _
  have hsum_int4 : IntervalIntegrable (fun y : ℝ => ∑ z ∈ Zfin, (m z : ℂ) * ((x₁ : ℂ) + (y : ℂ) * I - z)⁻¹)
      volume 0 (Real.pi / 2) := by
    have h := IntervalIntegrable.sum Zfin (fun z hz => (hterm_cont z hz).2.2.2.intervalIntegrable (μ := volume))
    exact h.congr fun y _ => Finset.sum_apply y Zfin _
  have hH_int1 : IntervalIntegrable (fun x : ℝ => deriv H ((x : ℂ) + (0 : ℝ) * I) / H ((x : ℂ) + (0 : ℝ) * I))
      volume x₁ x₂ :=
    (hH_cont.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simp⟩).intervalIntegrable
  have hH_int2 : IntervalIntegrable (fun x : ℝ => deriv H ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) / H ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I))
      volume x₁ x₂ :=
    (hH_cont.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simp [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]; positivity⟩).intervalIntegrable
  have hH_int3 : IntervalIntegrable (fun y : ℝ => deriv H ((x₂ : ℂ) + (y : ℂ) * I) / H ((x₂ : ℂ) + (y : ℂ) * I))
      volume 0 (Real.pi / 2) :=
    (hH_cont.comp (by fun_prop) fun y hy => ⟨by simp [hx₁₂.le], by simpa using hy⟩).intervalIntegrable
  have hH_int4 : IntervalIntegrable (fun y : ℝ => deriv H ((x₁ : ℂ) + (y : ℂ) * I) / H ((x₁ : ℂ) + (y : ℂ) * I))
      volume 0 (Real.pi / 2) :=
    (hH_cont.comp (by fun_prop) fun y hy => ⟨by simp [hx₁₂.le], by simpa using hy⟩).intervalIntegrable
  rw [rectBdryInt_add (f := fun w => ∑ z ∈ Zfin, (m z : ℂ) * (w - z)⁻¹) (g := fun w => deriv H w / H w)
      hsum_int1 hH_int1 hsum_int2 hH_int2 hsum_int3 hH_int3 hsum_int4 hH_int4,
    hH_bdry0, add_zero]
  unfold rectBdryInt
  rw [intervalIntegral.integral_finset_sum fun z hz => (hterm_cont z hz).1.intervalIntegrable,
    intervalIntegral.integral_finset_sum fun z hz => (hterm_cont z hz).2.1.intervalIntegrable,
    intervalIntegral.integral_finset_sum fun z hz => (hterm_cont z hz).2.2.1.intervalIntegrable,
    intervalIntegral.integral_finset_sum fun z hz => (hterm_cont z hz).2.2.2.intervalIntegrable]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hrec := rectBdryInt_const_mul (m z : ℂ) (fun w => (w - z)⁻¹) x₁ x₂ 0 (Real.pi / 2)
  have ⟨h1, h2, h3, h4⟩ := hZ_int z hz
  rw [rectBdryInt_inv_sub h1 h2 h3 h4] at hrec
  simpa [rectBdryInt] using hrec

-- Helper: small-y argument bound |theta eps| < 1/3 when C1 * eps < 1/4.
private lemma abs_theta_lt_third_of_small {ε : ℝ} (hε_pos : 0 < ε) (hC1ε : C1_const * ε < 1 / 4) :
    |theta ε| < 1 / 3 := by
  have hsmall : ∀ y ∈ Icc (0 : ℝ) ε, ‖phiZ ((y : ℂ) * I) - 1‖ < 1 / 4 := fun y hy => by
    calc ‖phiZ ((y : ℂ) * I) - 1‖ ≤ C1_const * ‖((y : ℂ) * I)‖ := norm_phiZ_sub_one_le (by simp)
      _ = C1_const * y := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]
      _ ≤ C1_const * ε := mul_le_mul_of_nonneg_left hy.2 C1_const_pos.le
      _ < 1 / 4 := hC1ε
  have hre_pos : ∀ y ∈ Icc (0 : ℝ) ε, 0 < (phiZ ((y : ℂ) * I)).re := fun y hy => by
    have hlt := hsmall y hy
    have := abs_le.mp (Complex.abs_re_le_norm (phiZ ((y : ℂ) * I) - 1))
    simp only [Complex.sub_re, Complex.one_re] at this; linarith
  have hcont_g : ContinuousOn (fun y : ℝ => theta y + (phiZ ((y : ℂ) * I)).arg) (Icc 0 ε) := by
    refine (continuousOn_theta.mono fun y hy => hy.1).add ?_
    intro y hy
    have hphi_c : ContinuousWithinAt (fun t : ℝ => phiZ ((t : ℂ) * I)) (Icc 0 ε) y :=
      (continuousOn_phiZ.comp (s := Icc 0 ε) (by fun_prop) fun t _ => by simp).continuousWithinAt hy
    exact ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => phiZ ((t : ℂ) * I))
      (Complex.continuousAt_arg (Or.inl (hre_pos y hy))) hphi_c
  have hconst : ∀ y ∈ Icc (0 : ℝ) ε, theta y + (phiZ ((y : ℂ) * I)).arg = 0 := by
    have h2pi : ∀ y ∈ Icc (0 : ℝ) ε, ∃ k : ℤ, theta y + (phiZ ((y : ℂ) * I)).arg = k * (2 * Real.pi) := by
      intro y hy
      have h1 := phiZ_I_mul_eq_norm_mul_exp_neg_I_theta hy.1
      have h2 := Complex.norm_mul_exp_arg_mul_I (phiZ ((y : ℂ) * I))
      have hne : ((‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (phiZ_I_mul_ne_zero hy.1)).ne'
      have hexp : Complex.exp ((phiZ ((y : ℂ) * I)).arg * I) = Complex.exp (-((theta y : ℂ) * I)) :=
        mul_left_cancel₀ hne (h2.trans h1)
      have h1' : Complex.exp ((((theta y + (phiZ ((y : ℂ) * I)).arg : ℝ) : ℂ)) * I) = 1 := by
        rw [show ((((theta y + (phiZ ((y : ℂ) * I)).arg : ℝ) : ℂ)) * I) =
            ((phiZ ((y : ℂ) * I)).arg : ℂ) * I - (-((theta y : ℂ) * I)) by push_cast; ring,
          Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1'
      refine ⟨k, ?_⟩
      have him := congrArg Complex.im hk
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
      linarith
    intro y hy
    by_contra hne0
    have h0 : theta 0 + (phiZ ((0 : ℝ) * I)).arg = 0 := by simp [theta_zero, phiZ_zero]
    have hhalf : Real.pi ∈ Icc (min (theta 0 + (phiZ ((0 : ℝ) * I)).arg) (theta y + (phiZ ((y : ℂ) * I)).arg))
        (max (theta 0 + (phiZ ((0 : ℝ) * I)).arg) (theta y + (phiZ ((y : ℂ) * I)).arg)) ∨
        -Real.pi ∈ Icc (min (theta 0 + (phiZ ((0 : ℝ) * I)).arg) (theta y + (phiZ ((y : ℂ) * I)).arg))
        (max (theta 0 + (phiZ ((0 : ℝ) * I)).arg) (theta y + (phiZ ((y : ℂ) * I)).arg)) := by
      obtain ⟨k, hk⟩ := h2pi y hy
      have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; exact hne0 hk
      rw [h0, hk]
      rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
      · right
        have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        constructor
        · exact le_trans (min_le_right _ _) (by nlinarith [Real.pi_pos])
        · exact le_trans (by linarith [Real.pi_pos]) (le_max_left _ _)
      · left
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        constructor
        · exact le_trans (min_le_left _ _) (by linarith [Real.pi_pos])
        · exact le_trans (by nlinarith [Real.pi_pos]) (le_max_right _ _)
    have hsub : Icc 0 y ⊆ Icc 0 ε := fun t ht => ⟨ht.1, le_trans ht.2 hy.2⟩
    have hreach : ∀ v ∈ Icc (min (theta 0 + (phiZ ((0 : ℝ) * I)).arg) (theta y + (phiZ ((y : ℂ) * I)).arg))
        (max (theta 0 + (phiZ ((0 : ℝ) * I)).arg) (theta y + (phiZ ((y : ℂ) * I)).arg)),
        ∃ t ∈ Icc 0 y, theta t + (phiZ ((t : ℂ) * I)).arg = v := fun v hv => by
      rcases le_total (theta 0 + (phiZ ((0 : ℝ) * I)).arg) (theta y + (phiZ ((y : ℂ) * I)).arg) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hv
        exact intermediate_value_Icc hy.1 (hcont_g.mono hsub) hv
      · rw [min_eq_right hle, max_eq_left hle] at hv
        exact intermediate_value_Icc' hy.1 (hcont_g.mono hsub) hv
    rcases hhalf with hp | hm
    · obtain ⟨t, ht, hteq⟩ := hreach Real.pi hp
      obtain ⟨k, hk⟩ := h2pi t (hsub ht)
      rw [hteq] at hk
      have hk2 : (2 * k : ℤ) = 1 := by
        have : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by
          push_cast; nlinarith [Real.pi_pos]
        exact_mod_cast this
      omega
    · obtain ⟨t, ht, hteq⟩ := hreach (-Real.pi) hm
      obtain ⟨k, hk⟩ := h2pi t (hsub ht)
      rw [hteq] at hk
      have hk2 : (2 * k : ℤ) = -1 := by
        have : ((2 * k : ℤ) : ℝ) = (-1 : ℝ) := by
          push_cast; nlinarith [Real.pi_pos]
        exact_mod_cast this
      omega
  have heq := hconst ε ⟨hε_pos.le, le_rfl⟩
  have hθ_eq : theta ε = -(phiZ ((ε : ℂ) * I)).arg := by linarith
  rw [hθ_eq, abs_neg]
  have h1 : phiZ ((ε : ℂ) * I) = 1 + (phiZ ((ε : ℂ) * I) - 1) := by ring
  rw [h1]; exact abs_arg_one_add_lt_third (hsmall ε ⟨hε_pos.le, le_rfl⟩)

-- Lemma 7(1): Zero-freeness of phiZ on the closed right half-plane {Re t >= 0}.
theorem phiZ_ne_zero_of_re_nonneg {t : ℂ} (ht : 0 ≤ t.re) : phiZ t ≠ 0 := by
  -- Reduce to the open first quadrant Q1 = {Re > 0, Im > 0}.
  suffices hQ1 : ∀ w : ℂ, 0 < w.re → 0 < w.im → phiZ w ≠ 0 by
    rcases eq_or_lt_of_le ht with hre0 | hre_pos
    · rcases le_or_gt 0 t.im with him0 | him_neg
      · have ht_eq : t = ((t.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [← hre0]
        rw [ht_eq]; exact phiZ_I_mul_ne_zero him0
      · have hconj_eq : starRingEnd ℂ t = (((-t.im : ℝ) : ℂ)) * I := by
          apply Complex.ext <;> simp [← hre0]
        intro h0
        have h1 : phiZ (starRingEnd ℂ t) = 0 := by rw [phiZ_conj, h0, map_zero]
        rw [hconj_eq] at h1
        exact phiZ_I_mul_ne_zero (by linarith) h1
    · rcases lt_trichotomy t.im 0 with him_neg | him0 | him_pos
      · intro h0
        have h1 : phiZ (starRingEnd ℂ t) = 0 := by rw [phiZ_conj, h0, map_zero]
        exact hQ1 (starRingEnd ℂ t) (by simp [hre_pos]) (by simp; linarith) h1
      · have ht_eq : t = (t.re : ℂ) := by apply Complex.ext <;> simp [him0]
        rw [ht_eq, phiZ_ofReal_eq_charFun hre_pos.le, charFun_muZ_eq_laplaceV]
        exact Complex.ofReal_ne_zero.mpr (laplaceV_pos (by positivity)).ne'
      · exact hQ1 t hre_pos him_pos
  -- Argument Principle on log-polar rectangle Q = [log eps, log R] x [0, pi/2] for Flog.
  intro t₀ ht₀_re ht₀_im
  have ht₀_ne : t₀ ≠ 0 := fun h => by rw [h] at ht₀_re; simp at ht₀_re
  have ht₀_norm : 0 < ‖t₀‖ := norm_pos_iff.mpr ht₀_ne
  set ε : ℝ := min (‖t₀‖ / 2) (1 / (8 * C1_const))
  have hε_pos : 0 < ε := lt_min (half_pos ht₀_norm) (by have := C1_const_pos; positivity)
  have hε_lt : ε < ‖t₀‖ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht₀_norm)
  have hC1ε : C1_const * ε < 1 / 4 := by
    have h1 : ε ≤ 1 / (8 * C1_const) := min_le_right _ _
    have h2 : C1_const * ε ≤ 1 / 8 := by
      calc C1_const * ε ≤ C1_const * (1 / (8 * C1_const)) :=
            mul_le_mul_of_nonneg_left h1 C1_const_pos.le
        _ = 1 / 8 := by field_simp [C1_const_pos.ne']
    linarith
  set R : ℝ := max (2 * ‖t₀‖) (8 * Real.sqrt (3 / (8 * Real.pi)) * C2_const + 1)
  have hR_gt : ‖t₀‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans ht₀_norm hR_gt
  have hεR : ε < R := lt_trans hε_lt hR_gt
  have hC2R : Real.sqrt (3 / (8 * Real.pi)) * C2_const / R < 1 / 4 := by
    have h1 : 8 * Real.sqrt (3 / (8 * Real.pi)) * C2_const < R :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hR_pos]; linarith
  set x₁ : ℝ := Real.log ε
  set x₂ : ℝ := Real.log R
  have hx₁₂ : x₁ < x₂ := Real.log_lt_log hε_pos hεR
  set Q : Set ℂ := uIcc x₁ x₂ ×ℂ uIcc 0 (Real.pi / 2)
  have hQ_sub : Q ⊆ S_strip := by
    intro w hw
    simp only [Q, Complex.mem_reProdIm, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hw
    exact ⟨by linarith [hw.2.1, Real.pi_pos], by linarith [hw.2.2, Real.pi_pos]⟩
  -- Key norm/perturbation facts on the 4 edges of Q.
  have hnorm_exp : ∀ w : ℂ, ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp
  have hbot_pos : ∀ x ∈ Icc x₁ x₂, 0 < (Flog (x : ℂ)).re ∧ (Flog (x : ℂ)).im = 0 := by
    intro x _
    have h1 : Flog (x : ℂ) = phiZ ((Real.exp x : ℝ) : ℂ) := by
      rw [Flog_eq_phiZ (by simp) (by simp; positivity), Complex.ofReal_exp]
    rw [h1, phiZ_ofReal_eq_charFun (Real.exp_pos x).le, charFun_muZ_eq_laplaceV]
    exact ⟨laplaceV_pos (by positivity), by simp⟩
  have htop_ne : ∀ x ∈ Icc x₁ x₂, Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) ≠ 0 := by
    intro x _
    have hexp : Complex.exp ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) = ((Real.exp x : ℝ) : ℂ) * I := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
    rw [Flog_eq_phiZ (by simp; positivity) (by simp), hexp]
    exact phiZ_I_mul_ne_zero (Real.exp_pos x).le
  have hleft_pert : ∀ α ∈ Icc (0 : ℝ) (Real.pi / 2),
      ‖Flog ((x₁ : ℂ) + (α : ℂ) * I) - 1‖ < 1 / 4 := by
    intro α hα
    rw [Flog_eq_phiZ (by simp [hα.1]) (by simp [hα.2])]
    have hre : 0 ≤ (Complex.exp ((x₁ : ℂ) + (α : ℂ) * I)).re := by
      rw [Complex.exp_re]
      exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
        ⟨by simp; linarith [hα.1, Real.pi_pos], by simp [hα.2]⟩)
    have hnorm : ‖Complex.exp ((x₁ : ℂ) + (α : ℂ) * I)‖ = ε := by
      rw [Complex.norm_exp]; simp [x₁, Real.exp_log hε_pos]
    calc ‖phiZ (Complex.exp ((x₁ : ℂ) + (α : ℂ) * I)) - 1‖
        ≤ C1_const * ‖Complex.exp ((x₁ : ℂ) + (α : ℂ) * I)‖ := norm_phiZ_sub_one_le hre
      _ = C1_const * ε := by rw [hnorm]
      _ < 1 / 4 := hC1ε
  -- Define error term E on right edge: exp(R*e^{i*alpha}) * Flog(log R + i*alpha) = sqrt(8pi/(3R)) * e^{-i*alpha/2} * (1 + E(alpha)).
  set cR : ℝ := Real.sqrt (8 * Real.pi / (3 * R))
  have hcR_pos : 0 < cR := Real.sqrt_pos.mpr (by positivity)
  let E_right : ℝ → ℂ := fun α =>
    (Complex.exp (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I)) * Flog ((x₂ : ℂ) + (α : ℂ) * I)) /
      ((cR : ℂ) * Complex.exp (-((α / 2 : ℝ) : ℂ) * I)) - 1
  have hright_pert : ∀ α ∈ Icc (0 : ℝ) (Real.pi / 2), ‖E_right α‖ < 1 / 4 := by
    intro α hα
    set w : ℂ := Complex.exp ((x₂ : ℂ) + (α : ℂ) * I)
    have hw_re : 0 ≤ w.re := by
      simp only [w, Complex.exp_re]
      exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
        ⟨by simp; linarith [hα.1, Real.pi_pos], by simp [hα.2]⟩)
    have hw_norm : ‖w‖ = R := by simp only [w, Complex.norm_exp]; simp [x₂, Real.exp_log hR_pos]
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hw_arg : w.arg = α := by
      have hrew : w = (R : ℂ) * (Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * I) := by
        simp only [w]
        rw [Complex.exp_add, ← Complex.ofReal_exp, show Real.exp x₂ = R from Real.exp_log hR_pos,
          Complex.exp_mul_I]
      rw [hrew]
      exact Complex.arg_mul_cos_add_sin_mul_I hR_pos ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos, hα.2]⟩
    have hcpow : ((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * w ^ (-(1 / 2 : ℂ)) =
        (cR : ℂ) * Complex.exp (-((α / 2 : ℝ) : ℂ) * I) := by
      have hlog : Complex.log w = ((Real.log R : ℝ) : ℂ) + (α : ℂ) * I := by
        apply Complex.ext
        · rw [Complex.log_re, hw_norm]; simp
        · rw [Complex.log_im, hw_arg]; simp
      rw [Complex.cpow_def_of_ne_zero hw_ne, hlog]
      have hRsq : (((R ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) = Complex.exp (((Real.log R * -(1 / 2 : ℝ) : ℝ) : ℂ)) := by
        rw [Real.rpow_def_of_pos hR_pos, Complex.ofReal_exp]
      have hcR_eq : cR = Real.sqrt (8 * Real.pi / 3) * R ^ (-(1 / 2 : ℝ)) := by
        unfold cR
        rw [show 8 * Real.pi / (3 * R) = (8 * Real.pi / 3) * R⁻¹ by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x := R⁻¹), ← Real.rpow_neg_one,
          ← Real.rpow_mul hR_pos.le]; norm_num
      rw [hcR_eq, Complex.ofReal_mul, hRsq, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hasym := norm_exp_mul_phiZ_sub_asymp_le hw_re hw_ne
    rw [hw_norm, hcpow] at hasym
    have hF : Flog ((x₂ : ℂ) + (α : ℂ) * I) = phiZ w := Flog_eq_phiZ (by simp [hα.1]) (by simp [hα.2])
    set denom : ℂ := (cR : ℂ) * Complex.exp (-((α / 2 : ℝ) : ℂ) * I)
    have hden_norm : ‖denom‖ = cR := by
      simp only [denom, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcR_pos]
      rw [show -((α / 2 : ℝ) : ℂ) * I = (((-(α / 2) : ℝ) : ℂ)) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hden_ne : denom ≠ 0 := by rw [← norm_ne_zero_iff, hden_norm]; exact hcR_pos.ne'
    have hE_eq : E_right α = (Complex.exp w * phiZ w - denom) / denom := by
      have hcR_ne : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcR_pos.ne'
      simp only [E_right, hF, denom, w]; field_simp [hcR_ne, Complex.exp_ne_zero]
    rw [hE_eq, norm_div, hden_norm]
    have hR32 : R ^ (3 / 2 : ℝ) = R * Real.sqrt R := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hcR_inv : 1 / (cR * Real.sqrt R) = Real.sqrt (3 / (8 * Real.pi)) := by
      have h1 : cR * Real.sqrt R = Real.sqrt (8 * Real.pi / 3) := by
        unfold cR; rw [← Real.sqrt_mul (by positivity),
          show 8 * Real.pi / (3 * R) * R = 8 * Real.pi / 3 by field_simp [hR_pos.ne']]
      rw [h1, one_div, ← Real.sqrt_inv, inv_div]
    calc ‖Complex.exp w * phiZ w - denom‖ / cR
        ≤ (C2_const / R ^ (3 / 2 : ℝ)) / cR := div_le_div_of_nonneg_right hasym hcR_pos.le
      _ = (1 / (cR * Real.sqrt R)) * C2_const / R := by rw [hR32]; ring
      _ = Real.sqrt (3 / (8 * Real.pi)) * C2_const / R := by rw [hcR_inv]
      _ < 1 / 4 := hC2R
  -- Flog has no zeros on the boundary of Q.
  have hF_bdry_ne : ∀ w ∈ Q, (w.re = x₁ ∨ w.re = x₂ ∨ w.im = 0 ∨ w.im = Real.pi / 2) → Flog w ≠ 0 := by
    intro w hw hbdry
    simp only [Q, Complex.mem_reProdIm, Set.uIcc_of_le hx₁₂.le,
      Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hw
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
    rcases hbdry with hx | hx | hy | hy
    · intro h0
      have hlt := hleft_pert w.im hw.2
      rw [← hx, ← hw_eq, h0, zero_sub, norm_neg, norm_one] at hlt; linarith
    · intro h0
      have hlt := hright_pert w.im hw.2
      simp only [E_right, ← hx, ← hw_eq, h0, mul_zero, zero_div, zero_sub, norm_neg, norm_one] at hlt
      linarith
    · have hpos := (hbot_pos w.re hw.1).1
      rw [hw_eq, hy]; simp only [Complex.ofReal_zero, zero_mul, add_zero]
      intro h0; rw [h0, Complex.zero_re] at hpos; linarith
    · rw [hw_eq, hy]; exact htop_ne w.re hw.1
  -- Apply Argument Principle to Flog on Q = [x1, x2] x [0, pi/2].
  obtain ⟨Zfin, m, hZ_mem, harg_prin⟩ :=
    argument_principle_Flog_rect hx₁₂ (hbot_pos x₁ ⟨le_rfl, hx₁₂.le⟩).1 hF_bdry_ne
  -- Directly compute Im(rectBdryInt (Flog'/Flog)) on the 4 edges via 4 explicit Complex.log primitives!
  have hF_cont : ContinuousOn (fun w => deriv Flog w / Flog w) {w ∈ Q | Flog w ≠ 0} := by
    refine ContinuousOn.div ?_ (differentiableOn_Flog.continuousOn.mono (fun w hw => hQ_sub hw.1))
      (fun w hw => hw.2)
    exact ((differentiableOn_Flog.analyticOnNhd isOpen_S_strip).deriv.continuousOn).mono
      (fun w hw => hQ_sub hw.1)
  -- Edge 1 (bottom): Im = 0.
  have hDelta1 : (∫ x in x₁..x₂, deriv Flog ((x : ℂ) + (0 : ℝ) * I) / Flog ((x : ℂ) + (0 : ℝ) * I)).im = 0 := by
    have hval : ∫ x in x₁..x₂, deriv Flog ((x : ℂ) + (0 : ℝ) * I) / Flog ((x : ℂ) + (0 : ℝ) * I) =
        Complex.log (Flog (x₂ : ℂ)) - Complex.log (Flog (x₁ : ℂ)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => Complex.log (Flog (x : ℂ)))
        (f' := fun x : ℝ => deriv Flog ((x : ℂ) + (0 : ℝ) * I) / Flog ((x : ℂ) + (0 : ℝ) * I))
        (a := x₁) (b := x₂) ?_ ?_
      · exact hftc
      · intro x hx
        rw [Set.uIcc_of_le hx₁₂.le] at hx
        have hF_diff : HasDerivAt (fun t : ℝ => Flog (t : ℂ)) (deriv Flog (x : ℂ)) x := by
          have hxS : (x : ℂ) ∈ S_strip := ⟨by simp only [Complex.ofReal_im]; linarith [Real.pi_pos],
            by simp only [Complex.ofReal_im]; linarith [Real.pi_pos]⟩
          have hd := (differentiableOn_Flog.differentiableAt (isOpen_S_strip.mem_nhds hxS)).hasDerivAt
          simpa using hasDerivAt_comp_real_complex (g := Flog) (h := fun t : ℝ => (t : ℂ))
            hd (Complex.ofRealCLM.hasDerivAt (x := x))
        have hslit : Flog (x : ℂ) ∈ slitPlane := Or.inl (hbot_pos x hx).1
        have hcomp := hasDerivAt_comp_real_complex (g := Complex.log) (h := fun t : ℝ => Flog (t : ℂ))
          (Complex.hasDerivAt_log hslit) hF_diff
        convert hcomp using 1; simp [div_eq_inv_mul]
      · refine ContinuousOn.intervalIntegrable ?_
        exact hF_cont.comp (by fun_prop) fun x hx =>
          ⟨⟨by simpa using hx, by simp⟩,
           hF_bdry_ne _ ⟨by simpa using hx, by simp⟩ (Or.inr (Or.inr (Or.inl (by simp))))⟩
    rw [hval, Complex.sub_im, Complex.log_im, Complex.log_im]
    have h1 := hbot_pos x₁ ⟨le_rfl, hx₁₂.le⟩
    have h2 := hbot_pos x₂ ⟨hx₁₂.le, le_rfl⟩
    have ha1 : (Flog (x₁ : ℂ)).arg = 0 := by rw [arg_eq_arctan_of_re_pos h1.1, h1.2, zero_div, Real.arctan_zero]
    have ha2 : (Flog (x₂ : ℂ)).arg = 0 := by rw [arg_eq_arctan_of_re_pos h2.1, h2.2, zero_div, Real.arctan_zero]
    rw [ha1, ha2, sub_self]
  -- Edge 2 (top): Im(-int top) = theta R - theta eps.
  have hDelta3 : (-(∫ x in x₁..x₂, deriv Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) /
      Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I))).im = theta R - theta ε := by
    let primTop : ℝ → ℂ := fun x =>
      -I * ((Real.exp x : ℝ) : ℂ) + Complex.log (Psi (Real.exp x))
    have hval : ∫ x in x₁..x₂, deriv Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) /
        Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) = primTop x₂ - primTop x₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primTop) (fun x hx => ?_) ?_
      · rw [Set.uIcc_of_le hx₁₂.le] at hx
        have hxS : (x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I ∈ S_strip :=
          ⟨by simp; linarith [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
        have hF_d : HasDerivAt (fun t : ℝ => Flog ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I))
            (deriv Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) x := by
          have hd := (differentiableOn_Flog.differentiableAt (isOpen_S_strip.mem_nhds hxS)).hasDerivAt
          have hl : HasDerivAt (fun t : ℝ => (t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (((Real.pi / 2 : ℝ) : ℂ) * I)
          simpa using hasDerivAt_comp_real_complex (g := Flog)
            (h := fun t : ℝ => (t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) hd hl
        have hPsi_eq : ∀ t : ℝ, Psi (Real.exp t) =
            Complex.exp (((Real.exp t : ℝ) : ℂ) * I) * Flog ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) := fun t => by
          have hexp : Complex.exp ((t : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) = ((Real.exp t : ℝ) : ℂ) * I := by
            rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, Complex.ofReal_div,
              Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
          rw [Flog_eq_phiZ (by simp; positivity) (by simp), hexp]; rfl
        have hE_d : HasDerivAt (fun t : ℝ => Complex.exp (((Real.exp t : ℝ) : ℂ) * I))
            (Complex.exp (((Real.exp x : ℝ) : ℂ) * I) * (((Real.exp x : ℝ) : ℂ) * I)) x := by
          have h1 : HasDerivAt (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * I) (((Real.exp x : ℝ) : ℂ) * I) x := by
            have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_exp x)
            simpa using h'.mul_const I
          simpa [mul_comm] using hasDerivAt_comp_real_complex (g := Complex.exp)
            (h := fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * I) (Complex.hasDerivAt_exp _) h1
        have hPsi_d : HasDerivAt (fun t : ℝ => Psi (Real.exp t))
            (Complex.exp (((Real.exp x : ℝ) : ℂ) * I) * (((Real.exp x : ℝ) : ℂ) * I) *
              Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) +
              Complex.exp (((Real.exp x : ℝ) : ℂ) * I) *
                deriv Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) x :=
          (hE_d.mul hF_d).congr_of_eventuallyEq (Eventually.of_forall hPsi_eq)
        have hPsi_slit : Psi (Real.exp x) ∈ slitPlane := Or.inl (Psi_re_pos (Real.exp_pos x).le)
        have hlog_d := hasDerivAt_comp_real_complex (g := Complex.log)
          (h := fun t : ℝ => Psi (Real.exp t)) (Complex.hasDerivAt_log hPsi_slit) hPsi_d
        have hlin_d : HasDerivAt (fun t : ℝ => -I * ((Real.exp t : ℝ) : ℂ))
            (-I * ((Real.exp x : ℝ) : ℂ)) x := by
          have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_exp x)
          simpa using h'.const_mul (-I)
        convert hlin_d.add hlog_d using 1
        dsimp only
        rw [hPsi_eq x]
        have hne1 : Complex.exp (((Real.exp x : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
        have hne2 : Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) ≠ 0 := htop_ne x hx
        field_simp [hne1, hne2]; ring
      · refine ContinuousOn.intervalIntegrable ?_
        exact hF_cont.comp (by fun_prop) fun x hx =>
          ⟨⟨by simpa using hx, by simp [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]; positivity⟩,
           hF_bdry_ne _ ⟨by simpa using hx, by simp [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]; positivity⟩
             (Or.inr (Or.inr (Or.inr (by simp))))⟩
    rw [hval, Complex.neg_im, Complex.sub_im]
    have him_prim : ∀ x : ℝ, (primTop x).im = -theta (Real.exp x) := fun x => by
      simp only [primTop, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im,
        arg_eq_arctan_of_re_pos (Psi_re_pos (Real.exp_pos x).le), theta]
      ring
    rw [him_prim x₂, him_prim x₁, show Real.exp x₂ = R from Real.exp_log hR_pos,
      show Real.exp x₁ = ε from Real.exp_log hε_pos]
    ring
  -- Edge 3 (right): Im(I * int right) = -(R + pi/4) + arg(1+E(pi/2)) - arg(1+E(0)).
  have hDelta2 : (I * ∫ α in (0 : ℝ)..(Real.pi / 2),
      deriv Flog ((x₂ : ℂ) + (α : ℂ) * I) / Flog ((x₂ : ℂ) + (α : ℂ) * I)).im =
      -(R + Real.pi / 4) + (1 + E_right (Real.pi / 2)).arg - (1 + E_right 0).arg := by
    let primRight : ℝ → ℂ := fun α =>
      -Complex.exp ((x₂ : ℂ) + (α : ℂ) * I) - ((α / 2 : ℝ) : ℂ) * I + Complex.log (1 + E_right α)
    have hval : I * ∫ α in (0 : ℝ)..(Real.pi / 2),
        deriv Flog ((x₂ : ℂ) + (α : ℂ) * I) / Flog ((x₂ : ℂ) + (α : ℂ) * I) =
        primRight (Real.pi / 2) - primRight 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primRight) (fun α hα => ?_) ?_
      · rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hα
        have hαS : (x₂ : ℂ) + (α : ℂ) * I ∈ S_strip :=
          ⟨by simp; linarith [hα.1, Real.pi_pos], by simp; linarith [hα.2, Real.pi_pos]⟩
        have hl : HasDerivAt (fun t : ℝ => (x₂ : ℂ) + (t : ℂ) * I) I α := by
          have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I α := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).mul_const I
          simpa using ht.const_add (x₂ : ℂ)
        have hF_d : HasDerivAt (fun t : ℝ => Flog ((x₂ : ℂ) + (t : ℂ) * I))
            (deriv Flog ((x₂ : ℂ) + (α : ℂ) * I) * I) α :=
          hasDerivAt_comp_real_complex (g := Flog) (h := fun t : ℝ => (x₂ : ℂ) + (t : ℂ) * I)
            (differentiableOn_Flog.differentiableAt (isOpen_S_strip.mem_nhds hαS)).hasDerivAt hl
        have hw_d : HasDerivAt (fun t : ℝ => Complex.exp ((x₂ : ℂ) + (t : ℂ) * I))
            (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I) * I) α :=
          hasDerivAt_comp_real_complex (g := Complex.exp) (h := fun t : ℝ => (x₂ : ℂ) + (t : ℂ) * I)
            (Complex.hasDerivAt_exp _) hl
        have hEE_d : HasDerivAt (fun t : ℝ => Complex.exp (Complex.exp ((x₂ : ℂ) + (t : ℂ) * I)))
            (Complex.exp (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I)) *
              (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I) * I)) α :=
          hasDerivAt_comp_real_complex (g := Complex.exp)
            (h := fun t : ℝ => Complex.exp ((x₂ : ℂ) + (t : ℂ) * I)) (Complex.hasDerivAt_exp _) hw_d
        have hrot_d : HasDerivAt (fun t : ℝ => Complex.exp (((t / 2 : ℝ) : ℂ) * I))
            (Complex.exp (((α / 2 : ℝ) : ℂ) * I) * ((1 / 2 : ℂ) * I)) α := by
          have h1 : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ) * I) ((1 / 2 : ℂ) * I) α := by
            have h' := ((Complex.ofRealCLM.hasDerivAt (x := α)).div_const (2 : ℂ)).mul_const I
            convert h' using 1
            ext t; simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_ofNat]
          exact hasDerivAt_comp_real_complex (g := Complex.exp)
            (h := fun t : ℝ => ((t / 2 : ℝ) : ℂ) * I) (Complex.hasDerivAt_exp _) h1
        have h1E_eq : ∀ t : ℝ, 1 + E_right t =
            (cR : ℂ)⁻¹ * Complex.exp (((t / 2 : ℝ) : ℂ) * I) *
              (Complex.exp (Complex.exp ((x₂ : ℂ) + (t : ℂ) * I)) * Flog ((x₂ : ℂ) + (t : ℂ) * I)) := fun t => by
          simp only [E_right, add_sub_cancel]
          rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
          have : -(-((t / 2 : ℝ) : ℂ) * I) = ((t / 2 : ℝ) : ℂ) * I := by ring
          rw [this]; ring
        have h1E_d : HasDerivAt (fun t : ℝ => 1 + E_right t)
            (((cR : ℂ)⁻¹ * (Complex.exp (((α / 2 : ℝ) : ℂ) * I) * ((1 / 2 : ℂ) * I))) *
              (Complex.exp (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I)) * Flog ((x₂ : ℂ) + (α : ℂ) * I)) +
             ((cR : ℂ)⁻¹ * Complex.exp (((α / 2 : ℝ) : ℂ) * I)) *
              ((Complex.exp (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I)) *
                (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I) * I)) * Flog ((x₂ : ℂ) + (α : ℂ) * I) +
               Complex.exp (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I)) *
                (deriv Flog ((x₂ : ℂ) + (α : ℂ) * I) * I))) α :=
          ((hrot_d.const_mul (cR : ℂ)⁻¹).mul (hEE_d.mul hF_d)).congr_of_eventuallyEq
            (Eventually.of_forall h1E_eq)
        have h1E_slit : 1 + E_right α ∈ slitPlane := by
          left
          have hlt := hright_pert α hα
          have := abs_le.mp (Complex.abs_re_le_norm (E_right α))
          simp only [Complex.add_re, Complex.one_re]; linarith
        have hlog_d := hasDerivAt_comp_real_complex (g := Complex.log)
          (h := fun t : ℝ => 1 + E_right t) (Complex.hasDerivAt_log h1E_slit) h1E_d
        have hhalf_d : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ) * I) ((1 / 2 : ℂ) * I) α := by
          have h' := ((Complex.ofRealCLM.hasDerivAt (x := α)).div_const (2 : ℂ)).mul_const I
          convert h' using 1
          ext t; simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_ofNat]
        convert (hw_d.neg.sub hhalf_d).add hlog_d using 1
        dsimp only
        rw [h1E_eq α]
        have hcR0 : (cR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcR_pos.ne'
        set e1 : ℂ := Complex.exp (((α / 2 : ℝ) : ℂ) * I)
        set e2 : ℂ := Complex.exp (Complex.exp ((x₂ : ℂ) + (α : ℂ) * I))
        set Fv : ℂ := Flog ((x₂ : ℂ) + (α : ℂ) * I)
        set dFv : ℂ := deriv Flog ((x₂ : ℂ) + (α : ℂ) * I)
        have hne1 : e1 ≠ 0 := Complex.exp_ne_zero _
        have hne2 : e2 ≠ 0 := Complex.exp_ne_zero _
        have hne3 : Fv ≠ 0 :=
          hF_bdry_ne _ ⟨by simp [hx₁₂.le], by simp [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2), hα.1, hα.2]⟩ (Or.inr (Or.inl (by simp)))
        field_simp [hcR0, hne1, hne2, hne3]; ring
      · refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (hF_cont.comp (by fun_prop) fun α hα => ?_)
        refine ⟨⟨by simp [hx₁₂.le], by simpa using hα⟩,
          hF_bdry_ne _ ⟨by simp [hx₁₂.le], by simpa using hα⟩ (Or.inr (Or.inl (by simp)))⟩
    rw [hval, Complex.sub_im]
    have h1 : (primRight (Real.pi / 2)).im = -(R + Real.pi / 4) + (1 + E_right (Real.pi / 2)).arg := by
      simp only [primRight]
      have hexp : Complex.exp ((x₂ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) = (R : ℂ) * I := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR_pos, Complex.exp_mul_I,
          Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
      rw [hexp]; simp [Complex.log_im]; ring
    have h0 : (primRight 0).im = (1 + E_right 0).arg := by
      simp only [primRight]
      have hexp : Complex.exp ((x₂ : ℂ) + ((0 : ℝ) : ℂ) * I) = (R : ℂ) := by
        rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_exp,
          show Real.exp x₂ = R from Real.exp_log hR_pos]
      rw [hexp]; simp [Complex.log_im]
    rw [h1, h0]
  -- Edge 4 (left): Im(-I * int left) = arg(Flog(log eps)) - arg(Flog(log eps + i*pi/2)).
  have hDelta4 : (-(I * ∫ α in (0 : ℝ)..(Real.pi / 2),
      deriv Flog ((x₁ : ℂ) + (α : ℂ) * I) / Flog ((x₁ : ℂ) + (α : ℂ) * I))).im =
      (Flog (x₁ : ℂ)).arg - (Flog ((x₁ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)).arg := by
    have hval : I * ∫ α in (0 : ℝ)..(Real.pi / 2),
        deriv Flog ((x₁ : ℂ) + (α : ℂ) * I) / Flog ((x₁ : ℂ) + (α : ℂ) * I) =
        Complex.log (Flog ((x₁ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) - Complex.log (Flog (x₁ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul,
        show Complex.log (Flog (x₁ : ℂ)) = Complex.log (Flog ((x₁ : ℂ) + ((0 : ℝ) : ℂ) * I)) by simp]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun α : ℝ => Complex.log (Flog ((x₁ : ℂ) + (α : ℂ) * I))) ?_ ?_
      · intro α hα
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hα
        have hαS : (x₁ : ℂ) + (α : ℂ) * I ∈ S_strip :=
          ⟨by simp; linarith [hα.1, Real.pi_pos], by simp; linarith [hα.2, Real.pi_pos]⟩
        have hl : HasDerivAt (fun t : ℝ => (x₁ : ℂ) + (t : ℂ) * I) I α := by
          have ht : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I α := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).mul_const I
          simpa using ht.const_add (x₁ : ℂ)
        have hF_d : HasDerivAt (fun t : ℝ => Flog ((x₁ : ℂ) + (t : ℂ) * I))
            (deriv Flog ((x₁ : ℂ) + (α : ℂ) * I) * I) α :=
          hasDerivAt_comp_real_complex (g := Flog) (h := fun t : ℝ => (x₁ : ℂ) + (t : ℂ) * I)
            (differentiableOn_Flog.differentiableAt (isOpen_S_strip.mem_nhds hαS)).hasDerivAt hl
        have hslit : Flog ((x₁ : ℂ) + (α : ℂ) * I) ∈ slitPlane := by
          left
          have hlt := hleft_pert α hα
          have := abs_le.mp (Complex.abs_re_le_norm (Flog ((x₁ : ℂ) + (α : ℂ) * I) - 1))
          simp only [Complex.sub_re, Complex.one_re] at this; linarith
        convert hasDerivAt_comp_real_complex (g := Complex.log)
          (h := fun t : ℝ => Flog ((x₁ : ℂ) + (t : ℂ) * I)) (Complex.hasDerivAt_log hslit) hF_d using 1; ring
      · refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (hF_cont.comp (by fun_prop) fun α hα => ?_)
        refine ⟨⟨by simp [hx₁₂.le], by simpa using hα⟩,
          hF_bdry_ne _ ⟨by simp [hx₁₂.le], by simpa using hα⟩ (Or.inl (by simp))⟩
    rw [hval, Complex.neg_im, Complex.sub_im, Complex.log_im, Complex.log_im]; ring
  -- Bound |theta eps| < 1/3 by continuity of theta(y) + arg(phiZ(i*y)) on [0, eps].
  have htheta_eps : |theta ε| < 1 / 3 := abs_theta_lt_third_of_small hε_pos hC1ε
  -- Sum the 4 imaginary parts and deduce 2*pi * (sum m_j) < 2*pi => sum m_j = 0!
  have hIm_eq : (rectBdryInt (fun w => deriv Flog w / Flog w) x₁ x₂ 0 (Real.pi / 2)).im =
      (theta R - theta ε) + (-(R + Real.pi / 4) + (1 + E_right (Real.pi / 2)).arg - (1 + E_right 0).arg) +
      ((Flog (x₁ : ℂ)).arg - (Flog ((x₁ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)).arg) := by
    unfold rectBdryInt
    have hsplit : ((∫ x in x₁..x₂, deriv Flog ((x : ℂ) + (0 : ℝ) * I) / Flog ((x : ℂ) + (0 : ℝ) * I)) -
        (∫ x in x₁..x₂, deriv Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) / Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)) +
        I * (∫ y in (0 : ℝ)..(Real.pi / 2), deriv Flog ((x₂ : ℂ) + (y : ℂ) * I) / Flog ((x₂ : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in (0 : ℝ)..(Real.pi / 2), deriv Flog ((x₁ : ℂ) + (y : ℂ) * I) / Flog ((x₁ : ℂ) + (y : ℂ) * I))).im =
        (∫ x in x₁..x₂, deriv Flog ((x : ℂ) + (0 : ℝ) * I) / Flog ((x : ℂ) + (0 : ℝ) * I)).im +
        (-(∫ x in x₁..x₂, deriv Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) / Flog ((x : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I))).im +
        (I * (∫ y in (0 : ℝ)..(Real.pi / 2), deriv Flog ((x₂ : ℂ) + (y : ℂ) * I) / Flog ((x₂ : ℂ) + (y : ℂ) * I))).im +
        (-(I * (∫ y in (0 : ℝ)..(Real.pi / 2), deriv Flog ((x₁ : ℂ) + (y : ℂ) * I) / Flog ((x₁ : ℂ) + (y : ℂ) * I)))).im := by
      simp [sub_eq_add_neg]
    rw [hsplit, hDelta1, hDelta3, hDelta2, hDelta4, zero_add]
  have hIm_lhs : (rectBdryInt (fun w => deriv Flog w / Flog w) x₁ x₂ 0 (Real.pi / 2)).im =
      ((∑ z ∈ Zfin, m z : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [harg_prin]; simp
  have hB1 : |theta R - R| < Real.pi / 2 := abs_theta_sub_lt_pi_div_two hR_pos.le
  have hB2 : |(1 + E_right (Real.pi / 2)).arg| < 1 / 3 :=
    abs_arg_one_add_lt_third (hright_pert (Real.pi / 2) ⟨by positivity, le_rfl⟩)
  have hB3 : |(1 + E_right 0).arg| < 1 / 3 :=
    abs_arg_one_add_lt_third (hright_pert 0 ⟨le_rfl, by positivity⟩)
  have hB4 : |(Flog (x₁ : ℂ)).arg| < 1 / 3 := by
    rw [show Flog (x₁ : ℂ) = 1 + (Flog ((x₁ : ℂ) + ((0 : ℝ) : ℂ) * I) - 1) by simp]
    exact abs_arg_one_add_lt_third (hleft_pert 0 ⟨le_rfl, by positivity⟩)
  have hB5 : |(Flog ((x₁ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I)).arg| < 1 / 3 := by
    rw [show Flog ((x₁ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) =
        1 + (Flog ((x₁ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) - 1) by ring]
    exact abs_arg_one_add_lt_third (hleft_pert (Real.pi / 2) ⟨by positivity, le_rfl⟩)
  have hsum_lt : ((∑ z ∈ Zfin, m z : ℕ) : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
    rw [← hIm_lhs, hIm_eq]
    have h1 := (abs_lt.mp hB1).2
    have h2 := (abs_lt.mp htheta_eps).1
    have h3 := (abs_lt.mp hB2).2
    have h4 := (abs_lt.mp hB3).1
    have h5 := (abs_lt.mp hB4).2
    have h6 := (abs_lt.mp hB5).1
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith
  have hsum0 : ∑ z ∈ Zfin, m z = 0 := by
    have hlt1 : ((∑ z ∈ Zfin, m z : ℕ) : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (by linarith [hsum_lt] :
        ((∑ z ∈ Zfin, m z : ℕ) : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi)) (by positivity)
    exact Nat.lt_one_iff.mp (by exact_mod_cast hlt1)
  -- Finally, w0 := Complex.log t0 lies in Q and satisfies exp w0 = t0; if phiZ t0 = 0 then m w0 >= 1!
  intro hphi0
  set w₀ : ℂ := Complex.log t₀
  have hw₀_re : w₀.re = Real.log ‖t₀‖ := Complex.log_re t₀
  have hw₀_im : w₀.im = t₀.arg := Complex.log_im t₀
  have hw₀_arg : 0 < t₀.arg ∧ t₀.arg < Real.pi / 2 :=
    ⟨arg_pos_of_im_pos ht₀_im, (arg_mem_Ioo_of_re_pos ht₀_re).2⟩
  have hw₀_Q : w₀ ∈ Q := by
    simp only [Q, Complex.mem_reProdIm, Set.uIcc_of_le hx₁₂.le,
      Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2), hw₀_re, hw₀_im]
    exact ⟨⟨(Real.log_lt_log hε_pos hε_lt).le, (Real.log_lt_log ht₀_norm hR_gt).le⟩,
      ⟨hw₀_arg.1.le, hw₀_arg.2.le⟩⟩
  have hFw₀ : Flog w₀ = 0 := by
    rw [Flog_eq_phiZ (by rw [hw₀_im]; exact hw₀_arg.1.le) (by rw [hw₀_im]; exact hw₀_arg.2.le),
      Complex.exp_log ht₀_ne, hphi0]
  have ⟨hw₀_Z, h1⟩ := hZ_mem w₀ hw₀_Q hFw₀
  have h2 : m w₀ ≤ ∑ z ∈ Zfin, m z := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw₀_Z
  omega

-- =========================================================================
-- Part 2: Holomorphic Logarithm Lphi and Cauchy-Stieltjes Formula (Lemma 7(2))
-- =========================================================================

noncomputable def Lphi (t : ℂ) : ℂ :=
  -((Real.log (phiZ (t.re : ℂ)).re : ℝ) : ℂ) -
    I * ∫ y in (0 : ℝ)..t.im, deriv phiZ ((t.re : ℂ) + (y : ℂ) * I) / phiZ ((t.re : ℂ) + (y : ℂ) * I)

lemma Lphi_ofReal {x : ℝ} (hx : 0 < x) :
    Lphi (x : ℂ) = -((Real.log (laplaceV (x ^ 2 / 2)) : ℝ) : ℂ) := by
  unfold Lphi
  simp only [Complex.ofReal_re, Complex.ofReal_im, intervalIntegral.integral_same, mul_zero,
    sub_zero]
  rw [phiZ_ofReal_eq_charFun hx.le, charFun_muZ_eq_laplaceV, Complex.ofReal_re]

lemma exp_neg_Lphi {t : ℂ} (ht : 0 < t.re) : Complex.exp (-Lphi t) = phiZ t := by
  set x : ℝ := t.re
  have hx : 0 < x := ht
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hphi_an : AnalyticOnNhd ℂ phiZ {z : ℂ | 0 < z.re} := differentiableOn_phiZ.analyticOnNhd hU_open
  have hcont_f : Continuous (fun y : ℝ => deriv phiZ ((x : ℂ) + (y : ℂ) * I) / phiZ ((x : ℂ) + (y : ℂ) * I)) := by
    refine Continuous.div ?_ ?_ (fun y => phiZ_ne_zero_of_re_nonneg (by simp [hx.le]))
    · exact hphi_an.deriv.continuousOn.comp_continuous (by fun_prop) fun y => by simp [hx]
    · exact differentiableOn_phiZ.continuousOn.comp_continuous (by fun_prop) fun y => by simp [hx]
  let g : ℝ → ℂ := fun y =>
    phiZ ((x : ℂ) + (y : ℂ) * I) * Complex.exp (Lphi ((x : ℂ) + (y : ℂ) * I))
  have hg_deriv : ∀ y : ℝ, HasDerivAt g 0 y := by
    intro y
    have hy_mem : (x : ℂ) + (y : ℂ) * I ∈ {z : ℂ | 0 < z.re} := by simp [hx]
    have hl : HasDerivAt (fun u : ℝ => (x : ℂ) + (u : ℂ) * I) I y := by
      have hu : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      simpa using hu.const_add (x : ℂ)
    have hphi_d : HasDerivAt (fun u : ℝ => phiZ ((x : ℂ) + (u : ℂ) * I))
        (deriv phiZ ((x : ℂ) + (y : ℂ) * I) * I) y :=
      hasDerivAt_comp_real_complex (differentiableOn_phiZ.differentiableAt (hU_open.mem_nhds hy_mem)).hasDerivAt hl
    have hint_d : HasDerivAt (fun u : ℝ => ∫ v in (0 : ℝ)..u,
        deriv phiZ ((x : ℂ) + (v : ℂ) * I) / phiZ ((x : ℂ) + (v : ℂ) * I))
        (deriv phiZ ((x : ℂ) + (y : ℂ) * I) / phiZ ((x : ℂ) + (y : ℂ) * I)) y :=
      intervalIntegral.integral_hasDerivAt_right (hcont_f.intervalIntegrable 0 y)
        (hcont_f.stronglyMeasurableAtFilter volume (𝓝 y)) hcont_f.continuousAt
    have hL_d : HasDerivAt (fun u : ℝ => Lphi ((x : ℂ) + (u : ℂ) * I))
        (-I * (deriv phiZ ((x : ℂ) + (y : ℂ) * I) / phiZ ((x : ℂ) + (y : ℂ) * I))) y := by
      have hrew : (fun u : ℝ => Lphi ((x : ℂ) + (u : ℂ) * I)) =
          fun u : ℝ => -((Real.log (phiZ (x : ℂ)).re : ℝ) : ℂ) -
            I * ∫ v in (0 : ℝ)..u, deriv phiZ ((x : ℂ) + (v : ℂ) * I) / phiZ ((x : ℂ) + (v : ℂ) * I) := by
        ext u; unfold Lphi; simp
      rw [hrew]
      convert (hint_d.const_mul I).const_sub _ using 1; ring
    have hexp_d : HasDerivAt (fun u : ℝ => Complex.exp (Lphi ((x : ℂ) + (u : ℂ) * I)))
        (Complex.exp (Lphi ((x : ℂ) + (y : ℂ) * I)) *
          (-I * (deriv phiZ ((x : ℂ) + (y : ℂ) * I) / phiZ ((x : ℂ) + (y : ℂ) * I)))) y :=
      hasDerivAt_comp_real_complex (Complex.hasDerivAt_exp _) hL_d
    convert hphi_d.mul hexp_d using 1
    have hne : phiZ ((x : ℂ) + (y : ℂ) * I) ≠ 0 := phiZ_ne_zero_of_re_nonneg (by simp [hx.le])
    field_simp [hne]; ring
  have hg_const : g t.im = g 0 :=
    is_const_of_deriv_eq_zero (fun y => (hg_deriv y).differentiableAt) (fun y => (hg_deriv y).deriv) t.im 0
  have hg0 : g 0 = 1 := by
    simp only [g, Complex.ofReal_zero, zero_mul, add_zero, Lphi_ofReal hx,
      phiZ_ofReal_eq_charFun hx.le, charFun_muZ_eq_laplaceV]
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (laplaceV_pos (by positivity))]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (laplaceV_pos (by positivity)).ne')
  have hgt : phiZ t * Complex.exp (Lphi t) = 1 := by
    have hrew : (x : ℂ) + (t.im : ℂ) * I = t := Complex.re_add_im t
    rw [← hrew]; exact hg_const.trans hg0
  calc Complex.exp (-Lphi t) = (Complex.exp (Lphi t))⁻¹ := Complex.exp_neg _
    _ = phiZ t := by
        rw [inv_eq_iff_eq_inv]
        exact eq_inv_of_mul_eq_one_right hgt

lemma hasDerivAt_Lphi {t₀ : ℂ} (ht₀ : 0 < t₀.re) :
    HasDerivAt Lphi (-deriv phiZ t₀ / phiZ t₀) t₀ := by
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hphi_an : AnalyticOnNhd ℂ phiZ {z : ℂ | 0 < z.re} := differentiableOn_phiZ.analyticOnNhd hU_open
  -- Use rectangle Cauchy theorem on [t0.re, t.re] x [0, t.im] to prove Lphi(t) - Lphi(t0) is locally -log(phiZ(t)/phiZ(t0)).
  have hrect_diff : ∀ t : ℂ, 0 < t.re →
      Lphi t - Lphi t₀ =
        -(∫ x in t₀.re..t.re, deriv phiZ ((x : ℂ) + (t.im : ℂ) * I) / phiZ ((x : ℂ) + (t.im : ℂ) * I)) -
        I * ∫ y in t₀.im..t.im, deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) / phiZ ((t₀.re : ℂ) + (y : ℂ) * I) := by
    intro t ht
    have hQ_sub : uIcc t₀.re t.re ×ℂ uIcc 0 t.im ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      simp only [Complex.mem_reProdIm, Set.mem_uIcc] at hz
      change 0 < z.re
      rcases hz.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hf_diff : DifferentiableOn ℂ (fun z => deriv phiZ z / phiZ z)
        (uIcc t₀.re t.re ×ℂ uIcc 0 t.im) := by
      intro z hz
      have hzU := hQ_sub hz
      exact ((hphi_an.deriv z hzU).differentiableAt.div
        (differentiableOn_phiZ.differentiableAt (hU_open.mem_nhds hzU))
        (phiZ_ne_zero_of_re_nonneg hzU.le)).differentiableWithinAt
    have h0 := rectBdryInt_eq_zero_of_differentiableOn hf_diff
    -- Bottom edge (y = 0) equals Real.log (phiZ t.re).re - Real.log (phiZ t0.re).re.
    have hbot : ∫ x in t₀.re..t.re, deriv phiZ ((x : ℂ) + ((0 : ℝ) : ℂ) * I) /
        phiZ ((x : ℂ) + ((0 : ℝ) : ℂ) * I) =
        ((Real.log (phiZ (t.re : ℂ)).re : ℝ) : ℂ) - ((Real.log (phiZ (t₀.re : ℂ)).re : ℝ) : ℂ) := by
      have hreal_log : ∀ x : ℝ, 0 < x → Complex.log (phiZ (x : ℂ)) = ((Real.log (phiZ (x : ℂ)).re : ℝ) : ℂ) := by
        intro x hx
        rw [phiZ_ofReal_eq_charFun hx.le, charFun_muZ_eq_laplaceV, Complex.ofReal_re,
          Complex.ofReal_log (laplaceV_pos (by positivity)).le]
      rw [← hreal_log t.re ht, ← hreal_log t₀.re ht₀]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => Complex.log (phiZ (x : ℂ))) ?_ ?_
      · intro x hx
        have hxpos : 0 < x := by rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hd := hasDerivAt_comp_real_complex
          (differentiableOn_phiZ.differentiableAt (hU_open.mem_nhds (by simp [hxpos]))).hasDerivAt
          (Complex.ofRealCLM.hasDerivAt (x := x))
        have hslit : phiZ (x : ℂ) ∈ slitPlane := by
          left; rw [phiZ_ofReal_eq_charFun hxpos.le, charFun_muZ_eq_laplaceV, Complex.ofReal_re]
          exact laplaceV_pos (by positivity)
        convert hasDerivAt_comp_real_complex (g := Complex.log) (h := fun t : ℝ => phiZ (t : ℂ))
          (Complex.hasDerivAt_log hslit) hd using 1
        simp [div_eq_inv_mul]
      · refine ContinuousOn.intervalIntegrable ?_
        exact (hf_diff.continuousOn).comp (by fun_prop) fun x hx =>
          ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩
    have hsplit_left : (∫ y in (0 : ℝ)..t.im, deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) /
          phiZ ((t₀.re : ℂ) + (y : ℂ) * I)) -
        (∫ y in (0 : ℝ)..t₀.im, deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) /
          phiZ ((t₀.re : ℂ) + (y : ℂ) * I)) =
        ∫ y in t₀.im..t.im, deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) /
          phiZ ((t₀.re : ℂ) + (y : ℂ) * I) := by
      have hc : Continuous (fun y : ℝ => deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) /
          phiZ ((t₀.re : ℂ) + (y : ℂ) * I)) :=
        Continuous.div (hphi_an.deriv.continuousOn.comp_continuous (by fun_prop) fun y => by simp [ht₀])
          (differentiableOn_phiZ.continuousOn.comp_continuous (by fun_prop) fun y => by simp [ht₀])
          (fun y => phiZ_ne_zero_of_re_nonneg (by simp [ht₀.le]))
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 t₀.im) (hc.intervalIntegrable (μ := volume) t₀.im t.im)
      linear_combination -h1
    unfold Lphi
    unfold rectBdryInt at h0
    rw [hbot] at h0
    linear_combination -h0 - I * hsplit_left
  -- From hrect_diff, Lphi is continuous at t0 (in fact on {Re > 0}), hence locally equals Lphi t0 - log(phiZ t / phiZ t0)!
  have hcont_L : ContinuousAt Lphi t₀ := by
    -- On ball(t0, t0.re / 2), deriv phiZ / phiZ is bounded by M, so ‖Lphi t - Lphi t0‖ <= M * (|t.re - t0.re| + |t.im - t0.im|).
    set r : ℝ := t₀.re / 2
    have hr : 0 < r := half_pos ht₀
    set K : Set ℂ := Icc (t₀.re - r) (t₀.re + r) ×ℂ Icc (t₀.im - r) (t₀.im + r)
    have hK_sub : K ⊆ {z : ℂ | 0 < z.re} := fun z hz => by
      simp only [K, Complex.mem_reProdIm, mem_Icc] at hz
      change 0 < z.re
      linarith [hz.1.1, show r = t₀.re / 2 from rfl]
    have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hf_cont : ContinuousOn (fun z => deriv phiZ z / phiZ z) K :=
      ContinuousOn.div (hphi_an.deriv.continuousOn.mono hK_sub)
        (differentiableOn_phiZ.continuousOn.mono hK_sub)
        (fun z hz => phiZ_ne_zero_of_re_nonneg (hK_sub hz).le)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hf_cont
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min r (ε / (2 * (max M 0 + 1))), lt_min hr (by positivity), fun t ht => ?_⟩
    rw [dist_eq_norm] at ht ⊢
    have htre_diff : |t.re - t₀.re| < r :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (t - t₀)) (lt_of_lt_of_le ht (min_le_left _ _))
    have htim_diff : |t.im - t₀.im| < r :=
      lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (t - t₀)) (lt_of_lt_of_le ht (min_le_left _ _))
    have ht_pos : 0 < t.re := by linarith [(abs_lt.mp htre_diff).1, show r = t₀.re / 2 from rfl]
    rw [hrect_diff t ht_pos]
    have hI1 : ‖∫ x in t₀.re..t.re, deriv phiZ ((x : ℂ) + (t.im : ℂ) * I) /
        phiZ ((x : ℂ) + (t.im : ℂ) * I)‖ ≤ max M 0 * |t.re - t₀.re| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      have hxK : (x : ℂ) + (t.im : ℂ) * I ∈ K := by
        simp only [K, Complex.mem_reProdIm, mem_Icc, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        have hx' := Set.uIoc_subset_uIcc hx
        constructor
        · rcases Set.mem_uIcc.mp hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            constructor <;> linarith [(abs_lt.mp htre_diff).1, (abs_lt.mp htre_diff).2]
        · constructor <;> linarith [(abs_lt.mp htim_diff).1, (abs_lt.mp htim_diff).2]
      exact le_trans (hM _ hxK) (le_max_left M 0)
    have hI2 : ‖∫ y in t₀.im..t.im, deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) /
        phiZ ((t₀.re : ℂ) + (y : ℂ) * I)‖ ≤ max M 0 * |t.im - t₀.im| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      have hyK : (t₀.re : ℂ) + (y : ℂ) * I ∈ K := by
        simp only [K, Complex.mem_reProdIm, mem_Icc, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        have hy' := Set.uIoc_subset_uIcc hy
        constructor
        · constructor <;> linarith
        · rcases Set.mem_uIcc.mp hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            constructor <;> linarith [(abs_lt.mp htim_diff).1, (abs_lt.mp htim_diff).2]
      exact le_trans (hM _ hyK) (le_max_left M 0)
    have hle1 : |t.re - t₀.re| ≤ ‖t - t₀‖ := by simpa using Complex.abs_re_le_norm (t - t₀)
    have hle2 : |t.im - t₀.im| ≤ ‖t - t₀‖ := by simpa using Complex.abs_im_le_norm (t - t₀)
    have hlt_eps : ‖t - t₀‖ < ε / (2 * (max M 0 + 1)) := lt_of_lt_of_le ht (min_le_right _ _)
    calc ‖-(∫ x in t₀.re..t.re, deriv phiZ ((x : ℂ) + (t.im : ℂ) * I) / phiZ ((x : ℂ) + (t.im : ℂ) * I)) -
            I * ∫ y in t₀.im..t.im, deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) / phiZ ((t₀.re : ℂ) + (y : ℂ) * I)‖
        ≤ ‖∫ x in t₀.re..t.re, deriv phiZ ((x : ℂ) + (t.im : ℂ) * I) / phiZ ((x : ℂ) + (t.im : ℂ) * I)‖ +
          ‖I * ∫ y in t₀.im..t.im, deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) / phiZ ((t₀.re : ℂ) + (y : ℂ) * I)‖ := by
          rw [sub_eq_add_neg]; exact (norm_add_le _ _).trans (by rw [norm_neg, norm_neg])
      _ = ‖∫ x in t₀.re..t.re, deriv phiZ ((x : ℂ) + (t.im : ℂ) * I) / phiZ ((x : ℂ) + (t.im : ℂ) * I)‖ +
          ‖∫ y in t₀.im..t.im, deriv phiZ ((t₀.re : ℂ) + (y : ℂ) * I) / phiZ ((t₀.re : ℂ) + (y : ℂ) * I)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ max M 0 * |t.re - t₀.re| + max M 0 * |t.im - t₀.im| := add_le_add hI1 hI2
      _ ≤ 2 * max M 0 * ‖t - t₀‖ := by nlinarith
      _ < 2 * (max M 0 + 1) * (ε / (2 * (max M 0 + 1))) := by nlinarith [norm_nonneg (t - t₀)]
      _ = ε := by field_simp [(by linarith : (2 * (max M 0 + 1) : ℝ) ≠ 0)]
  -- Compare Lphi locally with Lloc(t) := Lphi t0 - Complex.log (phiZ t / phiZ t0).
  let Lloc : ℂ → ℂ := fun t => Lphi t₀ - Complex.log (phiZ t / phiZ t₀)
  have hphi_ne0 : phiZ t₀ ≠ 0 := phiZ_ne_zero_of_re_nonneg ht₀.le
  have hLloc_deriv : HasDerivAt Lloc (-deriv phiZ t₀ / phiZ t₀) t₀ := by
    have hd1 : HasDerivAt (fun t => phiZ t / phiZ t₀) (deriv phiZ t₀ / phiZ t₀) t₀ :=
      (differentiableOn_phiZ.differentiableAt (hU_open.mem_nhds ht₀)).hasDerivAt.div_const _
    have hlog := (Complex.hasDerivAt_log (by rw [div_self hphi_ne0]; exact Or.inl (by norm_num))).comp t₀ hd1
    convert hlog.const_sub (Lphi t₀) using 1
    rw [div_self hphi_ne0]; ring
  have hLloc_eq : Lphi =ᶠ[𝓝 t₀] Lloc := by
    have hratio_c : ContinuousAt (fun t => phiZ t / phiZ t₀) t₀ :=
      (differentiableOn_phiZ.differentiableAt (hU_open.mem_nhds ht₀)).continuousAt.div_const _
    have hre_ev : ∀ᶠ t in 𝓝 t₀, 0 < (phiZ t / phiZ t₀).re :=
      (Complex.continuous_re.continuousAt.comp hratio_c).eventually
        (isOpen_Ioi.mem_nhds (by simp only [Function.comp_apply, Set.mem_Ioi]; rw [div_self hphi_ne0]; simp))
    have hdiff_c : ContinuousAt (fun t => Lphi t - Lloc t) t₀ :=
      hcont_L.sub hLloc_deriv.continuousAt
    have hsmall : ∀ᶠ t in 𝓝 t₀, ‖Lphi t - Lloc t‖ < 2 * Real.pi := by
      have h0 : Lphi t₀ - Lloc t₀ = 0 := by simp [Lloc, div_self hphi_ne0]
      exact (continuous_norm.continuousAt.comp hdiff_c).eventually
        (isOpen_Iio.mem_nhds (by simp [h0, Real.pi_pos]))
    filter_upwards [hU_open.mem_nhds ht₀, hre_ev, hsmall] with t ht hre hsm
    have hexp_eq : Complex.exp (Lloc t - Lphi t) = 1 := by
      rw [Complex.exp_sub, show Complex.exp (Lloc t) = Complex.exp (Lphi t₀) * (phiZ t / phiZ t₀)⁻¹ by
        simp only [Lloc, Complex.exp_sub, Complex.exp_log (slitPlane_ne_zero (Or.inl hre))]
        rw [div_eq_mul_inv]]
      have h1 : Complex.exp (Lphi t₀) = (phiZ t₀)⁻¹ := by
        calc Complex.exp (Lphi t₀) = (Complex.exp (-Lphi t₀))⁻¹ := by rw [Complex.exp_neg, inv_inv]
          _ = (phiZ t₀)⁻¹ := by rw [exp_neg_Lphi ht₀]
      have h2 : Complex.exp (Lphi t) = (phiZ t)⁻¹ := by
        calc Complex.exp (Lphi t) = (Complex.exp (-Lphi t))⁻¹ := by rw [Complex.exp_neg, inv_inv]
          _ = (phiZ t)⁻¹ := by rw [exp_neg_Lphi ht]
      rw [h1, h2]
      have hne := phiZ_ne_zero_of_re_nonneg ht.le
      field_simp [hphi_ne0, hne]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have hnorm : ‖Lloc t - Lphi t‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [norm_sub_rev] at hsm
    rw [hnorm] at hsm
    have hk0 : k = 0 := by
      have hlt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      rcases abs_lt.mp (by exact_mod_cast hlt : |k| < 1) with ⟨h1, h2⟩
      omega
    subst hk0; simp at hk; exact (sub_eq_zero.mp hk).symm
  exact hLloc_deriv.congr_of_eventuallyEq hLloc_eq

lemma differentiableOn_Lphi : DifferentiableOn ℂ Lphi {t : ℂ | 0 < t.re} :=
  fun _ ht => (hasDerivAt_Lphi ht).differentiableAt.differentiableWithinAt

-- Boundary values of Lphi along i*R.
noncomputable def Lbdry (y : ℝ) : ℂ :=
  -((Real.log ‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) +
    ((if 0 ≤ y then theta y else -theta (-y) : ℝ) : ℂ) * I

lemma exp_neg_Lbdry (y : ℝ) : Complex.exp (-Lbdry y) = phiZ ((y : ℂ) * I) := by
  by_cases hy : 0 ≤ y
  · have hpol := phiZ_I_mul_eq_norm_mul_exp_neg_I_theta hy
    have hnorm_pos : 0 < ‖phiZ ((y : ℂ) * I)‖ := norm_pos_iff.mpr (phiZ_I_mul_ne_zero hy)
    unfold Lbdry
    rw [if_pos hy, neg_add, neg_neg, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log hnorm_pos]
    conv_rhs => rw [hpol]
  · push_neg at hy
    have hpol := phiZ_I_mul_eq_norm_mul_exp_neg_I_theta (by linarith : 0 ≤ -y)
    have hconj : phiZ ((y : ℂ) * I) = starRingEnd ℂ (phiZ (((-y : ℝ) : ℂ) * I)) := by
      have h1 : ((y : ℂ) * I) = starRingEnd ℂ (((-y : ℝ) : ℂ) * I) := by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [h1, phiZ_conj]
    have hnorm_eq : ‖phiZ ((y : ℂ) * I)‖ = ‖phiZ (((-y : ℝ) : ℂ) * I)‖ := by
      rw [hconj, Complex.norm_conj]
    have hnorm_pos : 0 < ‖phiZ ((y : ℂ) * I)‖ := by
      rw [hnorm_eq]; exact norm_pos_iff.mpr (phiZ_I_mul_ne_zero (by linarith))
    unfold Lbdry
    rw [if_neg (not_le.mpr hy), neg_add, neg_neg, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log hnorm_pos, hnorm_eq]
    conv_rhs => rw [hconj, hpol, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

-- Helper: any continuous g on a connected set S with exp(g) = 1 and g z0 = 0 vanishes identically.
private lemma eq_zero_of_exp_eq_one_of_connected {S : Set ℂ} (hS : IsPreconnected S)
    {g : ℂ → ℂ} (hg : ContinuousOn g S) (hexp : ∀ z ∈ S, Complex.exp (g z) = 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ S) (hg₀ : g z₀ = 0) : ∀ z ∈ S, g z = 0 := by
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hclopen : IsClopen {z : S | g z = 0} := by
    constructor
    · exact isClosed_eq hg.restrict continuous_const
    · rw [isOpen_iff_mem_nhds]
      intro ⟨z, hz⟩ hz0
      have hsm : ∀ᶠ w : S in 𝓝 ⟨z, hz⟩, ‖g w‖ < 2 * Real.pi :=
        (continuous_norm.continuousAt.comp hg.restrict.continuousAt).eventually
          (isOpen_Iio.mem_nhds (by simp [show g z = 0 from hz0, Real.pi_pos]))
      filter_upwards [hsm] with ⟨w, hw⟩ hwsm
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp w hw)
      have hnorm : ‖g w‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [hnorm] at hwsm
      have hk0 : k = 0 := by
        have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
        rcases abs_lt.mp (by exact_mod_cast this : |k| < 1) with ⟨h1, h2⟩
        omega
      subst hk0; simpa using hk
  have huniv : {z : S | g z = 0} = Set.univ := hclopen.eq_univ ⟨⟨z₀, hz₀⟩, hg₀⟩
  intro z hz
  have : (⟨z, hz⟩ : S) ∈ Set.univ := Set.mem_univ _
  rw [← huniv] at this
  exact this

lemma Lphi_conj {t : ℂ} (ht : 0 < t.re) : Lphi (starRingEnd ℂ t) = starRingEnd ℂ (Lphi t) := by
  let G : ℂ → ℂ := fun z => starRingEnd ℂ (Lphi (starRingEnd ℂ z))
  have hG_cont : ContinuousOn G {z : ℂ | 0 < z.re} :=
    Complex.continuous_conj.comp_continuousOn
      (differentiableOn_Lphi.continuousOn.comp Complex.continuous_conj.continuousOn
        fun z hz => by simpa using hz)
  have hexp_eq : ∀ z ∈ {z : ℂ | 0 < z.re}, Complex.exp (G z - Lphi z) = 1 := fun z hz => by
    rw [Complex.exp_sub]
    have h1 : Complex.exp (G z) = (phiZ z)⁻¹ := by
      simp only [G, Complex.exp_conj]
      have h2 : Complex.exp (Lphi (starRingEnd ℂ z)) = (phiZ (starRingEnd ℂ z))⁻¹ := by
        calc Complex.exp (Lphi (starRingEnd ℂ z)) = (Complex.exp (-Lphi (starRingEnd ℂ z)))⁻¹ := by
              rw [Complex.exp_neg, inv_inv]
          _ = (phiZ (starRingEnd ℂ z))⁻¹ := by rw [exp_neg_Lphi (by simpa using hz)]
      rw [h2, map_inv₀, phiZ_conj, Complex.conj_conj]
    have h2 : Complex.exp (Lphi z) = (phiZ z)⁻¹ := by
      calc Complex.exp (Lphi z) = (Complex.exp (-Lphi z))⁻¹ := by rw [Complex.exp_neg, inv_inv]
        _ = (phiZ z)⁻¹ := by rw [exp_neg_Lphi hz]
    rw [h1, h2, div_self (inv_ne_zero (phiZ_ne_zero_of_re_nonneg hz.le))]
  have h1 : G 1 - Lphi 1 = 0 := by
    simp only [G, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal,
      Lphi_ofReal zero_lt_one, map_neg, sub_self]
  have h0 := eq_zero_of_exp_eq_one_of_connected (convex_halfSpace_re_gt 0).isPreconnected
    (hG_cont.sub differentiableOn_Lphi.continuousOn) hexp_eq (z₀ := 1) (by simp) h1
    (starRingEnd ℂ t) (by simpa using ht)
  simp only [G, Complex.conj_conj] at h0
  exact (sub_eq_zero.mp h0).symm

-- Small-norm identity: Lphi t = -Complex.log (phiZ t) on {Re t > 0, ‖t‖ <= 1/(2*C1)}.
lemma Lphi_eq_neg_log_small {t : ℂ} (ht : 0 < t.re) (hnorm : ‖t‖ ≤ 1 / (2 * C1_const)) :
    Lphi t = -Complex.log (phiZ t) := by
  set r : ℝ := 1 / (2 * C1_const)
  set S : Set ℂ := {z : ℂ | 0 < z.re ∧ ‖z‖ ≤ r}
  have hr : 0 < r := by have := C1_const_pos; positivity
  have hS_conv : Convex ℝ S := by
    have hball : Convex ℝ {z : ℂ | ‖z‖ ≤ r} := by
      have h := convex_closedBall (0 : ℂ) r
      rwa [show Metric.closedBall (0 : ℂ) r = {z : ℂ | ‖z‖ ≤ r} by ext z; simp [Metric.mem_closedBall]] at h
    exact (convex_halfSpace_re_gt 0).inter hball
  have hsmall : ∀ z ∈ S, ‖phiZ z - 1‖ ≤ 1 / 2 := fun z hz => by
    calc ‖phiZ z - 1‖ ≤ C1_const * ‖z‖ := norm_phiZ_sub_one_le hz.1.le
      _ ≤ C1_const * r := mul_le_mul_of_nonneg_left hz.2 C1_const_pos.le
      _ = 1 / 2 := by simp only [r]; field_simp [C1_const_pos.ne']
  have hre_pos : ∀ z ∈ S, 0 < (phiZ z).re := fun z hz => by
    have := abs_le.mp (Complex.abs_re_le_norm (phiZ z - 1))
    simp only [Complex.sub_re, Complex.one_re] at this; linarith [hsmall z hz]
  have hg_cont : ContinuousOn (fun z => Lphi z + Complex.log (phiZ z)) S := by
    refine (differentiableOn_Lphi.continuousOn.mono fun z hz => hz.1).add ?_
    intro z hz
    have hphi_w : ContinuousWithinAt phiZ S z :=
      (continuousOn_phiZ.mono (t := S) fun w hw => hw.1.le).continuousWithinAt hz
    exact ((Complex.hasDerivAt_log (Or.inl (hre_pos z hz))).continuousAt).comp_continuousWithinAt hphi_w
  have hexp : ∀ z ∈ S, Complex.exp (Lphi z + Complex.log (phiZ z)) = 1 := fun z hz => by
    rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (Or.inl (hre_pos z hz)))]
    have h1 : Complex.exp (Lphi z) = (phiZ z)⁻¹ := by
      rw [← neg_neg (Lphi z), Complex.exp_neg, exp_neg_Lphi hz.1]
    rw [h1, inv_mul_cancel₀ (phiZ_ne_zero_of_re_nonneg hz.1.le)]
  have hz0 : ((r / 2 : ℝ) : ℂ) ∈ S := by
    refine ⟨by simp; positivity, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith
  have hg0 : Lphi ((r / 2 : ℝ) : ℂ) + Complex.log (phiZ ((r / 2 : ℝ) : ℂ)) = 0 := by
    rw [Lphi_ofReal (half_pos hr), phiZ_ofReal_eq_charFun (half_pos hr).le,
      charFun_muZ_eq_laplaceV, Complex.ofReal_log (laplaceV_pos (by positivity)).le, neg_add_cancel]
  have h0 := eq_zero_of_exp_eq_one_of_connected hS_conv.isPreconnected hg_cont hexp hz0 hg0 t ⟨ht, hnorm⟩
  exact eq_neg_of_add_eq_zero_left h0

-- Boundary limit: Lphi(delta + y*I) -> Lbdry y as delta -> 0+ for every y != 0.
lemma tendsto_Lphi_to_Lbdry {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun δ : ℝ => Lphi ((δ : ℂ) + (y : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (Lbdry y)) := by
  -- Reduce y < 0 to y > 0 via Lphi_conj!
  suffices hpos : ∀ u : ℝ, 0 < u →
      Tendsto (fun δ : ℝ => Lphi ((δ : ℂ) + (u : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (Lbdry u)) by
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · have h1 := (Complex.continuous_conj.tendsto _).comp (hpos (-y) (neg_pos.mpr hy_neg))
      have hconj_bdry : starRingEnd ℂ (Lbdry (-y)) = Lbdry y := by
        unfold Lbdry
        have hnorm : ‖phiZ (((-y : ℝ) : ℂ) * I)‖ = ‖phiZ ((y : ℂ) * I)‖ := by
          have hrew : ((y : ℂ) * I) = starRingEnd ℂ (((-y : ℝ) : ℂ) * I) := by
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
          rw [hrew, phiZ_conj, Complex.norm_conj]
        rw [if_pos (by linarith : 0 ≤ -y), if_neg (not_le.mpr hy_neg), hnorm]
        simp [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj_bdry] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : 0 < δ := mem_Ioi.mp hδ
      have hrew : (δ : ℂ) + (y : ℂ) * I = starRingEnd ℂ ((δ : ℂ) + ((-y : ℝ) : ℂ) * I) := by
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      dsimp only [Function.comp_apply]
      rw [hrew, Lphi_conj (by simp [hδ0])]
    · exact hpos y hy_pos
  -- Case u > 0: split [0, u] at u0 := min (u/2) (1/(4*C1))!
  intro u hu
  set u₀ : ℝ := min (u / 2) (1 / (4 * C1_const))
  have hu₀_pos : 0 < u₀ := lt_min (half_pos hu) (by have := C1_const_pos; positivity)
  have hu₀_lt : u₀ < u := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hu)
  have hu₀_small : u₀ ≤ 1 / (4 * C1_const) := min_le_right _ _
  -- Step A: Lphi(delta + u0*I) -> -log(phiZ(u0*I)) = Lbdry u0 as delta -> 0+.
  have hlim_u₀ : Tendsto (fun δ : ℝ => Lphi ((δ : ℂ) + (u₀ : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 (Lbdry u₀)) := by
    have hsm_u₀ : ‖phiZ ((u₀ : ℂ) * I) - 1‖ ≤ 1 / 4 := by
      calc ‖phiZ ((u₀ : ℂ) * I) - 1‖ ≤ C1_const * ‖((u₀ : ℂ) * I)‖ := norm_phiZ_sub_one_le (by simp)
        _ = C1_const * u₀ := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu₀_pos]
        _ ≤ C1_const * (1 / (4 * C1_const)) := mul_le_mul_of_nonneg_left hu₀_small C1_const_pos.le
        _ = 1 / 4 := by field_simp [C1_const_pos.ne']
    have hre_u₀ : 0 < (phiZ ((u₀ : ℂ) * I)).re := by
      have := abs_le.mp (Complex.abs_re_le_norm (phiZ ((u₀ : ℂ) * I) - 1))
      simp only [Complex.sub_re, Complex.one_re] at this; linarith
    have hLbdry_u₀ : Lbdry u₀ = -Complex.log (phiZ ((u₀ : ℂ) * I)) := by
      -- On [0, u0], -Complex.log (phiZ (y*I)) and Lbdry y are continuous, exp(-.) agrees, equal at 0.
      have hre_all : ∀ y ∈ Icc 0 u₀, 0 < (phiZ ((y : ℂ) * I)).re := fun y hy => by
        have h1 : ‖phiZ ((y : ℂ) * I) - 1‖ ≤ 1 / 4 := by
          calc ‖phiZ ((y : ℂ) * I) - 1‖ ≤ C1_const * ‖((y : ℂ) * I)‖ := norm_phiZ_sub_one_le (by simp)
            _ = C1_const * y := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1]
            _ ≤ C1_const * u₀ := mul_le_mul_of_nonneg_left hy.2 C1_const_pos.le
            _ ≤ 1 / 4 := by
              calc C1_const * u₀ ≤ C1_const * (1 / (4 * C1_const)) := mul_le_mul_of_nonneg_left hu₀_small C1_const_pos.le
                _ = 1 / 4 := by field_simp [C1_const_pos.ne']
        have := abs_le.mp (Complex.abs_re_le_norm (phiZ ((y : ℂ) * I) - 1))
        simp only [Complex.sub_re, Complex.one_re] at this; linarith
      have hg_cont : ContinuousOn (fun y : ℝ => Lbdry y + Complex.log (phiZ ((y : ℂ) * I))) (Icc 0 u₀) := by
        have hLb_c : ContinuousOn Lbdry (Icc 0 u₀) := by
          have heq : EqOn Lbdry (fun y => -((Real.log ‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) + (theta y : ℂ) * I) (Icc 0 u₀) :=
            fun y hy => by unfold Lbdry; rw [if_pos hy.1]
          refine ContinuousOn.congr ?_ heq
          refine (ContinuousOn.neg (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.log ((continuousOn_phiZ.comp (by fun_prop) fun y _ => by simp).norm)
              fun y hy => (norm_pos_iff.mpr (phiZ_I_mul_ne_zero hy.1)).ne'))).add
            ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_theta.mono fun y hy => hy.1)).mul continuousOn_const)
        refine hLb_c.add fun y hy => ?_
        have hphi_w : ContinuousWithinAt (fun t : ℝ => phiZ ((t : ℂ) * I)) (Icc 0 u₀) y :=
          (continuousOn_phiZ.comp (s := Icc 0 u₀) (by fun_prop) fun t _ => by simp).continuousWithinAt hy
        exact ContinuousAt.comp_continuousWithinAt (f := fun t : ℝ => phiZ ((t : ℂ) * I))
          ((Complex.hasDerivAt_log (Or.inl (hre_all y hy))).continuousAt) hphi_w
      have h0 : Lbdry 0 + Complex.log (phiZ ((0 : ℝ) * I)) = 0 := by
        unfold Lbdry; simp [theta_zero, phiZ_zero]
      -- Pull back eq_zero_of_exp_eq_one_of_connected along R -> C, y |-> y (on Icc 0 u0)!
      have hconn : IsPreconnected ((fun y : ℝ => (y : ℂ)) '' Icc 0 u₀) :=
        (isPreconnected_Icc).image _ Complex.continuous_ofReal.continuousOn
      have h0_eq : Lbdry u₀ + Complex.log (phiZ ((u₀ : ℂ) * I)) = 0 := by
        have := eq_zero_of_exp_eq_one_of_connected hconn
          (g := fun z => Lbdry z.re + Complex.log (phiZ ((z.re : ℂ) * I)))
          (hg_cont.comp Complex.continuous_re.continuousOn fun z hz => by
            rcases hz with ⟨y, hy, rfl⟩; simpa using hy)
          (fun z hz => by
            rcases hz with ⟨y, hy, rfl⟩
            simp only [Complex.ofReal_re]
            rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (Or.inl (hre_all y hy)))]
            have h1 : Complex.exp (Lbdry y) = (phiZ ((y : ℂ) * I))⁻¹ := by
              rw [← neg_neg (Lbdry y), Complex.exp_neg, exp_neg_Lbdry y]
            rw [h1, inv_mul_cancel₀ (phiZ_I_mul_ne_zero hy.1)])
          ⟨0, ⟨le_rfl, hu₀_pos.le⟩, rfl⟩ (by simpa using h0) (u₀ : ℂ) ⟨u₀, ⟨hu₀_pos.le, le_rfl⟩, rfl⟩
        simpa using this
      exact eq_neg_of_add_eq_zero_left h0_eq
    rw [hLbdry_u₀]
    have hlim_log : Tendsto (fun δ : ℝ => -Complex.log (phiZ ((δ : ℂ) + (u₀ : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.log (phiZ ((u₀ : ℂ) * I)))) := by
      have hc : ContinuousWithinAt (fun δ : ℝ => phiZ ((δ : ℂ) + (u₀ : ℂ) * I)) (Ici 0) 0 :=
        continuousOn_phiZ.continuousWithinAt (by simp) |>.comp
          ((Complex.continuous_ofReal.add continuous_const).continuousWithinAt)
          (fun δ hδ => by simpa using hδ)
      have hc0 : ContinuousWithinAt (fun δ : ℝ => -Complex.log (phiZ ((δ : ℂ) + (u₀ : ℂ) * I))) (Ici 0) 0 :=
        (((Complex.hasDerivAt_log (Or.inl (by simpa using hre_u₀))).continuousAt).comp_continuousWithinAt hc).neg
      simpa using hc0.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    refine hlim_log.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by have := C1_const_pos; positivity : (0 : ℝ) < 1 / (4 * C1_const))] with δ hδ
    have hnorm : ‖(δ : ℂ) + (u₀ : ℂ) * I‖ ≤ 1 / (2 * C1_const) := by
      calc ‖(δ : ℂ) + (u₀ : ℂ) * I‖ ≤ ‖(δ : ℂ)‖ + ‖(u₀ : ℂ) * I‖ := norm_add_le _ _
        _ = δ + u₀ := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ.1, abs_of_pos hu₀_pos]
        _ ≤ 1 / (4 * C1_const) + 1 / (4 * C1_const) := add_le_add hδ.2.le hu₀_small
        _ = 1 / (2 * C1_const) := by ring
    exact (Lphi_eq_neg_log_small (by simp [hδ.1]) hnorm).symm
  -- Step B: On [u0, u], phiZExt is holomorphic and nonvanishing on a neighborhood of [0, 1] x [u0, u]!
  have hK_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hphiExt_an : AnalyticOnNhd ℂ phiZExt {z : ℂ | 0 < z.im} :=
    (differentiableOn_phiZExt.mono fun z hz => Or.inr hz).analyticOnNhd hK_open
  have hK_ne : ∀ z ∈ (Icc (0 : ℝ) 1 ×ℂ Icc u₀ u), phiZExt z ≠ 0 := by
    intro z hz
    simp only [Complex.mem_reProdIm, mem_Icc] at hz
    have him : 0 < z.im := lt_of_lt_of_le hu₀_pos hz.2.1
    rw [phiZExt_eq_phiZ hz.1.1 (Or.inr him)]
    exact phiZ_ne_zero_of_re_nonneg hz.1.1
  have hF_cont_K : ContinuousOn (fun z => deriv phiZExt z / phiZExt z) (Icc (0 : ℝ) 1 ×ℂ Icc u₀ u) := by
    have hsub : Icc (0 : ℝ) 1 ×ℂ Icc u₀ u ⊆ {z : ℂ | 0 < z.im} := fun z hz =>
      lt_of_lt_of_le hu₀_pos hz.2.1
    exact ContinuousOn.div (hphiExt_an.deriv.continuousOn.mono hsub)
      ((differentiableOn_phiZExt.mono fun z hz => Or.inr hz).continuousOn.mono hsub) hK_ne
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hF_cont_K
  -- Limit of integral on [u0, u] by DCT as delta -> 0+.
  have hint_lim : Tendsto (fun δ : ℝ => ∫ v in u₀..u,
      deriv phiZExt ((δ : ℂ) + (v : ℂ) * I) / phiZExt ((δ : ℂ) + (v : ℂ) * I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ v in u₀..u, deriv phiZExt ((v : ℂ) * I) / phiZExt ((v : ℂ) * I))) := by
    simp_rw [intervalIntegral.integral_of_le hu₀_lt.le]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      refine (hF_cont_K.comp (by fun_prop) fun v hv => ?_).aestronglyMeasurable measurableSet_Ioc
      exact ⟨⟨by simp [hδ.1.le], by simp [hδ.2.le]⟩, ⟨by simp [hv.1.le], by simp [hv.2]⟩⟩
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact le_trans (hM _ ⟨⟨by simp [hδ.1.le], by simp [hδ.2.le]⟩, ⟨by simp [hv.1.le], by simp [hv.2]⟩⟩)
        (le_max_left M 0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hmem : (v : ℂ) * I ∈ {z : ℂ | 0 < z.im} := by simp; linarith [hv.1]
      have hne : phiZExt ((v : ℂ) * I) ≠ 0 :=
        hK_ne ((v : ℂ) * I) ⟨⟨by simp, by simp⟩, ⟨by simp [hv.1.le], by simp [hv.2]⟩⟩
      have hc : ContinuousAt (fun z => deriv phiZExt z / phiZExt z) ((v : ℂ) * I) :=
        (hphiExt_an.deriv ((v : ℂ) * I) hmem).continuousAt.div
          ((differentiableOn_phiZExt.differentiableAt (Or.inr hmem |> fun h =>
            ((isOpen_lt continuous_const Complex.continuous_re).union hK_open).mem_nhds h)).continuousAt) hne
      have ha : ContinuousAt (fun δ : ℝ => (δ : ℂ) + (v : ℂ) * I) 0 := by fun_prop
      have hc0 : ContinuousAt (fun z => deriv phiZExt z / phiZExt z) (((0 : ℝ) : ℂ) + (v : ℂ) * I) := by
        simpa using hc
      have hlim := (ContinuousAt.comp (f := fun δ : ℝ => (δ : ℂ) + (v : ℂ) * I) hc0 ha).tendsto
      simpa using hlim.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  -- Step C: Show Lbdry u0 - I * int_{u0}^u (phiZExt'/phiZExt)(v*I) dv = Lbdry u!
  have hLbdry_int : Lbdry u₀ - I * ∫ v in u₀..u,
      deriv phiZExt ((v : ℂ) * I) / phiZExt ((v : ℂ) * I) = Lbdry u := by
    let G : ℝ → ℂ := fun w => Lbdry u₀ - I * ∫ v in u₀..w,
      deriv phiZExt ((v : ℂ) * I) / phiZExt ((v : ℂ) * I)
    have hcont_f : ContinuousOn (fun v : ℝ => deriv phiZExt ((v : ℂ) * I) / phiZExt ((v : ℂ) * I)) (Icc u₀ u) :=
      hF_cont_K.comp (by fun_prop) fun v hv => ⟨⟨by simp, by simp⟩, ⟨by simp [hv.1], by simp [hv.2]⟩⟩
    have hG_exp : ∀ w ∈ Icc u₀ u, Complex.exp (-G w) = phiZ ((w : ℂ) * I) := by
      -- Differentiate w |-> phiZExt(w*I) * exp(G w) on [u0, u]: derivative is 0 and value at u0 is 1!
      let q : ℝ → ℂ := fun w => phiZExt ((w : ℂ) * I) * Complex.exp (G w)
      have hq_cont : ContinuousOn q (Icc u₀ u) := by
        refine ((differentiableOn_phiZExt.mono fun z hz => Or.inr hz).continuousOn.comp
          (by fun_prop) fun w hw => by change 0 < ((w : ℂ) * I).im; simp; linarith [hw.1]).mul
          (Complex.continuous_exp.comp_continuousOn ?_)
        refine continuousOn_const.sub (continuousOn_const.mul ?_)
        exact intervalIntegral.continuousOn_primitive_interval' (hcont_f.intervalIntegrable_of_Icc hu₀_lt.le)
          (Set.left_mem_uIcc) |> fun h => by rwa [Set.uIcc_of_le hu₀_lt.le] at h
      have hq_d : ∀ w ∈ Ioo u₀ u, HasDerivAt q 0 w := by
        intro w hw
        have hw_mem : (w : ℂ) * I ∈ {z : ℂ | 0 < z.im} := by simp; linarith [hw.1]
        have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I w := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).mul_const I
        have h1 : HasDerivAt (fun t : ℝ => phiZExt ((t : ℂ) * I)) (deriv phiZExt ((w : ℂ) * I) * I) w :=
          hasDerivAt_comp_real_complex
            ((differentiableOn_phiZExt.mono fun z hz => Or.inr hz).differentiableAt (hK_open.mem_nhds hw_mem)).hasDerivAt hl
        have h2 : HasDerivAt G (-I * (deriv phiZExt ((w : ℂ) * I) / phiZExt ((w : ℂ) * I))) w := by
          have hint_d : HasDerivAt (fun t : ℝ => ∫ v in u₀..t,
              deriv phiZExt ((v : ℂ) * I) / phiZExt ((v : ℂ) * I))
              (deriv phiZExt ((w : ℂ) * I) / phiZExt ((w : ℂ) * I)) w :=
            intervalIntegral.integral_hasDerivAt_right
              ((hcont_f.mono (Set.Icc_subset_Icc le_rfl hw.2.le)).intervalIntegrable_of_Icc hw.1.le)
              ((hcont_f.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w hw)
              (hcont_f.continuousAt (isOpen_Ioo.mem_nhds hw |> Filter.mem_of_superset <| Set.Ioo_subset_Icc_self))
          convert (hint_d.const_mul I).const_sub (Lbdry u₀) using 1; ring
        have h3 := hasDerivAt_comp_real_complex (Complex.hasDerivAt_exp _) h2
        convert h1.mul h3 using 1
        have hne := hK_ne ((w : ℂ) * I) ⟨⟨by simp, by simp⟩, ⟨by simp [hw.1.le], by simp [hw.2.le]⟩⟩
        field_simp [hne]; ring
      have hq_const : ∀ w ∈ Icc u₀ u, q w = q u₀ := by
        intro w hw
        rcases eq_or_lt_of_le hw.1 with rfl | hlt
        · rfl
        · apply Complex.ext
          · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (q t).re) (fun _ => 0) hlt
              (Complex.continuous_re.comp_continuousOn (hq_cont.mono (Set.Icc_subset_Icc le_rfl hw.2)))
              (fun t ht => by
                have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
                  (hq_d t ⟨ht.1, lt_of_lt_of_le ht.2 hw.2⟩)
                simpa using h)
            have h0 : (q w).re - (q u₀).re = 0 :=
              (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
            linarith
          · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (q t).im) (fun _ => 0) hlt
              (Complex.continuous_im.comp_continuousOn (hq_cont.mono (Set.Icc_subset_Icc le_rfl hw.2)))
              (fun t ht => by
                have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
                  (hq_d t ⟨ht.1, lt_of_lt_of_le ht.2 hw.2⟩)
                simpa using h)
            have h0 : (q w).im - (q u₀).im = 0 :=
              (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
            linarith
      intro w hw
      have hqu₀ : q u₀ = 1 := by
        simp only [q, G, intervalIntegral.integral_same, mul_zero, sub_zero]
        rw [phiZExt_eq_phiZ (by simp) (Or.inr (by simp [hu₀_pos])), ← exp_neg_Lbdry u₀,
          Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
      have hqw := (hq_const w hw).trans hqu₀
      simp only [q] at hqw
      have hphi_eq : phiZExt ((w : ℂ) * I) = phiZ ((w : ℂ) * I) :=
        phiZExt_eq_phiZ (by simp) (Or.inr (by simp; linarith [hw.1]))
      rw [hphi_eq] at hqw
      calc Complex.exp (-G w) = (Complex.exp (G w))⁻¹ := Complex.exp_neg _
        _ = phiZ ((w : ℂ) * I) := by rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hqw
    have hG_cont : ContinuousOn G (Icc u₀ u) := by
      refine continuousOn_const.sub (continuousOn_const.mul ?_)
      have h := intervalIntegral.continuousOn_primitive_interval'
        (hcont_f.intervalIntegrable_of_Icc (μ := volume) hu₀_lt.le) Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hu₀_lt.le] at h
    have hLb_cont : ContinuousOn Lbdry (Icc u₀ u) := by
      have heq : EqOn Lbdry (fun y => -((Real.log ‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) + (theta y : ℂ) * I) (Icc u₀ u) :=
        fun y hy => by unfold Lbdry; rw [if_pos (by linarith [hy.1])]
      refine ContinuousOn.congr ?_ heq
      refine (ContinuousOn.neg (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.log ((continuousOn_phiZ.comp (by fun_prop) fun y _ => by simp).norm)
          fun y hy => (norm_pos_iff.mpr (phiZ_I_mul_ne_zero (by linarith [hy.1]))).ne'))).add
        ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_theta.mono fun y hy => by change 0 ≤ y; linarith [hy.1])).mul continuousOn_const)
    have hconn : IsPreconnected ((fun y : ℝ => (y : ℂ)) '' Icc u₀ u) :=
      isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
    have h0 := eq_zero_of_exp_eq_one_of_connected hconn
      (g := fun z => G z.re - Lbdry z.re)
      ((hG_cont.sub hLb_cont).comp Complex.continuous_re.continuousOn fun z hz => by
        rcases hz with ⟨w, hw, rfl⟩; simpa using hw)
      (fun z hz => by
        rcases hz with ⟨w, hw, rfl⟩
        simp only [Complex.ofReal_re, Complex.exp_sub]
        have h1 : Complex.exp (G w) = (phiZ ((w : ℂ) * I))⁻¹ := by
          rw [← neg_neg (G w), Complex.exp_neg, hG_exp w hw]
        have h2 : Complex.exp (Lbdry w) = (phiZ ((w : ℂ) * I))⁻¹ := by
          rw [← neg_neg (Lbdry w), Complex.exp_neg, exp_neg_Lbdry w]
        rw [h1, h2, div_self (inv_ne_zero (phiZ_I_mul_ne_zero (by linarith [hw.1])))])
      ⟨u₀, ⟨le_rfl, hu₀_lt.le⟩, rfl⟩
      (by simp [G]) (u : ℂ) ⟨u, ⟨hu₀_lt.le, le_rfl⟩, rfl⟩
    simpa [G, sub_eq_zero] using h0
  -- Combine Step A + Step B + Step C!
  have htot := hlim_u₀.sub ((tendsto_const_nhds (x := I)).mul hint_lim)
  rw [hLbdry_int] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : 0 < δ := mem_Ioi.mp hδ
  have hcongr_v : ∀ v ∈ uIcc u₀ u,
      deriv phiZExt ((δ : ℂ) + (v : ℂ) * I) / phiZExt ((δ : ℂ) + (v : ℂ) * I) =
      deriv phiZ ((δ : ℂ) + (v : ℂ) * I) / phiZ ((δ : ℂ) + (v : ℂ) * I) := by
    intro v _
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : phiZExt =ᶠ[𝓝 ((δ : ℂ) + (v : ℂ) * I)] phiZ := by
      filter_upwards [hopen.mem_nhds (by simp [hδ0])] with z hz
      exact phiZExt_eq_phiZ hz.le (Or.inl hz)
    rw [hev.deriv_eq, hev.self_of_nhds]
  rw [intervalIntegral.integral_congr hcongr_v]
  have hcont_d : Continuous (fun v : ℝ => deriv phiZ ((δ : ℂ) + (v : ℂ) * I) / phiZ ((δ : ℂ) + (v : ℂ) * I)) := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hphi_an := differentiableOn_phiZ.analyticOnNhd hopen
    exact Continuous.div (hphi_an.deriv.continuousOn.comp_continuous (by fun_prop) fun v => by simp [hδ0])
      (differentiableOn_phiZ.continuousOn.comp_continuous (by fun_prop) fun v => by simp [hδ0])
      (fun v => phiZ_ne_zero_of_re_nonneg (by simp [hδ0.le]))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont_d.intervalIntegrable (μ := volume) 0 u₀) (hcont_d.intervalIntegrable (μ := volume) u₀ u)
  unfold Lphi; simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  linear_combination -I * hadd

-- Elementary bound: ‖Complex.log (1 + w)‖ <= 2 * ‖w‖ for ‖w‖ <= 1/2.
private lemma norm_log_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
  have hre_ge : ∀ t ∈ uIcc (0 : ℝ) 1, 1 / 2 ≤ (1 + (t : ℂ) * w).re := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖w‖ ≤ 1 * (1 / 2) := mul_le_mul ht.2 hw (norm_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have h2 := abs_le.mp (Complex.abs_re_le_norm ((t : ℂ) * w))
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hnorm_ge : ∀ t ∈ uIcc (0 : ℝ) 1, 1 / 2 ≤ ‖1 + (t : ℂ) * w‖ := fun t ht =>
    le_trans (hre_ge t ht) (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hftc : ∫ t in (0 : ℝ)..1, w / (1 + (t : ℂ) * w) = Complex.log (1 + w) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Complex.log (1 + (t : ℂ) * w))
      (f' := fun t : ℝ => w / (1 + (t : ℂ) * w)) (a := 0) (b := 1) ?_ ?_
    · simpa using h
    · intro t ht
      have hslit : 1 + (t : ℂ) * w ∈ slitPlane := Or.inl (by linarith [hre_ge t ht])
      have hlin : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * w) w t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_add (1 : ℂ)
      convert hasDerivAt_comp_real_complex (g := Complex.log) (h := fun s : ℝ => 1 + (s : ℂ) * w)
        (Complex.hasDerivAt_log hslit) hlin using 1
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (by fun_prop) fun t ht h0 => ?_
      have := hnorm_ge t ht; rw [h0, norm_zero] at this; linarith
  rw [← hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ‖w‖)
    (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ => w / (1 + (t : ℂ) * w)) fun t ht => by
      have ht' : t ∈ uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le zero_le_one]
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact ⟨ht.1.le, ht.2⟩
      rw [norm_div]
      calc ‖w‖ / ‖1 + (t : ℂ) * w‖ ≤ ‖w‖ / (1 / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg w) (by positivity) (hnorm_ge t ht')
        _ = 2 * ‖w‖ := by ring
  simpa using hbound

-- Global linear bound on Lphi (on {Re > 0}), Lbdry, and theta (on (0, infty)).
lemma Lphi_linear_bound :
    ∃ C_L : ℝ, 0 < C_L ∧
      (∀ t : ℂ, 0 < t.re → ‖Lphi t‖ ≤ C_L * ‖t‖) ∧
      (∀ y : ℝ, 0 < y → ‖Lbdry y‖ ≤ C_L * y) ∧
      (∀ y : ℝ, 0 < y → theta y ≤ C_L * y) := by
  set r₀ : ℝ := 1 / (2 * C1_const)
  have hr₀_pos : 0 < r₀ := by have := C1_const_pos; positivity
  set c_asymp : ℝ := Real.sqrt (8 * Real.pi / 3)
  have hc_pos : 0 < c_asymp := Real.sqrt_pos.mpr (by positivity)
  set R₀ : ℝ := max 1 (max (r₀ + 1) (2 * C2_const / c_asymp))
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  have hR₀_gt_r₀ : r₀ < R₀ := by
    have : r₀ + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hR₀_asymp : 2 * C2_const / c_asymp ≤ R₀ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  -- Regime 1: small norm ‖t‖ <= r0.
  have hsmall : ∀ t : ℂ, 0 < t.re → ‖t‖ ≤ r₀ → ‖Lphi t‖ ≤ (2 * C1_const) * ‖t‖ := by
    intro t ht hle
    rw [Lphi_eq_neg_log_small ht hle, norm_neg]
    have h1 : ‖phiZ t - 1‖ ≤ 1 / 2 := by
      calc ‖phiZ t - 1‖ ≤ C1_const * ‖t‖ := norm_phiZ_sub_one_le ht.le
        _ ≤ C1_const * r₀ := mul_le_mul_of_nonneg_left hle C1_const_pos.le
        _ = 1 / 2 := by simp only [r₀]; field_simp [C1_const_pos.ne']
    have hrew : phiZ t = 1 + (phiZ t - 1) := by ring
    rw [hrew]
    calc ‖Complex.log (1 + (phiZ t - 1))‖ ≤ 2 * ‖phiZ t - 1‖ := norm_log_one_add_le h1
      _ ≤ 2 * (C1_const * ‖t‖) := mul_le_mul_of_nonneg_left (norm_phiZ_sub_one_le ht.le) zero_le_two
      _ = (2 * C1_const) * ‖t‖ := by ring
  -- Regime 2: large norm R0 <= ‖t‖.
  set C_large : ℝ := 3 / 2 + Real.pi / 2 + |Real.log c_asymp| + 1
  have hlarge : ∀ t : ℂ, 0 < t.re → R₀ ≤ ‖t‖ → ‖Lphi t‖ ≤ C_large * ‖t‖ := by
    set S_large : Set ℂ := {t : ℂ | 0 < t.re ∧ R₀ ≤ ‖t‖}
    let E_asymp : ℂ → ℂ := fun t =>
      (Complex.exp t * phiZ t) / ((c_asymp : ℂ) * t ^ (-(1 / 2 : ℂ))) - 1
    let G : ℂ → ℂ := fun t =>
      t + (1 / 2 : ℂ) * Complex.log t - ((Real.log c_asymp : ℝ) : ℂ) -
        Complex.log (1 + E_asymp t)
    have hE_bound : ∀ t ∈ S_large, ‖E_asymp t‖ ≤ 1 / 2 := by
      intro t ht
      have hne : t ≠ 0 := fun h => by have h1 := ht.1; rw [h, Complex.zero_re] at h1; exact lt_irrefl 0 h1
      have htn : 0 < ‖t‖ := norm_pos_iff.mpr hne
      have hcp_ne : t ^ (-(1 / 2 : ℂ)) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
      have hcp_norm : ‖t ^ (-(1 / 2 : ℂ))‖ = ‖t‖ ^ (-(1 / 2 : ℝ)) := by
        simpa [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring] using
          norm_cpow_ofReal hne (-(1 / 2 : ℝ))
      have hc_ne : (c_asymp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hrew : E_asymp t = (Complex.exp t * phiZ t - (c_asymp : ℂ) * t ^ (-(1 / 2 : ℂ))) /
          ((c_asymp : ℂ) * t ^ (-(1 / 2 : ℂ))) := by
        simp only [E_asymp]; field_simp [hc_ne, hcp_ne]
      rw [hrew, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, hcp_norm]
      have hasy := norm_exp_mul_phiZ_sub_asymp_le ht.1.le hne
      have hden_pos : 0 < c_asymp * ‖t‖ ^ (-(1 / 2 : ℝ)) :=
        mul_pos hc_pos (Real.rpow_pos_of_pos htn _)
      have hpow_mul : ‖t‖ ^ (3 / 2 : ℝ) * ‖t‖ ^ (-(1 / 2 : ℝ)) = ‖t‖ := by
        rw [← Real.rpow_add htn]; norm_num
      calc ‖Complex.exp t * phiZ t - (c_asymp : ℂ) * t ^ (-(1 / 2 : ℂ))‖ /
              (c_asymp * ‖t‖ ^ (-(1 / 2 : ℝ)))
          ≤ (C2_const / ‖t‖ ^ (3 / 2 : ℝ)) / (c_asymp * ‖t‖ ^ (-(1 / 2 : ℝ))) :=
            div_le_div_of_nonneg_right hasy hden_pos.le
        _ = C2_const / (c_asymp * ‖t‖) := by
            rw [div_div]
            congr 1
            calc ‖t‖ ^ (3 / 2 : ℝ) * (c_asymp * ‖t‖ ^ (-(1 / 2 : ℝ)))
                = c_asymp * (‖t‖ ^ (3 / 2 : ℝ) * ‖t‖ ^ (-(1 / 2 : ℝ))) := by ring
              _ = c_asymp * ‖t‖ := by rw [hpow_mul]
        _ ≤ C2_const / (c_asymp * R₀) :=
            div_le_div_of_nonneg_left C2_const_pos.le (mul_pos hc_pos hR₀_pos)
              (mul_le_mul_of_nonneg_left ht.2 hc_pos.le)
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ (mul_pos hc_pos hR₀_pos)]
            have h1 : 2 * C2_const ≤ R₀ * c_asymp := (div_le_iff₀ hc_pos).mp hR₀_asymp
            linarith
    have h1E_re : ∀ t ∈ S_large, 0 < (1 + E_asymp t).re := fun t ht => by
      have := abs_le.mp (Complex.abs_re_le_norm (E_asymp t))
      simp only [Complex.add_re, Complex.one_re]; linarith [hE_bound t ht]
    have hS_preconn : IsPreconnected S_large := by
      have himg : S_large = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) ''
          (Ici R₀ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
        ext t
        constructor
        · intro ⟨ht_re, ht_norm⟩
          refine ⟨(‖t‖, t.arg), ⟨ht_norm, arg_mem_Ioo_of_re_pos ht_re⟩, ?_⟩
          exact Complex.norm_mul_exp_arg_mul_I t
        · rintro ⟨⟨r, α⟩, ⟨hr, hα⟩, rfl⟩
          have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
          have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
          refine ⟨?_, ?_⟩
          · dsimp only
            rw [Complex.exp_mul_I, mul_add]
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            exact mul_pos hr_pos hcos
          · dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hr
      rw [himg]
      exact (isPreconnected_Ici.prod isPreconnected_Ioo).image _ (by fun_prop)
    have hG_cont : ContinuousOn G S_large := by
      have hcp_c : ContinuousOn (fun t : ℂ => t ^ (-(1 / 2 : ℂ))) S_large := fun t ht =>
        ((Complex.hasStrictDerivAt_cpow_const (Or.inl ht.1)).continuousAt).continuousWithinAt
      have hE_c : ContinuousOn E_asymp S_large := by
        refine (ContinuousOn.div (Complex.continuous_exp.continuousOn.mul
          (continuousOn_phiZ.mono fun t ht => ht.1.le))
          (continuousOn_const.mul hcp_c) fun t ht => ?_).sub continuousOn_const
        have hne : t ≠ 0 := fun h => by have h1 := ht.1; rw [h, Complex.zero_re] at h1; exact lt_irrefl 0 h1
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
          (by rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _)
      have hlogt_c : ContinuousOn Complex.log S_large := fun t ht =>
        ((Complex.hasDerivAt_log (Or.inl ht.1)).continuousAt).continuousWithinAt
      have hlog1E_c : ContinuousOn (fun t => Complex.log (1 + E_asymp t)) S_large := fun t ht => by
        have h1E_w : ContinuousWithinAt (fun u => 1 + E_asymp u) S_large t :=
          (continuousOn_const.add hE_c).continuousWithinAt ht
        exact ContinuousAt.comp_continuousWithinAt (f := fun u => 1 + E_asymp u)
          ((Complex.hasDerivAt_log (Or.inl (h1E_re t ht))).continuousAt) h1E_w
      exact ((continuousOn_id.add (continuousOn_const.mul hlogt_c)).sub continuousOn_const).sub hlog1E_c
    have hexp_eq : ∀ t ∈ S_large, Complex.exp (G t - Lphi t) = 1 := by
      intro t ht
      have hne : t ≠ 0 := fun h => by have h1 := ht.1; rw [h, Complex.zero_re] at h1; exact lt_irrefl 0 h1
      have h1 : Complex.exp (-(G t)) = phiZ t := by
        have hneg : -(G t) = -t + (Complex.log t * (-(1 / 2 : ℂ))) +
            ((Real.log c_asymp : ℝ) : ℂ) + Complex.log (1 + E_asymp t) := by
          simp only [G]; ring
        rw [hneg, Complex.exp_add, Complex.exp_add, Complex.exp_add,
          ← Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_exp, Real.exp_log hc_pos,
          Complex.exp_log (slitPlane_ne_zero (Or.inl (h1E_re t ht)))]
        simp only [E_asymp, add_sub_cancel]
        have hc_ne : (c_asymp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        have hcp_ne : t ^ (-(1 / 2 : ℂ)) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
        calc Complex.exp (-t) * t ^ (-(1 / 2 : ℂ)) * (c_asymp : ℂ) *
              (Complex.exp t * phiZ t / ((c_asymp : ℂ) * t ^ (-(1 / 2 : ℂ))))
            = Complex.exp (-t) * Complex.exp t * phiZ t := by field_simp [hc_ne, hcp_ne]
          _ = phiZ t := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      rw [Complex.exp_sub]
      have hG_inv : Complex.exp (G t) = (phiZ t)⁻¹ := by
        rw [← neg_neg (G t), Complex.exp_neg, h1]
      have hL_inv : Complex.exp (Lphi t) = (phiZ t)⁻¹ := by
        rw [← neg_neg (Lphi t), Complex.exp_neg, exp_neg_Lphi ht.1]
      rw [hG_inv, hL_inv, div_self (inv_ne_zero (phiZ_ne_zero_of_re_nonneg ht.1.le))]
    have hR₀_mem : (R₀ : ℂ) ∈ S_large := by
      refine ⟨by simp [hR₀_pos], ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀_pos]
    have hG_R₀ : G (R₀ : ℂ) - Lphi (R₀ : ℂ) = 0 := by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp_eq (R₀ : ℂ) hR₀_mem)
      -- Both G(R0) and Lphi(R0) are purely real!
      have him_L : (Lphi (R₀ : ℂ)).im = 0 := by
        rw [Lphi_ofReal hR₀_pos]; simp
      have h1E_real : 1 + E_asymp (R₀ : ℂ) =
          (((Real.exp R₀ * laplaceV (R₀ ^ 2 / 2)) / (c_asymp * R₀ ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) := by
        simp only [E_asymp, add_sub_cancel]
        rw [← Complex.ofReal_exp, phiZ_ofReal_eq_charFun hR₀_pos.le, charFun_muZ_eq_laplaceV,
          show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hR₀_pos.le]
        push_cast; rfl
      have h1E_pos : 0 < (Real.exp R₀ * laplaceV (R₀ ^ 2 / 2)) / (c_asymp * R₀ ^ (-(1 / 2 : ℝ))) :=
        div_pos (mul_pos (Real.exp_pos _) (laplaceV_pos (by positivity)))
          (mul_pos hc_pos (Real.rpow_pos_of_pos hR₀_pos _))
      have him_G : (G (R₀ : ℂ)).im = 0 := by
        simp only [G, h1E_real, ← Complex.ofReal_log hR₀_pos.le, ← Complex.ofReal_log h1E_pos.le]
        simp
      have him0 : (G (R₀ : ℂ) - Lphi (R₀ : ℂ)).im = 0 := by rw [Complex.sub_im, him_G, him_L, sub_self]
      rw [hk] at him0
      simp only [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, mul_zero, zero_mul, add_zero, sub_zero, mul_one] at him0
      have hk0 : k = 0 := by
        rcases mul_eq_zero.mp him0 with h | h
        · exact_mod_cast h
        · linarith [Real.pi_pos]
      subst hk0; simpa using hk
    have hGL_eq : ∀ t ∈ S_large, G t = Lphi t := fun t ht =>
      sub_eq_zero.mp (eq_zero_of_exp_eq_one_of_connected hS_preconn
        (hG_cont.sub (differentiableOn_Lphi.continuousOn.mono fun z hz => hz.1))
        hexp_eq hR₀_mem hG_R₀ t ht)
    intro t ht hge
    have htS : t ∈ S_large := ⟨ht, hge⟩
    rw [← hGL_eq t htS]
    have hnorm_ge1 : 1 ≤ ‖t‖ := le_trans hR₀_ge1 hge
    have hlog_t : ‖Complex.log t‖ ≤ ‖t‖ + Real.pi := by
      have hdecomp : Complex.log t = ((Real.log ‖t‖ : ℝ) : ℂ) + (t.arg : ℂ) * I := by
        apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
      rw [hdecomp]
      calc ‖((Real.log ‖t‖ : ℝ) : ℂ) + (t.arg : ℂ) * I‖
          ≤ ‖((Real.log ‖t‖ : ℝ) : ℂ)‖ + ‖(t.arg : ℂ) * I‖ := norm_add_le _ _
        _ = |Real.log ‖t‖| + |t.arg| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖t‖ + Real.pi := by
            have h1 : |Real.log ‖t‖| ≤ ‖t‖ := by
              rw [abs_of_nonneg (Real.log_nonneg hnorm_ge1)]
              linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hnorm_ge1)]
            have h2 : |t.arg| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg t).le, Complex.arg_le_pi t⟩
            linarith
    have hlog_1E : ‖Complex.log (1 + E_asymp t)‖ ≤ 1 := by
      calc ‖Complex.log (1 + E_asymp t)‖ ≤ 2 * ‖E_asymp t‖ := norm_log_one_add_le (hE_bound t htS)
        _ ≤ 2 * (1 / 2) := by linarith [hE_bound t htS]
        _ = 1 := by ring
    calc ‖G t‖
        = ‖(t + (1 / 2 : ℂ) * Complex.log t) - ((Real.log c_asymp : ℝ) : ℂ) -
            Complex.log (1 + E_asymp t)‖ := rfl
      _ ≤ ‖t + (1 / 2 : ℂ) * Complex.log t - ((Real.log c_asymp : ℝ) : ℂ)‖ +
            ‖Complex.log (1 + E_asymp t)‖ := norm_sub_le _ _
      _ ≤ (‖t + (1 / 2 : ℂ) * Complex.log t‖ + ‖((Real.log c_asymp : ℝ) : ℂ)‖) + 1 := by
            linarith [norm_sub_le (t + (1 / 2 : ℂ) * Complex.log t) ((Real.log c_asymp : ℝ) : ℂ)]
      _ ≤ (‖t‖ + ‖(1 / 2 : ℂ) * Complex.log t‖ + |Real.log c_asymp|) + 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            linarith [norm_add_le t ((1 / 2 : ℂ) * Complex.log t)]
      _ ≤ (‖t‖ + (1 / 2) * (‖t‖ + Real.pi) + |Real.log c_asymp|) + 1 := by
            rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
            linarith
      _ = (3 / 2) * ‖t‖ + (Real.pi / 2 + |Real.log c_asymp| + 1) * 1 := by ring
      _ ≤ (3 / 2) * ‖t‖ + (Real.pi / 2 + |Real.log c_asymp| + 1) * ‖t‖ := by
            have hnn : 0 ≤ Real.pi / 2 + |Real.log c_asymp| + 1 := by positivity
            nlinarith
      _ = C_large * ‖t‖ := by simp only [C_large]; ring
  -- Regime 3: compact annulus K = {0 <= Re t, r0 <= ‖t‖ <= R0}.
  set K : Set ℂ := {t : ℂ | 0 ≤ t.re ∧ r₀ ≤ ‖t‖ ∧ ‖t‖ ≤ R₀}
  let LphiExt : ℂ → ℂ := fun t => if 0 < t.re then Lphi t else Lbdry t.im
  have hLphiExt_conj : ∀ w : ℂ, 0 ≤ w.re → LphiExt (starRingEnd ℂ w) = starRingEnd ℂ (LphiExt w) := by
    intro w hw
    by_cases hpos : 0 < w.re
    · simp only [LphiExt, Complex.conj_re, if_pos hpos]
      exact Lphi_conj hpos
    · have h0 : w.re = 0 := le_antisymm (not_lt.mp hpos) hw
      simp only [LphiExt, Complex.conj_re, h0, lt_irrefl, ↓reduceIte, Complex.conj_im]
      unfold Lbdry
      have hnorm : ‖phiZ (((-w.im : ℝ) : ℂ) * I)‖ = ‖phiZ ((w.im : ℂ) * I)‖ := by
        have hrew : ((-w.im : ℝ) : ℂ) * I = starRingEnd ℂ ((w.im : ℂ) * I) := by
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
        rw [hrew, phiZ_conj, Complex.norm_conj]
      rw [hnorm]
      by_cases him0 : w.im = 0
      · simp [him0, theta_zero]
      · rcases lt_or_gt_of_ne him0 with him_neg | him_pos
        · rw [if_pos (by linarith : 0 ≤ -w.im), if_neg (not_le.mpr him_neg)]
          simp [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        · rw [if_neg (by linarith : ¬(0 ≤ -w.im)), if_pos him_pos.le]
          simp [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hcont_pos_im : ∀ z ∈ K, z.re = 0 → 0 < z.im → ContinuousWithinAt LphiExt K z := by
    intro z hz hre0 him_pos
    have hz_open : z ∈ {w : ℂ | 0 < w.im} := him_pos
    have hopen_im : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hphiExt_c : ContinuousAt phiZExt z :=
      (differentiableOn_phiZExt.differentiableAt
        (((isOpen_lt continuous_const Complex.continuous_re).union hopen_im).mem_nhds
          (Or.inr hz_open))).continuousAt
    have hphiExt_ne : phiZExt z ≠ 0 := by
      rw [phiZExt_eq_phiZ hz.1 (Or.inr him_pos)]
      exact phiZ_ne_zero_of_re_nonneg hz.1
    have hrat_c : ContinuousAt (fun w => phiZExt w / phiZExt z) z :=
      hphiExt_c.div_const (phiZExt z)
    have hrat_at : phiZExt z / phiZExt z = 1 := div_self hphiExt_ne
    have hnhds : ∀ᶠ w in 𝓝 z, ‖phiZExt w / phiZExt z - 1‖ < 1 / 2 ∧ 0 < w.im := by
      have h1 : ∀ᶠ w in 𝓝 z, ‖phiZExt w / phiZExt z - 1‖ < 1 / 2 :=
        (continuous_norm.continuousAt.comp (hrat_c.sub continuousAt_const)).eventually
          (isOpen_Iio.mem_nhds (by simp [hrat_at]))
      exact h1.and (hopen_im.mem_nhds hz_open)
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff.mp hnhds
    set U_pos : Set ℂ := Metric.ball z ρ ∩ {w : ℂ | 0 < w.re}
    have hU_conv : Convex ℝ U_pos := (convex_ball z ρ).inter (convex_halfSpace_re_gt 0)
    have hrat_re : ∀ w ∈ Metric.ball z ρ, 0 < (phiZExt w / phiZExt z).re := fun w hw => by
      have h1 := (hρ_ball (Metric.mem_ball.mp hw)).1
      have := abs_le.mp (Complex.abs_re_le_norm (phiZExt w / phiZExt z - 1))
      simp only [Complex.sub_re, Complex.one_re] at this; linarith
    let g : ℂ → ℂ := fun w => Lphi w + Complex.log (phiZExt w / phiZExt z) - Lbdry z.im
    have hg_cont : ContinuousOn g U_pos := by
      refine ((differentiableOn_Lphi.continuousOn.mono fun w hw => hw.2).add ?_).sub continuousOn_const
      intro w hw
      have hw_open : w ∈ {u : ℂ | 0 < u.re} ∪ {u : ℂ | 0 < u.im} := Or.inl hw.2
      have hphi_at : ContinuousAt phiZExt w :=
        (differentiableOn_phiZExt.differentiableAt
          (((isOpen_lt continuous_const Complex.continuous_re).union hopen_im).mem_nhds hw_open)).continuousAt
      exact (ContinuousAt.comp (f := fun u => phiZExt u / phiZExt z)
        ((Complex.hasDerivAt_log (Or.inl (hrat_re w hw.1))).continuousAt)
        (hphi_at.div_const (phiZExt z))).continuousWithinAt
    have hz_eq : z = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hre0]
    have hg_exp : ∀ w ∈ U_pos, Complex.exp (g w) = 1 := fun w hw => by
      simp only [g, Complex.exp_sub, Complex.exp_add]
      have h1 : Complex.exp (Lphi w) = (phiZ w)⁻¹ := by
        rw [← neg_neg (Lphi w), Complex.exp_neg, exp_neg_Lphi hw.2]
      have h2 : Complex.exp (Lbdry z.im) = (phiZ z)⁻¹ := by
        rw [← neg_neg (Lbdry z.im), Complex.exp_neg, exp_neg_Lbdry z.im, ← hz_eq]
      have h3 : Complex.exp (Complex.log (phiZExt w / phiZExt z)) = phiZ w / phiZ z := by
        rw [Complex.exp_log (slitPlane_ne_zero (Or.inl (hrat_re w hw.1))),
          phiZExt_eq_phiZ hw.2.le (Or.inl hw.2), phiZExt_eq_phiZ hz.1 (Or.inr him_pos)]
      rw [h1, h2, h3]
      have hne1 := phiZ_ne_zero_of_re_nonneg hw.2.le
      have hne2 := phiZ_ne_zero_of_re_nonneg hz.1
      field_simp [hne1, hne2]
    have hg_lim0 : Tendsto (fun δ : ℝ => g ((δ : ℂ) + (z.im : ℂ) * I)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 := tendsto_Lphi_to_Lbdry him_pos.ne'
      have h2 : Tendsto (fun δ : ℝ => Complex.log (phiZExt ((δ : ℂ) + (z.im : ℂ) * I) / phiZExt z))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcomp : ContinuousAt (fun δ : ℝ => Complex.log (phiZExt ((δ : ℂ) + (z.im : ℂ) * I) / phiZExt z)) 0 := by
          have ha : ContinuousAt (fun δ : ℝ => (δ : ℂ) + (z.im : ℂ) * I) 0 := by fun_prop
          have hval : ((0 : ℝ) : ℂ) + (z.im : ℂ) * I = z := by rw [hz_eq]; simp
          refine ContinuousAt.comp (f := fun δ : ℝ => phiZExt ((δ : ℂ) + (z.im : ℂ) * I) / phiZExt z)
            ((Complex.hasDerivAt_log (Or.inl (by dsimp only; rw [hval, hrat_at]; simp))).continuousAt) ?_
          have hrc : ContinuousAt (fun w => phiZExt w / phiZExt z) (((0 : ℝ) : ℂ) + (z.im : ℂ) * I) := by
            rwa [hval]
          exact ContinuousAt.comp (f := fun δ : ℝ => (δ : ℂ) + (z.im : ℂ) * I) hrc ha
        have hval0 : Complex.log (phiZExt (((0 : ℝ) : ℂ) + (z.im : ℂ) * I) / phiZExt z) = 0 := by
          rw [show ((0 : ℝ) : ℂ) + (z.im : ℂ) * I = z by rw [hz_eq]; simp, hrat_at, Complex.log_one]
        have htend := hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [hval0] at htend
      have hsub := (h1.add h2).sub (tendsto_const_nhds (x := Lbdry z.im))
      simpa [g] using hsub
    have hev_small : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        ‖g ((δ : ℂ) + (z.im : ℂ) * I)‖ < 2 * Real.pi ∧ δ < ρ :=
      ((continuous_norm.continuousAt.tendsto.comp hg_lim0).eventually
        (isOpen_Iio.mem_nhds (by simp [Real.pi_pos]))).and
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hρ_pos) fun δ hδ => hδ.2)
    obtain ⟨δ₀, ⟨hδ₀_sm, hδ₀_lt⟩, hδ₀_mem⟩ := (hev_small.and self_mem_nhdsWithin).exists
    have hδ₀_pos : 0 < δ₀ := mem_Ioi.mp hδ₀_mem
    have hpt_mem : (δ₀ : ℂ) + (z.im : ℂ) * I ∈ U_pos := by
      refine ⟨?_, by simp [hδ₀_pos]⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show (δ₀ : ℂ) + (z.im : ℂ) * I - z = (δ₀ : ℂ) by rw [← hz_eq]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ₀_pos]
      exact hδ₀_lt
    have hg_pt0 : g ((δ₀ : ℂ) + (z.im : ℂ) * I) = 0 := by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hg_exp _ hpt_mem)
      have hnorm : ‖g ((δ₀ : ℂ) + (z.im : ℂ) * I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [hnorm] at hδ₀_sm
      have hk0 : k = 0 := by
        have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
        rcases abs_lt.mp (by exact_mod_cast this : |k| < 1) with ⟨h1, h2⟩
        omega
      subst hk0; simpa using hk
    have hg_zero_all : ∀ w ∈ U_pos, g w = 0 :=
      eq_zero_of_exp_eq_one_of_connected hU_conv.isPreconnected hg_cont hg_exp hpt_mem hg_pt0
    have hLphiExt_eq : ∀ w ∈ Metric.ball z ρ ∩ {w : ℂ | 0 ≤ w.re},
        LphiExt w = Lbdry z.im - Complex.log (phiZExt w / phiZExt z) := by
      intro w ⟨hw_ball, hw_re⟩
      by_cases hpos : 0 < w.re
      · simp only [LphiExt, if_pos hpos]
        have h0 := hg_zero_all w ⟨hw_ball, hpos⟩
        simp only [g] at h0; linear_combination h0
      · have hw_re0 : w.re = 0 := le_antisymm (not_lt.mp hpos) hw_re
        have hw_im : 0 < w.im := (hρ_ball (Metric.mem_ball.mp hw_ball)).2
        have hw_eq : w = (w.im : ℂ) * I := by apply Complex.ext <;> simp [hw_re0]
        simp only [LphiExt, if_neg hpos]
        -- Take limit delta -> 0+ along delta + w.im * I!
        have hdist_w : dist w z < ρ := Metric.mem_ball.mp hw_ball
        have hlim_lhs := tendsto_Lphi_to_Lbdry hw_im.ne'
        have hlim_rhs : Tendsto (fun δ : ℝ => Lbdry z.im -
            Complex.log (phiZExt ((δ : ℂ) + (w.im : ℂ) * I) / phiZExt z))
            (𝓝[>] (0 : ℝ)) (𝓝 (Lbdry z.im - Complex.log (phiZExt w / phiZExt z))) := by
          have hw_open : w ∈ {u : ℂ | 0 < u.re} ∪ {u : ℂ | 0 < u.im} := Or.inr hw_im
          have hphi_w : ContinuousAt phiZExt w :=
            (differentiableOn_phiZExt.differentiableAt
              (((isOpen_lt continuous_const Complex.continuous_re).union hopen_im).mem_nhds hw_open)).continuousAt
          have hc_at : ContinuousAt (fun δ : ℝ => Lbdry z.im -
              Complex.log (phiZExt ((δ : ℂ) + (w.im : ℂ) * I) / phiZExt z)) 0 := by
            have ha : ContinuousAt (fun δ : ℝ => (δ : ℂ) + (w.im : ℂ) * I) 0 := by fun_prop
            have hval : ((0 : ℝ) : ℂ) + (w.im : ℂ) * I = w := by rw [hw_eq]; simp
            have h1 : ContinuousAt (fun u => Lbdry z.im - Complex.log (phiZExt u / phiZExt z))
                (((0 : ℝ) : ℂ) + (w.im : ℂ) * I) := by
              rw [hval]
              exact continuousAt_const.sub
                (ContinuousAt.comp (f := fun u => phiZExt u / phiZExt z)
                  ((Complex.hasDerivAt_log (Or.inl (hrat_re w hw_ball))).continuousAt)
                  (hphi_w.div_const _))
            exact ContinuousAt.comp (f := fun δ : ℝ => (δ : ℂ) + (w.im : ℂ) * I) h1 ha
          have hval0 : Lbdry z.im - Complex.log (phiZExt (((0 : ℝ) : ℂ) + (w.im : ℂ) * I) / phiZExt z) =
              Lbdry z.im - Complex.log (phiZExt w / phiZExt z) := by
            rw [show ((0 : ℝ) : ℂ) + (w.im : ℂ) * I = w by rw [hw_eq]; simp]
          have htend := hc_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          rwa [hval0] at htend
        have hev_eq : (fun δ : ℝ => Lphi ((δ : ℂ) + (w.im : ℂ) * I)) =ᶠ[𝓝[>] (0 : ℝ)]
            (fun δ : ℝ => Lbdry z.im - Complex.log (phiZExt ((δ : ℂ) + (w.im : ℂ) * I) / phiZExt z)) := by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hdist_w)] with δ hδ
          have hmem : (δ : ℂ) + (w.im : ℂ) * I ∈ U_pos := by
            refine ⟨?_, by simp [hδ.1]⟩
            rw [Metric.mem_ball, dist_eq_norm]
            calc ‖(δ : ℂ) + (w.im : ℂ) * I - z‖ = ‖(δ : ℂ) + (w - z)‖ := by
                  rw [show (δ : ℂ) + (w.im : ℂ) * I = (δ : ℂ) + w by rw [← hw_eq]]; ring_nf
              _ ≤ ‖(δ : ℂ)‖ + ‖w - z‖ := norm_add_le _ _
              _ = δ + dist w z := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ.1, dist_eq_norm]
              _ < ρ := by linarith [hδ.2]
          have h0 := hg_zero_all _ hmem
          simp only [g] at h0; linear_combination h0
        exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
    have hloc_c : ContinuousAt (fun w => Lbdry z.im - Complex.log (phiZExt w / phiZExt z)) z :=
      continuousAt_const.sub (ContinuousAt.comp (f := fun w => phiZExt w / phiZExt z)
        ((Complex.hasDerivAt_log (Or.inl (by dsimp only; rw [hrat_at]; simp))).continuousAt) hrat_c)
    refine hloc_c.continuousWithinAt.congr_of_eventuallyEq ?_
      (hLphiExt_eq z ⟨Metric.mem_ball_self hρ_pos, hz.1⟩)
    have hmem : K ∩ Metric.ball z ρ ∈ 𝓝[K] z :=
      inter_mem_nhdsWithin K (Metric.ball_mem_nhds z hρ_pos)
    filter_upwards [hmem] with w ⟨hw_K, hw_ball⟩
    exact hLphiExt_eq w ⟨hw_ball, hw_K.1⟩
  have hK_cont : ContinuousOn LphiExt K := by
    intro z hz
    by_cases hre : 0 < z.re
    · have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hc : ContinuousAt Lphi z := differentiableOn_Lphi.continuousOn.continuousAt (hopen.mem_nhds hre)
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [LphiExt, hre])
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hre)] with w hw
      simp [LphiExt, hw]
    · have hre0 : z.re = 0 := le_antisymm (not_lt.mp hre) hz.1
      have him_ne : z.im ≠ 0 := by
        intro him0
        have hz0 : z = 0 := Complex.ext hre0 him0
        have := hz.2.1; rw [hz0, norm_zero] at this; linarith
      rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
      · have hconj_mem : starRingEnd ℂ z ∈ K :=
          ⟨by simpa using hz.1, by simpa using hz.2.1, by simpa using hz.2.2⟩
        have hc_conj := hcont_pos_im (starRingEnd ℂ z) hconj_mem (by simp [hre0]) (by simp; linarith)
        have hcomp : ContinuousWithinAt (fun w => starRingEnd ℂ (LphiExt (starRingEnd ℂ w))) K z := by
          have h1 : ContinuousWithinAt (starRingEnd ℂ) K z := Complex.continuous_conj.continuousWithinAt
          have hmaps : Set.MapsTo (starRingEnd ℂ) K K := fun w hw =>
            ⟨by simpa using hw.1, by simpa using hw.2.1, by simpa using hw.2.2⟩
          exact Complex.continuous_conj.continuousAt.comp_continuousWithinAt (hc_conj.comp h1 hmaps)
        refine hcomp.congr (fun w hw => ?_) ?_
        · rw [hLphiExt_conj w hw.1, Complex.conj_conj]
        · rw [hLphiExt_conj z hz.1, Complex.conj_conj]
      · exact hcont_pos_im z hz hre0 him_pos
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    exact (isCompact_closedBall (0 : ℂ) R₀).of_isClosed_subset hclosed (fun t ht => by
      simpa [Metric.mem_closedBall] using ht.2.2)
  obtain ⟨M_K, hM_K⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  set C_L : ℝ := max (2 * C1_const) (max C_large (max M_K 0 / r₀))
  have hC_L_pos : 0 < C_L := lt_of_lt_of_le (by have := C1_const_pos; positivity) (le_max_left _ _)
  have hbound_Lphi : ∀ t : ℂ, 0 < t.re → ‖Lphi t‖ ≤ C_L * ‖t‖ := by
    intro t ht
    by_cases h1 : ‖t‖ ≤ r₀
    · exact le_trans (hsmall t ht h1)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg t))
    · by_cases h2 : R₀ ≤ ‖t‖
      · exact le_trans (hlarge t ht h2)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg t))
      · push_neg at h1 h2
        have htK : t ∈ K := ⟨ht.le, h1.le, h2.le⟩
        have hMK_t : ‖Lphi t‖ ≤ max M_K 0 := by
          have := hM_K t htK
          simp only [LphiExt, if_pos ht] at this
          exact le_trans this (le_max_left _ _)
        calc ‖Lphi t‖ ≤ max M_K 0 := hMK_t
          _ = (max M_K 0 / r₀) * r₀ := by field_simp [hr₀_pos.ne']
          _ ≤ (max M_K 0 / r₀) * ‖t‖ := mul_le_mul_of_nonneg_left h1.le (by positivity)
          _ ≤ C_L * ‖t‖ := mul_le_mul_of_nonneg_right
              (le_trans (le_max_right _ _) (le_max_right _ _)) (norm_nonneg t)
  have hbound_Lbdry : ∀ y : ℝ, 0 < y → ‖Lbdry y‖ ≤ C_L * y := by
    intro y hy
    have hlim_l : Tendsto (fun δ : ℝ => ‖Lphi ((δ : ℂ) + (y : ℂ) * I)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖Lbdry y‖) :=
      continuous_norm.continuousAt.tendsto.comp (tendsto_Lphi_to_Lbdry hy.ne')
    have hlim_r : Tendsto (fun δ : ℝ => C_L * ‖(δ : ℂ) + (y : ℂ) * I‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (C_L * y)) := by
      have h1 : ContinuousAt (fun δ : ℝ => C_L * ‖(δ : ℂ) + (y : ℂ) * I‖) 0 := by fun_prop
      have hval : C_L * ‖((0 : ℝ) : ℂ) + (y : ℂ) * I‖ = C_L * y := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
      have htend := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at htend
    refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hbound_Lphi _ (by simp [mem_Ioi.mp hδ])
  refine ⟨C_L, hC_L_pos, hbound_Lphi, hbound_Lbdry, fun y hy => ?_⟩
  have htheta_eq : theta y = (Lbdry y).im := by
    unfold Lbdry; rw [if_pos hy.le]; simp
  rw [htheta_eq]
  exact le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) (hbound_Lbdry y hy))

-- Cauchy-Stieltjes integral representation of Lphi(t0) for t0 > 0.
lemma integrableOn_stieltjes_kernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => (y ^ 2 + a)⁻¹) (Ioi (0 : ℝ)) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hc : ContinuousOn (fun y : ℝ => (y ^ 2 + a)⁻¹) (Icc 0 1) :=
      ContinuousOn.inv₀ (by fun_prop) fun y _ => by positivity
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hc2 : ContinuousOn (fun y : ℝ => (y ^ 2 + a)⁻¹) (Ioi 1) :=
      ContinuousOn.inv₀ (by fun_prop) fun y _ => by positivity
    refine hdom.mono' (hc2.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := lt_trans zero_lt_one hy
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
      show y ^ (-2 : ℝ) = (y ^ 2)⁻¹ by rw [Real.rpow_neg hy0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact inv_anti₀ (by positivity) (by linarith)

lemma integrableOn_stieltjes_theta {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => (a / (y ^ 2 + a)) * (theta y / y)) (Ioi (0 : ℝ)) volume := by
  obtain ⟨C_L, hCL_pos, _, _, htheta_le⟩ := Lphi_linear_bound
  have hdom : IntegrableOn (fun y : ℝ => (a * C_L) * (y ^ 2 + a)⁻¹) (Ioi (0 : ℝ)) volume :=
    (integrableOn_stieltjes_kernel ha).const_mul (a * C_L)
  have hcont : ContinuousOn (fun y : ℝ => (a / (y ^ 2 + a)) * (theta y / y)) (Ioi (0 : ℝ)) := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ => by positivity).mul ?_
    exact (continuousOn_theta.mono fun y hy => (mem_Ioi.mp hy).le).div continuousOn_id
      fun y hy => (mem_Ioi.mp hy).ne'
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hth_nn : 0 ≤ theta y := (theta_pos hy0).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : theta y / y ≤ C_L := (div_le_iff₀ hy0).mpr (htheta_le y hy0)
  calc (a / (y ^ 2 + a)) * (theta y / y) ≤ (a / (y ^ 2 + a)) * C_L :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (a * C_L) * (y ^ 2 + a)⁻¹ := by ring

private lemma Lphi_stieltjes_left_eval {t₀ R C_L : ℝ} (ht₀ : 0 < t₀) (hR_pos : 0 < R)
    (hCL_pos : 0 < C_L) (hbound_Lbdry : ∀ y : ℝ, 0 < y → ‖Lbdry y‖ ≤ C_L * y) :
    -I * ∫ y in (-R)..R,
        2 * (t₀ : ℂ) ^ 2 * Lbdry y / (((y : ℂ) * I) * (-((y ^ 2 + t₀ ^ 2 : ℝ) : ℂ))) =
      4 * I * ((∫ y in (0 : ℝ)..R, (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ) := by
  let limF : ℝ → ℂ := fun y =>
    2 * (t₀ : ℂ) ^ 2 * Lbdry y / (((y : ℂ) * I) * (-((y ^ 2 + t₀ ^ 2 : ℝ) : ℂ)))
  have hlimF_int_pos : IntegrableOn limF (Ioc 0 R) volume := by
    have hcont : ContinuousOn limF (Ioi 0) := by
      have hLb_c : ContinuousOn Lbdry (Ioi 0) := by
        have heq : EqOn Lbdry (fun y => -((Real.log ‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) + (theta y : ℂ) * I) (Ioi 0) :=
          fun y hy => by unfold Lbdry; rw [if_pos (mem_Ioi.mp hy).le]
        refine ContinuousOn.congr ?_ heq
        refine (ContinuousOn.neg (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.log ((continuousOn_phiZ.comp (by fun_prop) fun y _ => by simp).norm)
            fun y hy => (norm_pos_iff.mpr (phiZ_I_mul_ne_zero (mem_Ioi.mp hy).le)).ne'))).add
          ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_theta.mono fun y hy => (mem_Ioi.mp hy).le)).mul continuousOn_const)
      refine (continuousOn_const.mul hLb_c).div (by fun_prop) fun y hy =>
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hy).ne') Complex.I_ne_zero)
          (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))
    refine (integrableOn_const (C := 2 * C_L) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    simp only [limF, norm_div, norm_mul, norm_neg, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀,
      abs_of_pos hy0, abs_of_pos (by positivity : 0 < y ^ 2 + t₀ ^ 2)]
    calc 2 * t₀ ^ 2 * ‖Lbdry y‖ / (y * (y ^ 2 + t₀ ^ 2))
        ≤ 2 * t₀ ^ 2 * (C_L * y) / (y * t₀ ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hbound_Lbdry y hy0) (by positivity))
            (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith) hy0.le)
      _ = 2 * C_L := by field_simp [hy0.ne', ht₀.ne']
  have hlimF_neg : ∀ y : ℝ, y ≠ 0 → limF (-y) = starRingEnd ℂ (limF y) := fun y hy => by
    have hLb_conj : Lbdry (-y) = starRingEnd ℂ (Lbdry y) := by
      unfold Lbdry
      have hnorm : ‖phiZ (((-y : ℝ) : ℂ) * I)‖ = ‖phiZ ((y : ℂ) * I)‖ := by
        have hrew : ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((y : ℂ) * I) := by
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
        rw [hrew, phiZ_conj, Complex.norm_conj]
      rw [hnorm]
      rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
      · rw [if_pos (by linarith : 0 ≤ -y), if_neg (not_le.mpr hy_neg)]
        simp [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      · rw [if_neg (by linarith : ¬(0 ≤ -y)), if_pos hy_pos.le]
        simp [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp only [limF, hLb_conj, map_div₀, map_mul, map_neg, map_pow, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, neg_sq, Complex.ofReal_neg]
    ring
  have hlimF_ii_pos : IntervalIntegrable limF volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mpr hlimF_int_pos
  have hlimF_ii_neg : IntervalIntegrable limF volume (-R) 0 := by
    have h1 : IntervalIntegrable (fun y => starRingEnd ℂ (limF y)) volume 0 R :=
      ⟨Complex.conjCLE.integrable_comp_iff.mpr hlimF_ii_pos.1,
        Complex.conjCLE.integrable_comp_iff.mpr hlimF_ii_pos.2⟩
    have h2 : IntervalIntegrable (fun y => limF (-y)) volume 0 R := by
      refine IntervalIntegrable.congr_ae h1 ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy _
      exact (hlimF_neg y hy).symm
    have h3 : IntervalIntegrable (fun y => limF (-y)) volume (-(-R)) (-0) := by
      rw [neg_neg, neg_zero]
      exact h2.symm
    exact (IntervalIntegrable.iff_comp_neg (f := limF) (a := -R) (b := 0) enorm_ne_top).mpr h3
  change -I * ∫ y in (-R)..R, limF y = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hlimF_ii_neg hlimF_ii_pos]
  have hsub_neg : ∫ y in (-R)..0, limF y = ∫ y in (0 : ℝ)..R, limF (-y) := by
    have h := (intervalIntegral.integral_comp_neg (f := limF) (a := (0 : ℝ)) (b := R)).symm
    rwa [neg_zero] at h
  rw [hsub_neg]
  have hcongr_neg : ∫ y in (0 : ℝ)..R, limF (-y) = ∫ y in (0 : ℝ)..R, starRingEnd ℂ (limF y) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy _
    exact hlimF_neg y hy
  rw [hcongr_neg, ← intervalIntegral.integral_add (by
    exact ⟨Complex.conjCLE.integrable_comp_iff.mpr hlimF_ii_pos.1,
      Complex.conjCLE.integrable_comp_iff.mpr hlimF_ii_pos.2⟩) hlimF_ii_pos]
  rw [← intervalIntegral.integral_const_mul]
  have hpoint : ∀ y ∈ Ioc 0 R,
      -I * (starRingEnd ℂ (limF y) + limF y) =
      4 * I * (((t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hre_lim : (limF y).re = -2 * t₀ ^ 2 * theta y / (y * (y ^ 2 + t₀ ^ 2)) := by
      have hL : Lbdry y = -((Real.log ‖phiZ ((y : ℂ) * I)‖ : ℝ) : ℂ) + (theta y : ℂ) * I := by
        unfold Lbdry; rw [if_pos hy0.le]
      have hrew : limF y = (2 * (t₀ : ℂ) ^ 2 * Lbdry y * I) / ((y * (y ^ 2 + t₀ ^ 2) : ℝ) : ℂ) := by
        simp only [limF]
        have hne1 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
        have hne2 : ((y ^ 2 + t₀ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        push_cast; field_simp [hne1, hne2, Complex.I_ne_zero]
        rw [Complex.I_sq]; ring
      rw [hrew, Complex.div_ofReal_re, hL]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, sq]
      ring
    have hsum_conj : starRingEnd ℂ (limF y) + limF y = ((2 * (limF y).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    rw [hsum_conj, hre_lim]
    push_cast
    have hy_c : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    have hd_c : (y : ℂ) ^ 2 + (t₀ : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : y ^ 2 + t₀ ^ 2 ≠ 0)
    field_simp [hy_c, hd_c]; ring
  rw [intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_of_le hR_pos.le]
  rw [setIntegral_congr_fun measurableSet_Ioc hpoint, integral_const_mul]
  have hcast := Complex.ofRealCLM.integral_comp_comm
    (φ := fun a : ℝ => (t₀ ^ 2 / (a ^ 2 + t₀ ^ 2)) * (theta a / a))
    ((integrableOn_stieltjes_theta (sq_pos_of_pos ht₀)).mono_set (Set.Ioc_subset_Ioi_self (b := R)))
  exact congrArg (4 * I * ·) hcast

lemma Lphi_eq_cauchy_stieltjes {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Lphi (t₀ : ℂ) = ((2 / Real.pi : ℝ) : ℂ) *
      ((∫ y in Ioi (0 : ℝ), (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ) := by
  obtain ⟨C_L, hCL_pos, hbound_Lphi, hbound_Lbdry, _⟩ := Lphi_linear_bound
  let F : ℂ → ℂ := fun t => 2 * (t₀ : ℂ) ^ 2 * Lphi t / (t * (t + (t₀ : ℂ)))
  let g : ℂ → ℂ := fun t => F t / (t - (t₀ : ℂ))
  have hg_eq : ∀ t : ℂ, g t = 2 * (t₀ : ℂ) ^ 2 * Lphi t / (t * (t ^ 2 - (t₀ : ℂ) ^ 2)) := fun t => by
    simp only [g, F, div_div]; congr 1; ring
  have hF_diff : DifferentiableOn ℂ F {t : ℂ | 0 < t.re} := by
    refine (differentiableOn_const _ |>.mul differentiableOn_Lphi).div
      (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const _))) fun t ht => ?_
    refine mul_ne_zero (fun h => by rw [h] at ht; simp at ht) (fun h => ?_)
    have htre : 0 < t.re := ht
    have := congrArg Complex.re h; simp at this; linarith
  have hF_t₀ : F (t₀ : ℂ) = Lphi (t₀ : ℂ) := by
    simp only [F]
    have ht₀c : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
    field_simp [ht₀c]; ring
  have hdslope_diff : DifferentiableOn ℂ (dslope F (t₀ : ℂ)) {t : ℂ | 0 < t.re} :=
    differentiableOn_dslope_open (isOpen_lt continuous_const Complex.continuous_re) (by simp [ht₀]) hF_diff
  -- Rectangle identity for any R >= 2*t0 and 0 < delta <= t0/2.
  have hrect : ∀ R : ℝ, 2 * t₀ ≤ R → ∀ δ : ℝ, 0 < δ → δ ≤ t₀ / 2 →
      rectBdryInt g δ R (-R) R = 2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) := by
    intro R hR δ hδ hδ_le
    have hδR : δ < R := by linarith
    have hrect_sub : uIcc δ R ×ℂ uIcc (-R) R ⊆ {t : ℂ | 0 < t.re} := by
      intro z hz
      rw [Complex.mem_reProdIm, Set.uIcc_of_le hδR.le] at hz
      exact lt_of_lt_of_le hδ hz.1.1
    have hsplit : ∀ t : ℂ, t ≠ (t₀ : ℂ) → g t = dslope F (t₀ : ℂ) t + Lphi (t₀ : ℂ) * (t - (t₀ : ℂ))⁻¹ := by
      intro t hne
      rw [← hF_t₀, dslope_of_ne F hne, slope_def_field]
      simp only [g]; field_simp [sub_ne_zero.mpr hne]; ring
    have hne_bdry1 : ∀ x ∈ uIcc δ R, (x : ℂ) + ((-R : ℝ) : ℂ) * I ≠ (t₀ : ℂ) := fun x _ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne_bdry2 : ∀ x ∈ uIcc δ R, (x : ℂ) + (R : ℂ) * I ≠ (t₀ : ℂ) := fun x _ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne_bdry3 : ∀ y ∈ uIcc (-R) R, (R : ℂ) + (y : ℂ) * I ≠ (t₀ : ℂ) := fun y _ h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hne_bdry4 : ∀ y ∈ uIcc (-R) R, (δ : ℂ) + (y : ℂ) * I ≠ (t₀ : ℂ) := fun y _ h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hcongr : rectBdryInt g δ R (-R) R =
        rectBdryInt (fun t => dslope F (t₀ : ℂ) t + Lphi (t₀ : ℂ) * (t - (t₀ : ℂ))⁻¹) δ R (-R) R := by
      unfold rectBdryInt
      rw [intervalIntegral.integral_congr fun x hx => hsplit _ (hne_bdry1 x hx),
        intervalIntegral.integral_congr fun x hx => hsplit _ (hne_bdry2 x hx),
        intervalIntegral.integral_congr fun y hy => hsplit _ (hne_bdry3 y hy),
        intervalIntegral.integral_congr fun y hy => hsplit _ (hne_bdry4 y hy)]
    rw [hcongr]
    have hdc := hdslope_diff.continuousOn.mono hrect_sub
    have hinv_c1 : ContinuousOn (fun x : ℝ => Lphi (t₀ : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I - (t₀ : ℂ))⁻¹) (uIcc δ R) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx h0 => hne_bdry1 x hx (sub_eq_zero.mp h0))
    have hinv_c2 : ContinuousOn (fun x : ℝ => Lphi (t₀ : ℂ) * ((x : ℂ) + (R : ℂ) * I - (t₀ : ℂ))⁻¹) (uIcc δ R) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx h0 => hne_bdry2 x hx (sub_eq_zero.mp h0))
    have hinv_c3 : ContinuousOn (fun y : ℝ => Lphi (t₀ : ℂ) * ((R : ℂ) + (y : ℂ) * I - (t₀ : ℂ))⁻¹) (uIcc (-R) R) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy h0 => hne_bdry3 y hy (sub_eq_zero.mp h0))
    have hinv_c4 : ContinuousOn (fun y : ℝ => Lphi (t₀ : ℂ) * ((δ : ℂ) + (y : ℂ) * I - (t₀ : ℂ))⁻¹) (uIcc (-R) R) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun y hy h0 => hne_bdry4 y hy (sub_eq_zero.mp h0))
    have hRnn : -R ≤ R := by linarith
    have hd_i1 : IntervalIntegrable (fun x : ℝ => dslope F (t₀ : ℂ) ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume δ R :=
      (hdc.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simp [hRnn]⟩).intervalIntegrable
    have hd_i2 : IntervalIntegrable (fun x : ℝ => dslope F (t₀ : ℂ) ((x : ℂ) + (R : ℂ) * I)) volume δ R :=
      (hdc.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simp [hRnn]⟩).intervalIntegrable
    have hd_i3 : IntervalIntegrable (fun y : ℝ => dslope F (t₀ : ℂ) ((R : ℂ) + (y : ℂ) * I)) volume (-R) R :=
      (hdc.comp (by fun_prop) fun y hy => ⟨by simp [hδR.le], by simpa using hy⟩).intervalIntegrable
    have hd_i4 : IntervalIntegrable (fun y : ℝ => dslope F (t₀ : ℂ) ((δ : ℂ) + (y : ℂ) * I)) volume (-R) R :=
      (hdc.comp (by fun_prop) fun y hy => ⟨by simp [hδR.le], by simpa using hy⟩).intervalIntegrable
    rw [rectBdryInt_add (f := dslope F (t₀ : ℂ)) (g := fun t => Lphi (t₀ : ℂ) * (t - (t₀ : ℂ))⁻¹)
        hd_i1 hinv_c1.intervalIntegrable hd_i2 hinv_c2.intervalIntegrable
        hd_i3 hinv_c3.intervalIntegrable hd_i4 hinv_c4.intervalIntegrable,
      rectBdryInt_eq_zero_of_differentiableOn (hdslope_diff.mono hrect_sub), zero_add,
      rectBdryInt_const_mul, rectBdryInt_inv_sub (by simp; linarith) (by simp; linarith)
        (by simp; linarith) (by simp; linarith)]
    ring
  -- Outer edges bound: for R >= 2*t0 and 0 < delta <= t0/2, ‖g(t)‖ <= (8/3)*C_L*t0^2 / R^2 whenever ‖t‖ >= R.
  have hg_outer : ∀ R : ℝ, 2 * t₀ ≤ R → ∀ t : ℂ, 0 < t.re → R ≤ ‖t‖ →
      ‖g t‖ ≤ (8 / 3) * C_L * t₀ ^ 2 / R ^ 2 := by
    intro R hR t ht hnorm
    have hR_pos : 0 < R := by linarith
    have htn : 0 < ‖t‖ := lt_of_lt_of_le hR_pos hnorm
    have hden : (3 / 4) * R ^ 2 ≤ ‖t ^ 2 - (t₀ : ℂ) ^ 2‖ := by
      have h1 : ‖t ^ 2‖ - ‖(t₀ : ℂ) ^ 2‖ ≤ ‖t ^ 2 - (t₀ : ℂ) ^ 2‖ := norm_sub_norm_le _ _
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀] at h1
      nlinarith
    rw [hg_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_pow,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
    have hnum : 2 * t₀ ^ 2 * ‖Lphi t‖ ≤ 2 * t₀ ^ 2 * (C_L * ‖t‖) :=
      mul_le_mul_of_nonneg_left (hbound_Lphi t ht) (by positivity)
    have hden_pos : 0 < ‖t‖ * ((3 / 4) * R ^ 2) := by positivity
    calc 2 * t₀ ^ 2 * ‖Lphi t‖ / (‖t‖ * ‖t ^ 2 - (t₀ : ℂ) ^ 2‖)
        ≤ 2 * t₀ ^ 2 * (C_L * ‖t‖) / (‖t‖ * ((3 / 4) * R ^ 2)) :=
          div_le_div₀ (by positivity) hnum hden_pos (mul_le_mul_of_nonneg_left hden htn.le)
      _ = (8 / 3) * C_L * t₀ ^ 2 / R ^ 2 := by field_simp [htn.ne', hR_pos.ne']; ring
  -- For fixed R >= 2*t0, bound the difference between 2*pi*I*Lphi(t0) and the R-truncated theta integral by O(1/R)!
  have htrunc_bound : ∀ R : ℝ, 2 * t₀ ≤ R →
      ‖2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) -
        4 * I * ((∫ y in (0 : ℝ)..R, (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ)‖ ≤
      (32 / 3) * C_L * t₀ ^ 2 / R := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    -- For every 0 < delta <= t0/2, bound ‖2*pi*I*Lphi(t0) - (-I * int_{-R}^R g(delta + y*I))‖ <= (32/3)*C_L*t0^2/R.
    have houter_delta : ∀ δ : ℝ, 0 < δ → δ ≤ t₀ / 2 →
        ‖2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) -
          (-I * ∫ y in (-R)..R, g ((δ : ℂ) + (y : ℂ) * I))‖ ≤ (32 / 3) * C_L * t₀ ^ 2 / R := by
      intro δ hδ hδ_le
      have hδR : δ < R := by linarith
      have hrew : 2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) -
            (-I * ∫ y in (-R)..R, g ((δ : ℂ) + (y : ℂ) * I)) =
          (∫ x in δ..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x in δ..R, g ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)) := by
        rw [← hrect R hR δ hδ hδ_le]; unfold rectBdryInt; ring
      rw [hrew]
      have hbot : ‖∫ x in δ..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ (8 / 3) * C_L * t₀ ^ 2 / R := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := (8 / 3) * C_L * t₀ ^ 2 / R ^ 2)
          (a := δ) (b := R) (f := fun x : ℝ => g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) fun x hx => by
            rw [Set.uIoc_of_le hδR.le] at hx
            refine hg_outer R hR _ (by simp; linarith [hx.1]) ?_
            have := Complex.abs_im_le_norm ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero,
              abs_neg, abs_of_pos hR_pos] at this
            exact this
        calc ‖∫ x in δ..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖
            ≤ ((8 / 3) * C_L * t₀ ^ 2 / R ^ 2) * |R - δ| := h1
          _ ≤ ((8 / 3) * C_L * t₀ ^ 2 / R ^ 2) * R := by
              rw [abs_of_pos (sub_pos.mpr hδR)]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (8 / 3) * C_L * t₀ ^ 2 / R := by field_simp [hR_pos.ne']
      have htop : ‖∫ x in δ..R, g ((x : ℂ) + (R : ℂ) * I)‖ ≤ (8 / 3) * C_L * t₀ ^ 2 / R := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := (8 / 3) * C_L * t₀ ^ 2 / R ^ 2)
          (a := δ) (b := R) (f := fun x : ℝ => g ((x : ℂ) + (R : ℂ) * I)) fun x hx => by
            rw [Set.uIoc_of_le hδR.le] at hx
            refine hg_outer R hR _ (by simp; linarith [hx.1]) ?_
            have := Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * I)
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero,
              abs_of_pos hR_pos] at this
            exact this
        calc ‖∫ x in δ..R, g ((x : ℂ) + (R : ℂ) * I)‖
            ≤ ((8 / 3) * C_L * t₀ ^ 2 / R ^ 2) * |R - δ| := h1
          _ ≤ ((8 / 3) * C_L * t₀ ^ 2 / R ^ 2) * R := by
              rw [abs_of_pos (sub_pos.mpr hδR)]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (8 / 3) * C_L * t₀ ^ 2 / R := by field_simp [hR_pos.ne']
      have hright : ‖I * ∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)‖ ≤ (16 / 3) * C_L * t₀ ^ 2 / R := by
        rw [norm_mul, Complex.norm_I, one_mul]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := (8 / 3) * C_L * t₀ ^ 2 / R ^ 2)
          (a := -R) (b := R) (f := fun y : ℝ => g ((R : ℂ) + (y : ℂ) * I)) fun y _ => by
            refine hg_outer R hR _ (by simp [hR_pos]) ?_
            have := Complex.abs_re_le_norm ((R : ℂ) + (y : ℂ) * I)
            simpa [abs_of_pos hR_pos] using this
        calc ‖∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I)‖
            ≤ ((8 / 3) * C_L * t₀ ^ 2 / R ^ 2) * |R - (-R)| := h1
          _ = ((8 / 3) * C_L * t₀ ^ 2 / R ^ 2) * (2 * R) := by
              rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]
          _ = (16 / 3) * C_L * t₀ ^ 2 / R := by field_simp [hR_pos.ne']; ring
      calc ‖(∫ x in δ..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x in δ..R, g ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I))‖
          ≤ ‖(∫ x in δ..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x in δ..R, g ((x : ℂ) + (R : ℂ) * I))‖ +
            ‖I * (∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
        _ ≤ (‖∫ x in δ..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
              ‖∫ x in δ..R, g ((x : ℂ) + (R : ℂ) * I)‖) +
            ‖I * (∫ y in (-R)..R, g ((R : ℂ) + (y : ℂ) * I))‖ := by
            linarith [norm_sub_le (∫ x in δ..R, g ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
              (∫ x in δ..R, g ((x : ℂ) + (R : ℂ) * I))]
        _ ≤ (8 / 3) * C_L * t₀ ^ 2 / R + (8 / 3) * C_L * t₀ ^ 2 / R +
            (16 / 3) * C_L * t₀ ^ 2 / R := by linarith
        _ = (32 / 3) * C_L * t₀ ^ 2 / R := by ring
    -- Limit of left edge as delta -> 0+ via DCT with constant bound (8/3)*C_L!
    let limF : ℝ → ℂ := fun y =>
      2 * (t₀ : ℂ) ^ 2 * Lbdry y / (((y : ℂ) * I) * (-((y ^ 2 + t₀ ^ 2 : ℝ) : ℂ)))
    have hleft_lim : Tendsto (fun δ : ℝ => ∫ y in (-R)..R, g ((δ : ℂ) + (y : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in (-R)..R, limF y)) := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (8 / 3) * C_L) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [Ioo_mem_nhdsGT (half_pos ht₀)] with δ hδ
        have hc : ContinuousOn (fun y : ℝ => g ((δ : ℂ) + (y : ℂ) * I)) (Ioc (-R) R) := by
          have hg_c : ContinuousOn g {t : ℂ | 0 < t.re ∧ t ≠ (t₀ : ℂ)} := by
            refine ContinuousOn.div (hF_diff.continuousOn.mono fun t ht => ht.1)
              (continuousOn_id.sub continuousOn_const) fun t ht => sub_ne_zero.mpr ht.2
          refine hg_c.comp (by fun_prop) fun y _ => ⟨by simp [hδ.1], fun h => ?_⟩
          have := congrArg Complex.re h; simp at this; linarith [hδ.2]
        exact hc.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (half_pos ht₀)] with δ hδ
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
        set t : ℂ := (δ : ℂ) + (y : ℂ) * I
        have ht_re : 0 < t.re := by simp [t, hδ.1]
        have htn : 0 < ‖t‖ := norm_pos_iff.mpr (fun h => by rw [h] at ht_re; simp at ht_re)
        have hden : (3 / 4) * t₀ ^ 2 ≤ ‖t ^ 2 - (t₀ : ℂ) ^ 2‖ := by
          have hre_sq : (t ^ 2 - (t₀ : ℂ) ^ 2).re = δ ^ 2 - y ^ 2 - t₀ ^ 2 := by
            simp only [t, sq, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
              Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, add_zero, sub_zero, zero_add]
          have hle : (t ^ 2 - (t₀ : ℂ) ^ 2).re ≤ -((3 / 4) * t₀ ^ 2) := by
            rw [hre_sq]; nlinarith [hδ.1, hδ.2]
          calc (3 / 4) * t₀ ^ 2 ≤ -(t ^ 2 - (t₀ : ℂ) ^ 2).re := by linarith
            _ ≤ |(t ^ 2 - (t₀ : ℂ) ^ 2).re| := neg_le_abs _
            _ ≤ ‖t ^ 2 - (t₀ : ℂ) ^ 2‖ := Complex.abs_re_le_norm _
        rw [hg_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_pow,
          show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀]
        have hnum : 2 * t₀ ^ 2 * ‖Lphi t‖ ≤ 2 * t₀ ^ 2 * (C_L * ‖t‖) :=
          mul_le_mul_of_nonneg_left (hbound_Lphi t ht_re) (by positivity)
        calc 2 * t₀ ^ 2 * ‖Lphi t‖ / (‖t‖ * ‖t ^ 2 - (t₀ : ℂ) ^ 2‖)
            ≤ 2 * t₀ ^ 2 * (C_L * ‖t‖) / (‖t‖ * ((3 / 4) * t₀ ^ 2)) :=
              div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_left hden htn.le)
          _ = (8 / 3) * C_L := by field_simp [htn.ne', ht₀.ne']; ring
      · have hae_ne : ∀ᵐ y : ℝ ∂volume.restrict (Ioc (-R) R), y ≠ 0 := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy _
          exact hy
        filter_upwards [hae_ne] with y hy
        have h1 := tendsto_Lphi_to_Lbdry hy
        have hden_lim : Tendsto (fun δ : ℝ =>
            ((δ : ℂ) + (y : ℂ) * I) * (((δ : ℂ) + (y : ℂ) * I) ^ 2 - (t₀ : ℂ) ^ 2))
            (𝓝[>] (0 : ℝ)) (𝓝 (((y : ℂ) * I) * (-((y ^ 2 + t₀ ^ 2 : ℝ) : ℂ)))) := by
          have hc : ContinuousAt (fun δ : ℝ =>
              ((δ : ℂ) + (y : ℂ) * I) * (((δ : ℂ) + (y : ℂ) * I) ^ 2 - (t₀ : ℂ) ^ 2)) 0 := by fun_prop
          have hval : (((0 : ℝ) : ℂ) + (y : ℂ) * I) * ((((0 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2 - (t₀ : ℂ) ^ 2) =
              ((y : ℂ) * I) * (-((y ^ 2 + t₀ ^ 2 : ℝ) : ℂ)) := by
            push_cast; rw [show ((0 : ℂ) + (y : ℂ) * I) = (y : ℂ) * I by ring, mul_pow, Complex.I_sq]; ring
          have htend := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          rwa [hval] at htend
        have hden_ne : ((y : ℂ) * I) * (-((y ^ 2 + t₀ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero)
            (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))
        have hquot := ((tendsto_const_nhds (x := 2 * (t₀ : ℂ) ^ 2)).mul h1).div hden_lim hden_ne
        exact hquot.congr fun δ => (hg_eq _).symm
    -- Evaluate -I * int_{-R}^R limF y = 4 * I * int_0^R (t0^2/(y^2+t0^2)) * (theta y / y)!
    have hlimF_eval : -I * ∫ y in (-R)..R, limF y =
        4 * I * ((∫ y in (0 : ℝ)..R, (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ) :=
      Lphi_stieltjes_left_eval ht₀ hR_pos hCL_pos hbound_Lbdry
    -- Pass to the limit delta -> 0+ in houter_delta!
    have hnorm_lim : Tendsto (fun δ : ℝ =>
        ‖2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) - (-I * ∫ y in (-R)..R, g ((δ : ℂ) + (y : ℂ) * I))‖)
        (𝓝[>] (0 : ℝ))
        (𝓝 ‖2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) -
          4 * I * ((∫ y in (0 : ℝ)..R, (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ)‖) := by
      rw [← hlimF_eval]
      exact continuous_norm.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul hleft_lim))
    refine le_of_tendsto hnorm_lim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht₀)] with δ hδ
    exact houter_delta δ hδ.1 hδ.2.le
  -- Now let R -> infty!
  have hlim_int : Tendsto (fun R : ℝ =>
      ∫ y in (0 : ℝ)..R, (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y))
      atTop (𝓝 (∫ y in Ioi (0 : ℝ), (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_stieltjes_theta (sq_pos_of_pos ht₀)) tendsto_id
  have hlim_lhs : Tendsto (fun R : ℝ =>
      ‖2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) -
        4 * I * ((∫ y in (0 : ℝ)..R, (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ)‖)
      atTop
      (𝓝 ‖2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) -
        4 * I * ((∫ y in Ioi (0 : ℝ), (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ)‖) :=
    continuous_norm.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp hlim_int)))
  have hlim_rhs : Tendsto (fun R : ℝ => (32 / 3) * C_L * t₀ ^ 2 / R) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_id
  have hle0 : ‖2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) -
      4 * I * ((∫ y in Ioi (0 : ℝ), (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ)‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_atTop.mpr ⟨2 * t₀, fun R hR => htrunc_bound R hR⟩)
  have heq0 : 2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ) =
      4 * I * ((∫ y in Ioi (0 : ℝ), (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  calc Lphi (t₀ : ℂ) = (2 * (Real.pi : ℂ) * I * Lphi (t₀ : ℂ)) / (2 * (Real.pi : ℂ) * I) := by
        field_simp [hpi_ne, Complex.I_ne_zero]
    _ = (4 * I * ((∫ y in Ioi (0 : ℝ), (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ)) /
          (2 * (Real.pi : ℂ) * I) := by rw [heq0]
    _ = 2 / (Real.pi : ℂ) *
          ((∫ y in Ioi (0 : ℝ), (t₀ ^ 2 / (y ^ 2 + t₀ ^ 2)) * (theta y / y) : ℝ) : ℂ) := by
        field_simp [hpi_ne, Complex.I_ne_zero]; ring

-- =========================================================================
-- Part 3: Lemma 7(3) — Complete Bernstein Property of h(s) = -log L_V(s)
-- =========================================================================

noncomputable def hFunc (s : ℝ) : ℝ := -Real.log (laplaceV s)

lemma laplaceV_eq_phiZ_re {s : ℝ} (hs : 0 ≤ s) :
    laplaceV s = (phiZ ((Real.sqrt (2 * s) : ℝ) : ℂ)).re := by
  have h1 := phiZ_ofReal_eq_charFun (Real.sqrt_nonneg (2 * s))
  rw [charFun_muZ_eq_laplaceV, Real.sq_sqrt (by linarith), show 2 * s / 2 = s by ring] at h1
  rw [h1]; simp

lemma laplaceV_zero : laplaceV 0 = 1 := by
  rw [laplaceV_eq_phiZ_re le_rfl]; simp [phiZ_zero]

lemma continuousOn_laplaceV : ContinuousOn laplaceV (Ici 0) := by
  have h1 : ContinuousOn (fun s : ℝ => (phiZ ((Real.sqrt (2 * s) : ℝ) : ℂ)).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_phiZ.comp (by fun_prop) fun s _ => by simp [Real.sqrt_nonneg])
  exact h1.congr fun s hs => laplaceV_eq_phiZ_re hs

lemma tendsto_laplaceV_atTop : Tendsto laplaceV atTop (𝓝 0) := by
  have hbound : ∀ s : ℝ, 1 ≤ s → laplaceV s ≤
      (Real.sqrt (8 * Real.pi / 3) + C2_const) * Real.exp (-Real.sqrt (2 * s)) := by
    intro s hs
    set t : ℝ := Real.sqrt (2 * s)
    have ht_ge1 : 1 ≤ t := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have hphi : phiZ (t : ℂ) = (laplaceV s : ℂ) := by
      rw [phiZ_ofReal_eq_charFun ht_pos.le, charFun_muZ_eq_laplaceV,
        Real.sq_sqrt (by linarith), show 2 * s / 2 = s by ring]
    have hasy := norm_exp_mul_phiZ_sub_asymp_le (t := (t : ℂ)) (by simp [ht_pos.le])
      (Complex.ofReal_ne_zero.mpr ht_pos.ne')
    have htri := norm_le_insert (Complex.exp (t : ℂ) * phiZ (t : ℂ))
      (((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ)))
    have hnorm_lhs : ‖Complex.exp (t : ℂ) * phiZ (t : ℂ)‖ = Real.exp t * laplaceV s := by
      rw [hphi, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (Real.exp_pos _) (laplaceV_pos (by linarith)))]
    have hnorm_main : ‖((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        Real.sqrt (8 * Real.pi / 3) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        show ‖(t : ℂ) ^ (-(1 / 2 : ℂ))‖ = t ^ (-(1 / 2 : ℝ)) by
          simpa using Complex.norm_cpow_eq_rpow_re_of_pos ht_pos (-(1 / 2 : ℂ))]
      have hpow : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 (by norm_num)
      calc Real.sqrt (8 * Real.pi / 3) * t ^ (-(1 / 2 : ℝ))
          ≤ Real.sqrt (8 * Real.pi / 3) * 1 := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
        _ = Real.sqrt (8 * Real.pi / 3) := mul_one _
    have hnorm_err : C2_const / ‖(t : ℂ)‖ ^ (3 / 2 : ℝ) ≤ C2_const := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hpow : 1 ≤ t ^ (3 / 2 : ℝ) := Real.one_le_rpow ht_ge1 (by norm_num)
      exact div_le_self C2_const_pos.le hpow
    have hprod : Real.exp t * laplaceV s ≤ Real.sqrt (8 * Real.pi / 3) + C2_const := by
      have hsub : ‖Complex.exp (t : ℂ) * phiZ (t : ℂ)‖ -
          ‖((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
          C2_const / ‖(t : ℂ)‖ ^ (3 / 2 : ℝ) :=
        le_trans (norm_sub_norm_le _ _) hasy
      rw [hnorm_lhs] at hsub
      linarith
    calc laplaceV s = (Real.exp t * laplaceV s) * Real.exp (-t) := by
          rw [mul_assoc, mul_comm (laplaceV s), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, one_mul]
      _ ≤ (Real.sqrt (8 * Real.pi / 3) + C2_const) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
  refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun s hs => (laplaceV_pos hs).le⟩)
    (eventually_atTop.mpr ⟨1, hbound⟩) ?_
  have hsqrt : Tendsto (fun s : ℝ => Real.sqrt (2 * s)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (b ^ 2 / 2), fun s hs => by
      have h1 : b ^ 2 ≤ 2 * s := by
        have := le_trans (le_max_right 0 (b ^ 2 / 2)) hs; linarith
      calc b ≤ |b| := le_abs_self b
        _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
        _ ≤ Real.sqrt (2 * s) := Real.sqrt_le_sqrt h1⟩
  have hexp : Tendsto (fun s : ℝ => Real.exp (-Real.sqrt (2 * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt)
  simpa using tendsto_const_nhds.mul hexp

lemma hFunc_zero : hFunc 0 = 0 := by simp [hFunc, laplaceV_zero]

lemma continuousOn_hFunc : ContinuousOn hFunc (Ici 0) :=
  (continuousOn_laplaceV.log fun _ hs => (laplaceV_pos hs).ne').neg

lemma hFunc_eq_stieltjes {s : ℝ} (hs : 0 < s) :
    hFunc s = (4 / Real.pi) * ∫ y in Ioi (0 : ℝ), (s / (y ^ 2 + 2 * s)) * (theta y / y) := by
  set t₀ : ℝ := Real.sqrt (2 * s)
  have ht₀ : 0 < t₀ := Real.sqrt_pos.mpr (by linarith)
  have ht₀_sq : t₀ ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
  have h1 := congrArg Complex.re (Lphi_eq_cauchy_stieltjes ht₀)
  rw [Lphi_ofReal ht₀, ht₀_sq, show 2 * s / 2 = s by ring] at h1
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero] at h1
  rw [show hFunc s = -Real.log (laplaceV s) from rfl, h1]
  have h2 : ∫ y in Ioi (0 : ℝ), (2 * s / (y ^ 2 + 2 * s)) * (theta y / y) =
      2 * ∫ y in Ioi (0 : ℝ), (s / (y ^ 2 + 2 * s)) * (theta y / y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_; ring
  rw [h2]; ring

lemma hFunc_pos {s : ℝ} (hs : 0 < s) : 0 < hFunc s := by
  rw [hFunc_eq_stieltjes hs]
  refine mul_pos (by positivity) ?_
  let f : ℝ → ℝ := fun y => (s / (y ^ 2 + 2 * s)) * (theta y / y)
  have hf_cont : ContinuousOn f (Icc 1 2) := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ => by positivity).mul ?_
    exact (continuousOn_theta.mono fun y hy => by change 0 ≤ y; linarith [hy.1]).div continuousOn_id
      fun y hy => by linarith [hy.1]
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, ⟨le_rfl, one_le_two⟩⟩ hf_cont
  have hm_pos : 0 < f y₀ := by
    have hy0 : 0 < y₀ := by linarith [hy₀.1]
    exact mul_pos (div_pos hs (by positivity)) (div_pos (theta_pos hy0) hy0)
  have hint_all : IntegrableOn f (Ioi 0) volume := by
    have h : IntegrableOn (fun y : ℝ => (1 / 2) * ((2 * s / (y ^ 2 + 2 * s)) * (theta y / y))) (Ioi 0) volume :=
      (integrableOn_stieltjes_theta (a := 2 * s) (by positivity)).const_mul (1 / 2)
    exact h.congr_fun (fun y _ => by simp only [f]; ring) measurableSet_Ioi
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun y hy => by change 0 < y; linarith [hy.1]
  have hle : ∫ y in Icc (1 : ℝ) 2, f y ≤ ∫ y in Ioi (0 : ℝ), f y :=
    setIntegral_mono_set hint_all
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
        mul_nonneg (div_nonneg hs.le (by positivity)) (div_nonneg (theta_pos hy).le (mem_Ioi.mp hy).le))
      (Eventually.of_forall hsub)
  have hlow : f y₀ ≤ ∫ y in Icc (1 : ℝ) 2, f y := by
    have h1 : ∫ _ in Icc (1 : ℝ) 2, f y₀ ≤ ∫ y in Icc (1 : ℝ) 2, f y :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint_all.mono_set hsub) measurableSet_Icc fun y hy => hmin hy
    have h2 : ∫ _ in Icc (1 : ℝ) 2, f y₀ = f y₀ := by
      simp; ring
    linarith
  linarith

-- Explicit k-th derivative of hFunc' on (0, infty): hFuncDeriv k s = (d^{k+1}/ds^{k+1}) hFunc s.
noncomputable def hFuncDeriv (k : ℕ) (s : ℝ) : ℝ :=
  (4 / Real.pi) * ((-1 : ℝ) ^ k * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ k) *
    ∫ y in Ioi (0 : ℝ), (y / (y ^ 2 + 2 * s) ^ (k + 2)) * theta y

private lemma integrableOn_hFuncDeriv_integrand (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => (y / (y ^ 2 + a) ^ (k + 2)) * theta y) (Ioi (0 : ℝ)) volume := by
  obtain ⟨C_L, hCL_pos, _, _, htheta_le⟩ := Lphi_linear_bound
  have hdom : IntegrableOn (fun y : ℝ => (C_L / a ^ k) * (y ^ 2 + a)⁻¹) (Ioi (0 : ℝ)) volume :=
    (integrableOn_stieltjes_kernel ha).const_mul (C_L / a ^ k)
  have hcont : ContinuousOn (fun y : ℝ => (y / (y ^ 2 + a) ^ (k + 2)) * theta y) (Ioi (0 : ℝ)) :=
    (ContinuousOn.div continuousOn_id (by fun_prop) fun y _ => by positivity).mul
      (continuousOn_theta.mono fun y hy => (mem_Ioi.mp hy).le)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hden_pos : 0 < y ^ 2 + a := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hy0.le (by positivity)) (theta_pos hy0).le)]
  have h1 : y * theta y ≤ C_L * y ^ 2 := by
    have := mul_le_mul_of_nonneg_left (htheta_le y hy0) hy0.le; linarith
  have h2 : y ^ 2 ≤ y ^ 2 + a := by linarith
  have h3 : a ^ k * (y ^ 2 + a) ^ 2 ≤ (y ^ 2 + a) ^ (k + 2) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (by nlinarith) k) (by positivity)
  calc (y / (y ^ 2 + a) ^ (k + 2)) * theta y
      = (y * theta y) / (y ^ 2 + a) ^ (k + 2) := by ring
    _ ≤ (C_L * (y ^ 2 + a)) / (a ^ k * (y ^ 2 + a) ^ 2) :=
        div_le_div₀ (by positivity) (by nlinarith) (by positivity) h3
    _ = (C_L / a ^ k) * (y ^ 2 + a)⁻¹ := by field_simp [ha.ne', hden_pos.ne']

lemma hasDerivAt_hFunc {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt hFunc (hFuncDeriv 0 s₀) s₀ := by
  obtain ⟨C_L, hCL_pos, _, _, htheta_le⟩ := Lphi_linear_bound
  set ε : ℝ := s₀ / 2
  have hε : 0 < ε := half_pos hs₀
  let F : ℝ → ℝ → ℝ := fun s y => (s / (y ^ 2 + 2 * s)) * (theta y / y)
  let F' : ℝ → ℝ → ℝ := fun s y => (y / (y ^ 2 + 2 * s) ^ 2) * theta y
  have hball_pos : ∀ s ∈ Metric.ball s₀ ε, s₀ / 2 < s := fun s hs => by
    have := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    linarith [show ε = s₀ / 2 from rfl]
  have hdiff_int : HasDerivAt (fun s => ∫ y in Ioi (0 : ℝ), F s y)
      (∫ y in Ioi (0 : ℝ), F' s₀ y) s₀ := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := F) (F' := F') (x₀ := s₀) (ε := ε)
      (bound := fun y => C_L * (y ^ 2 + s₀)⁻¹)
      hε
      (by
        filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
        have hs_pos : 0 < s := by linarith [hball_pos s hs]
        have hcont : ContinuousOn (F s) (Ioi 0) :=
          (ContinuousOn.div continuousOn_const (by fun_prop) fun y _ => by positivity).mul
            ((continuousOn_theta.mono fun y hy => (mem_Ioi.mp hy).le).div continuousOn_id
              fun y hy => (mem_Ioi.mp hy).ne')
        exact hcont.aestronglyMeasurable measurableSet_Ioi)
      (by
        have h1 : IntegrableOn (fun y : ℝ => (1 / 2) * ((2 * s₀ / (y ^ 2 + 2 * s₀)) * (theta y / y))) (Ioi 0) volume :=
          (integrableOn_stieltjes_theta (a := 2 * s₀) (by positivity)).const_mul (1 / 2)
        exact h1.congr_fun (fun y _ => by simp only [F]; ring) measurableSet_Ioi)
      (by
        have hcont : ContinuousOn (F' s₀) (Ioi 0) :=
          (ContinuousOn.div continuousOn_id (by fun_prop) fun y _ => by positivity).mul
            (continuousOn_theta.mono fun y hy => (mem_Ioi.mp hy).le)
        exact hcont.aestronglyMeasurable measurableSet_Ioi)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy s hs
        have hy0 : 0 < y := mem_Ioi.mp hy
        have hs_gt : s₀ / 2 < s := hball_pos s hs
        have hs_pos : 0 < s := by linarith
        have hden_ge : y ^ 2 + s₀ ≤ y ^ 2 + 2 * s := by linarith
        have hden_pos : 0 < y ^ 2 + s₀ := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hy0.le (by positivity)) (theta_pos hy0).le)]
        have h1 : y * theta y ≤ C_L * y ^ 2 := by
          have := mul_le_mul_of_nonneg_left (htheta_le y hy0) hy0.le; linarith
        calc (y / (y ^ 2 + 2 * s) ^ 2) * theta y
            = (y * theta y) / (y ^ 2 + 2 * s) ^ 2 := by ring
          _ ≤ (C_L * (y ^ 2 + s₀)) / (y ^ 2 + s₀) ^ 2 :=
              div_le_div₀ (by positivity) (by nlinarith) (by positivity)
                (pow_le_pow_left₀ hden_pos.le hden_ge 2)
          _ = C_L * (y ^ 2 + s₀)⁻¹ := by field_simp [hden_pos.ne'])
      ((integrableOn_stieltjes_kernel hs₀).const_mul C_L)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy s hs
        have hy0 : 0 < y := mem_Ioi.mp hy
        have hs_pos : 0 < s := by linarith [hball_pos s hs]
        have hden_ne : y ^ 2 + 2 * s ≠ 0 := by positivity
        have hd_den : HasDerivAt (fun t : ℝ => y ^ 2 + 2 * t) 2 s := by
          simpa using ((hasDerivAt_id s).const_mul 2).const_add (y ^ 2)
        have hd_q := (hasDerivAt_id s).div hd_den hden_ne
        convert hd_q.mul_const (theta y / y) using 1
        simp only [F', id_eq]; field_simp [hy0.ne', hden_ne]; ring)
    exact h.2
  have hev : hFunc =ᶠ[𝓝 s₀] (fun s => (4 / Real.pi) * ∫ y in Ioi (0 : ℝ), F s y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs₀] with s hs
    exact hFunc_eq_stieltjes hs
  have hmul := hdiff_int.const_mul (4 / Real.pi)
  have hval : (4 / Real.pi) * ∫ y in Ioi (0 : ℝ), F' s₀ y = hFuncDeriv 0 s₀ := by
    simp only [hFuncDeriv, F', pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, mul_one]
  rw [hval] at hmul
  exact hmul.congr_of_eventuallyEq hev

lemma hasDerivAt_hFuncDeriv (k : ℕ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (hFuncDeriv k) (hFuncDeriv (k + 1) s₀) s₀ := by
  obtain ⟨C_L, hCL_pos, _, _, htheta_le⟩ := Lphi_linear_bound
  set ε : ℝ := s₀ / 2
  have hε : 0 < ε := half_pos hs₀
  let F : ℝ → ℝ → ℝ := fun s y => (y / (y ^ 2 + 2 * s) ^ (k + 2)) * theta y
  let F' : ℝ → ℝ → ℝ := fun s y => -(2 * ((k + 2 : ℕ) : ℝ)) * (y / (y ^ 2 + 2 * s) ^ (k + 3)) * theta y
  have hball_pos : ∀ s ∈ Metric.ball s₀ ε, s₀ / 2 < s := fun s hs => by
    have := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    linarith [show ε = s₀ / 2 from rfl]
  have hdiff_int : HasDerivAt (fun s => ∫ y in Ioi (0 : ℝ), F s y)
      (∫ y in Ioi (0 : ℝ), F' s₀ y) s₀ := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := F) (F' := F') (x₀ := s₀) (ε := ε)
      (bound := fun y => (2 * ((k + 2 : ℕ) : ℝ) * C_L / s₀ ^ (k + 1)) * (y ^ 2 + s₀)⁻¹)
      hε
      (by
        filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
        have hs_pos : 0 < s := by linarith [hball_pos s hs]
        have hcont : ContinuousOn (F s) (Ioi 0) :=
          (ContinuousOn.div continuousOn_id (by fun_prop) fun y _ => by positivity).mul
            (continuousOn_theta.mono fun y hy => (mem_Ioi.mp hy).le)
        exact hcont.aestronglyMeasurable measurableSet_Ioi)
      (integrableOn_hFuncDeriv_integrand k (by positivity))
      (by
        have hcont : ContinuousOn (F' s₀) (Ioi 0) :=
          (continuousOn_const.mul (ContinuousOn.div continuousOn_id (by fun_prop) fun y _ => by positivity)).mul
            (continuousOn_theta.mono fun y hy => (mem_Ioi.mp hy).le)
        exact hcont.aestronglyMeasurable measurableSet_Ioi)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy s hs
        have hy0 : 0 < y := mem_Ioi.mp hy
        have hs_gt : s₀ / 2 < s := hball_pos s hs
        have hs_pos : 0 < s := by linarith
        have hden_ge : y ^ 2 + s₀ ≤ y ^ 2 + 2 * s := by linarith
        have hden_pos : 0 < y ^ 2 + s₀ := by positivity
        have h2k_pos : 0 < 2 * ((k + 2 : ℕ) : ℝ) := by positivity
        simp only [F', Real.norm_eq_abs]
        rw [show -(2 * ((k + 2 : ℕ) : ℝ)) * (y / (y ^ 2 + 2 * s) ^ (k + 3)) * theta y =
              -((2 * ((k + 2 : ℕ) : ℝ)) * ((y * theta y) / (y ^ 2 + 2 * s) ^ (k + 3))) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg h2k_pos.le (div_nonneg (mul_nonneg hy0.le (theta_pos hy0).le) (by positivity)))]
        have h1 : y * theta y ≤ C_L * (y ^ 2 + s₀) := by
          have := mul_le_mul_of_nonneg_left (htheta_le y hy0) hy0.le; nlinarith
        have hpow_le : s₀ ^ (k + 1) * (y ^ 2 + s₀) ^ 2 ≤ (y ^ 2 + 2 * s) ^ (k + 3) := by
          calc s₀ ^ (k + 1) * (y ^ 2 + s₀) ^ 2
              ≤ (y ^ 2 + s₀) ^ (k + 1) * (y ^ 2 + s₀) ^ 2 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₀.le (by nlinarith) (k + 1)) (by positivity)
            _ = (y ^ 2 + s₀) ^ (k + 3) := by rw [← pow_add]
            _ ≤ (y ^ 2 + 2 * s) ^ (k + 3) := pow_le_pow_left₀ hden_pos.le hden_ge (k + 3)
        calc 2 * ((k + 2 : ℕ) : ℝ) * (y * theta y / (y ^ 2 + 2 * s) ^ (k + 3))
            ≤ 2 * ((k + 2 : ℕ) : ℝ) * (C_L * (y ^ 2 + s₀) / (s₀ ^ (k + 1) * (y ^ 2 + s₀) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) h1 (by positivity) hpow_le) h2k_pos.le
          _ = (2 * ((k + 2 : ℕ) : ℝ) * C_L / s₀ ^ (k + 1)) * (y ^ 2 + s₀)⁻¹ := by
              field_simp [hs₀.ne', hden_pos.ne'])
      ((integrableOn_stieltjes_kernel hs₀).const_mul _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy s hs
        have hs_pos : 0 < s := by linarith [hball_pos s hs]
        have hden_ne : y ^ 2 + 2 * s ≠ 0 := by positivity
        have hd_den : HasDerivAt (fun t : ℝ => y ^ 2 + 2 * t) 2 s := by
          simpa using ((hasDerivAt_id s).const_mul 2).const_add (y ^ 2)
        have hd_pow : HasDerivAt (fun t : ℝ => (y ^ 2 + 2 * t) ^ (k + 2))
            (((k + 2 : ℕ) : ℝ) * (y ^ 2 + 2 * s) ^ (k + 1) * 2) s :=
          hd_den.pow (k + 2)
        have hd_div := (hasDerivAt_const s y).div hd_pow (pow_ne_zero (k + 2) hden_ne)
        convert hd_div.mul_const (theta y) using 1
        simp only [F']
        have hpow_split : ((y ^ 2 + 2 * s) ^ (k + 2)) ^ 2 =
            (y ^ 2 + 2 * s) ^ (k + 1) * (y ^ 2 + 2 * s) ^ (k + 3) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hpow_split]
        have hne1 : (y ^ 2 + 2 * s) ^ (k + 1) ≠ 0 := pow_ne_zero _ hden_ne
        have hne2 : (y ^ 2 + 2 * s) ^ (k + 3) ≠ 0 := pow_ne_zero _ hden_ne
        field_simp [hne1, hne2]; ring)
    exact h.2
  have hmul := hdiff_int.const_mul ((4 / Real.pi) * ((-1 : ℝ) ^ k * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ k))
  convert hmul using 1
  simp only [hFuncDeriv, F']
  have hpull : ∫ y in Ioi (0 : ℝ), -(2 * ((k + 2 : ℕ) : ℝ)) * (y / (y ^ 2 + 2 * s₀) ^ (k + 3)) * theta y =
      -(2 * ((k + 2 : ℕ) : ℝ)) * ∫ y in Ioi (0 : ℝ), (y / (y ^ 2 + 2 * s₀) ^ (k + 3)) * theta y := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by ring
  rw [hpull, show k + 1 + 2 = k + 3 by omega, pow_succ, pow_succ,
    show k + 1 + 1 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  push_cast; ring

lemma contDiffOn_hFuncDeriv (k : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (hFuncDeriv k) (Ioi 0) := by
  have hnat : ∀ n : ℕ, ∀ m : ℕ, ContDiffOn ℝ n (hFuncDeriv m) (Ioi 0) := by
    intro n
    induction n with
    | zero =>
      intro m
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact fun s hs => (hasDerivAt_hFuncDeriv m hs).continuousAt.continuousWithinAt
    | succ n ih =>
      intro m
      simp only [Nat.cast_add, Nat.cast_one]
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun s hs => (hasDerivAt_hFuncDeriv m hs).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact (ih (m + 1)).congr fun s hs => (hasDerivAt_hFuncDeriv m hs).deriv
  exact contDiffOn_infty.mpr fun n => hnat n k

lemma contDiffOn_hFunc : ContDiffOn ℝ (⊤ : ℕ∞) hFunc (Ioi 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun s hs => (hasDerivAt_hFunc hs).differentiableAt.differentiableWithinAt, ?_⟩
  exact (contDiffOn_hFuncDeriv 0).congr fun s hs => (hasDerivAt_hFunc hs).deriv

lemma iteratedDeriv_deriv_hFunc (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (deriv hFunc) s = hFuncDeriv k s := by
  induction k generalizing s with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (hasDerivAt_hFunc hs).deriv
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (deriv hFunc) =ᶠ[𝓝 s] hFuncDeriv k := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      exact ih ht
    rw [hev.deriv_eq]
    exact (hasDerivAt_hFuncDeriv k hs).deriv

lemma completelyMonotone_deriv_hFunc : CompletelyMonotone (deriv hFunc) := by
  refine ⟨(contDiffOn_hFuncDeriv 0).congr fun s hs => (hasDerivAt_hFunc hs).deriv, ?_⟩
  intro k s hs
  rw [iteratedDeriv_deriv_hFunc k hs]
  unfold hFuncDeriv
  have hsign : (-1 : ℝ) ^ k * ((4 / Real.pi) * ((-1 : ℝ) ^ k * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ k)) =
      (4 / Real.pi) * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ k := by
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ k * ((4 / Real.pi) * ((-1 : ℝ) ^ k * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ k))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((4 / Real.pi) * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ k) := by ring
      _ = (4 / Real.pi) * ((k + 1).factorial : ℝ) * (2 : ℝ) ^ k := by rw [hsq, one_mul]
  rw [← mul_assoc, hsign]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun y hy => ?_)
  have hy0 : 0 < y := mem_Ioi.mp hy
  exact mul_nonneg (div_nonneg hy0.le (by positivity)) (theta_pos hy0).le

lemma completelyMonotone_exp_neg_mul_hFunc {α : ℝ} (hα : 0 < α) :
    CompletelyMonotone (fun s => Real.exp (-(α * hFunc s))) := by
  have hcm_d : CompletelyMonotone (deriv (fun s => α * hFunc s)) := by
    have heq : EqOn (deriv (fun s => α * hFunc s)) (fun s => α * deriv hFunc s) (Ioi 0) := by
      intro s hs
      exact deriv_const_mul α (hasDerivAt_hFunc hs).differentiableAt
    have hbase := completelyMonotone_deriv_hFunc.const_mul hα.le
    refine ⟨hbase.1.congr heq, fun n s hs => ?_⟩
    have hev : deriv (fun t => α * hFunc t) =ᶠ[𝓝 s] (fun t => α * deriv hFunc t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      exact heq ht
    rw [hev.iteratedDeriv_eq n]
    exact hbase.2 n s hs
  exact completelyMonotone_exp_neg.comp_bernstein
    (contDiffOn_const.mul contDiffOn_hFunc)
    (fun s hs => mul_pos hα (hFunc_pos hs))
    hcm_d

end FrontierRL.TsallisFTPL344

end Stage4A_Lemma7

-- =============================================================================
-- Stage 4B: Fractional Powers, Infinite Divisibility, Uniqueness, and Public Certification Targets
-- =============================================================================
section Stage4B_MainCert

open scoped Topology ENNReal BigOperators Real
open Complex MeasureTheory Filter Set

namespace FrontierRL.TsallisFTPL344

-- =========================================================================
-- Section 1: Fractional Powers psiAlpha(alpha, s) = exp(-alpha * h(s))
-- =========================================================================

noncomputable def psiAlpha (α s : ℝ) : ℝ :=
  Real.exp (-(α * hFunc s))

lemma psiAlpha_eq_rpow {α s : ℝ} (hs : 0 ≤ s) :
    psiAlpha α s = (laplaceV s) ^ α := by
  unfold psiAlpha hFunc
  rw [Real.rpow_def_of_pos (laplaceV_pos hs)]
  congr 1; ring

lemma psiAlpha_pos (α s : ℝ) : 0 < psiAlpha α s :=
  Real.exp_pos _

lemma psiAlpha_le_one {α s : ℝ} (hα : 0 < α) (hs : 0 ≤ s) :
    psiAlpha α s ≤ 1 := by
  unfold psiAlpha
  rw [Real.exp_le_one_iff]
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [hFunc_zero]
  · linarith [mul_pos hα (hFunc_pos hpos)]

lemma psiAlpha_zero (α : ℝ) : psiAlpha α 0 = 1 := by
  simp [psiAlpha, hFunc_zero]

lemma continuousOn_psiAlpha (α : ℝ) : ContinuousOn (psiAlpha α) (Ici 0) :=
  Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul continuousOn_hFunc).neg)

lemma tendsto_psiAlpha_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (psiAlpha α) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => (laplaceV s) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
    (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp tendsto_laplaceV_atTop
  rw [Real.zero_rpow hα.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact (psiAlpha_eq_rpow hs).symm

-- Global exponential decay of laplaceV(s) for s >= 1.
lemma laplaceV_le_exp_neg_sqrt {s : ℝ} (hs : 1 ≤ s) :
    laplaceV s ≤ (Real.sqrt (8 * Real.pi / 3) + C2_const) * Real.exp (-Real.sqrt (2 * s)) := by
  set t : ℝ := Real.sqrt (2 * s)
  have ht_ge1 : 1 ≤ t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hphi : phiZ (t : ℂ) = (laplaceV s : ℂ) := by
    rw [phiZ_ofReal_eq_charFun ht_pos.le, charFun_muZ_eq_laplaceV,
      Real.sq_sqrt (by linarith), show 2 * s / 2 = s by ring]
  have hasy := norm_exp_mul_phiZ_sub_asymp_le (t := (t : ℂ)) (by simp [ht_pos.le])
    (Complex.ofReal_ne_zero.mpr ht_pos.ne')
  have hnorm_lhs : ‖Complex.exp (t : ℂ) * phiZ (t : ℂ)‖ = Real.exp t * laplaceV s := by
    rw [hphi, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) (laplaceV_pos (by linarith)))]
  have hnorm_main : ‖((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
      Real.sqrt (8 * Real.pi / 3) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      show ‖(t : ℂ) ^ (-(1 / 2 : ℂ))‖ = t ^ (-(1 / 2 : ℝ)) by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos ht_pos (-(1 / 2 : ℂ))]
    have hpow : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 (by norm_num)
    calc Real.sqrt (8 * Real.pi / 3) * t ^ (-(1 / 2 : ℝ))
        ≤ Real.sqrt (8 * Real.pi / 3) * 1 := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
      _ = Real.sqrt (8 * Real.pi / 3) := mul_one _
  have hnorm_err : C2_const / ‖(t : ℂ)‖ ^ (3 / 2 : ℝ) ≤ C2_const := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact div_le_self C2_const_pos.le (Real.one_le_rpow ht_ge1 (by norm_num))
  have hprod : Real.exp t * laplaceV s ≤ Real.sqrt (8 * Real.pi / 3) + C2_const := by
    have hsub := le_trans (norm_sub_norm_le (Complex.exp (t : ℂ) * phiZ (t : ℂ))
      (((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * (t : ℂ) ^ (-(1 / 2 : ℂ)))) hasy
    rw [hnorm_lhs] at hsub
    linarith
  calc laplaceV s = (Real.exp t * laplaceV s) * Real.exp (-t) := by
        rw [mul_assoc, mul_comm (laplaceV s), ← mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
    _ ≤ (Real.sqrt (8 * Real.pi / 3) + C2_const) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

lemma psiAlpha_sq_half_exp_decay {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, psiAlpha α (t ^ 2 / 2) ≤ C * Real.exp (-(α * |t|)) := by
  set C₀ : ℝ := Real.sqrt (8 * Real.pi / 3) + C2_const
  have hC₀_pos : 0 < C₀ := add_pos (Real.sqrt_pos.mpr (by positivity)) C2_const_pos
  set C : ℝ := max (C₀ ^ α) (Real.exp (2 * α))
  refine ⟨C, lt_of_lt_of_le (Real.rpow_pos_of_pos hC₀_pos α) (le_max_left _ _), fun t => ?_⟩
  by_cases ht : 2 ≤ |t|
  · have hs1 : 1 ≤ t ^ 2 / 2 := by
      have : 4 ≤ |t| ^ 2 := by nlinarith
      rw [sq_abs] at this; linarith
    have hlap := laplaceV_le_exp_neg_sqrt hs1
    have hsq : Real.sqrt (2 * (t ^ 2 / 2)) = |t| := by
      rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rw [hsq] at hlap
    rw [psiAlpha_eq_rpow (by positivity)]
    have hrpow : (laplaceV (t ^ 2 / 2)) ^ α ≤ (C₀ * Real.exp (-|t|)) ^ α :=
      Real.rpow_le_rpow (laplaceV_pos (by positivity)).le hlap hα.le
    rw [Real.mul_rpow hC₀_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
    have hrew : -|t| * α = -(α * |t|) := by ring
    rw [hrew] at hrpow
    exact le_trans hrpow (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push_neg at ht
    have hle1 : psiAlpha α (t ^ 2 / 2) ≤ 1 := psiAlpha_le_one hα (by positivity)
    have h1 : (1 : ℝ) ≤ Real.exp (2 * α) * Real.exp (-(α * |t|)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    exact le_trans hle1 (le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-(c * |t|))) volume := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Ioi (0 : ℝ)) volume := by
    have := integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
    exact this.congr_fun (fun t _ => by congr 1; ring) measurableSet_Ioi
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-(c * |t|))) (Ioi (0 : ℝ)) volume :=
    h1.congr_fun (fun t ht => by rw [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-(c * |t|))) (Iic (0 : ℝ)) volume := by
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (c * t)) (Iic (0 : ℝ)) volume :=
      integrableOn_exp_mul_Iic hc (0 : ℝ)
    exact h2.congr_fun (fun t ht => by rw [abs_of_nonpos (mem_Iic.mp ht)]; congr 1; ring) measurableSet_Iic
  have huniv : (Iic (0 : ℝ) ∪ Ioi (0 : ℝ)) = univ := Iic_union_Ioi
  rw [← integrableOn_univ, ← huniv]
  exact hneg.union hpos

lemma integrable_abs_pow_mul_psiAlpha {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * psiAlpha α (t ^ 2 / 2)) volume := by
  obtain ⟨C, hC_pos, hdec⟩ := psiAlpha_sq_half_exp_decay hα
  set K : ℝ := C * (2 / α) ^ k * (k.factorial : ℝ)
  have hdom : Integrable (fun t : ℝ => K * Real.exp (-((α / 2) * |t|))) volume :=
    (integrable_exp_neg_mul_abs (half_pos hα)).const_mul K
  have hcont : Continuous (fun t : ℝ => |t| ^ k * psiAlpha α (t ^ 2 / 2)) :=
    (continuous_abs.pow k).mul
      (continuousOn_psiAlpha α |>.comp_continuous (by fun_prop) fun t => mem_Ici.mpr (by positivity))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k) (psiAlpha_pos _ _).le)]
  have hfac : ((α / 2) * |t|) ^ k / (k.factorial : ℝ) ≤ Real.exp ((α / 2) * |t|) :=
    Real.pow_div_factorial_le_exp ((α / 2) * |t|) (by positivity) k
  have hpow : |t| ^ k ≤ (2 / α) ^ k * (k.factorial : ℝ) * Real.exp ((α / 2) * |t|) := by
    have h1 : ((α / 2) * |t|) ^ k ≤ (k.factorial : ℝ) * Real.exp ((α / 2) * |t|) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))).mp hfac
      linarith
    rw [mul_pow] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 / α) ^ k)
    have hcancel : (2 / α) ^ k * ((α / 2) ^ k * |t| ^ k) = |t| ^ k := by
      rw [← mul_assoc, ← mul_pow, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], one_pow, one_mul]
    rw [hcancel] at hmul
    linarith
  calc |t| ^ k * psiAlpha α (t ^ 2 / 2)
      ≤ |t| ^ k * (C * Real.exp (-(α * |t|))) :=
        mul_le_mul_of_nonneg_left (hdec t) (pow_nonneg (abs_nonneg t) k)
    _ ≤ ((2 / α) ^ k * (k.factorial : ℝ) * Real.exp ((α / 2) * |t|)) * (C * Real.exp (-(α * |t|))) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = K * (Real.exp ((α / 2) * |t|) * Real.exp (-(α * |t|))) := by simp only [K]; ring
    _ = K * Real.exp (-((α / 2) * |t|)) := by rw [← Real.exp_add]; congr 2; ring

-- Existence of positive mixing measure nu_alpha for every alpha > 0 via Bernstein's theorem!
lemma exists_mixing_alpha {α : ℝ} (hα : 0 < α) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧
      ∀ s : ℝ, 0 ≤ s → psiAlpha α s = ∫ v, Real.exp (-s * v) ∂ν :=
  bernstein_theorem_pos (completelyMonotone_exp_neg_mul_hFunc hα)
    (continuousOn_psiAlpha α) (psiAlpha_zero α) (tendsto_psiAlpha_atTop hα)

-- =========================================================================
-- Section 2: General Normal Variance Mixture Construction for Any (alpha, nu)
-- =========================================================================

noncomputable def gaussMixDensity (ν : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ v, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) ∂ν

noncomputable def gaussMixMeasure (ν : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (gaussMixDensity ν x))

-- Cosine-Gaussian identity: int_R cos(t*x) * exp(-t^2*v/2) dt = sqrt(2*pi/v) * exp(-x^2/(2*v)).
private lemma integral_cos_mul_exp_neg_sq {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ∫ t : ℝ, Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v) =
      Real.sqrt (2 * Real.pi / v) * Real.exp (-(x ^ 2) / (2 * v)) := by
  have hv_inv : 0 < v⁻¹ := inv_pos.mpr hv
  have hcf := gaussian_charFun_integral hv_inv x
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v⁻¹) := Real.sqrt_pos.mpr (by positivity)
  have hmul : ∫ t : ℝ, Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) *
        ((Real.exp (-(t ^ 2 / 2) * v) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi / v) * Real.exp (-(x ^ 2) / (2 * v)) : ℝ) : ℂ) := by
    have h1 := congrArg (fun z : ℂ => ((Real.sqrt (2 * Real.pi * v⁻¹) : ℝ) : ℂ) * z) hcf
    dsimp only at h1
    rw [← integral_const_mul] at h1
    have hre1 : (fun t : ℝ => ((Real.sqrt (2 * Real.pi * v⁻¹) : ℝ) : ℂ) *
        (Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) *
          (((Real.sqrt (2 * Real.pi * v⁻¹))⁻¹ * Real.exp (-(t ^ 2) / (2 * v⁻¹)) : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) *
          ((Real.exp (-(t ^ 2 / 2) * v) : ℝ) : ℂ) := by
      ext t
      have hsq : -(t ^ 2) / (2 * v⁻¹) = -(t ^ 2 / 2) * v := by field_simp [hv.ne']
      rw [hsq, Complex.ofReal_mul, Complex.ofReal_inv]
      have hne : ((Real.sqrt (2 * Real.pi * v⁻¹) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      calc ((Real.sqrt (2 * Real.pi * v⁻¹) : ℝ) : ℂ) *
            (Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) *
              (((Real.sqrt (2 * Real.pi * v⁻¹)) : ℂ)⁻¹ * (Real.exp (-(t ^ 2 / 2) * v) : ℂ)))
          = (((Real.sqrt (2 * Real.pi * v⁻¹) : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi * v⁻¹) : ℝ) : ℂ)⁻¹) *
              (Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) * (Real.exp (-(t ^ 2 / 2) * v) : ℂ)) := by ring
        _ = Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) * (Real.exp (-(t ^ 2 / 2) * v) : ℂ) := by
              rw [mul_inv_cancel₀ hne, one_mul]
    rw [hre1] at h1
    rw [h1, ← Complex.ofReal_mul]
    congr 1
    rw [div_eq_mul_inv (2 * Real.pi) v]
    congr 2; field_simp [hv.ne']
  have hint_c : Integrable (fun t : ℝ => Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) *
      ((Real.exp (-(t ^ 2 / 2) * v) : ℝ) : ℂ)) volume := by
    have hdom : Integrable (fun t : ℝ => Real.exp (-(v / 2) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [norm_mul, show (x : ℂ) * (t : ℂ) * Complex.I = ((x * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have : -(t ^ 2 / 2) * v = -(v / 2) * t ^ 2 := by ring
    rw [this]
  have hre := congrArg Complex.re hmul
  rw [show (∫ t : ℝ, Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) *
        ((Real.exp (-(t ^ 2 / 2) * v) : ℝ) : ℂ)).re =
      Complex.reCLM (∫ t : ℝ, Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) *
        ((Real.exp (-(t ^ 2 / 2) * v) : ℝ) : ℂ)) from rfl,
    ← Complex.reCLM.integral_comp_comm hint_c, Complex.ofReal_re] at hre
  rw [← hre]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [Complex.reCLM_apply,
    show (x : ℂ) * (t : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, mul_one, add_zero, sub_zero]

lemma integrable_inv_sqrt_of_mixing {α : ℝ} (hα : 0 < α) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Iic 0) = 0)
    (hν_lap : ∀ s : ℝ, 0 ≤ s → psiAlpha α s = ∫ v, Real.exp (-s * v) ∂ν) :
    Integrable (fun v : ℝ => (Real.sqrt (2 * Real.pi * v))⁻¹) ν := by
  have hν_ae : ∀ᵐ v ∂ν, 0 < v := by rw [ae_iff]; simpa [not_lt] using hν_supp
  have hmeas2 : Measurable (Function.uncurry fun t v : ℝ =>
      ENNReal.ofReal (Real.exp (-(t ^ 2 / 2) * v))) :=
    (Real.continuous_exp.measurable.comp
      (((measurable_fst.pow_const 2).div_const 2).neg.mul measurable_snd)).ennreal_ofReal
  have hton := lintegral_lintegral_swap (μ := volume) (ν := ν) hmeas2.aemeasurable
  have hlhs : ∫⁻ t : ℝ, ∫⁻ v, ENNReal.ofReal (Real.exp (-(t ^ 2 / 2) * v)) ∂ν < ⊤ := by
    have hinner : ∀ t : ℝ, ∫⁻ v, ENNReal.ofReal (Real.exp (-(t ^ 2 / 2) * v)) ∂ν =
        ENNReal.ofReal (psiAlpha α (t ^ 2 / 2)) := by
      intro t
      have hint_v : Integrable (fun v : ℝ => Real.exp (-(t ^ 2 / 2) * v)) ν := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
        filter_upwards [hν_ae] with v hv
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [sq_nonneg t]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun _ => (Real.exp_pos _).le),
        ← hν_lap (t ^ 2 / 2) (by positivity)]
    simp_rw [hinner]
    have hint_t : Integrable (fun t : ℝ => psiAlpha α (t ^ 2 / 2)) volume := by
      simpa using integrable_abs_pow_mul_psiAlpha hα 0
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => (psiAlpha_pos _ _).le)]
    exact ENNReal.ofReal_lt_top
  have hrhs : ∫⁻ v, ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(t ^ 2 / 2) * v)) ∂volume ∂ν =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ v, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) ∂ν := by
    have hinner : ∀ᵐ v ∂ν, ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(t ^ 2 / 2) * v)) ∂volume =
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) := by
      filter_upwards [hν_ae] with v hv
      have hint_t : Integrable (fun t : ℝ => Real.exp (-(t ^ 2 / 2) * v)) volume := by
        have h1 := integrable_exp_neg_mul_sq (b := v / 2) (by positivity)
        exact h1.congr (ae_of_all _ fun t => by dsimp only; congr 1; ring)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      have h0 := integral_cos_mul_exp_neg_sq hv 0
      simp only [mul_zero, Real.cos_zero, one_mul, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one] at h0
      rw [h0, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hne : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq : Real.sqrt (2 * Real.pi / v) * Real.sqrt (2 * Real.pi * v) = 2 * Real.pi := by
        rw [← Real.sqrt_mul (by positivity),
          show (2 * Real.pi / v) * (2 * Real.pi * v) = (2 * Real.pi) ^ 2 by field_simp [hv.ne'],
          Real.sqrt_sq (by positivity)]
      field_simp [hne]; linarith
    have hm_inv : Measurable (fun v : ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹)) :=
      (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv.ennreal_ofReal
    rw [lintegral_congr_ae hinner, lintegral_const_mul _ hm_inv]
  rw [hton, hrhs] at hlhs
  have hfin : ∫⁻ v, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) ∂ν < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlhs
    exact lt_irrefl ⊤ hlhs
  refine ⟨((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  convert hfin using 1
  refine lintegral_congr fun v => ?_
  rw [Real.enorm_eq_ofReal (by positivity)]

lemma gaussMixDensity_eq_fourier {α : ℝ} (hα : 0 < α) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Iic 0) = 0)
    (hν_lap : ∀ s : ℝ, 0 ≤ s → psiAlpha α s = ∫ v, Real.exp (-s * v) ∂ν) (x : ℝ) :
    gaussMixDensity ν x = (1 / (2 * Real.pi)) * ∫ t : ℝ, Real.cos (t * x) * psiAlpha α (t ^ 2 / 2) := by
  have hν_ae : ∀ᵐ v ∂ν, 0 < v := by rw [ae_iff]; simpa [not_lt] using hν_supp
  have hint2d : Integrable (Function.uncurry fun t v : ℝ =>
      Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v)) (volume.prod ν) := by
    have hm : Measurable (Function.uncurry fun t v : ℝ =>
        Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v)) :=
      (Real.continuous_cos.measurable.comp (measurable_fst.mul measurable_const)).mul
        (Real.continuous_exp.measurable.comp
          (((measurable_fst.pow_const 2).div_const 2).neg.mul measurable_snd))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
    have hinner : ∀ t : ℝ, ∫⁻ v, ‖Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v)‖ₑ ∂ν ≤
        ENNReal.ofReal (psiAlpha α (t ^ 2 / 2)) := by
      intro t
      have hle : ∀ v : ℝ, ‖Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v)‖ₑ ≤
          ENNReal.ofReal (Real.exp (-(t ^ 2 / 2) * v)) := fun v => by
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))
      have hint_v : Integrable (fun v : ℝ => Real.exp (-(t ^ 2 / 2) * v)) ν := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
        filter_upwards [hν_ae] with v hv
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [sq_nonneg t]
      calc ∫⁻ v, ‖Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v)‖ₑ ∂ν
          ≤ ∫⁻ v, ENNReal.ofReal (Real.exp (-(t ^ 2 / 2) * v)) ∂ν := lintegral_mono hle
        _ = ENNReal.ofReal (psiAlpha α (t ^ 2 / 2)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun _ => (Real.exp_pos _).le),
              ← hν_lap (t ^ 2 / 2) (by positivity)]
    have hint_t : Integrable (fun t : ℝ => psiAlpha α (t ^ 2 / 2)) volume := by
      simpa using integrable_abs_pow_mul_psiAlpha hα 0
    calc ∫⁻ t : ℝ, ∫⁻ v, ‖Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v)‖ₑ ∂ν
        ≤ ∫⁻ t : ℝ, ENNReal.ofReal (psiAlpha α (t ^ 2 / 2)) := lintegral_mono hinner
      _ = ENNReal.ofReal (∫ t : ℝ, psiAlpha α (t ^ 2 / 2)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => (psiAlpha_pos _ _).le)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hswap := integral_integral_swap hint2d
  have hlhs : ∫ t : ℝ, ∫ v, Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v) ∂ν =
      ∫ t : ℝ, Real.cos (t * x) * psiAlpha α (t ^ 2 / 2) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [integral_const_mul, ← hν_lap (t ^ 2 / 2) (by positivity)]
  have hrhs : ∫ v, (∫ t : ℝ, Real.cos (t * x) * Real.exp (-(t ^ 2 / 2) * v) ∂volume) ∂ν =
      (2 * Real.pi) * gaussMixDensity ν x := by
    unfold gaussMixDensity
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hν_ae] with v hv
    rw [integral_cos_mul_exp_neg_sq hv x]
    have hne : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (2 * Real.pi / v) * Real.sqrt (2 * Real.pi * v) = 2 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * Real.pi / v) * (2 * Real.pi * v) = (2 * Real.pi) ^ 2 by field_simp [hv.ne'],
        Real.sqrt_sq (by positivity)]
    have heq : Real.sqrt (2 * Real.pi / v) = 2 * Real.pi * (Real.sqrt (2 * Real.pi * v))⁻¹ := by
      field_simp [hne]; linarith
    rw [heq]; ring
  rw [hlhs, hrhs] at hswap
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]; linarith

-- Smoothness C^infty of gaussMixDensity via differentiating the Fourier integral.
private noncomputable def fourierDerivAlpha (α : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ t : ℝ, t ^ k * Real.cos (t * x + (k : ℝ) * (Real.pi / 2)) * psiAlpha α (t ^ 2 / 2)

private lemma hasDerivAt_fourierDerivAlpha {α : ℝ} (hα : 0 < α) (k : ℕ) (x₀ : ℝ) :
    HasDerivAt (fourierDerivAlpha α k) (fourierDerivAlpha α (k + 1) x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x t =>
    t ^ k * Real.cos (t * x + (k : ℝ) * (Real.pi / 2)) * psiAlpha α (t ^ 2 / 2)
  let F' : ℝ → ℝ → ℝ := fun x t =>
    t ^ (k + 1) * Real.cos (t * x + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) * psiAlpha α (t ^ 2 / 2)
  have hcont_psi : Continuous (fun t : ℝ => psiAlpha α (t ^ 2 / 2)) :=
    (continuousOn_psiAlpha α).comp_continuous (by fun_prop) fun t => mem_Ici.mpr (by positivity)
  have hdiff_int : HasDerivAt (fun x => ∫ t : ℝ, F x t) (∫ t : ℝ, F' x₀ t) x₀ := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (x₀ := x₀) (ε := 1)
      (bound := fun t => |t| ^ (k + 1) * psiAlpha α (t ^ 2 / 2))
      zero_lt_one
      (Eventually.of_forall fun x =>
        (((continuous_pow k).mul (Real.continuous_cos.comp
          ((continuous_id.mul continuous_const).add continuous_const))).mul hcont_psi).aestronglyMeasurable)
      (by
        refine (integrable_abs_pow_mul_psiAlpha hα k).mono'
          ((((continuous_pow k).mul (Real.continuous_cos.comp
            ((continuous_id.mul continuous_const).add continuous_const))).mul hcont_psi).aestronglyMeasurable)
          (ae_of_all _ fun t => ?_)
        simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (psiAlpha_pos _ _)]
        calc |t| ^ k * |Real.cos (t * x₀ + (k : ℝ) * (Real.pi / 2))| * psiAlpha α (t ^ 2 / 2)
            ≤ |t| ^ k * 1 * psiAlpha α (t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg (abs_nonneg t) k))
                (psiAlpha_pos _ _).le
          _ = |t| ^ k * psiAlpha α (t ^ 2 / 2) := by ring)
      ((((continuous_pow (k + 1)).mul (Real.continuous_cos.comp
        ((continuous_id.mul continuous_const).add continuous_const))).mul hcont_psi).aestronglyMeasurable)
      (ae_of_all _ fun t x _ => by
        simp only [F', Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (psiAlpha_pos _ _)]
        calc |t| ^ (k + 1) * |Real.cos (t * x + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2))| * psiAlpha α (t ^ 2 / 2)
            ≤ |t| ^ (k + 1) * 1 * psiAlpha α (t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg (abs_nonneg t) (k + 1)))
                (psiAlpha_pos _ _).le
          _ = |t| ^ (k + 1) * psiAlpha α (t ^ 2 / 2) := by ring)
      (integrable_abs_pow_mul_psiAlpha hα (k + 1))
      (ae_of_all _ fun t x _ => by
        have hlin : HasDerivAt (fun u : ℝ => t * u + (k : ℝ) * (Real.pi / 2)) t x := by
          simpa using ((hasDerivAt_id x).const_mul t).add_const ((k : ℝ) * (Real.pi / 2))
        have hcos := (Real.hasDerivAt_cos (t * x + (k : ℝ) * (Real.pi / 2))).comp x hlin
        have htot := (hcos.const_mul (t ^ k)).mul_const (psiAlpha α (t ^ 2 / 2))
        convert htot using 1
        simp only [F']
        have hshift : Real.cos (t * x + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
            -Real.sin (t * x + (k : ℝ) * (Real.pi / 2)) := by
          rw [show t * x + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) =
              (t * x + (k : ℝ) * (Real.pi / 2)) + Real.pi / 2 by push_cast; ring,
            Real.cos_add_pi_div_two]
        rw [hshift, pow_succ]; ring)
    exact h.2
  exact hdiff_int.const_mul (1 / (2 * Real.pi))

lemma contDiff_gaussMixDensity {α : ℝ} (hα : 0 < α) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Iic 0) = 0)
    (hν_lap : ∀ s : ℝ, 0 ≤ s → psiAlpha α s = ∫ v, Real.exp (-s * v) ∂ν) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussMixDensity ν) := by
  have heq0 : gaussMixDensity ν = fourierDerivAlpha α 0 := by
    ext x
    rw [gaussMixDensity_eq_fourier hα hν_supp hν_lap x]
    simp [fourierDerivAlpha]
  rw [heq0]
  have hnat : ∀ n : ℕ, ∀ k : ℕ, ContDiff ℝ n (fourierDerivAlpha α k) := by
    intro n
    induction n with
    | zero =>
      intro k
      simp only [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fourierDerivAlpha hα k x).continuousAt
    | succ n ih =>
      intro k
      simp only [Nat.cast_add, Nat.cast_one]
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_fourierDerivAlpha hα k x).differentiableAt, by simp, ?_⟩
      have hderiv : deriv (fourierDerivAlpha α k) = fourierDerivAlpha α (k + 1) := by
        ext x; exact (hasDerivAt_fourierDerivAlpha hα k x).deriv
      rw [hderiv]
      exact ih (k + 1)
  exact contDiff_infty.mpr fun n => hnat n 0

-- Positivity, boundedness, evenness, probability measure, symmetry, full support, and charFun of gaussMixMeasure.
lemma gaussMixDensity_pos_and_le {α : ℝ} (hα : 0 < α) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Iic 0) = 0)
    (hν_lap : ∀ s : ℝ, 0 ≤ s → psiAlpha α s = ∫ v, Real.exp (-s * v) ∂ν) (x : ℝ) :
    0 < gaussMixDensity ν x ∧ gaussMixDensity ν x ≤ gaussMixDensity ν 0 := by
  have hν_ae : ∀ᵐ v ∂ν, 0 < v := by rw [ae_iff]; simpa [not_lt] using hν_supp
  have hint0 := integrable_inv_sqrt_of_mixing hα hν_supp hν_lap
  have hint_x : Integrable (fun v : ℝ =>
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v))) ν := by
    refine hint0.mono'
      (((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv).mul
        (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul measurable_id)))).aestronglyMeasurable ?_
    filter_upwards [hν_ae] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))
  constructor
  · unfold gaussMixDensity
    have hnn : 0 ≤ ∫ v, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) ∂ν :=
      integral_nonneg fun v => by positivity
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun v => by positivity) hint_x).mp h0.symm
      have hcontra : ∀ᵐ v ∂ν, False := by
        filter_upwards [hae0, hν_ae] with v hv hv_pos
        exact (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)).ne' hv
      have huniv : ν univ = 0 := by rw [ae_iff] at hcontra; simp at hcontra
      exact absurd huniv (by simp)
    · exact hpos
  · unfold gaussMixDensity
    refine integral_mono_ae hint_x ?_ ?_
    · refine hint0.congr (ae_of_all _ fun v => ?_); simp
    · filter_upwards [hν_ae] with v hv
      simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))

lemma gaussMixDensity_even (ν : Measure ℝ) (x : ℝ) :
    gaussMixDensity ν (-x) = gaussMixDensity ν x := by
  simp [gaussMixDensity]

lemma gaussMixMeasure_properties {α : ℝ} (hα : 0 < α) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Iic 0) = 0)
    (hν_lap : ∀ s : ℝ, 0 ≤ s → psiAlpha α s = ∫ v, Real.exp (-s * v) ∂ν) :
    IsProbabilityMeasure (gaussMixMeasure ν) ∧
    gaussMixMeasure ν ≪ volume ∧
    (gaussMixMeasure ν).map Neg.neg = gaussMixMeasure ν ∧
    (∀ U : Set ℝ, IsOpen U → U.Nonempty → 0 < gaussMixMeasure ν U) ∧
    (∀ t : ℝ, charFun (gaussMixMeasure ν) t = ((psiAlpha α (t ^ 2 / 2) : ℝ) : ℂ)) := by
  have hν_ae : ∀ᵐ v ∂ν, 0 < v := by rw [ae_iff]; simpa [not_lt] using hν_supp
  have hcont_f : Continuous (gaussMixDensity ν) :=
    (contDiff_gaussMixDensity hα hν_supp hν_lap).continuous
  have hpos_f : ∀ x : ℝ, 0 < gaussMixDensity ν x := fun x =>
    (gaussMixDensity_pos_and_le hα hν_supp hν_lap x).1
  have hint0 := integrable_inv_sqrt_of_mixing hα hν_supp hν_lap
  have hint_v : ∀ x : ℝ, Integrable (fun v : ℝ =>
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v))) ν := fun x => by
    refine hint0.mono'
      (((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv).mul
        (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul measurable_id)))).aestronglyMeasurable ?_
    filter_upwards [hν_ae] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))
  -- Total mass = 1 by Tonelli!
  have htot_lint : ∫⁻ x : ℝ, ENNReal.ofReal (gaussMixDensity ν x) = 1 := by
    have hm : Measurable (Function.uncurry fun x v : ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)))) :=
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)).inv.mul
        (Real.continuous_exp.measurable.comp (((measurable_fst.pow_const 2).neg).div
          (measurable_const.mul measurable_snd)))).ennreal_ofReal
    have hton := lintegral_lintegral_swap (μ := volume) (ν := ν) hm.aemeasurable
    have hlhs : ∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * v))) ∂ν =
        ∫⁻ x : ℝ, ENNReal.ofReal (gaussMixDensity ν x) := by
      refine lintegral_congr fun x => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_v x) (ae_of_all _ fun _ => by positivity)]
      rfl
    have hrhs : ∫⁻ v, ∫⁻ x : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * v))) ∂volume ∂ν = 1 := by
      have hinner : ∀ᵐ v ∂ν, ∫⁻ x : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ *
            Real.exp (-(x ^ 2) / (2 * v))) ∂volume = 1 := by
        filter_upwards [hν_ae] with v hv
        have hint_x : Integrable (fun x : ℝ =>
            (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v))) volume := by
          have h1 := (integrable_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)).const_mul
            (Real.sqrt (2 * Real.pi * v))⁻¹
          exact h1.congr (ae_of_all _ fun x => by dsimp only; congr 2; ring)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun _ => by positivity),
          gaussian_density_integral hv, ENNReal.ofReal_one]
      rw [lintegral_congr_ae hinner, lintegral_const, one_mul, measure_univ]
    rw [← hlhs, hton, hrhs]
  have hprob : IsProbabilityMeasure (gaussMixMeasure ν) := by
    refine ⟨?_⟩
    rw [gaussMixMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, htot_lint]
  have hac : gaussMixMeasure ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hsymm : (gaussMixMeasure ν).map Neg.neg = gaussMixMeasure ν := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_neg hs, gaussMixMeasure,
      withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
    have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x => ENNReal.ofReal (gaussMixDensity ν x)) s
    simpa [gaussMixDensity_even] using h1
  have hsupp : ∀ U : Set ℝ, IsOpen U → U.Nonempty → 0 < gaussMixMeasure ν U := by
    intro U hU ⟨x₀, hx₀⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    have hsub : Icc (x₀ - r / 2) (x₀ + r / 2) ⊆ U := fun x hx =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    have hne_icc : (Icc (x₀ - r / 2) (x₀ + r / 2)).Nonempty := ⟨x₀, ⟨by linarith, by linarith⟩⟩
    obtain ⟨y₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne_icc hcont_f.continuousOn
    have hm_pos : 0 < gaussMixDensity ν y₀ := hpos_f y₀
    have hmono : gaussMixMeasure ν (Icc (x₀ - r / 2) (x₀ + r / 2)) ≤ gaussMixMeasure ν U :=
      measure_mono hsub
    have hlow : ENNReal.ofReal (gaussMixDensity ν y₀ * r) ≤
        gaussMixMeasure ν (Icc (x₀ - r / 2) (x₀ + r / 2)) := by
      rw [gaussMixMeasure, withDensity_apply _ measurableSet_Icc]
      calc ENNReal.ofReal (gaussMixDensity ν y₀ * r)
          = ENNReal.ofReal (gaussMixDensity ν y₀) * volume (Icc (x₀ - r / 2) (x₀ + r / 2)) := by
            rw [Real.volume_Icc, show x₀ + r / 2 - (x₀ - r / 2) = r by ring,
              ENNReal.ofReal_mul hm_pos.le]
        _ = ∫⁻ _ in Icc (x₀ - r / 2) (x₀ + r / 2), ENNReal.ofReal (gaussMixDensity ν y₀) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Icc (x₀ - r / 2) (x₀ + r / 2), ENNReal.ofReal (gaussMixDensity ν x) :=
            setLIntegral_mono' measurableSet_Icc fun x hx =>
              ENNReal.ofReal_le_ofReal (hmin hx)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hm_pos hr_pos)) (le_trans hlow hmono)
  have hchar : ∀ t : ℝ, charFun (gaussMixMeasure ν) t = ((psiAlpha α (t ^ 2 / 2) : ℝ) : ℂ) := by
    intro t
    rw [charFun_apply_real, gaussMixMeasure,
      integral_withDensity_eq_integral_toReal_smul hcont_f.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hrew : ∫ x : ℝ, (ENNReal.ofReal (gaussMixDensity ν x)).toReal •
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        ∫ x : ℝ, ∫ v, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
          (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) : ℝ) : ℂ) ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hpos_f x).le, Complex.real_smul]
      have hofR := (Complex.ofRealCLM.integral_comp_comm (hint_v x)).symm
      change ((gaussMixDensity ν x : ℝ) : ℂ) * _ = _
      unfold gaussMixDensity
      rw [← Complex.ofRealCLM_apply, hofR, mul_comm, ← integral_const_mul]
      rfl
    rw [hrew]
    have hint2d : Integrable (Function.uncurry fun x v : ℝ =>
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
          (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) : ℝ) : ℂ))
        (volume.prod ν) := by
      have hm : Measurable (Function.uncurry fun x v : ℝ =>
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
            (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) : ℝ) : ℂ)) :=
        (Complex.continuous_exp.measurable.comp
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
            measurable_const)).mul
          (Complex.continuous_ofReal.measurable.comp
            ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)).inv.mul
              (Real.continuous_exp.measurable.comp (((measurable_fst.pow_const 2).neg).div
                (measurable_const.mul measurable_snd)))))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
      have hinner : ∀ x : ℝ, ∫⁻ v, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
            (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) : ℝ) : ℂ)‖ₑ ∂ν =
          ENNReal.ofReal (gaussMixDensity ν x) := by
        intro x
        have hnorm : ∀ v : ℝ, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
              (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) : ℝ) : ℂ)‖ₑ =
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v))) := fun v => by
          rw [enorm_mul, ← Complex.ofReal_mul, ← ofReal_norm_eq_enorm,
            Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul, ← ofReal_norm_eq_enorm,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        simp_rw [hnorm]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_v x) (ae_of_all _ fun _ => by positivity)]
        rfl
      simp_rw [Function.uncurry_apply_pair, hinner, htot_lint]
      exact ENNReal.one_lt_top
    rw [integral_integral_swap hint2d]
    have hcongr : ∫ v, (∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) *
          (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)) : ℝ) : ℂ) ∂volume) ∂ν =
        ∫ v, ((Real.exp (-(t ^ 2 / 2) * v) : ℝ) : ℂ) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hν_ae] with v hv
      rw [gaussian_charFun_integral hv t]
      congr 2; ring
    rw [hcongr]
    have hint_lap : Integrable (fun v : ℝ => Real.exp (-(t ^ 2 / 2) * v)) ν := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards [hν_ae] with v hv
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [sq_nonneg t]
    rw [show (∫ v, ((Real.exp (-(t ^ 2 / 2) * v) : ℝ) : ℂ) ∂ν) =
          ∫ v, Complex.ofRealCLM (Real.exp (-(t ^ 2 / 2) * v)) ∂ν from rfl,
      Complex.ofRealCLM.integral_comp_comm hint_lap, Complex.ofRealCLM_apply,
      ← hν_lap (t ^ 2 / 2) (by positivity)]
  exact ⟨hprob, hac, hsymm, hsupp, hchar⟩

-- =========================================================================
-- Section 3: Main Theorem 1 — Existence, Uniqueness, Moment Bound, Inf. Div.
-- =========================================================================

noncomputable def nuMix : Measure ℝ :=
  Classical.choose (exists_mixing_alpha (α := 1 / 2) (by norm_num))

instance isProbabilityMeasure_nuMix : IsProbabilityMeasure nuMix :=
  (Classical.choose_spec (exists_mixing_alpha (α := 1 / 2) (by norm_num))).1

lemma nuMix_Iic_zero : nuMix (Iic 0) = 0 :=
  (Classical.choose_spec (exists_mixing_alpha (α := 1 / 2) (by norm_num))).2.1

lemma laplace_nuMix {s : ℝ} (hs : 0 ≤ s) :
    psiAlpha (1 / 2) s = ∫ v, Real.exp (-s * v) ∂nuMix :=
  (Classical.choose_spec (exists_mixing_alpha (α := 1 / 2) (by norm_num))).2.2 s hs

noncomputable def fD (x : ℝ) : ℝ := gaussMixDensity nuMix x

noncomputable def measD : Measure ℝ := gaussMixMeasure nuMix

instance isProbabilityMeasure_measD : IsProbabilityMeasure measD :=
  (gaussMixMeasure_properties (by norm_num) nuMix_Iic_zero (fun _ hs => laplace_nuMix hs)).1

lemma measD_ac : measD ≪ volume :=
  (gaussMixMeasure_properties (by norm_num) nuMix_Iic_zero (fun _ hs => laplace_nuMix hs)).2.1

lemma measD_symm : measD.map Neg.neg = measD :=
  (gaussMixMeasure_properties (by norm_num) nuMix_Iic_zero (fun _ hs => laplace_nuMix hs)).2.2.1

lemma measD_fullSupport : ∀ U : Set ℝ, IsOpen U → U.Nonempty → 0 < measD U :=
  (gaussMixMeasure_properties (by norm_num) nuMix_Iic_zero (fun _ hs => laplace_nuMix hs)).2.2.2.1

lemma charFun_measD (t : ℝ) :
    charFun measD t = ((psiAlpha (1 / 2) (t ^ 2 / 2) : ℝ) : ℂ) :=
  (gaussMixMeasure_properties (by norm_num) nuMix_Iic_zero (fun _ hs => laplace_nuMix hs)).2.2.2.2 t

lemma contDiff_fD : ContDiff ℝ (⊤ : ℕ∞) fD :=
  contDiff_gaussMixDensity (by norm_num) nuMix_Iic_zero (fun _ hs => laplace_nuMix hs)

lemma fD_pos_and_le (x : ℝ) : 0 < fD x ∧ fD x ≤ fD 0 :=
  gaussMixDensity_pos_and_le (by norm_num) nuMix_Iic_zero (fun _ hs => laplace_nuMix hs) x

lemma fD_even (x : ℝ) : fD (-x) = fD x := gaussMixDensity_even nuMix x

-- Characteristic function of Y - X for i.i.d. X, Y ~ D.
lemma charFun_diff_prod {D : Measure ℝ} [IsProbabilityMeasure D] (t : ℝ) :
    charFun ((D.prod D).map (fun xy : ℝ × ℝ => xy.2 - xy.1)) t =
      charFun D t * charFun D (-t) := by
  have hmeas : Measurable (fun xy : ℝ × ℝ => xy.2 - xy.1) := measurable_snd.sub measurable_fst
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hrew : (fun xy : ℝ × ℝ => Complex.exp ((t : ℂ) * ((xy.2 - xy.1 : ℝ) : ℂ) * Complex.I)) =
      fun xy : ℝ × ℝ =>
        Complex.exp (((-t : ℝ) : ℂ) * (xy.1 : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * (xy.2 : ℂ) * Complex.I) := by
    ext ⟨x, y⟩
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hrew,
    integral_prod_mul (f := fun x : ℝ => Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * Complex.I))
      (g := fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)),
    mul_comm, ← charFun_apply_real, ← charFun_apply_real]

lemma measD_diff_eq_muZ :
    (measD.prod measD).map (fun xy : ℝ × ℝ => xy.2 - xy.1) = muZ := by
  have hmeas : Measurable (fun xy : ℝ × ℝ => xy.2 - xy.1) := measurable_snd.sub measurable_fst
  haveI : IsProbabilityMeasure ((measD.prod measD).map (fun xy : ℝ × ℝ => xy.2 - xy.1)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_diff_prod, charFun_measD t, charFun_measD (-t), neg_sq, charFun_muZ_eq_laplaceV,
    ← Complex.ofReal_mul, psiAlpha_eq_rpow (by positivity)]
  congr 1
  rw [← Real.rpow_add (laplaceV_pos (by positivity))]
  norm_num

-- V1 + V2 =^d V, hence E[sqrt V1] <= E[sqrt V] and E[|X|] <= 4 * (sqrt 2 - 1).
lemma nuMix_conv_eq_rhoMix :
    (nuMix.prod nuMix).map (fun vv : ℝ × ℝ => vv.1 + vv.2) = rhoMix := by
  have hmeas : Measurable (fun vv : ℝ × ℝ => vv.1 + vv.2) := measurable_fst.add measurable_snd
  haveI : IsProbabilityMeasure ((nuMix.prod nuMix).map (fun vv : ℝ × ℝ => vv.1 + vv.2)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hnu_ae : ∀ᵐ v ∂nuMix, 0 < v := by rw [ae_iff]; simpa [not_lt] using nuMix_Iic_zero
  have hconv_Iio : ((nuMix.prod nuMix).map (fun vv : ℝ × ℝ => vv.1 + vv.2)) (Iio 0) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iio]
    have hsub : (fun vv : ℝ × ℝ => vv.1 + vv.2) ⁻¹' Iio 0 ⊆
        (Iic (0 : ℝ) ×ˢ univ) ∪ (univ ×ˢ Iic (0 : ℝ)) := by
      intro ⟨v₁, v₂⟩ hv
      simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_Iic, mem_univ, and_true, true_and] at hv ⊢
      by_cases h1 : v₁ ≤ 0
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, Measure.prod_prod, Measure.prod_prod, nuMix_Iic_zero]
    simp
  have hrho_Iio : rhoMix (Iio 0) = 0 :=
    measure_mono_null Set.Iio_subset_Iic_self rhoMix_Iic_zero
  refine measure_eq_of_laplace_eq hconv_Iio hrho_Iio fun s hs => ?_
  rw [integral_map hmeas.aemeasurable (by fun_prop)]
  have hrew : (fun vv : ℝ × ℝ => Real.exp (-s * (vv.1 + vv.2))) =
      fun vv : ℝ × ℝ => Real.exp (-s * vv.1) * Real.exp (-s * vv.2) := by
    ext ⟨v₁, v₂⟩; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, integral_prod_mul (f := fun v : ℝ => Real.exp (-s * v)) (g := fun v : ℝ => Real.exp (-s * v)),
    ← laplace_nuMix hs, psiAlpha_eq_rpow hs, ← Real.rpow_add (laplaceV_pos hs)]
  norm_num
  unfold laplaceV
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only; congr 1; ring

lemma measD_abs_moment_le :
    Integrable (fun x : ℝ => |x|) measD ∧
      ∫ x, |x| ∂measD ≤ 4 * (Real.sqrt 2 - 1) := by
  have hnu_ae : ∀ᵐ v ∂nuMix, 0 < v := by rw [ae_iff]; simpa [not_lt] using nuMix_Iic_zero
  have hmeas_add : Measurable (fun vv : ℝ × ℝ => vv.1 + vv.2) := measurable_fst.add measurable_snd
  obtain ⟨hsqrt_rho_int, hsqrt_rho_eq⟩ := integrable_sqrt_rhoMix_and_eq
  -- Bound lintegral of sqrt(v1) under nuMix by lintegral of sqrt(v) under rhoMix!
  have hlint_le : ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂nuMix ≤
      ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂rhoMix := by
    have h1 : ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂nuMix =
        ∫⁻ vv : ℝ × ℝ, ENNReal.ofReal (Real.sqrt vv.1) ∂(nuMix.prod nuMix) := by
      have hm_fst : Measurable (fun vv : ℝ × ℝ => ENNReal.ofReal (Real.sqrt vv.1)) :=
        (Real.continuous_sqrt.measurable.comp measurable_fst).ennreal_ofReal
      rw [lintegral_prod _ hm_fst.aemeasurable]
      simp [lintegral_const, measure_univ]
    have h2 : ∫⁻ vv : ℝ × ℝ, ENNReal.ofReal (Real.sqrt vv.1) ∂(nuMix.prod nuMix) ≤
        ∫⁻ vv : ℝ × ℝ, ENNReal.ofReal (Real.sqrt (vv.1 + vv.2)) ∂(nuMix.prod nuMix) := by
      refine lintegral_mono_ae ?_
      have hprod_ae : ∀ᵐ vv : ℝ × ℝ ∂(nuMix.prod nuMix), 0 < vv.1 ∧ 0 < vv.2 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst |>.inter
          (measurableSet_lt measurable_const measurable_snd))).mpr
          (by filter_upwards [hnu_ae] with v₁ hv₁; filter_upwards [hnu_ae] with v₂ hv₂; exact ⟨hv₁, hv₂⟩)
      filter_upwards [hprod_ae] with ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by linarith))
    have h3 : ∫⁻ vv : ℝ × ℝ, ENNReal.ofReal (Real.sqrt (vv.1 + vv.2)) ∂(nuMix.prod nuMix) =
        ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂rhoMix := by
      rw [← nuMix_conv_eq_rhoMix, lintegral_map (Real.continuous_sqrt.measurable.ennreal_ofReal) hmeas_add]
    exact le_trans h1.le (le_trans h2 h3.le)
  have hlint_rho_eq : ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂rhoMix =
      ENNReal.ofReal (∫ v, Real.sqrt v ∂rhoMix) :=
    (ofReal_integral_eq_lintegral_ofReal hsqrt_rho_int (ae_of_all _ fun v => Real.sqrt_nonneg v)).symm
  -- Tonelli for E[|X|] under measD = sqrt(2/pi) * E[sqrt(V1)]!
  have hmeas2 : Measurable (Function.uncurry fun x v : ℝ =>
      ENNReal.ofReal (|x| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v))))) :=
    ((continuous_abs.measurable.comp measurable_fst).mul
      ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)).inv.mul
        (Real.continuous_exp.measurable.comp (((measurable_fst.pow_const 2).neg).div
          (measurable_const.mul measurable_snd))))).ennreal_ofReal
  have hton := lintegral_lintegral_swap (μ := volume) (ν := nuMix) hmeas2.aemeasurable
  have hint0 := integrable_inv_sqrt_of_mixing (by norm_num) nuMix_Iic_zero (fun _ hs => laplace_nuMix hs)
  have hlhs : ∫⁻ x : ℝ, ∫⁻ v, ENNReal.ofReal (|x| * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(x ^ 2) / (2 * v)))) ∂nuMix =
      ∫⁻ x, ENNReal.ofReal |x| ∂measD := by
    have hinner : ∀ x : ℝ, ∫⁻ v, ENNReal.ofReal (|x| * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * v)))) ∂nuMix = ENNReal.ofReal (|x| * fD x) := by
      intro x
      have hint_v : Integrable (fun v : ℝ =>
          (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v))) nuMix := by
        refine hint0.mono'
          (((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv).mul
            (Real.continuous_exp.measurable.comp (measurable_const.div (measurable_const.mul measurable_id)))).aestronglyMeasurable ?_
        filter_upwards [hnu_ae] with v hv
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))
      simp_rw [ENNReal.ofReal_mul (abs_nonneg x)]
      rw [lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun _ => by positivity)]
      rfl
    simp_rw [hinner]
    change ∫⁻ x : ℝ, ENNReal.ofReal (|x| * fD x) =
      ∫⁻ x, ENNReal.ofReal |x| ∂(volume.withDensity fun x => ENNReal.ofReal (fD x))
    rw [lintegral_withDensity_eq_lintegral_mul volume (contDiff_fD.continuous.measurable.ennreal_ofReal)
        continuous_abs.measurable.ennreal_ofReal]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (fD_pos_and_le x).1.le, mul_comm]
  have hrhs : ∫⁻ v, ∫⁻ x : ℝ, ENNReal.ofReal (|x| * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(x ^ 2) / (2 * v)))) ∂volume ∂nuMix =
      ENNReal.ofReal (Real.sqrt (2 / Real.pi)) * ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂nuMix := by
    have hinner : ∀ᵐ v ∂nuMix, ∫⁻ x : ℝ, ENNReal.ofReal (|x| * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(x ^ 2) / (2 * v)))) ∂volume =
        ENNReal.ofReal (Real.sqrt (2 / Real.pi)) * ENNReal.ofReal (Real.sqrt v) := by
      filter_upwards [hnu_ae] with v hv
      have hint_x : Integrable (fun x : ℝ =>
          |x| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2) / (2 * v)))) volume := by
        have h1 := (integrable_mul_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)).abs.const_mul
          (Real.sqrt (2 * Real.pi * v))⁻¹
        refine h1.congr (ae_of_all _ fun x => ?_)
        dsimp only
        rw [abs_mul, abs_of_pos (Real.exp_pos _), show -(2 * v)⁻¹ * x ^ 2 = -(x ^ 2) / (2 * v) by ring]
        ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
          (ae_of_all _ fun x => mul_nonneg (abs_nonneg x) (by positivity)),
        gaussian_abs_moment hv, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← Real.sqrt_mul (by positivity)]
      congr 2; ring
    rw [lintegral_congr_ae hinner, lintegral_const_mul _ (by fun_prop)]
  have hlint_abs_le : ∫⁻ x, ENNReal.ofReal |x| ∂measD ≤ ENNReal.ofReal (4 * (Real.sqrt 2 - 1)) := by
    rw [← hlhs, hton, hrhs]
    calc ENNReal.ofReal (Real.sqrt (2 / Real.pi)) * ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂nuMix
        ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi)) * ∫⁻ v, ENNReal.ofReal (Real.sqrt v) ∂rhoMix :=
          mul_le_mul_left' hlint_le _
      _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * ∫ v, Real.sqrt v ∂rhoMix) := by
          rw [hlint_rho_eq, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ = ENNReal.ofReal (4 * (Real.sqrt 2 - 1)) := by rw [hsqrt_rho_eq]
  have hint_abs : Integrable (fun x : ℝ => |x|) measD := by
    refine ⟨continuous_abs.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ x, ‖|x|‖ₑ ∂measD = ∫⁻ x, ENNReal.ofReal |x| ∂measD := by
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal (abs_nonneg x)]
    rw [heq]
    exact lt_of_le_of_lt hlint_abs_le ENNReal.ofReal_lt_top
  refine ⟨hint_abs, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun x => abs_nonneg x)] at hlint_abs_le
  have hnn2 : 0 ≤ 4 * (Real.sqrt 2 - 1) := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff hnn2).mp hlint_abs_le

-- Continuity of charFun of any probability measure (via DCT).
private lemma continuous_charFun_real {D : Measure ℝ} [IsProbabilityMeasure D] :
    Continuous (charFun D) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hlim : Tendsto (fun t : ℝ => ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂D)
      (𝓝 t₀) (𝓝 (∫ x, Complex.exp ((t₀ : ℂ) * (x : ℂ) * Complex.I) ∂D)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · exact Eventually.of_forall fun t => (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · exact ae_of_all _ fun x => (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).continuousAt.tendsto
  simpa [ContinuousAt, ← charFun_apply_real] using hlim

-- Uniqueness among ALL symmetric probability measures reproducing muZ!
theorem measD_unique {D' : Measure ℝ} [IsProbabilityMeasure D']
    (hsymm : D'.map Neg.neg = D')
    (hdiff : (D'.prod D').map (fun xy : ℝ × ℝ => xy.2 - xy.1) = muZ) :
    D' = measD := by
  have hreal : ∀ t : ℝ, (charFun D' t).im = 0 := by
    intro t
    have hneg_eq : charFun D' (-t) = charFun D' t := by
      rw [charFun_apply_real, charFun_apply_real]
      conv_rhs => rw [← hsymm]
      rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      congr 1; push_cast; ring
    have hconj : starRingEnd ℂ (charFun D' t) = charFun D' t := by
      rw [← charFun_neg, hneg_eq]
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him
    linarith
  have hsq : ∀ t : ℝ, ((charFun D' t).re) ^ 2 = laplaceV (t ^ 2 / 2) := by
    intro t
    have h1 := congrArg (fun μ => charFun μ t) hdiff
    dsimp only at h1
    rw [charFun_diff_prod, charFun_muZ_eq_laplaceV] at h1
    have hneg_eq : charFun D' (-t) = charFun D' t := by
      rw [charFun_neg]; apply Complex.ext <;> simp [hreal t]
    rw [hneg_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.mul_re, Complex.ofReal_re, hreal t, mul_zero, sub_zero] at hre
    linarith [sq ((charFun D' t).re)]
  have hne0 : ∀ t : ℝ, (charFun D' t).re ≠ 0 := by
    intro t h0
    have := hsq t
    rw [h0, zero_pow two_ne_zero] at this
    exact (laplaceV_pos (by positivity)).ne this
  have h0_pos : 0 < (charFun D' 0).re := by
    rw [charFun_zero]; simp
  have hpos_all : ∀ t : ℝ, 0 < (charFun D' t).re := by
    intro t
    by_contra hle
    push_neg at hle
    have hneg : (charFun D' t).re < 0 := lt_of_le_of_ne hle (hne0 t)
    have hc : Continuous (fun u : ℝ => (charFun D' u).re) :=
      Complex.continuous_re.comp continuous_charFun_real
    rcases le_total 0 t with ht | ht
    · obtain ⟨c, _, hc0⟩ := intermediate_value_Icc' ht hc.continuousOn ⟨hneg.le, h0_pos.le⟩
      exact hne0 c hc0
    · obtain ⟨c, _, hc0⟩ := intermediate_value_Icc ht hc.continuousOn ⟨hneg.le, h0_pos.le⟩
      exact hne0 c hc0
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_measD, psiAlpha_eq_rpow (by positivity)]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have h1 : (charFun D' t).re = Real.sqrt (laplaceV (t ^ 2 / 2)) := by
      rw [← hsq t, Real.sqrt_sq (hpos_all t).le]
    rw [h1, Real.sqrt_eq_rpow]
  · rw [Complex.ofReal_im, hreal t]

-- Infinite divisibility of measD!
theorem measD_infinitely_divisible {n : ℕ} (hn : 0 < n) :
    ∃ D_n : Measure ℝ, IsProbabilityMeasure D_n ∧ D_n.map Neg.neg = D_n ∧
      ∀ t : ℝ, charFun measD t = (charFun D_n t) ^ n := by
  have hα : 0 < (1 : ℝ) / (2 * (n : ℝ)) := by positivity
  obtain ⟨ν, hprob, hsupp, hlap⟩ := exists_mixing_alpha hα
  haveI : IsProbabilityMeasure ν := hprob
  have ⟨hDprob, _, hDsymm, _, hDchar⟩ := gaussMixMeasure_properties hα hsupp (fun _ hs => hlap _ hs)
  refine ⟨gaussMixMeasure ν, hDprob, hDsymm, fun t => ?_⟩
  rw [charFun_measD, hDchar, ← Complex.ofReal_pow]
  congr 1
  simp only [psiAlpha, ← Real.exp_nat_mul]
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

-- =========================================================================
-- Section 4: Public Certification Targets (FrontierRL.TsallisFTPL344.Certificate)
-- =========================================================================

namespace Certificate

def ftrlFtplEquivalence : Prop :=
  (∀ s₁ s₂ : ℝ, ∃! p ∈ Icc (0 : ℝ) 1,
    ∀ q ∈ Icc (0 : ℝ) 1, ftrlObj s₁ s₂ q ≤ ftrlObj s₁ s₂ p) ∧
  (∀ (D : Measure ℝ) [IsProbabilityMeasure D], D ≪ volume →
    (D.prod D) {xy : ℝ × ℝ | xy.1 = xy.2} = 0) ∧
  (∀ (D : Measure ℝ) [IsProbabilityMeasure D],
    ((∀ s₁ s₂ : ℝ, ∃! p ∈ Icc (0 : ℝ) 1,
      (∀ q ∈ Icc (0 : ℝ) 1, ftrlObj s₁ s₂ q ≤ ftrlObj s₁ s₂ p) ∧
      (D.prod D) {xy : ℝ × ℝ | s₂ + xy.2 ≤ s₁ + xy.1} = ENNReal.ofReal p) ↔
     (∀ p ∈ Ioo (0 : ℝ) 1,
      (D.prod D) {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile p} = ENNReal.ofReal p)) ∧
    ((∀ p ∈ Ioo (0 : ℝ) 1,
      (D.prod D) {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile p} = ENNReal.ofReal p) ↔
     (D.prod D).map (fun xy : ℝ × ℝ => xy.2 - xy.1) = muZ)) ∧
  muZ.map Neg.neg = muZ ∧
  ∫ z : ℝ, |z| * fZ z = 4 * (Real.sqrt 2 - 1)

theorem checkedFtrlFtplEquivalence : ftrlFtplEquivalence :=
  ⟨ftrlObj_unique_maximizer,
   fun _ _ hac => prod_diag_zero_of_ac hac,
   fun _ _ => ⟨ftrl_ftpl_iff_quantile, ftpl_iff_diff_eq_muZ⟩,
   muZ_symm,
   integral_abs_mul_fZ⟩

def normalVarianceMixture : Prop :=
  CompletelyMonotone Hfunc ∧
  (∃! ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Iic 0) = 0 ∧
    ∀ z : ℝ, fZ z = ∫ v, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(z ^ 2) / (2 * v)) ∂ρ) ∧
  (∀ t : ℝ, charFun muZ t = ((laplaceV (t ^ 2 / 2) : ℝ) : ℂ)) ∧
  (∀ s : ℝ, 0 ≤ s → 0 < laplaceV s) ∧
  Integrable (fun v : ℝ => Real.sqrt v) rhoMix ∧
  Real.sqrt (2 / Real.pi) * ∫ v, Real.sqrt v ∂rhoMix = 4 * (Real.sqrt 2 - 1)

theorem checkedNormalVarianceMixture : normalVarianceMixture :=
  ⟨completelyMonotone_Hfunc,
   exists_unique_mixing_measure_rho,
   charFun_muZ_eq_laplaceV,
   fun _ hs => laplaceV_pos hs,
   integrable_sqrt_rhoMix_and_eq.1,
   integrable_sqrt_rhoMix_and_eq.2⟩

def branchCutAndRotation : Prop :=
  DifferentiableOn ℂ phiZ {t : ℂ | 0 < t.re} ∧
  ContinuousOn phiZ {t : ℂ | 0 ≤ t.re} ∧
  (∀ t : ℝ, 0 ≤ t → phiZ (t : ℂ) = charFun muZ t) ∧
  (∀ t : ℂ, 0 ≤ t.re → t ≠ 0 →
    ‖Complex.exp t * phiZ t - ((Real.sqrt (8 * Real.pi / 3) : ℝ) : ℂ) * t ^ (-(1 / 2 : ℂ))‖ ≤
      C2_const / ‖t‖ ^ (3 / 2 : ℝ)) ∧
  (∀ y : ℝ, 0 ≤ y → Psi y = ∫ τ in Ioi (0 : ℝ), Complex.exp (-(y * τ : ℝ)) * W τ) ∧
  ∫ τ in Ioi (0 : ℝ), W τ = 1

theorem checkedBranchCutAndRotation : branchCutAndRotation :=
  ⟨differentiableOn_phiZ,
   continuousOn_phiZ,
   fun _ ht => phiZ_ofReal_eq_charFun ht,
   fun _ ht hne => norm_exp_mul_phiZ_sub_asymp_le ht hne,
   fun _ hy => Psi_eq_laplace_W hy,
   integral_W_eq_one⟩

def bernsteinPositivity : Prop :=
  (∀ y : ℝ, 0 ≤ y → 0 < (Psi y).re) ∧
  (∀ y : ℝ, 0 < y → 0 < y * (Psi y).re - (Psi y).im) ∧
  (∀ y : ℝ, 0 ≤ y → phiZ ((y : ℂ) * I) ≠ 0) ∧
  (∀ y : ℝ, 0 < y → 0 < theta y) ∧
  (∀ y : ℝ, 0 ≤ y → |theta y - y| < Real.pi / 2)

theorem checkedBernsteinPositivity : bernsteinPositivity :=
  ⟨fun _ hy => Psi_re_pos hy,
   fun _ hy => y_mul_Psi_re_sub_im_pos hy,
   fun _ hy => phiZ_I_mul_ne_zero hy,
   fun _ hy => theta_pos hy,
   fun _ hy => abs_theta_sub_lt_pi_div_two hy⟩

def zeroFreeAndCompleteBernstein : Prop :=
  (∀ t : ℂ, 0 ≤ t.re → phiZ t ≠ 0) ∧
  (∀ s : ℝ, 0 < s →
    hFunc s = (4 / Real.pi) * ∫ y in Ioi (0 : ℝ), (s / (y ^ 2 + 2 * s)) * (theta y / y)) ∧
  CompletelyMonotone (deriv hFunc) ∧
  (∀ α : ℝ, 0 < α → CompletelyMonotone (fun s => Real.exp (-(α * hFunc s))))

theorem checkedZeroFreeAndCompleteBernstein : zeroFreeAndCompleteBernstein :=
  ⟨fun _ ht => phiZ_ne_zero_of_re_nonneg ht,
   fun _ hs => hFunc_eq_stieltjes hs,
   completelyMonotone_deriv_hFunc,
   fun _ hα => completelyMonotone_exp_neg_mul_hFunc hα⟩

def mainExistenceUniqueness : Prop :=
  ∃ D : Measure ℝ,
    IsProbabilityMeasure D ∧
    D.map Neg.neg = D ∧
    D ≪ volume ∧
    (∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x : ℝ, 0 < f x ∧ f x ≤ f 0) ∧
      (∀ x : ℝ, f (-x) = f x) ∧
      D = volume.withDensity (fun x => ENNReal.ofReal (f x))) ∧
    (∀ U : Set ℝ, IsOpen U → U.Nonempty → 0 < D U) ∧
    Integrable (fun x : ℝ => |x|) D ∧
    ∫ x, |x| ∂D ≤ 4 * (Real.sqrt 2 - 1) ∧
    (D.prod D) {xy : ℝ × ℝ | xy.1 = xy.2} = 0 ∧
    (∀ p ∈ Ioo (0 : ℝ) 1,
      (D.prod D) {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile p} = ENNReal.ofReal p) ∧
    (∀ s₁ s₂ : ℝ, ∃! p ∈ Icc (0 : ℝ) 1,
      (∀ q ∈ Icc (0 : ℝ) 1, ftrlObj s₁ s₂ q ≤ ftrlObj s₁ s₂ p) ∧
      (D.prod D) {xy : ℝ × ℝ | s₂ + xy.2 ≤ s₁ + xy.1} = ENNReal.ofReal p) ∧
    (∀ (D' : Measure ℝ) [IsProbabilityMeasure D'],
      D'.map Neg.neg = D' →
      (∀ p ∈ Ioo (0 : ℝ) 1,
        (D'.prod D') {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile p} = ENNReal.ofReal p) →
      D' = D) ∧
    (∀ n : ℕ, 0 < n → ∃ D_n : Measure ℝ,
      IsProbabilityMeasure D_n ∧ D_n.map Neg.neg = D_n ∧
      ∀ t : ℝ, charFun D t = (charFun D_n t) ^ n)

theorem checkedMainExistenceUniqueness : mainExistenceUniqueness := by
  have hquant : ∀ p ∈ Ioo (0 : ℝ) 1,
      (measD.prod measD) {xy : ℝ × ℝ | xy.2 - xy.1 ≤ tsallisQuantile p} = ENNReal.ofReal p :=
    ftpl_iff_diff_eq_muZ.mpr measD_diff_eq_muZ
  refine ⟨measD, isProbabilityMeasure_measD, measD_symm, measD_ac,
    ⟨fD, contDiff_fD, fD_pos_and_le, fD_even, rfl⟩,
    measD_fullSupport, measD_abs_moment_le.1, measD_abs_moment_le.2,
    prod_diag_zero_of_ac measD_ac,
    hquant,
    ftrl_ftpl_iff_quantile.mpr hquant,
    fun D' _ hsymm hq => measD_unique hsymm (ftpl_iff_diff_eq_muZ.mp hq),
    fun _ hn => measD_infinitely_divisible hn⟩

end Certificate

end FrontierRL.TsallisFTPL344

end Stage4B_MainCert

-- Public target comparisons and axiom reports.
example : FrontierRL.TsallisFTPL344.Certificate.ftrlFtplEquivalence := FrontierRL.TsallisFTPL344.Certificate.checkedFtrlFtplEquivalence
#print axioms FrontierRL.TsallisFTPL344.Certificate.checkedFtrlFtplEquivalence
example : FrontierRL.TsallisFTPL344.Certificate.normalVarianceMixture := FrontierRL.TsallisFTPL344.Certificate.checkedNormalVarianceMixture
#print axioms FrontierRL.TsallisFTPL344.Certificate.checkedNormalVarianceMixture
example : FrontierRL.TsallisFTPL344.Certificate.branchCutAndRotation := FrontierRL.TsallisFTPL344.Certificate.checkedBranchCutAndRotation
#print axioms FrontierRL.TsallisFTPL344.Certificate.checkedBranchCutAndRotation
example : FrontierRL.TsallisFTPL344.Certificate.bernsteinPositivity := FrontierRL.TsallisFTPL344.Certificate.checkedBernsteinPositivity
#print axioms FrontierRL.TsallisFTPL344.Certificate.checkedBernsteinPositivity
example : FrontierRL.TsallisFTPL344.Certificate.zeroFreeAndCompleteBernstein := FrontierRL.TsallisFTPL344.Certificate.checkedZeroFreeAndCompleteBernstein
#print axioms FrontierRL.TsallisFTPL344.Certificate.checkedZeroFreeAndCompleteBernstein
example : FrontierRL.TsallisFTPL344.Certificate.mainExistenceUniqueness := FrontierRL.TsallisFTPL344.Certificate.checkedMainExistenceUniqueness
#print axioms FrontierRL.TsallisFTPL344.Certificate.checkedMainExistenceUniqueness

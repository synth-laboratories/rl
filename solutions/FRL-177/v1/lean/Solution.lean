import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Connected.Basic

set_option autoImplicit false

namespace FrontierRL.BellmanClosed177

open scoped BigOperators Classical
open Finset

noncomputable section

-- ===== Stage1_AlgebraicBundle.lean =====

-- Section 1: Exact Model Matching question.json

abbrev SignedMeas := ℝ →₀ ℝ

def aug : SignedMeas →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun _ : ℝ => (1 : ℝ))

lemma aug_apply (μ : SignedMeas) : aug μ = μ.sum (fun _ p => p) := by
  simp [aug, Finsupp.linearCombination_apply, Finsupp.sum]

lemma aug_single (x c : ℝ) : aug (Finsupp.single x c) = c := by
  simp [aug, Finsupp.linearCombination_single]

def ProbLaw : Type :=
  {ν : SignedMeas // (∀ x, 0 ≤ ν x) ∧ aug ν = 1}

lemma ProbLaw.ext {ν μ : ProbLaw} (h : ν.1 = μ.1) : ν = μ :=
  Subtype.ext h

lemma ProbLaw.nonneg (ν : ProbLaw) (x : ℝ) : 0 ≤ ν.1 x :=
  ν.2.1 x

lemma ProbLaw.aug_eq (ν : ProbLaw) : aug ν.1 = 1 :=
  ν.2.2

lemma ProbLaw.sum_eq (ν : ProbLaw) : ν.1.sum (fun _ p => p) = 1 := by
  rw [← aug_apply, ν.2.2]

def supp (ν : ProbLaw) : Finset ℝ := ν.1.support

lemma mem_supp_iff (ν : ProbLaw) (x : ℝ) : x ∈ supp ν ↔ 0 < ν.1 x := by
  rw [supp, Finsupp.mem_support_iff]
  constructor
  · intro h
    exact lt_of_le_of_ne (ν.nonneg x) (Ne.symm h)
  · intro h
    exact ne_of_gt h

lemma supp_nonempty (ν : ProbLaw) : (supp ν).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ν.1 = 0 := Finsupp.support_eq_empty.mp h
  have h1 := ν.aug_eq
  rw [h0, map_zero] at h1
  norm_num at h1

def dirac (x : ℝ) : ProbLaw :=
  ⟨Finsupp.single x 1,
    ⟨fun y => by by_cases hy : x = y <;> simp [hy],
     aug_single x 1⟩⟩

lemma dirac_apply (x y : ℝ) : (dirac x).1 y = if x = y then 1 else 0 := by
  simp [dirac, Finsupp.single_apply]

lemma supp_dirac (x : ℝ) : supp (dirac x) = {x} := by
  simp [supp, dirac, Finsupp.support_single_ne_zero]

def shiftLin (r : ℝ) : SignedMeas →ₗ[ℝ] SignedMeas :=
  Finsupp.lmapDomain ℝ ℝ (fun x : ℝ => x + r)

lemma shiftLin_apply (r : ℝ) (μ : SignedMeas) :
    shiftLin r μ = Finsupp.mapDomain (fun x : ℝ => x + r) μ := rfl

lemma shiftLin_single (r x c : ℝ) :
    shiftLin r (Finsupp.single x c) = Finsupp.single (x + r) c := by
  simp [shiftLin_apply, Finsupp.mapDomain_single]

lemma shiftLin_eval_add (r : ℝ) (μ : SignedMeas) (x : ℝ) :
    (shiftLin r μ) (x + r) = μ x := by
  rw [shiftLin_apply]
  exact Finsupp.mapDomain_apply (add_left_injective r) μ x

lemma shiftLin_eval (r : ℝ) (μ : SignedMeas) (y : ℝ) :
    (shiftLin r μ) y = μ (y - r) := by
  have h : y = (y - r) + r := by ring
  conv_lhs => rw [h]
  exact shiftLin_eval_add r μ (y - r)

lemma shiftLin_zero (μ : SignedMeas) : shiftLin 0 μ = μ := by
  ext y
  simp [shiftLin_eval]

lemma shiftLin_add (r₁ r₂ : ℝ) (μ : SignedMeas) :
    shiftLin (r₁ + r₂) μ = shiftLin r₁ (shiftLin r₂ μ) := by
  ext y
  simp [shiftLin_eval, sub_sub]

lemma aug_shiftLin (r : ℝ) (μ : SignedMeas) : aug (shiftLin r μ) = aug μ := by
  rw [aug_apply, aug_apply, shiftLin_apply, Finsupp.sum_mapDomain_index]
  · simp
  · intro _ _ _; ring

def shift (r : ℝ) (ν : ProbLaw) : ProbLaw :=
  ⟨shiftLin r ν.1,
    ⟨fun y => by rw [shiftLin_eval]; exact ν.nonneg (y - r),
     by rw [aug_shiftLin, ν.aug_eq]⟩⟩

lemma shift_zero (ν : ProbLaw) : shift 0 ν = ν :=
  ProbLaw.ext (shiftLin_zero ν.1)

lemma shift_add (r₁ r₂ : ℝ) (ν : ProbLaw) :
    shift (r₁ + r₂) ν = shift r₁ (shift r₂ ν) :=
  ProbLaw.ext (shiftLin_add r₁ r₂ ν.1)

lemma shift_dirac (r x : ℝ) : shift r (dirac x) = dirac (x + r) :=
  ProbLaw.ext (shiftLin_single r x 1)

lemma supp_shift (r : ℝ) (ν : ProbLaw) : supp (shift r ν) = (supp ν).image (· + r) := by
  ext y
  simp only [mem_supp_iff, Finset.mem_image, shift, shiftLin_eval]
  constructor
  · intro hy
    exact ⟨y - r, hy, by ring⟩
  · rintro ⟨x, hx, rfl⟩
    simpa using hx

def mix {n : ℕ} (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) (r : Fin n → ℝ)
    (ν : Fin n → ProbLaw) : ProbLaw :=
  ⟨∑ i : Fin n, p i • (shift (r i) (ν i)).1,
    ⟨fun x => by
      rw [Finsupp.finset_sum_apply]
      exact Finset.sum_nonneg (fun i _ => by
        rw [Finsupp.smul_apply, smul_eq_mul]
        exact mul_nonneg (hp.1 i) ((shift (r i) (ν i)).nonneg x)),
     by
      rw [map_sum]
      calc ∑ i : Fin n, aug (p i • (shift (r i) (ν i)).1)
          = ∑ i : Fin n, p i * aug (shift (r i) (ν i)).1 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [map_smul, smul_eq_mul]
        _ = ∑ i : Fin n, p i := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [(shift (r i) (ν i)).aug_eq, mul_one]
        _ = 1 := hp.2⟩⟩

def mix2 (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ν μ : ProbLaw) : ProbLaw :=
  ⟨(1 - t) • ν.1 + t • μ.1,
    ⟨fun x => by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (ν.nonneg x))
        (mul_nonneg ht0 (μ.nonneg x)),
     by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ν.aug_eq, μ.aug_eq]
      ring⟩⟩

lemma mix2_zero (ν μ : ProbLaw) : mix2 0 le_rfl zero_le_one ν μ = ν := by
  apply ProbLaw.ext
  simp [mix2]

lemma mix2_one (ν μ : ProbLaw) : mix2 1 zero_le_one le_rfl ν μ = μ := by
  apply ProbLaw.ext
  simp [mix2]

lemma mix2_self (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ν : ProbLaw) :
    mix2 t ht0 ht1 ν ν = ν := by
  apply ProbLaw.ext
  ext x
  simp only [mix2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

lemma mix2_comm (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ν μ : ProbLaw) :
    mix2 t ht0 ht1 ν μ = mix2 (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) μ ν := by
  apply ProbLaw.ext
  ext x
  simp only [mix2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

lemma shift_mix2 (r t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ν μ : ProbLaw) :
    shift r (mix2 t ht0 ht1 ν μ) = mix2 t ht0 ht1 (shift r ν) (shift r μ) := by
  apply ProbLaw.ext
  simp only [shift, mix2, map_add, map_smul]

lemma supp_mix2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ν μ : ProbLaw) :
    supp (mix2 t ht0.le ht1.le ν μ) = supp ν ∪ supp μ := by
  ext x
  simp only [mem_supp_iff, Finset.mem_union, mix2, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul]
  have h1 : 0 < 1 - t := sub_pos.mpr ht1
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    have hν : ν.1 x = 0 := le_antisymm h'.1 (ν.nonneg x)
    have hμ : μ.1 x = 0 := le_antisymm h'.2 (μ.nonneg x)
    rw [hν, hμ] at h
    linarith
  · rintro (h | h)
    · linarith [mul_pos h1 h, mul_nonneg ht0.le (μ.nonneg x)]
    · linarith [mul_nonneg h1.le (ν.nonneg x), mul_pos ht0 h]

lemma supp_mix {n : ℕ} (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) (r : Fin n → ℝ)
    (ν : Fin n → ProbLaw) :
    supp (mix p hp r ν) =
      (Finset.univ.filter (fun i : Fin n => 0 < p i)).biUnion
        (fun i => (supp (ν i)).image (· + r i)) := by
  ext x
  simp only [mem_supp_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    ← supp_shift, mix, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    have h0 : ∑ i : Fin n, p i * (shift (r i) (ν i)).1 x = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rcases eq_or_lt_of_le (hp.1 i) with hpi | hpi
      · rw [← hpi, zero_mul]
      · have hle : (shift (r i) (ν i)).1 x ≤ 0 := h' i hpi
        have heq : (shift (r i) (ν i)).1 x = 0 := le_antisymm hle ((shift (r i) (ν i)).nonneg x)
        rw [heq, mul_zero]
    linarith
  · rintro ⟨i, hpi, hxi⟩
    have hterm : 0 < p i * (shift (r i) (ν i)).1 x := mul_pos hpi hxi
    have hle : p i * (shift (r i) (ν i)).1 x ≤ ∑ j : Fin n, p j * (shift (r j) (ν j)).1 x :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (hp.1 j) ((shift (r j) (ν j)).nonneg x)) (Finset.mem_univ i)
    linarith

def expect (f : ℝ → ℝ) (ν : ProbLaw) : ℝ :=
  ν.1.sum (fun x p => p * f x)

lemma expect_dirac (f : ℝ → ℝ) (x : ℝ) : expect f (dirac x) = f x := by
  simp [expect, dirac]

lemma expect_const (c : ℝ) (ν : ProbLaw) : expect (fun _ => c) ν = c := by
  unfold expect
  rw [Finsupp.sum, ← Finset.sum_mul]
  have h := ν.sum_eq
  rw [Finsupp.sum] at h
  rw [h, one_mul]

lemma expect_shift (f : ℝ → ℝ) (r : ℝ) (ν : ProbLaw) :
    expect f (shift r ν) = expect (fun x => f (x + r)) ν := by
  unfold expect
  change (Finsupp.mapDomain (fun x : ℝ => x + r) ν.1).sum (fun x p => p * f x) = _
  rw [Finsupp.sum_mapDomain_index]
  · simp
  · intro _ _ _; ring

lemma expect_mix2 (f : ℝ → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ν μ : ProbLaw) :
    expect f (mix2 t ht0 ht1 ν μ) = (1 - t) * expect f ν + t * expect f μ := by
  unfold expect
  simp only [mix2]
  rw [Finsupp.sum_add_index']
  · rw [Finsupp.sum_smul_index', Finsupp.sum_smul_index']
    · simp only [Finsupp.sum, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    · intro _; ring
    · intro _; ring
  · intro _; ring
  · intro _ _ _; ring

lemma expect_eq_linearCombination (f : ℝ → ℝ) (ν : ProbLaw) :
    expect f ν = Finsupp.linearCombination ℝ f ν.1 := by
  simp [expect, Finsupp.linearCombination_apply, Finsupp.sum]

lemma expect_mix {n : ℕ} (f : ℝ → ℝ) (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n))
    (r : Fin n → ℝ) (ν : Fin n → ProbLaw) :
    expect f (mix p hp r ν) = ∑ i : Fin n, p i * expect (fun x => f (x + r i)) (ν i) := by
  rw [expect_eq_linearCombination]
  change Finsupp.linearCombination ℝ f (∑ i : Fin n, p i • (shift (r i) (ν i)).1) = _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, smul_eq_mul, ← expect_eq_linearCombination, expect_shift]

lemma expect_congr {f g : ℝ → ℝ} {ν : ProbLaw} (h : ∀ x ∈ supp ν, f x = g x) :
    expect f ν = expect g ν := by
  unfold expect
  rw [Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl (fun x hx => by rw [h x hx])

def BellmanClosed {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∀ (n : ℕ) (_ : 1 ≤ n) (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) (r : Fin n → ℝ),
    ∃ Φ : (Fin n → Fin m → ℝ) → Fin m → ℝ,
      ∀ ν : Fin n → ProbLaw, U (mix p hp r ν) = Φ (fun i => U (ν i))

-- Remark 1.1: Every finitely supported law is realized at horizon 1 from dirac 0.
theorem mdp_horizon_one_realization (ν : ProbLaw) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) (r : Fin n → ℝ),
      ν = mix p hp r (fun _ => dirac 0) := by
  let s := supp ν
  have hs : s.Nonempty := supp_nonempty ν
  let n := s.card
  have hn : 1 ≤ n := Finset.Nonempty.card_pos hs
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let p : Fin n → ℝ := fun i => ν.1 (e i).1
  let r : Fin n → ℝ := fun i => (e i).1
  have hp : p ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ν.nonneg (e i).1, ?_⟩
    have hsum := ν.sum_eq
    rw [Finsupp.sum] at hsum
    calc ∑ i : Fin n, ν.1 (e i).1
        = ∑ x : s, ν.1 x.1 := e.sum_comp (fun x : s => ν.1 x.1)
      _ = ∑ x ∈ s, ν.1 x := Finset.sum_coe_sort s (fun x => ν.1 x)
      _ = 1 := hsum
  refine ⟨n, hn, p, hp, r, ?_⟩
  apply ProbLaw.ext
  ext y
  simp only [mix, shift_dirac, zero_add, Finsupp.finset_sum_apply, Finsupp.smul_apply,
    dirac_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hy : y ∈ s
  · let i₀ : Fin n := e.symm ⟨y, hy⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, p, r]
    · intro i _ hne
      have hne' : r i ≠ y := by
        intro heq
        apply hne
        apply e.injective
        ext
        simpa [r, i₀] using heq
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · have hy0 : ν.1 y = 0 := Finsupp.notMem_support_iff.mp hy
    rw [hy0]
    symm
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hne : r i ≠ y := fun h => hy (h ▸ (e i).2)
    simp [hne]

-- Section 2: Preliminary Algebraic Lemmas

def TransInvConvexCongr {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  (∀ ν μ r, U ν = U μ → U (shift r ν) = U (shift r μ)) ∧
  (∀ ν μ η (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
    U ν = U μ → U (mix2 t ht0.le ht1.le ν η) = U (mix2 t ht0.le ht1.le μ η))

lemma transInvConvexCongr_twoSided {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hU : TransInvConvexCongr U) {ν₁ μ₁ ν₂ μ₂ : ProbLaw}
    (h1 : U ν₁ = U μ₁) (h2 : U ν₂ = U μ₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    U (mix2 t ht0 ht1 ν₁ ν₂) = U (mix2 t ht0 ht1 μ₁ μ₂) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simpa [mix2_zero] using h1
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simpa [mix2_one] using h2
  have step1 := hU.2 ν₁ μ₁ ν₂ t ht0' ht1' h1
  have step2 : U (mix2 t ht0 ht1 μ₁ ν₂) = U (mix2 t ht0 ht1 μ₁ μ₂) := by
    rw [mix2_comm t ht0 ht1 μ₁ ν₂, mix2_comm t ht0 ht1 μ₁ μ₂]
    exact hU.2 ν₂ μ₂ μ₁ (1 - t) (sub_pos.mpr ht1') (sub_lt_self 1 ht0') h2
  exact step1.trans step2

-- Lemma 2.1: Reduction to Binary Mixtures and Translations
theorem bellmanClosed_iff_transInv_convexCongr {m : ℕ} (U : ProbLaw → Fin m → ℝ) :
    BellmanClosed U ↔ TransInvConvexCongr U := by
  constructor
  · intro hBC
    refine ⟨?_, ?_⟩
    · intro ν μ r hEq
      let p : Fin 1 → ℝ := fun _ => 1
      have hp : p ∈ stdSimplex ℝ (Fin 1) := ⟨fun _ => zero_le_one, by simp [p]⟩
      obtain ⟨Φ, hΦ⟩ := hBC 1 le_rfl p hp (fun _ => r)
      have hν : mix p hp (fun _ => r) (fun _ => ν) = shift r ν := by
        apply ProbLaw.ext; simp [mix, p]
      have hμ : mix p hp (fun _ => r) (fun _ => μ) = shift r μ := by
        apply ProbLaw.ext; simp [mix, p]
      rw [← hν, ← hμ, hΦ, hΦ]
      congr 1; funext i; exact hEq
    · intro ν μ η t ht0 ht1 hEq
      let p : Fin 2 → ℝ := ![1 - t, t]
      have hp : p ∈ stdSimplex ℝ (Fin 2) := by
        refine ⟨fun i => by fin_cases i <;> simp [p] <;> linarith, ?_⟩
        simp [p, Fin.sum_univ_two]
      obtain ⟨Φ, hΦ⟩ := hBC 2 (by norm_num) p hp (fun _ => 0)
      have hν : mix p hp (fun _ => 0) ![ν, η] = mix2 t ht0.le ht1.le ν η := by
        apply ProbLaw.ext
        simp [mix, mix2, p, Fin.sum_univ_two, shift_zero]
      have hμ : mix p hp (fun _ => 0) ![μ, η] = mix2 t ht0.le ht1.le μ η := by
        apply ProbLaw.ext
        simp [mix, mix2, p, Fin.sum_univ_two, shift_zero]
      rw [← hν, ← hμ, hΦ, hΦ]
      congr 1; ext i; fin_cases i <;> simp [hEq]
  · intro hCongr
    have hind : ∀ (n : ℕ) (_ : 1 ≤ n) (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n))
        (r : Fin n → ℝ) (ν μ : Fin n → ProbLaw),
        (∀ i, U (ν i) = U (μ i)) → U (mix p hp r ν) = U (mix p hp r μ) := by
      intro n
      induction n with
      | zero => intro hn; omega
      | succ k ih =>
        intro _ p hp r ν μ hEq
        cases k with
        | zero =>
          have hp0 : p 0 = 1 := by simpa [Fin.sum_univ_one] using hp.2
          have h1 : mix p hp r ν = shift (r 0) (ν 0) := by
            apply ProbLaw.ext; simp [mix, hp0]
          have h2 : mix p hp r μ = shift (r 0) (μ 0) := by
            apply ProbLaw.ext; simp [mix, hp0]
          rw [h1, h2]
          exact hCongr.1 (ν 0) (μ 0) (r 0) (hEq 0)
        | succ k' =>
          let n' := k' + 1
          have hn' : 1 ≤ n' := Nat.succ_pos k'
          let pLast := p (Fin.last n')
          have hpLast_nonneg : 0 ≤ pLast := hp.1 (Fin.last n')
          have hsum_split : (∑ i : Fin n', p i.castSucc) + pLast = 1 := by
            have := hp.2
            rw [Fin.sum_univ_castSucc] at this
            exact this
          have hsum_nonneg : 0 ≤ ∑ i : Fin n', p i.castSucc :=
            Finset.sum_nonneg (fun i _ => hp.1 i.castSucc)
          have hpLast_le : pLast ≤ 1 := by linarith
          rcases eq_or_lt_of_le hpLast_le with hpLast_eq | hpLast_lt
          · have hzero : ∀ i : Fin n', p i.castSucc = 0 := by
              have hsum0 : ∑ i : Fin n', p i.castSucc = 0 := by linarith
              exact fun i => (Finset.sum_eq_zero_iff_of_nonneg
                (fun j _ => hp.1 j.castSucc)).mp hsum0 i (Finset.mem_univ i)
            have h1 : mix p hp r ν = shift (r (Fin.last n')) (ν (Fin.last n')) := by
              apply ProbLaw.ext
              change ∑ i : Fin (n' + 1), p i • (shift (r i) (ν i)).1 = _
              rw [Fin.sum_univ_castSucc]
              have h0 : ∑ i : Fin n', p i.castSucc • (shift (r i.castSucc) (ν i.castSucc)).1 = 0 :=
                Finset.sum_eq_zero (fun i _ => by rw [hzero i, zero_smul])
              rw [h0, zero_add]
              change pLast • (shift (r (Fin.last n')) (ν (Fin.last n'))).1 = _
              rw [hpLast_eq, one_smul]
            have h2 : mix p hp r μ = shift (r (Fin.last n')) (μ (Fin.last n')) := by
              apply ProbLaw.ext
              change ∑ i : Fin (n' + 1), p i • (shift (r i) (μ i)).1 = _
              rw [Fin.sum_univ_castSucc]
              have h0 : ∑ i : Fin n', p i.castSucc • (shift (r i.castSucc) (μ i.castSucc)).1 = 0 :=
                Finset.sum_eq_zero (fun i _ => by rw [hzero i, zero_smul])
              rw [h0, zero_add]
              change pLast • (shift (r (Fin.last n')) (μ (Fin.last n'))).1 = _
              rw [hpLast_eq, one_smul]
            rw [h1, h2]
            exact hCongr.1 _ _ _ (hEq (Fin.last n'))
          · let s := 1 - pLast
            have hs : 0 < s := sub_pos.mpr hpLast_lt
            have hs_eq : ∑ i : Fin n', p i.castSucc = s := by linarith
            let q : Fin n' → ℝ := fun i => p i.castSucc / s
            have hq : q ∈ stdSimplex ℝ (Fin n') := by
              refine ⟨fun i => div_nonneg (hp.1 i.castSucc) hs.le, ?_⟩
              simp only [q, div_eq_mul_inv, ← Finset.sum_mul, hs_eq]
              exact mul_inv_cancel₀ hs.ne'
            let r' : Fin n' → ℝ := fun i => r i.castSucc
            let ν' : Fin n' → ProbLaw := fun i => ν i.castSucc
            let μ' : Fin n' → ProbLaw := fun i => μ i.castSucc
            have hαβ : U (mix q hq r' ν') = U (mix q hq r' μ') :=
              ih hn' q hq r' ν' μ' (fun i => hEq i.castSucc)
            have hlast : U (shift (r (Fin.last n')) (ν (Fin.last n'))) =
                U (shift (r (Fin.last n')) (μ (Fin.last n'))) :=
              hCongr.1 _ _ _ (hEq (Fin.last n'))
            have h1 : mix p hp r ν =
                mix2 pLast hpLast_nonneg hpLast_le (mix q hq r' ν')
                  (shift (r (Fin.last n')) (ν (Fin.last n'))) := by
              apply ProbLaw.ext
              change ∑ i : Fin (n' + 1), p i • (shift (r i) (ν i)).1 =
                (1 - pLast) • (∑ i : Fin n', q i • (shift (r' i) (ν' i)).1) +
                  pLast • (shift (r (Fin.last n')) (ν (Fin.last n'))).1
              rw [Fin.sum_univ_castSucc, Finset.smul_sum]
              congr 1
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [smul_smul]
              have hmul : (1 - pLast) * q i = p i.castSucc := by
                change s * (p i.castSucc / s) = p i.castSucc
                exact mul_div_cancel₀ _ hs.ne'
              rw [hmul]
            have h2 : mix p hp r μ =
                mix2 pLast hpLast_nonneg hpLast_le (mix q hq r' μ')
                  (shift (r (Fin.last n')) (μ (Fin.last n'))) := by
              apply ProbLaw.ext
              change ∑ i : Fin (n' + 1), p i • (shift (r i) (μ i)).1 =
                (1 - pLast) • (∑ i : Fin n', q i • (shift (r' i) (μ' i)).1) +
                  pLast • (shift (r (Fin.last n')) (μ (Fin.last n'))).1
              rw [Fin.sum_univ_castSucc, Finset.smul_sum]
              congr 1
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [smul_smul]
              have hmul : (1 - pLast) * q i = p i.castSucc := by
                change s * (p i.castSucc / s) = p i.castSucc
                exact mul_div_cancel₀ _ hs.ne'
              rw [hmul]
            rw [h1, h2]
            exact transInvConvexCongr_twoSided hCongr hαβ hlast hpLast_nonneg hpLast_le
    intro n hn p hp r
    classical
    refine ⟨fun u => if h : ∃ ν : Fin n → ProbLaw, (fun i => U (ν i)) = u then
      U (mix p hp r (Classical.choose h)) else 0, ?_⟩
    intro ν
    have hex : ∃ ν' : Fin n → ProbLaw, (fun i => U (ν' i)) = fun i => U (ν i) := ⟨ν, rfl⟩
    dsimp only
    rw [dif_pos hex]
    have hch := Classical.choose_spec hex
    exact hind n hn p hp r ν (Classical.choose hex) (fun i => (congrFun hch i).symm)

-- Definition 2.2: Convex Spaces (Barycentric Algebras)
structure ConvexSpace (C : Type*) where
  bary : (t : ℝ) → 0 ≤ t → t ≤ 1 → C → C → C
  bary_one : ∀ x y, bary 1 zero_le_one le_rfl x y = x
  bary_zero : ∀ x y, bary 0 le_rfl zero_le_one x y = y
  bary_idem : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) x, bary t ht0 ht1 x x = x
  bary_comm : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) x y,
    bary t ht0 ht1 x y = bary (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) y x
  bary_assoc : ∀ (t u : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (htu : t * u < 1) x y z,
    bary u hu0 hu1 (bary t ht0 ht1 x y) z =
      bary (t * u) (mul_nonneg ht0 hu0) htu.le x
        (bary ((1 - t) * u / (1 - t * u))
          (div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hu0) (sub_pos.mpr htu).le)
          ((div_le_one (sub_pos.mpr htu)).mpr (by nlinarith))
          y z)

lemma ConvexSpace.bary_congr {C : Type*} (S : ConvexSpace C) {t t' : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht0' : 0 ≤ t') (ht1' : t' ≤ 1) (heq : t = t') (x y : C) :
    S.bary t ht0 ht1 x y = S.bary t' ht0' ht1' x y := by
  subst heq
  rfl

def ConvexSpace.IsOpen {C : Type*} (S : ConvexSpace C) : Prop :=
  ∀ x y : C, ∃ (z : C) (μ : ℝ) (h0 : 0 < μ) (h1 : μ < 1), y = S.bary μ h0.le h1.le x z

def ConvexSpace.IsCancellative {C : Type*} (S : ConvexSpace C) : Prop :=
  ∀ (a b c : C) (t : ℝ) (h0 : 0 < t) (h1 : t < 1),
    S.bary t h0.le h1.le a c = S.bary t h0.le h1.le b c → a = b

-- Lemma 2.3: Every Open Convex Space Is Cancellative
theorem open_convexSpace_cancellative {C : Type*} (S : ConvexSpace C) (hopen : S.IsOpen) :
    S.IsCancellative := by
  have hstep : ∀ (a b c : C) (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1),
      S.bary lam hl0.le hl1.le a c = S.bary lam hl0.le hl1.le b c →
      ∃ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1), a = S.bary t ht0.le ht1.le b a := by
    intro a b c lam hl0 hl1 heq
    obtain ⟨d, μ, hμ0, hμ1, ha_eq⟩ := hopen c a
    let denom := 1 - lam + lam * μ
    have hdenom_pos : 0 < denom := by dsimp [denom]; nlinarith
    have hα0 : 0 < μ / denom := div_pos hμ0 hdenom_pos
    have hα1 : μ / denom < 1 := (div_lt_one hdenom_pos).mpr (by dsimp [denom]; nlinarith)
    let α := μ / denom
    have hlamα_lt : lam * α < 1 := by
      have : lam * α < 1 * 1 := mul_lt_mul' hl1.le hα1 hα0.le zero_lt_one
      linarith
    have hlamα_pos : 0 < lam * α := mul_pos hl0 hα0
    have hfrac : (1 - lam) * α / (1 - lam * α) = μ := by
      have h1 : 1 - lam * α = (1 - lam) / denom := by
        dsimp [α, denom]
        have hne : 1 - lam + lam * μ ≠ 0 := hdenom_pos.ne'
        field_simp [hne]
        ring
      rw [h1]
      dsimp [α]
      have h1ml : 1 - lam ≠ 0 := (sub_pos.mpr hl1).ne'
      field_simp [hdenom_pos.ne', h1ml]
    have hident : ∀ x : C,
        S.bary α hα0.le hα1.le (S.bary lam hl0.le hl1.le x c) d =
          S.bary (lam * α) hlamα_pos.le hlamα_lt.le x a := by
      intro x
      rw [S.bary_assoc lam α hl0.le hl1.le hα0.le hα1.le hlamα_lt x c d]
      congr 1
      rw [S.bary_congr _ _ hμ0.le hμ1.le hfrac c d]
      exact ha_eq.symm
    refine ⟨lam * α, hlamα_pos, hlamα_lt, ?_⟩
    calc a = S.bary (lam * α) hlamα_pos.le hlamα_lt.le a a :=
              (S.bary_idem (lam * α) hlamα_pos.le hlamα_lt.le a).symm
      _ = S.bary α hα0.le hα1.le (S.bary lam hl0.le hl1.le a c) d := (hident a).symm
      _ = S.bary α hα0.le hα1.le (S.bary lam hl0.le hl1.le b c) d := by rw [heq]
      _ = S.bary (lam * α) hlamα_pos.le hlamα_lt.le b a := hident b
  intro a b c lam hl0 hl1 heq
  obtain ⟨t, ht0, ht1, ha_t⟩ := hstep a b c lam hl0 hl1 heq
  obtain ⟨s, hs0, hs1, hb_s⟩ := hstep b a c lam hl0 hl1 heq.symm
  have ha_le : ∀ (r : ℝ) (hr0 : 0 < r) (hrt : r ≤ t),
      a = S.bary r hr0.le (hrt.trans ht1.le) b a := by
    intro r hr0 hrt
    rcases eq_or_lt_of_le hrt with rfl | hrlt
    · exact ha_t
    · let u := r / t
      have hu0 : 0 < u := div_pos hr0 ht0
      have hu1 : u < 1 := (div_lt_one ht0).mpr hrlt
      have htu : t * u = r := mul_div_cancel₀ r ht0.ne'
      have htu_lt : t * u < 1 := by rw [htu]; exact hrlt.trans ht1
      calc a = S.bary u hu0.le hu1.le a a := (S.bary_idem u hu0.le hu1.le a).symm
        _ = S.bary u hu0.le hu1.le (S.bary t ht0.le ht1.le b a) a := by
              exact congrArg (fun x => S.bary u hu0.le hu1.le x a) ha_t
        _ = S.bary (t * u) (mul_nonneg ht0.le hu0.le) htu_lt.le b
              (S.bary ((1 - t) * u / (1 - t * u)) _ _ a a) :=
              S.bary_assoc t u ht0.le ht1.le hu0.le hu1.le htu_lt b a a
        _ = S.bary (t * u) (mul_nonneg ht0.le hu0.le) htu_lt.le b a := by
              rw [S.bary_idem]
        _ = S.bary r hr0.le (hrt.trans ht1.le) b a :=
              S.bary_congr _ _ _ _ htu b a
  have hb_pow : ∀ k : ℕ, 1 ≤ k →
      b = S.bary ((1 - s) ^ k) (pow_nonneg (sub_nonneg.mpr hs1.le) k)
        (pow_le_one₀ (sub_nonneg.mpr hs1.le) (sub_le_self 1 hs0.le)) b a := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        calc b = S.bary s hs0.le hs1.le a b := hb_s
          _ = S.bary (1 - s) (sub_nonneg.mpr hs1.le) (sub_le_self 1 hs0.le) b a :=
                S.bary_comm s hs0.le hs1.le a b
          _ = S.bary ((1 - s) ^ 1) _ _ b a :=
                S.bary_congr _ _ _ _ (pow_one (1 - s)).symm b a
      | succ k' =>
        have hk' : 1 ≤ k' + 1 := Nat.succ_pos k'
        have ih' := ih hk'
        have h1ms_pos : 0 < 1 - s := sub_pos.mpr hs1
        have h1ms_lt : 1 - s < 1 := sub_lt_self 1 hs0
        have hpow_pos : 0 < (1 - s) ^ (k' + 1) := pow_pos h1ms_pos (k' + 1)
        have hpow_lt : (1 - s) ^ (k' + 1) < 1 := pow_lt_one₀ h1ms_pos.le h1ms_lt (by omega)
        have hprod_lt : (1 - s) ^ (k' + 1) * (1 - s) < 1 := by
          have := mul_lt_mul' hpow_lt.le h1ms_lt h1ms_pos.le zero_lt_one
          linarith
        have hb1 : b = S.bary (1 - s) h1ms_pos.le h1ms_lt.le b a := by
          calc b = S.bary s hs0.le hs1.le a b := hb_s
            _ = S.bary (1 - s) h1ms_pos.le h1ms_lt.le b a := S.bary_comm s hs0.le hs1.le a b
        calc b = S.bary (1 - s) h1ms_pos.le h1ms_lt.le b a := hb1
          _ = S.bary (1 - s) h1ms_pos.le h1ms_lt.le
                (S.bary ((1 - s) ^ (k' + 1)) hpow_pos.le hpow_lt.le b a) a :=
                congrArg (fun x => S.bary (1 - s) h1ms_pos.le h1ms_lt.le x a) ih'
          _ = S.bary ((1 - s) ^ (k' + 1) * (1 - s)) (mul_nonneg hpow_pos.le h1ms_pos.le)
                hprod_lt.le b (S.bary _ _ _ a a) :=
                S.bary_assoc _ _ hpow_pos.le hpow_lt.le h1ms_pos.le h1ms_lt.le hprod_lt b a a
          _ = S.bary ((1 - s) ^ (k' + 1) * (1 - s)) (mul_nonneg hpow_pos.le h1ms_pos.le)
                hprod_lt.le b a := by rw [S.bary_idem]
          _ = S.bary ((1 - s) ^ (k' + 2)) _ _ b a :=
                S.bary_congr _ _ _ _ (by ring) b a
  have h1ms_pos : 0 < 1 - s := sub_pos.mpr hs1
  have h1ms_lt : 1 - s < 1 := sub_lt_self 1 hs0
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one ht0 h1ms_lt
  let k := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right k₀ 1
  have hpow_le : (1 - s) ^ k ≤ t := by
    have hmono : (1 - s) ^ k ≤ (1 - s) ^ k₀ :=
      pow_le_pow_of_le_one h1ms_pos.le h1ms_lt.le (le_max_left k₀ 1)
    exact hmono.trans hk₀.le
  have hpow_pos : 0 < (1 - s) ^ k := pow_pos h1ms_pos k
  have ha_eq := ha_le ((1 - s) ^ k) hpow_pos hpow_le
  have hb_eq := hb_pow k hk1
  exact ha_eq.trans hb_eq.symm

-- Convex congruence on a convex subset K of a real vector space E
structure ConvexCongruence {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Set E) (hK : Convex ℝ K) where
  rel : K → K → Prop
  iseqv : Equivalence rel
  mix_compat : ∀ (a b c : K) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    rel a b →
    rel ⟨t • a.1 + (1 - t) • c.1, hK a.2 c.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩
        ⟨t • b.1 + (1 - t) • c.1, hK b.2 c.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩

def ConvexCongruence.setoid {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {hK : Convex ℝ K} (C : ConvexCongruence K hK) : Setoid K :=
  ⟨C.rel, C.iseqv⟩

lemma ConvexCongruence.mix_compat_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {hK : Convex ℝ K} (C : ConvexCongruence K hK)
    {a₁ b₁ a₂ b₂ : K} (h1 : C.rel a₁ b₁) (h2 : C.rel a₂ b₂)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    C.rel ⟨t • a₁.1 + (1 - t) • a₂.1, hK a₁.2 a₂.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩
          ⟨t • b₁.1 + (1 - t) • b₂.1, hK b₁.2 b₂.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩ := by
  have s1 := C.mix_compat a₁ b₁ a₂ t ht0 ht1 h1
  have s2 := C.mix_compat a₂ b₂ b₁ (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) h2
  have eq1 : (⟨(1 - t) • a₂.1 + (1 - (1 - t)) • b₁.1,
      hK a₂.2 b₁.2 (sub_nonneg.mpr ht1) (sub_nonneg.mpr (sub_le_self 1 ht0)) (by ring)⟩ : K) =
      ⟨t • b₁.1 + (1 - t) • a₂.1, hK b₁.2 a₂.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩ := by
    apply Subtype.ext; simp only [sub_sub_cancel]; abel
  have eq2 : (⟨(1 - t) • b₂.1 + (1 - (1 - t)) • b₁.1,
      hK b₂.2 b₁.2 (sub_nonneg.mpr ht1) (sub_nonneg.mpr (sub_le_self 1 ht0)) (by ring)⟩ : K) =
      ⟨t • b₁.1 + (1 - t) • b₂.1, hK b₁.2 b₂.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩ := by
    apply Subtype.ext; simp only [sub_sub_cancel]; abel
  rw [eq1, eq2] at s2
  exact C.iseqv.trans s1 s2

def ConvexCongruence.quotientSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {hK : Convex ℝ K} (C : ConvexCongruence K hK) :
    ConvexSpace (Quotient C.setoid) where
  bary t ht0 ht1 := Quotient.lift₂
    (fun a b => Quotient.mk C.setoid
      ⟨t • a.1 + (1 - t) • b.1, hK a.2 b.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩)
    (fun _ _ _ _ h1 h2 => Quotient.sound (C.mix_compat_two h1 h2 t ht0 ht1))
  bary_one x y := Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    have : (⟨(1 : ℝ) • a.1 + (1 - 1) • b.1,
        hK a.2 b.2 zero_le_one (sub_nonneg.mpr le_rfl) (by ring)⟩ : K) = a := by
      apply Subtype.ext; simp
    rw [this]
    exact C.iseqv.refl a)
  bary_zero x y := Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    have : (⟨(0 : ℝ) • a.1 + (1 - 0) • b.1,
        hK a.2 b.2 le_rfl (sub_nonneg.mpr zero_le_one) (by ring)⟩ : K) = b := by
      apply Subtype.ext; simp
    rw [this]
    exact C.iseqv.refl b)
  bary_idem t ht0 ht1 x := Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    have : (⟨t • a.1 + (1 - t) • a.1,
        hK a.2 a.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩ : K) = a := by
      apply Subtype.ext; dsimp only; rw [← add_smul]; simp
    rw [this]
    exact C.iseqv.refl a)
  bary_comm t ht0 ht1 x y := Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    have : (⟨t • a.1 + (1 - t) • b.1,
        hK a.2 b.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩ : K) =
        ⟨(1 - t) • b.1 + (1 - (1 - t)) • a.1,
        hK b.2 a.2 (sub_nonneg.mpr ht1) (sub_nonneg.mpr (sub_le_self 1 ht0)) (by ring)⟩ := by
      apply Subtype.ext; simp only [sub_sub_cancel]; abel
    rw [this]
    exact C.iseqv.refl _)
  bary_assoc t u ht0 ht1 hu0 hu1 htu x y z := Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    have hden : 1 - t * u ≠ 0 := (sub_pos.mpr htu).ne'
    have hEq : (⟨u • (t • a.1 + (1 - t) • b.1) + (1 - u) • c.1,
        hK (hK a.2 b.2 ht0 (sub_nonneg.mpr ht1) (by ring)) c.2 hu0 (sub_nonneg.mpr hu1) (by ring)⟩ : K) =
        ⟨(t * u) • a.1 + (1 - t * u) • (((1 - t) * u / (1 - t * u)) • b.1 +
          (1 - (1 - t) * u / (1 - t * u)) • c.1),
        hK a.2 (hK b.2 c.2
          (div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hu0) (sub_pos.mpr htu).le)
          (sub_nonneg.mpr ((div_le_one (sub_pos.mpr htu)).mpr (by nlinarith))) (by ring))
          (mul_nonneg ht0 hu0) (sub_nonneg.mpr htu.le) (by ring)⟩ := by
      apply Subtype.ext
      simp only [smul_add, smul_smul]
      have h1 : u * t = t * u := mul_comm u t
      have h2 : (1 - t * u) * ((1 - t) * u / (1 - t * u)) = u * (1 - t) := by
        field_simp [hden]
      have h3 : (1 - t * u) * (1 - (1 - t) * u / (1 - t * u)) = 1 - u := by
        field_simp [hden]; ring
      rw [h1, h2, h3, add_assoc]
    rw [hEq]
    exact C.iseqv.refl _)

lemma ConvexCongruence.finset_mix_compat {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {hK : Convex ℝ K} (C : ConvexCongruence K hK) :
    ∀ (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
      (a b : ℕ → K), (∀ i ∈ s, C.rel (a i) (b i)) →
      C.rel ⟨∑ i ∈ s, w i • (a i).1, hK.sum_mem hw hsum (fun i _ => (a i).2)⟩
            ⟨∑ i ∈ s, w i • (b i).1, hK.sum_mem hw hsum (fun i _ => (b i).2)⟩ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w _ hsum _ _ _
    simp at hsum
  | @insert x s hx ih =>
    intro w hw hsum a b hab
    rw [Finset.sum_insert hx] at hsum
    have hwx : 0 ≤ w x := hw x (Finset.mem_insert_self x s)
    have hs_nonneg : 0 ≤ ∑ i ∈ s, w i :=
      Finset.sum_nonneg (fun i hi => hw i (Finset.mem_insert_of_mem hi))
    have hwx_le : w x ≤ 1 := by linarith
    rcases eq_or_lt_of_le hwx_le with hwx1 | hwx_lt
    · have hsum0 : ∑ i ∈ s, w i = 0 := by linarith
      have hw0 : ∀ i ∈ s, w i = 0 := fun i hi =>
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => hw j (Finset.mem_insert_of_mem hj))).mp hsum0 i hi
      have h1 : (⟨∑ i ∈ insert x s, w i • (a i).1,
          hK.sum_mem hw (by rw [Finset.sum_insert hx]; exact hsum) (fun i _ => (a i).2)⟩ : K) =
          a x := by
        apply Subtype.ext
        dsimp only
        rw [Finset.sum_insert hx, hwx1, one_smul]
        have : ∑ i ∈ s, w i • (a i).1 = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hw0 i hi, zero_smul])
        rw [this, add_zero]
      have h2 : (⟨∑ i ∈ insert x s, w i • (b i).1,
          hK.sum_mem hw (by rw [Finset.sum_insert hx]; exact hsum) (fun i _ => (b i).2)⟩ : K) =
          b x := by
        apply Subtype.ext
        dsimp only
        rw [Finset.sum_insert hx, hwx1, one_smul]
        have : ∑ i ∈ s, w i • (b i).1 = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hw0 i hi, zero_smul])
        rw [this, add_zero]
      rw [h1, h2]
      exact hab x (Finset.mem_insert_self x s)
    · let rem := 1 - w x
      have hrem_pos : 0 < rem := sub_pos.mpr hwx_lt
      have hrem_eq : ∑ i ∈ s, w i = rem := by linarith
      let w' : ℕ → ℝ := fun i => w i / rem
      have hw' : ∀ i ∈ s, 0 ≤ w' i := fun i hi =>
        div_nonneg (hw i (Finset.mem_insert_of_mem hi)) hrem_pos.le
      have hsum' : ∑ i ∈ s, w' i = 1 := by
        simp only [w', div_eq_mul_inv, ← Finset.sum_mul, hrem_eq]
        exact mul_inv_cancel₀ hrem_pos.ne'
      have hsub := ih w' hw' hsum' a b (fun i hi => hab i (Finset.mem_insert_of_mem hi))
      have hcomb := C.mix_compat_two (hab x (Finset.mem_insert_self x s)) hsub (w x) hwx hwx_le
      have h1 : (⟨∑ i ∈ insert x s, w i • (a i).1,
          hK.sum_mem hw (by rw [Finset.sum_insert hx]; exact hsum) (fun i _ => (a i).2)⟩ : K) =
          ⟨w x • (a x).1 + (1 - w x) • ∑ i ∈ s, w' i • (a i).1,
            hK (a x).2 (hK.sum_mem hw' hsum' (fun i _ => (a i).2)) hwx (sub_nonneg.mpr hwx_le)
              (by ring)⟩ := by
        apply Subtype.ext
        dsimp only
        rw [Finset.sum_insert hx, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [smul_smul]
        change w i • (a i).1 = (rem * (w i / rem)) • (a i).1
        rw [mul_div_cancel₀ _ hrem_pos.ne']
      have h2 : (⟨∑ i ∈ insert x s, w i • (b i).1,
          hK.sum_mem hw (by rw [Finset.sum_insert hx]; exact hsum) (fun i _ => (b i).2)⟩ : K) =
          ⟨w x • (b x).1 + (1 - w x) • ∑ i ∈ s, w' i • (b i).1,
            hK (b x).2 (hK.sum_mem hw' hsum' (fun i _ => (b i).2)) hwx (sub_nonneg.mpr hwx_le)
              (by ring)⟩ := by
        apply Subtype.ext
        dsimp only
        rw [Finset.sum_insert hx, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [smul_smul]
        change w i • (b i).1 = (rem * (w i / rem)) • (b i).1
        rw [mul_div_cancel₀ _ hrem_pos.ne']
      rw [h1, h2]
      exact hcomb

-- Lemma 2.4: Cancellative Quotients of Convex Subsets of a Vector Space Are Linear Quotients
theorem cancellative_quotient_iff_mem_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {hK : Convex ℝ K} (C : ConvexCongruence K hK)
    (hcanc : C.quotientSpace.IsCancellative) (ν μ : K) :
    C.rel ν μ ↔
      ν.1 - μ.1 ∈ Submodule.span ℝ {v : E | ∃ a b : K, C.rel a b ∧ v = a.1 - b.1} := by
  let S : Set E := {v : E | ∃ a b : K, C.rel a b ∧ v = a.1 - b.1}
  constructor
  · intro h
    exact Submodule.subset_span ⟨ν, μ, h, rfl⟩
  · intro hmem
    classical
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨f, hf_supp, hsum⟩ := hmem
    -- Re-index positive terms over Finset ℕ via an equivalence with f.support
    let n := f.support.card
    let e : Fin n ≃ f.support := (Fintype.equivFinOfCardEq (Fintype.card_coe f.support)).symm
    -- For each j : Fin n, pick positive weight c j > 0 and pair (α j, β j) with C.rel (α j) (β j)
    have hterm : ∀ j : Fin n,
        ∃ (c : ℝ) (α β : K), 0 < c ∧ C.rel α β ∧ f (e j).1 • (e j).1 = c • (α.1 - β.1) := by
      intro j
      have hmemS : (e j).1 ∈ S := hf_supp (e j).2
      obtain ⟨a, b, hab, hv⟩ := hmemS
      have hfj : f (e j).1 ≠ 0 := Finsupp.mem_support_iff.mp (e j).2
      rcases lt_or_gt_of_ne hfj with hneg | hpos
      · refine ⟨-f (e j).1, b, a, neg_pos.mpr hneg, C.iseqv.symm hab, ?_⟩
        rw [hv, neg_smul, ← smul_neg, neg_sub]
      · exact ⟨f (e j).1, a, b, hpos, hab, by rw [hv]⟩
    choose c α β hc_pos hrel hterm_eq using hterm
    by_cases hn0 : n = 0
    · have hf0 : f = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hn0)
      rw [hf0] at hsum
      simp only [Finsupp.sum_zero_index] at hsum
      have hνμ : ν = μ := Subtype.ext (sub_eq_zero.mp hsum.symm)
      rw [hνμ]
      exact C.iseqv.refl μ
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let Sc : ℝ := ∑ j : Fin n, c j
      have hSc_pos : 0 < Sc := by
        have : 0 < c ⟨0, hn_pos⟩ := hc_pos ⟨0, hn_pos⟩
        have hle : c ⟨0, hn_pos⟩ ≤ Sc :=
          Finset.single_le_sum (fun j _ => (hc_pos j).le) (Finset.mem_univ _)
        linarith
      let w : ℕ → ℝ := fun k => if hk : k < n then c ⟨k, hk⟩ / Sc else 0
      let α' : ℕ → K := fun k => if hk : k < n then α ⟨k, hk⟩ else ν
      let β' : ℕ → K := fun k => if hk : k < n then β ⟨k, hk⟩ else μ
      have hw : ∀ k ∈ Finset.range n, 0 ≤ w k := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        simp only [w, dif_pos hkn]
        exact div_nonneg (hc_pos ⟨k, hkn⟩).le hSc_pos.le
      have hw_sum : ∑ k ∈ Finset.range n, w k = 1 := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => w k)]
        have : ∀ j : Fin n, w j.1 = c j / Sc := fun j => dif_pos j.2
        simp_rw [this, div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hSc_pos.ne'
      have hab' : ∀ k ∈ Finset.range n, C.rel (α' k) (β' k) := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        simp only [α', β', dif_pos hkn]
        exact hrel ⟨k, hkn⟩
      let α₀ : K := ⟨∑ k ∈ Finset.range n, w k • (α' k).1,
        hK.sum_mem hw hw_sum (fun k _ => (α' k).2)⟩
      let β₀ : K := ⟨∑ k ∈ Finset.range n, w k • (β' k).1,
        hK.sum_mem hw hw_sum (fun k _ => (β' k).2)⟩
      have hαβ₀ : C.rel α₀ β₀ := C.finset_mix_compat (Finset.range n) w hw hw_sum α' β' hab'
      have hdiff : ν.1 - μ.1 = Sc • (α₀.1 - β₀.1) := by
        rw [← hsum]
        calc f.sum (fun v r => r • v)
            = ∑ v ∈ f.support, f v • v := rfl
          _ = ∑ v : f.support, f v.1 • v.1 := (Finset.sum_coe_sort f.support _).symm
          _ = ∑ j : Fin n, f (e j).1 • (e j).1 := (e.sum_comp (fun v : f.support => f v.1 • v.1)).symm
          _ = ∑ j : Fin n, c j • ((α j).1 - (β j).1) :=
                Finset.sum_congr rfl (fun j _ => hterm_eq j)
          _ = Sc • (α₀.1 - β₀.1) := by
                simp only [α₀, β₀, ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_smul]
                rw [← Fin.sum_univ_eq_sum_range]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                simp only [w, α', β', dif_pos j.2]
                rw [mul_div_cancel₀ _ hSc_pos.ne']
      let Cval := 1 + Sc
      have hC_pos : 0 < Cval := by dsimp [Cval]; linarith
      let lam := 1 / Cval
      have hlam0 : 0 < lam := div_pos zero_lt_one hC_pos
      have hlam1 : lam < 1 := (div_lt_one hC_pos).mpr (by dsimp [Cval]; linarith)
      have h1mlam : 1 - lam = Sc / Cval := by
        dsimp [lam, Cval]; field_simp [hC_pos.ne']; ring
      have hcomb_eq : (⟨lam • ν.1 + (1 - lam) • β₀.1,
          hK ν.2 β₀.2 hlam0.le (sub_nonneg.mpr hlam1.le) (by ring)⟩ : K) =
          ⟨lam • μ.1 + (1 - lam) • α₀.1,
          hK μ.2 α₀.2 hlam0.le (sub_nonneg.mpr hlam1.le) (by ring)⟩ := by
        apply Subtype.ext
        dsimp only
        rw [h1mlam]
        have hstep1 : lam • (ν.1 - μ.1) = (Sc / Cval) • (α₀.1 - β₀.1) := by
          rw [hdiff, smul_smul]
          congr 1
          dsimp [lam]; ring
        rw [smul_sub, smul_sub] at hstep1
        have hstep2 : lam • ν.1 - lam • μ.1 + (lam • μ.1 + (Sc / Cval) • β₀.1) =
            (Sc / Cval) • α₀.1 - (Sc / Cval) • β₀.1 + (lam • μ.1 + (Sc / Cval) • β₀.1) :=
          congrArg (· + (lam • μ.1 + (Sc / Cval) • β₀.1)) hstep1
        have hL : lam • ν.1 - lam • μ.1 + (lam • μ.1 + (Sc / Cval) • β₀.1) =
            lam • ν.1 + (Sc / Cval) • β₀.1 := by abel
        have hR : (Sc / Cval) • α₀.1 - (Sc / Cval) • β₀.1 + (lam • μ.1 + (Sc / Cval) • β₀.1) =
            lam • μ.1 + (Sc / Cval) • α₀.1 := by abel
        rw [hL, hR] at hstep2
        exact hstep2
      have hq_eq : C.quotientSpace.bary lam hlam0.le hlam1.le
            (Quotient.mk C.setoid ν) (Quotient.mk C.setoid β₀) =
          C.quotientSpace.bary lam hlam0.le hlam1.le
            (Quotient.mk C.setoid μ) (Quotient.mk C.setoid β₀) := by
        have hαβq : Quotient.mk C.setoid α₀ = Quotient.mk C.setoid β₀ := Quotient.sound hαβ₀
        have h1 : C.quotientSpace.bary lam hlam0.le hlam1.le
            (Quotient.mk C.setoid ν) (Quotient.mk C.setoid β₀) =
            Quotient.mk C.setoid ⟨lam • ν.1 + (1 - lam) • β₀.1,
              hK ν.2 β₀.2 hlam0.le (sub_nonneg.mpr hlam1.le) (by ring)⟩ := rfl
        have h2 : C.quotientSpace.bary lam hlam0.le hlam1.le
            (Quotient.mk C.setoid μ) (Quotient.mk C.setoid α₀) =
            Quotient.mk C.setoid ⟨lam • μ.1 + (1 - lam) • α₀.1,
              hK μ.2 α₀.2 hlam0.le (sub_nonneg.mpr hlam1.le) (by ring)⟩ := rfl
        rw [h1, ← hαβq, h2, hcomb_eq]
      exact Quotient.exact (hcanc _ _ _ lam hlam0 hlam1 hq_eq)

-- Section 3A: Weak Topology and Proposition 3.3 (Explicit Borel-Measurable Lossless Encoding)

-- Weak topology on ProbLaw induced by bounded continuous test functions C_b(ℝ)
def weakTopology : TopologicalSpace ProbLaw :=
  ⨅ φ : BoundedContinuousFunction ℝ ℝ,
    TopologicalSpace.induced (fun ν : ProbLaw => expect φ ν) inferInstance

def weakBorel : MeasurableSpace ProbLaw :=
  @borel ProbLaw weakTopology

-- Piecewise linear tent bump function in C_b(ℝ): 1 at c, 0 outside (c - δ, c + δ), in [0, 1]
def tentFun (c δ : ℝ) (hδ : 0 < δ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (1 - |x - c| / δ), by fun_prop⟩
    1
    (fun x y => by
      have hx0 : 0 ≤ max (0 : ℝ) (1 - |x - c| / δ) := le_max_left _ _
      have hx1 : max (0 : ℝ) (1 - |x - c| / δ) ≤ 1 := by
        apply max_le zero_le_one
        have : 0 ≤ |x - c| / δ := div_nonneg (abs_nonneg _) hδ.le
        linarith
      have hy0 : 0 ≤ max (0 : ℝ) (1 - |y - c| / δ) := le_max_left _ _
      have hy1 : max (0 : ℝ) (1 - |y - c| / δ) ≤ 1 := by
        apply max_le zero_le_one
        have : 0 ≤ |y - c| / δ := div_nonneg (abs_nonneg _) hδ.le
        linarith
      rw [Real.dist_eq, abs_le]
      dsimp only [ContinuousMap.coe_mk]
      constructor <;> linarith)

lemma tentFun_nonneg (c δ : ℝ) (hδ : 0 < δ) (x : ℝ) : 0 ≤ tentFun c δ hδ x :=
  le_max_left _ _

lemma tentFun_self (c δ : ℝ) (hδ : 0 < δ) : tentFun c δ hδ c = 1 := by
  simp [tentFun]

lemma tentFun_eq_zero_of_ge (c δ : ℝ) (hδ : 0 < δ) {x : ℝ} (hx : δ ≤ |x - c|) :
    tentFun c δ hδ x = 0 := by
  change max (0 : ℝ) (1 - |x - c| / δ) = 0
  apply max_eq_left
  have : 1 ≤ |x - c| / δ := (one_le_div hδ).mpr hx
  linarith

lemma tentFun_pos_iff (c δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    0 < tentFun c δ hδ x ↔ |x - c| < δ := by
  change 0 < max (0 : ℝ) (1 - |x - c| / δ) ↔ |x - c| < δ
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl 0)
    · have : |x - c| / δ < 1 := by linarith
      exact (div_lt_one hδ).mp this
  · intro h
    right
    have : |x - c| / δ < 1 := (div_lt_one hδ).mpr h
    linarith

-- Plateau bump function in C_b(ℝ): 1 on [c - δ, c + δ], 0 outside (c - 2δ, c + 2δ), in [0, 1]
def plateauFun (c δ : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 (2 - |x - c| / δ)), by fun_prop⟩
    1
    (fun x y => by
      have hx0 : 0 ≤ min (1 : ℝ) (max 0 (2 - |x - c| / δ)) :=
        le_min zero_le_one (le_max_left _ _)
      have hx1 : min (1 : ℝ) (max 0 (2 - |x - c| / δ)) ≤ 1 := min_le_left _ _
      have hy0 : 0 ≤ min (1 : ℝ) (max 0 (2 - |y - c| / δ)) :=
        le_min zero_le_one (le_max_left _ _)
      have hy1 : min (1 : ℝ) (max 0 (2 - |y - c| / δ)) ≤ 1 := min_le_left _ _
      rw [Real.dist_eq, abs_le]
      dsimp only [ContinuousMap.coe_mk]
      constructor <;> linarith)

lemma plateauFun_eq_one (c δ : ℝ) (hδ : 0 < δ) {x : ℝ} (hx : |x - c| ≤ δ) :
    plateauFun c δ x = 1 := by
  change min (1 : ℝ) (max 0 (2 - |x - c| / δ)) = 1
  apply min_eq_left
  apply le_max_of_le_right
  have : |x - c| / δ ≤ 1 := (div_le_one hδ).mpr hx
  linarith

lemma plateauFun_eq_zero (c δ : ℝ) (hδ : 0 < δ) {x : ℝ} (hx : 2 * δ ≤ |x - c|) :
    plateauFun c δ x = 0 := by
  change min (1 : ℝ) (max 0 (2 - |x - c| / δ)) = 0
  have hmax : max (0 : ℝ) (2 - |x - c| / δ) = 0 := by
    apply max_eq_left
    have : 2 ≤ |x - c| / δ := (le_div_iff₀ hδ).mpr hx
    linarith
  rw [hmax]
  exact min_eq_right zero_le_one

lemma expect_continuous_weak (φ : BoundedContinuousFunction ℝ ℝ) :
    @Continuous ProbLaw ℝ weakTopology inferInstance (fun ν => expect φ ν) := by
  letI : TopologicalSpace ProbLaw := weakTopology
  exact continuous_iInf_dom (i := φ) continuous_induced_dom

lemma isOpen_expect_pos (φ : BoundedContinuousFunction ℝ ℝ) :
    @IsOpen ProbLaw weakTopology {ν : ProbLaw | 0 < expect φ ν} := by
  letI : TopologicalSpace ProbLaw := weakTopology
  exact isOpen_Ioi.preimage (expect_continuous_weak φ)

def F_le (k : ℕ) : Set ProbLaw := {ν : ProbLaw | (supp ν).card ≤ k}
def F_eq (k : ℕ) : Set ProbLaw := {ν : ProbLaw | (supp ν).card = k}

lemma isClosed_F_le (k : ℕ) : @IsClosed ProbLaw weakTopology (F_le k) := by
  letI : TopologicalSpace ProbLaw := weakTopology
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro ν hν
  simp only [Set.mem_compl_iff, F_le, Set.mem_setOf_eq, not_le] at hν
  -- ν has at least k + 1 distinct support points
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hν
  -- Pick separation radius δ > 0 so intervals (x - δ, x + δ) for x ∈ s are pairwise disjoint
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * δ ≤ |x - y| := by
    let pairs := (s ×ˢ s).filter (fun p : ℝ × ℝ => p.1 ≠ p.2)
    by_cases hp : pairs.Nonempty
    · let d := pairs.inf' hp (fun p => |p.1 - p.2|)
      have hd : 0 < d := by
        rw [Finset.lt_inf'_iff]
        intro p hp'
        rw [Finset.mem_filter] at hp'
        exact abs_pos.mpr (sub_ne_zero.mpr hp'.2)
      refine ⟨d / 2, by linarith, ?_⟩
      intro x hx y hy hne
      have hmem : (x, y) ∈ pairs := by
        simp [pairs, hx, hy, hne]
      have hle : d ≤ |x - y| := Finset.inf'_le _ hmem
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx y hy hne
      exact absurd ⟨(x, y), by simp [pairs, hx, hy, hne]⟩ hp
  obtain ⟨δ, hδ, hsep⟩ := hδ_ex
  let U : Set ProbLaw := ⋂ x ∈ s, {μ : ProbLaw | 0 < expect (tentFun x δ hδ) μ}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro μ hμ
    simp only [Set.mem_compl_iff, F_le, Set.mem_setOf_eq, not_le]
    -- For each x ∈ s, μ has an atom y_x ∈ supp μ with |y_x - x| < δ
    have hex : ∀ x ∈ s, ∃ y ∈ supp μ, |y - x| < δ := by
      intro x hx
      have hpos : 0 < expect (tentFun x δ hδ) μ := by
        simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hμ
        exact hμ x hx
      by_contra hall
      push_neg at hall
      have h0 : expect (tentFun x δ hδ) μ = 0 := by
        unfold expect
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero (fun y hy => ?_)
        rw [tentFun_eq_zero_of_ge x δ hδ (hall y hy), mul_zero]
      linarith
    choose f hf_mem hf_dist using hex
    have hinj : Set.InjOn (fun x => if hx : x ∈ s then f x hx else 0) (s : Set ℝ) := by
      intro x hx y hy heq
      have hx' : x ∈ s := hx
      have hy' : y ∈ s := hy
      simp only [dif_pos hx', dif_pos hy'] at heq
      by_contra hne
      have h1 := hf_dist x hx'
      have h2 := hf_dist y hy'
      rw [heq] at h1
      have htri : |x - y| ≤ |f y hy' - x| + |f y hy' - y| := by
        have : x - y = (f y hy' - y) - (f y hy' - x) := by ring
        rw [this]
        linarith [abs_sub (f y hy' - y) (f y hy' - x)]
      have h2d := hsep x hx' y hy' hne
      linarith
    have himg_sub : s.image (fun x => if hx : x ∈ s then f x hx else 0) ⊆ supp μ := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      simp only [dif_pos hx]
      exact hf_mem x hx
    have hcard_le : k + 1 ≤ (supp μ).card := by
      calc k + 1 = s.card := hs_card.symm
        _ = (s.image (fun x => if hx : x ∈ s then f x hx else 0)).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (supp μ).card := Finset.card_le_card himg_sub
    omega
  · exact isOpen_biInter_finset (fun x _ => isOpen_expect_pos (tentFun x δ hδ))
  · simp only [U, Set.mem_iInter, Set.mem_setOf_eq]
    intro x hx
    have hxν : x ∈ supp ν := hs_sub hx
    rw [mem_supp_iff] at hxν
    unfold expect
    rw [Finsupp.sum]
    have hterm : 0 < ν.1 x * tentFun x δ hδ x := by
      rw [tentFun_self]; linarith
    have hle : ν.1 x * tentFun x δ hδ x ≤ ∑ y ∈ ν.1.support, ν.1 y * tentFun x δ hδ y :=
      Finset.single_le_sum (fun y _ => mul_nonneg (ν.nonneg y) (tentFun_nonneg x δ hδ y)) (hs_sub hx)
    linarith

lemma measurableSet_F_eq (k : ℕ) : @MeasurableSet ProbLaw weakBorel (F_eq k) := by
  letI : TopologicalSpace ProbLaw := weakTopology
  letI : MeasurableSpace ProbLaw := weakBorel
  haveI : BorelSpace ProbLaw := ⟨rfl⟩
  cases k with
  | zero =>
    have h0 : F_eq 0 = ∅ := by
      ext ν
      simp only [F_eq, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact Finset.Nonempty.card_ne_zero (supp_nonempty ν)
    rw [h0]
    exact MeasurableSet.empty
  | succ k =>
    have heq : F_eq (k + 1) = F_le (k + 1) \ F_le k := by
      ext ν
      simp only [F_eq, F_le, Set.mem_diff, Set.mem_setOf_eq]
      omega
    rw [heq]
    exact (isClosed_F_le (k + 1)).measurableSet.diff (isClosed_F_le k).measurableSet

-- Sorted atoms and weights of ν ∈ ProbLaw
def sortedAtoms (ν : ProbLaw) : List ℝ :=
  (supp ν).sort (· ≤ ·)

lemma sortedAtoms_length (ν : ProbLaw) : (sortedAtoms ν).length = (supp ν).card :=
  Finset.length_sort _

lemma sortedAtoms_pairwise_lt (ν : ProbLaw) : (sortedAtoms ν).Pairwise (· < ·) := by
  have hle : (sortedAtoms ν).Pairwise (· ≤ ·) := Finset.sort_sorted (· ≤ ·) (supp ν)
  have hnd : (sortedAtoms ν).Nodup := Finset.sort_nodup (· ≤ ·) (supp ν)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
  have h2 : (sortedAtoms ν)[i] ≠ (sortedAtoms ν)[j] :=
    List.pairwise_iff_getElem.mp hnd i j hi hj hij
  exact lt_of_le_of_ne h1 h2

lemma mem_sortedAtoms_iff (ν : ProbLaw) (x : ℝ) : x ∈ sortedAtoms ν ↔ x ∈ supp ν :=
  Finset.mem_sort _

def atomAt (ν : ProbLaw) (j : ℕ) : ℝ :=
  if hj : j < (sortedAtoms ν).length then (sortedAtoms ν)[j] else 0

def weightAt (ν : ProbLaw) (j : ℕ) : ℝ :=
  ν.1 (atomAt ν j)

lemma atomAt_eq_getElem {ν : ProbLaw} {j : ℕ} (hj : j < (sortedAtoms ν).length) :
    atomAt ν j = (sortedAtoms ν)[j] :=
  dif_pos hj

lemma atomAt_mem_supp {ν : ProbLaw} {j : ℕ} (hj : j < (supp ν).card) :
    atomAt ν j ∈ supp ν := by
  have hlen : j < (sortedAtoms ν).length := by rw [sortedAtoms_length]; exact hj
  rw [atomAt_eq_getElem hlen, ← mem_sortedAtoms_iff]
  exact List.getElem_mem hlen

lemma atomAt_strictMono {ν : ProbLaw} {i j : ℕ} (hi : i < j) (hj : j < (supp ν).card) :
    atomAt ν i < atomAt ν j := by
  have hli : i < (sortedAtoms ν).length := by rw [sortedAtoms_length]; omega
  have hlj : j < (sortedAtoms ν).length := by rw [sortedAtoms_length]; exact hj
  rw [atomAt_eq_getElem hli, atomAt_eq_getElem hlj]
  exact List.pairwise_iff_getElem.mp (sortedAtoms_pairwise_lt ν) i j hli hlj hi

lemma weightAt_pos {ν : ProbLaw} {j : ℕ} (hj : j < (supp ν).card) :
    0 < weightAt ν j :=
  (mem_supp_iff ν _).mp (atomAt_mem_supp hj)

lemma weightAt_le_one {ν : ProbLaw} {j : ℕ} (hj : j < (supp ν).card) :
    weightAt ν j ≤ 1 := by
  have hsum := ν.sum_eq
  rw [Finsupp.sum] at hsum
  have hle : weightAt ν j ≤ ∑ x ∈ ν.1.support, ν.1 x :=
    Finset.single_le_sum (fun x _ => ν.nonneg x) (atomAt_mem_supp hj)
  linarith

-- Helper: on F_eq k, if a measure μ has an atom inside (x_j - δ, x_j + δ) for each j < k
-- where the intervals are separated, then atomAt μ j is that unique atom!
lemma atomAt_eq_of_separated {k : ℕ} {ν μ : ProbLaw}
    (hμ : (supp μ).card = k) {δ : ℝ}
    (hsep : ∀ i j : ℕ, i < j → j < k → atomAt ν i + 2 * δ < atomAt ν j)
    (hhit : ∀ j < k, ∃ y ∈ supp μ, |y - atomAt ν j| < δ) :
    ∀ j < k, |atomAt μ j - atomAt ν j| < δ := by
  choose y hy_mem hy_dist using hhit
  -- The chosen atoms y 0, ..., y (k-1) are strictly increasing!
  have hy_mono : ∀ i j (hi : i < k) (hj : j < k), i < j → y i hi < y j hj := by
    intro i j hi hj hij
    have h1 := hy_dist i hi
    have h2 := hy_dist j hj
    have h3 := hsep i j hij hj
    rw [abs_lt] at h1 h2
    linarith
  -- So they are all k elements of supp μ, in strictly increasing order!
  let L : List ℝ := (List.finRange k).map (fun j : Fin k => y j.1 j.2)
  have hL_len : L.length = k := by simp [L]
  have hL_lt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [L, List.length_map, List.length_finRange] at hi hj
    simp only [L, List.getElem_map, List.getElem_finRange]
    exact hy_mono i j hi hj hij
  have hL_nd : L.Nodup := hL_lt.imp (fun h => ne_of_lt h)
  have hL_sub : L.toFinset ⊆ supp μ := by
    intro z hz
    rw [List.mem_toFinset] at hz
    simp only [L, List.mem_map, List.mem_finRange, true_and] at hz
    obtain ⟨j, rfl⟩ := hz
    exact hy_mem j.1 j.2
  have hL_card : L.toFinset.card = (supp μ).card := by
    rw [List.toFinset_card_of_nodup hL_nd, hL_len, hμ]
  have hL_finset : L.toFinset = supp μ := Finset.eq_of_subset_of_card_le hL_sub hL_card.ge
  -- Since sortedAtoms μ is also strictly sorted with the exact same elements, L = sortedAtoms μ!
  have hL_eq : L = sortedAtoms μ := by
    apply List.eq_of_perm_of_sorted (r := (· ≤ ·))
    · unfold sortedAtoms
      rw [List.perm_ext_iff_of_nodup hL_nd (Finset.sort_nodup (· ≤ ·) (supp μ))]
      intro z
      rw [← List.mem_toFinset, hL_finset, Finset.mem_sort]
    · exact hL_lt.imp le_of_lt
    · exact Finset.sort_sorted (· ≤ ·) (supp μ)
  intro j hj
  have hget : atomAt μ j = y j hj := by
    have hlen : j < (sortedAtoms μ).length := by rw [sortedAtoms_length, hμ]; exact hj
    rw [atomAt_eq_getElem hlen]
    have hcongr : (sortedAtoms μ)[j] = L[j]'(by rw [hL_len]; exact hj) := by
      congr 1; exact hL_eq.symm
    rw [hcongr]
    simp [L]
  rw [hget]
  exact hy_dist j hj

lemma continuousOn_atomAt_and_weightAt (k j : ℕ) (hj : j < k) :
    @ContinuousOn ProbLaw ℝ weakTopology inferInstance (fun ν => atomAt ν j) (F_eq k) ∧
    @ContinuousOn ProbLaw ℝ weakTopology inferInstance (fun ν => weightAt ν j) (F_eq k) := by
  letI : TopologicalSpace ProbLaw := weakTopology
  -- Helper: minimum gap between consecutive atoms of ν ∈ F_eq k
  have hgap : ∀ ν ∈ F_eq k, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ a b : ℕ, a < b → b < k → atomAt ν a + 4 * δ₀ < atomAt ν b := by
    intro ν hν
    have hcard : (supp ν).card = k := hν
    let pairs := ((Finset.range k) ×ˢ (Finset.range k)).filter (fun p : ℕ × ℕ => p.1 < p.2)
    by_cases hp : pairs.Nonempty
    · let g := pairs.inf' hp (fun p => atomAt ν p.2 - atomAt ν p.1)
      have hg : 0 < g := by
        rw [Finset.lt_inf'_iff]
        intro p hp'
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
        have := atomAt_strictMono (ν := ν) hp'.2 (hcard.symm ▸ hp'.1.2)
        linarith
      refine ⟨g / 5, by linarith, ?_⟩
      intro a b hab hb
      have hmem : (a, b) ∈ pairs := by
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, hb⟩, hab⟩
      have hle : g ≤ atomAt ν b - atomAt ν a := Finset.inf'_le _ hmem
      linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro a b hab hb
      exact absurd ⟨(a, b), by
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, hb⟩, hab⟩⟩ hp
  constructor
  · -- Continuity of atomAt · j on F_eq k
    rw [continuousOn_iff]
    intro ν hν U hU hmemU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (atomAt ν j) hmemU
    obtain ⟨δ₀, hδ₀, hsep₀⟩ := hgap ν hν
    let δ := min δ₀ ε
    have hδ : 0 < δ := lt_min hδ₀ hε
    let W : Set ProbLaw := ⋂ i ∈ Finset.range k, {μ | 0 < expect (tentFun (atomAt ν i) δ hδ) μ}
    refine ⟨W, isOpen_biInter_finset (fun i _ => isOpen_expect_pos _), ?_, ?_⟩
    · simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq]
      intro i hi
      have hcard : (supp ν).card = k := hν
      have himem : atomAt ν i ∈ supp ν := atomAt_mem_supp (hcard.symm ▸ hi)
      unfold expect
      rw [Finsupp.sum]
      have hterm : 0 < ν.1 (atomAt ν i) * tentFun (atomAt ν i) δ hδ (atomAt ν i) := by
        rw [tentFun_self, mul_one]; exact (mem_supp_iff ν _).mp himem
      have hle : ν.1 (atomAt ν i) * tentFun (atomAt ν i) δ hδ (atomAt ν i) ≤
          ∑ y ∈ ν.1.support, ν.1 y * tentFun (atomAt ν i) δ hδ y :=
        Finset.single_le_sum
          (fun y _ => mul_nonneg (ν.nonneg y) (tentFun_nonneg (atomAt ν i) δ hδ y)) himem
      linarith
    · intro μ ⟨hμW, hμF⟩
      have hhit : ∀ i < k, ∃ y ∈ supp μ, |y - atomAt ν i| < δ := by
        intro i hi
        have hpos : 0 < expect (tentFun (atomAt ν i) δ hδ) μ := by
          simp only [W, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at hμW
          exact hμW i hi
        by_contra hall
        push_neg at hall
        have h0 : expect (tentFun (atomAt ν i) δ hδ) μ = 0 := by
          unfold expect
          rw [Finsupp.sum]
          exact Finset.sum_eq_zero (fun y hy => by
            rw [tentFun_eq_zero_of_ge _ δ hδ (hall y hy), mul_zero])
        linarith
      have hsep : ∀ a b, a < b → b < k → atomAt ν a + 2 * δ < atomAt ν b := by
        intro a b hab hb
        have := hsep₀ a b hab hb
        have hle : δ ≤ δ₀ := min_le_left _ _
        linarith
      have hdist := atomAt_eq_of_separated hμF hsep hhit j hj
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hdist (min_le_right _ _)
  · -- Continuity of weightAt · j on F_eq k
    rw [continuousOn_iff]
    intro ν hν U hU hmemU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (weightAt ν j) hmemU
    obtain ⟨δ, hδ, hsep⟩ := hgap ν hν
    let φ := plateauFun (atomAt ν j) δ
    let W₁ : Set ProbLaw := ⋂ i ∈ Finset.range k, {μ | 0 < expect (tentFun (atomAt ν i) δ hδ) μ}
    let W₂ : Set ProbLaw := {μ | |expect φ μ - weightAt ν j| < ε}
    have hW₁_open : IsOpen W₁ := isOpen_biInter_finset (fun i _ => isOpen_expect_pos _)
    have hW₂_open : IsOpen W₂ :=
      (isOpen_Iio.preimage (continuous_abs.comp ((expect_continuous_weak φ).sub continuous_const)))
    have hφ_eval : ∀ μ ∈ F_eq k, (∀ i < k, |atomAt μ i - atomAt ν i| < δ) →
        expect φ μ = weightAt μ j := by
      intro μ hμ hclose
      have hcard : (supp μ).card = k := hμ
      unfold expect
      rw [Finsupp.sum]
      rw [Finset.sum_eq_single (atomAt μ j)]
      · rw [plateauFun_eq_one (atomAt ν j) δ hδ (hclose j hj).le, mul_one]; rfl
      · intro y hy hne
        -- y ∈ supp μ, so y = atomAt μ i for some i < k with i ≠ j
        have hy' : y ∈ supp μ := hy
        rw [← mem_sortedAtoms_iff] at hy'
        obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hy'
        have hik : i < k := by rw [sortedAtoms_length, hcard] at hi_len; exact hi_len
        have hy_eq : y = atomAt μ i := by
          rw [atomAt_eq_getElem hi_len]; exact hi_eq.symm
        have hij : i ≠ j := by intro h; subst h; exact hne hy_eq
        have hfar : 2 * δ ≤ |y - atomAt ν j| := by
          rw [hy_eq]
          have hci := hclose i hik
          rw [abs_lt] at hci
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hs := hsep i j hlt hj
            rw [abs_of_neg (by linarith)]
            linarith
          · have hs := hsep j i hgt hik
            rw [abs_of_nonneg (by linarith)]
            linarith
        rw [plateauFun_eq_zero (atomAt ν j) δ hδ hfar, mul_zero]
      · intro hnot; exact absurd (atomAt_mem_supp (hcard.symm ▸ hj)) hnot
    refine ⟨W₁ ∩ W₂, hW₁_open.inter hW₂_open, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [W₁, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq]
        intro i hi
        have hcard : (supp ν).card = k := hν
        have himem : atomAt ν i ∈ supp ν := atomAt_mem_supp (hcard.symm ▸ hi)
        unfold expect
        rw [Finsupp.sum]
        have hterm : 0 < ν.1 (atomAt ν i) * tentFun (atomAt ν i) δ hδ (atomAt ν i) := by
          rw [tentFun_self, mul_one]; exact (mem_supp_iff ν _).mp himem
        have hle : ν.1 (atomAt ν i) * tentFun (atomAt ν i) δ hδ (atomAt ν i) ≤
            ∑ y ∈ ν.1.support, ν.1 y * tentFun (atomAt ν i) δ hδ y :=
          Finset.single_le_sum
            (fun y _ => mul_nonneg (ν.nonneg y) (tentFun_nonneg (atomAt ν i) δ hδ y)) himem
        linarith
      · simp only [W₂, Set.mem_setOf_eq]
        rw [hφ_eval ν hν (fun i _ => by simp [hδ]), sub_self, abs_zero]
        exact hε
    · intro μ ⟨⟨hμW₁, hμW₂⟩, hμF⟩
      have hhit : ∀ i < k, ∃ y ∈ supp μ, |y - atomAt ν i| < δ := by
        intro i hi
        have hpos : 0 < expect (tentFun (atomAt ν i) δ hδ) μ := by
          simp only [W₁, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at hμW₁
          exact hμW₁ i hi
        by_contra hall
        push_neg at hall
        have h0 : expect (tentFun (atomAt ν i) δ hδ) μ = 0 := by
          unfold expect
          rw [Finsupp.sum]
          exact Finset.sum_eq_zero (fun y hy => by
            rw [tentFun_eq_zero_of_ge _ δ hδ (hall y hy), mul_zero])
        linarith
      have hsep2 : ∀ a b, a < b → b < k → atomAt ν a + 2 * δ < atomAt ν b := by
        intro a b hab hb
        have := hsep a b hab hb
        linarith
      have hclose := atomAt_eq_of_separated hμF hsep2 hhit
      have heval := hφ_eval μ hμF hclose
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp only
      rw [← heval]
      exact hμW₂

-- Sigmoid bijection ℝ → (0, 1)
def sigmoid (t : ℝ) : ℝ := Real.arctan t / Real.pi + 1 / 2

lemma sigmoid_pos (t : ℝ) : 0 < sigmoid t := by
  have h := Real.neg_pi_div_two_lt_arctan t
  have hpi := Real.pi_pos
  unfold sigmoid
  have : -(1 / 2 : ℝ) < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ hpi]; linarith
  linarith

lemma sigmoid_lt_one (t : ℝ) : sigmoid t < 1 := by
  have h := Real.arctan_lt_pi_div_two t
  have hpi := Real.pi_pos
  unfold sigmoid
  have : Real.arctan t / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi]; linarith
  linarith

lemma sigmoid_injective : Function.Injective sigmoid := by
  intro x y h
  unfold sigmoid at h
  have h1 : Real.arctan x = Real.arctan y := by
    have hpi := Real.pi_pos.ne'
    have h2 : Real.arctan x / Real.pi = Real.arctan y / Real.pi := by linarith
    exact (div_left_inj' hpi).mp h2
  exact Real.arctan_injective h1

-- Binary digits of x ∈ (0, 1)
def binDigit (x : ℝ) (n : ℕ) : ℕ :=
  Int.toNat (Int.floor ((2 : ℝ) ^ (n + 1) * x) % 2)

lemma binDigit_le_one (x : ℝ) (n : ℕ) : binDigit x n ≤ 1 := by
  unfold binDigit
  have h : Int.floor ((2 : ℝ) ^ (n + 1) * x) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  omega

lemma binDigit_partial_sum {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (binDigit x n : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) =
      (Int.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N := by
  induction N with
  | zero =>
    have hfl : Int.floor x = 0 := Int.floor_eq_zero_iff.mpr ⟨hx0.le, hx1⟩
    simp [hfl]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    set q : ℤ := Int.floor ((2 : ℝ) ^ N * x)
    set m : ℤ := Int.floor ((2 : ℝ) ^ (N + 1) * x)
    have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ N * x := Int.floor_le _
    have hq_lt : (2 : ℝ) ^ N * x < (q : ℝ) + 1 := Int.lt_floor_add_one _
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (N + 1) * x := Int.floor_le _
    have hm_lt : (2 : ℝ) ^ (N + 1) * x < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : (2 : ℝ) ^ (N + 1) * x = 2 * ((2 : ℝ) ^ N * x) := by rw [pow_succ]; ring
    have hm_ge : 2 * q ≤ m := by
      have : ((2 * q : ℤ) : ℝ) ≤ (2 : ℝ) ^ (N + 1) * x := by
        push_cast; rw [hmul]; linarith
      exact Int.le_floor.mpr this
    have hm_lt' : m < 2 * q + 2 := by
      have h1 : (m : ℝ) < ((2 * q + 2 : ℤ) : ℝ) := by
        push_cast; rw [hmul] at hm_le; linarith
      exact_mod_cast h1
    have hmod_nonneg : 0 ≤ m % 2 := Int.emod_nonneg m (by norm_num)
    have hmod_eq : m - 2 * q = m % 2 := by omega
    have hbit_cast : (binDigit x N : ℝ) = (m : ℝ) - 2 * (q : ℝ) := by
      unfold binDigit
      have h1 : ((Int.toNat (m % 2) : ℤ) : ℝ) = ((m % 2 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hmod_nonneg]
      have h2 : (Int.toNat (m % 2) : ℝ) = ((m % 2 : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hmod_nonneg
      rw [h2, ← hmod_eq]
      push_cast; ring
    rw [hbit_cast]
    have h2N : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [pow_succ, inv_pow]
    field_simp [h2N]
    ring

lemma binDigit_injective {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (h : ∀ n : ℕ, binDigit x n = binDigit y n) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  have hsum_eq : (Int.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N =
      (Int.floor ((2 : ℝ) ^ N * y) : ℝ) / (2 : ℝ) ^ N := by
    rw [← binDigit_partial_sum hx0 hx1 N, ← binDigit_partial_sum hy0 hy1 N]
    exact Finset.sum_congr rfl (fun n _ => by rw [h n])
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
  have hx_lo : x - (1 / 2 : ℝ) ^ N < (Int.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N := by
    have := Int.lt_floor_add_one ((2 : ℝ) ^ N * x)
    rw [one_div, inv_pow, lt_div_iff₀ h2N]
    have hmul : (2 : ℝ) ^ N * ((2 : ℝ) ^ N)⁻¹ = 1 := mul_inv_cancel₀ h2N.ne'
    nlinarith
  have hx_hi : (Int.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N ≤ x :=
    (div_le_iff₀ h2N).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have hy_lo : y - (1 / 2 : ℝ) ^ N < (Int.floor ((2 : ℝ) ^ N * y) : ℝ) / (2 : ℝ) ^ N := by
    have := Int.lt_floor_add_one ((2 : ℝ) ^ N * y)
    rw [one_div, inv_pow, lt_div_iff₀ h2N]
    have hmul : (2 : ℝ) ^ N * ((2 : ℝ) ^ N)⁻¹ = 1 := mul_inv_cancel₀ h2N.ne'
    nlinarith
  have hy_hi : (Int.floor ((2 : ℝ) ^ N * y) : ℝ) / (2 : ℝ) ^ N ≤ y :=
    (div_le_iff₀ h2N).mpr (by rw [mul_comm]; exact Int.floor_le _)
  rw [hsum_eq] at hx_lo hx_hi
  have habs : |x - y| < (1 / 2 : ℝ) ^ N := by
    rw [abs_lt]; constructor <;> linarith
  linarith

-- Encoding coordinates and interleaved ternary series U_enc
def encCoord (ν : ProbLaw) (j : ℕ) : ℝ :=
  if j % 2 = 0 then sigmoid (atomAt ν (j / 2)) else weightAt ν (j / 2) / 2

lemma encCoord_pos {ν : ProbLaw} {j : ℕ} (hj : j < 2 * (supp ν).card) :
    0 < encCoord ν j := by
  unfold encCoord
  split_ifs
  · exact sigmoid_pos _
  · exact half_pos (weightAt_pos (by omega))

lemma encCoord_lt_one {ν : ProbLaw} {j : ℕ} (hj : j < 2 * (supp ν).card) :
    encCoord ν j < 1 := by
  unfold encCoord
  split_ifs
  · exact sigmoid_lt_one _
  · have hle := weightAt_le_one (ν := ν) (j := j / 2) (by omega)
    linarith

def encBit (ν : ProbLaw) (r : ℕ) : ℕ :=
  let k := (supp ν).card
  binDigit (encCoord ν (r % (2 * k))) (r / (2 * k))

lemma encBit_le_one (ν : ProbLaw) (r : ℕ) : encBit ν r ≤ 1 :=
  binDigit_le_one _ _

def encSeries (ν : ProbLaw) : ℝ :=
  ∑' r : ℕ, (encBit ν r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)

def U_enc (ν : ProbLaw) : ℝ :=
  ((supp ν).card : ℝ) + encSeries ν

lemma summable_ternary_geom : Summable (fun r : ℕ => (3 : ℝ)⁻¹ ^ (r + 1)) := by
  have h : Summable (fun r : ℕ => (3 : ℝ)⁻¹ ^ r) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h' := h.mul_left (3 : ℝ)⁻¹
  refine h'.congr (fun r => ?_)
  rw [pow_succ, mul_comm]

lemma tsum_ternary_geom : (∑' r : ℕ, (3 : ℝ)⁻¹ ^ (r + 1)) = 1 / 2 := by
  have h : (∑' r : ℕ, (3 : ℝ)⁻¹ ^ (r + 1)) = (3 : ℝ)⁻¹ * ∑' r : ℕ, (3 : ℝ)⁻¹ ^ r := by
    rw [← tsum_mul_left]
    congr 1; funext r; rw [pow_succ, mul_comm]
  rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma summable_encBit (ν : ProbLaw) :
    Summable (fun r : ℕ => (encBit ν r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)) := by
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) summable_ternary_geom
  have hle : (encBit ν r : ℝ) ≤ 1 := by exact_mod_cast encBit_le_one ν r
  calc (encBit ν r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)
      ≤ 1 * (3 : ℝ)⁻¹ ^ (r + 1) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (3 : ℝ)⁻¹ ^ (r + 1) := one_mul _

lemma encSeries_nonneg (ν : ProbLaw) : 0 ≤ encSeries ν :=
  tsum_nonneg (fun _ => by positivity)

lemma encSeries_le_half (ν : ProbLaw) : encSeries ν ≤ 1 / 2 := by
  calc encSeries ν
      ≤ ∑' r : ℕ, (3 : ℝ)⁻¹ ^ (r + 1) :=
        Summable.tsum_le_tsum (fun r => by
          have hle : (encBit ν r : ℝ) ≤ 1 := by exact_mod_cast encBit_le_one ν r
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹) (r + 1)])
          (summable_encBit ν) summable_ternary_geom
    _ = 1 / 2 := tsum_ternary_geom

lemma ternary_series_injective {a b : ℕ → ℕ} (ha : ∀ r, a r ≤ 1) (hb : ∀ r, b r ≤ 1)
    (heq : (∑' r : ℕ, (a r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)) =
      ∑' r : ℕ, (b r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)) : a = b := by
  have hsumA : Summable (fun r : ℕ => (a r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => by
      have : (a r : ℝ) ≤ 1 := by exact_mod_cast ha r
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹) (r + 1)])
      summable_ternary_geom
  have hsumB : Summable (fun r : ℕ => (b r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => by
      have : (b r : ℝ) ≤ 1 := by exact_mod_cast hb r
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹) (r + 1)])
      summable_ternary_geom
  by_contra hne
  have hex : ∃ r, a r ≠ b r := by
    by_contra hall; push_neg at hall; exact hne (funext hall)
  classical
  have htail_gen : ∀ (N : ℕ) (c : ℕ → ℕ), (∀ r, c r ≤ 1) →
      (∑' r : ℕ, (c (r + (N + 1)) : ℝ) * (3 : ℝ)⁻¹ ^ (r + (N + 1) + 1)) ≤
        (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ (N + 1) := by
    intro N c hc
    have hsumC0 : Summable (fun r : ℕ => (c r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => by
        have : (c r : ℝ) ≤ 1 := by exact_mod_cast hc r
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹) (r + 1)])
        summable_ternary_geom
    have hsumC : Summable (fun r : ℕ => (c (r + (N + 1)) : ℝ) * (3 : ℝ)⁻¹ ^ (r + (N + 1) + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ => (c n : ℝ) * (3 : ℝ)⁻¹ ^ (n + 1)) (N + 1)).mpr hsumC0
    have hsumG : Summable (fun r : ℕ => (3 : ℝ)⁻¹ ^ (N + 1) * (3 : ℝ)⁻¹ ^ (r + 1)) :=
      summable_ternary_geom.mul_left _
    calc (∑' r : ℕ, (c (r + (N + 1)) : ℝ) * (3 : ℝ)⁻¹ ^ (r + (N + 1) + 1))
        ≤ ∑' r : ℕ, (3 : ℝ)⁻¹ ^ (N + 1) * (3 : ℝ)⁻¹ ^ (r + 1) := by
          refine Summable.tsum_le_tsum (fun r => ?_) hsumC hsumG
          have h1 : (c (r + (N + 1)) : ℝ) ≤ 1 := by exact_mod_cast hc _
          have hpow : (3 : ℝ)⁻¹ ^ (r + (N + 1) + 1) = (3 : ℝ)⁻¹ ^ (N + 1) * (3 : ℝ)⁻¹ ^ (r + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          have hp1 : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (N + 1) := by positivity
          have hp2 : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ (r + 1) := by positivity
          calc (c (r + (N + 1)) : ℝ) * ((3 : ℝ)⁻¹ ^ (N + 1) * (3 : ℝ)⁻¹ ^ (r + 1))
              ≤ 1 * ((3 : ℝ)⁻¹ ^ (N + 1) * (3 : ℝ)⁻¹ ^ (r + 1)) :=
                mul_le_mul_of_nonneg_right h1 (mul_nonneg hp1 hp2)
            _ = (3 : ℝ)⁻¹ ^ (N + 1) * (3 : ℝ)⁻¹ ^ (r + 1) := one_mul _
      _ = (3 : ℝ)⁻¹ ^ (N + 1) * ∑' r : ℕ, (3 : ℝ)⁻¹ ^ (r + 1) := tsum_mul_left
      _ = (1 / 2 : ℝ) * (3 : ℝ)⁻¹ ^ (N + 1) := by rw [tsum_ternary_geom]; ring
  set N := Nat.find hex with hN_def
  have hN_ne : a N ≠ b N := Nat.find_spec hex
  have hlt : ∀ r < N, a r = b r := fun r hr => by
    by_contra h; exact Nat.find_min hex hr h
  have hsplitA := hsumA.sum_add_tsum_nat_add (N + 1)
  have hsplitB := hsumB.sum_add_tsum_nat_add (N + 1)
  have hprefix : ∑ r ∈ Finset.range N, (a r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1) =
      ∑ r ∈ Finset.range N, (b r : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1) :=
    Finset.sum_congr rfl (fun r hr => by rw [hlt r (Finset.mem_range.mp hr)])
  have hdiff : ((a N : ℝ) - (b N : ℝ)) * (3 : ℝ)⁻¹ ^ (N + 1) =
      (∑' r : ℕ, (b (r + (N + 1)) : ℝ) * (3 : ℝ)⁻¹ ^ (r + (N + 1) + 1)) -
      (∑' r : ℕ, (a (r + (N + 1)) : ℝ) * (3 : ℝ)⁻¹ ^ (r + (N + 1) + 1)) := by
    rw [← hsplitA, ← hsplitB, Finset.sum_range_succ, Finset.sum_range_succ, hprefix] at heq
    linarith
  have htailA0 : 0 ≤ ∑' r : ℕ, (a (r + (N + 1)) : ℝ) * (3 : ℝ)⁻¹ ^ (r + (N + 1) + 1) :=
    tsum_nonneg (fun _ => by positivity)
  have htailB0 : 0 ≤ ∑' r : ℕ, (b (r + (N + 1)) : ℝ) * (3 : ℝ)⁻¹ ^ (r + (N + 1) + 1) :=
    tsum_nonneg (fun _ => by positivity)
  have htailA1 := htail_gen N a ha
  have htailB1 := htail_gen N b hb
  have hpow_pos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ (N + 1) := by positivity
  have hcase : (a N = 1 ∧ b N = 0) ∨ (a N = 0 ∧ b N = 1) := by
    have := ha N; have := hb N; omega
  rcases hcase with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · rw [h1, h0] at hdiff; simp only [Nat.cast_one, Nat.cast_zero, sub_zero, one_mul] at hdiff
    linarith
  · rw [h0, h1] at hdiff; simp only [Nat.cast_zero, Nat.cast_one, zero_sub, neg_mul, one_mul] at hdiff
    linarith

lemma U_enc_injective : Function.Injective U_enc := by
  intro ν μ hEq
  have hcard : (supp ν).card = (supp μ).card := by
    have h1 := encSeries_nonneg ν
    have h2 := encSeries_le_half ν
    have h3 := encSeries_nonneg μ
    have h4 := encSeries_le_half μ
    have hdiff : (((supp ν).card : ℤ) - ((supp μ).card : ℤ) : ℝ) = encSeries μ - encSeries ν := by
      unfold U_enc at hEq
      push_cast; linarith
    have habs : |(((supp ν).card : ℤ) - ((supp μ).card : ℤ) : ℝ)| ≤ 1 / 2 := by
      rw [hdiff, abs_le]; constructor <;> linarith
    have hint : ((supp ν).card : ℤ) - ((supp μ).card : ℤ) = 0 := by
      by_contra hne
      have hge1 : (1 : ℝ) ≤ |(((supp ν).card : ℤ) - ((supp μ).card : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |((supp ν).card : ℤ) - ((supp μ).card : ℤ)| :=
          Int.one_le_abs hne
        exact_mod_cast this
      linarith
    omega
  have hser : encSeries ν = encSeries μ := by
    unfold U_enc at hEq
    rw [hcard] at hEq
    linarith
  have hbits : encBit ν = encBit μ :=
    ternary_series_injective (encBit_le_one ν) (encBit_le_one μ) hser
  set k := (supp ν).card
  have hk_pos : 0 < k := Finset.Nonempty.card_pos (supp_nonempty ν)
  have hcoord : ∀ j < 2 * k, encCoord ν j = encCoord μ j := by
    intro j hj
    apply binDigit_injective (encCoord_pos hj) (encCoord_lt_one hj)
      (encCoord_pos (hcard ▸ hj)) (encCoord_lt_one (hcard ▸ hj))
    intro n
    have hbit := congrFun hbits (2 * k * n + j)
    unfold encBit at hbit
    have hmod : (2 * k * n + j) % (2 * k) = j := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hdiv : (2 * k * n + j) / (2 * k) = n := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
    change binDigit (encCoord ν ((2 * k * n + j) % (2 * k))) ((2 * k * n + j) / (2 * k)) =
      binDigit (encCoord μ ((2 * k * n + j) % (2 * (supp μ).card)))
        ((2 * k * n + j) / (2 * (supp μ).card)) at hbit
    rw [← hcard, hmod, hdiv] at hbit
    exact hbit
  have hatom : ∀ i < k, atomAt ν i = atomAt μ i := by
    intro i hi
    have h := hcoord (2 * i) (by omega)
    simp only [encCoord, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by norm_num : 0 < 2)] at h
    exact sigmoid_injective h
  have hweight : ∀ i < k, weightAt ν i = weightAt μ i := by
    intro i hi
    have h := hcoord (2 * i + 1) (by omega)
    have hodd : (2 * i + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * i + 1) / 2 = i := by omega
    simp only [encCoord, hodd, ↓reduceIte, hdiv] at h
    linarith
  have hsupp_eq : supp ν = supp μ := by
    ext x
    rw [← mem_sortedAtoms_iff, ← mem_sortedAtoms_iff]
    constructor
    · intro hx
      obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hx
      have hik : i < k := by rw [sortedAtoms_length] at hi_len; exact hi_len
      have hx_eq : x = atomAt ν i := by
        rw [atomAt_eq_getElem hi_len]; exact hi_eq.symm
      rw [hx_eq, hatom i hik, mem_sortedAtoms_iff]
      exact atomAt_mem_supp (hcard ▸ hik)
    · intro hx
      obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hx
      have hik : i < k := by rw [sortedAtoms_length, ← hcard] at hi_len; exact hi_len
      have hx_eq : x = atomAt μ i := by
        rw [atomAt_eq_getElem hi_len]; exact hi_eq.symm
      rw [hx_eq, ← hatom i hik, mem_sortedAtoms_iff]
      exact atomAt_mem_supp hik
  apply ProbLaw.ext
  ext x
  by_cases hx : x ∈ supp ν
  · rw [← mem_sortedAtoms_iff] at hx
    obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hx
    have hik : i < k := by rw [sortedAtoms_length] at hi_len; exact hi_len
    have hx_eq : x = atomAt ν i := by
      rw [atomAt_eq_getElem hi_len]; exact hi_eq.symm
    calc ν.1 x = weightAt ν i := by rw [hx_eq]; rfl
      _ = weightAt μ i := hweight i hik
      _ = μ.1 x := by rw [hx_eq, hatom i hik]; rfl
  · have hx' : x ∉ supp μ := hsupp_eq ▸ hx
    rw [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp hx']

-- Measurability of floor, binDigit, pointwise limits in ℝ, and U_enc
lemma measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have heq : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro hx
      exact ⟨Int.floor x, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
    · rintro ⟨z, hz, h1, h2⟩
      have : Int.floor x = z := Int.floor_eq_iff.mpr ⟨h1, h2⟩
      rwa [this]
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable s) (fun _ _ => measurableSet_Ico)

lemma measurable_binDigit (n : ℕ) : Measurable (fun x : ℝ => (binDigit x n : ℝ)) := by
  unfold binDigit
  have h1 : Measurable (fun x : ℝ => Int.floor ((2 : ℝ) ^ (n + 1) * x)) :=
    measurable_int_floor.comp (measurable_const.mul measurable_id)
  have h2 : Measurable (fun z : ℤ => (Int.toNat (z % 2) : ℝ)) := measurable_of_countable _
  exact h2.comp h1

lemma measurable_of_tendsto_real {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hlim : ∀ x, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) :
    Measurable g := by
  apply measurable_of_Iic
  intro c
  have heq : g ⁻¹' Set.Iic c = ⋂ k : ℕ, ⋃ M : ℕ, ⋂ n ≥ M, (f n) ⁻¹' Set.Iio (c + 1 / ((k : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_iUnion, Set.mem_Iio]
    constructor
    · intro hgx k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hmem : Set.Iio (c + 1 / ((k : ℝ) + 1)) ∈ nhds (g x) :=
        Iio_mem_nhds (by linarith)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((hlim x).eventually hmem)
      exact ⟨M, hM⟩
    · intro hall
      by_contra hgt
      push_neg at hgt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      obtain ⟨M, hM⟩ := hall k
      have hlt : c + 1 / ((k : ℝ) + 1) < g x := by linarith
      have hmem : Set.Ioi (c + 1 / ((k : ℝ) + 1)) ∈ nhds (g x) := Ioi_mem_nhds hlt
      obtain ⟨M', hM'⟩ := Filter.eventually_atTop.mp ((hlim x).eventually hmem)
      have h1 := hM (max M M') (le_max_left M M')
      have h2 := hM' (max M M') (le_max_right M M')
      linarith
  rw [heq]
  exact MeasurableSet.iInter (fun _ => MeasurableSet.iUnion (fun _ =>
    MeasurableSet.iInter (fun n => MeasurableSet.iInter (fun _ => (hf n) measurableSet_Iio))))

lemma measurable_U_enc : @Measurable ProbLaw ℝ weakBorel inferInstance U_enc := by
  letI : TopologicalSpace ProbLaw := weakTopology
  letI : MeasurableSpace ProbLaw := weakBorel
  haveI : BorelSpace ProbLaw := ⟨rfl⟩
  -- Use countable Borel partition F_eq k (k : ℕ)
  rw [measurable_iff_comap_le]
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  have hcov : U_enc ⁻¹' t = ⋃ k : ℕ, (F_eq k ∩ U_enc ⁻¹' t) := by
    ext ν
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, F_eq, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨(supp ν).card, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [hcov]
  refine MeasurableSet.iUnion (fun k => ?_)
  cases k with
  | zero =>
    have h0 : F_eq 0 = ∅ := by
      ext ν; simp only [F_eq, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact Finset.Nonempty.card_ne_zero (supp_nonempty ν)
    rw [h0, Set.empty_inter]
    exact MeasurableSet.empty
  | succ k' =>
    let k := k' + 1
    -- Define a fixed-k function agreeing with U_enc on F_eq k
    let encBitK : ℕ → ProbLaw → ℝ := fun r ν =>
      (binDigit (encCoord ν (r % (2 * k))) (r / (2 * k)) : ℝ) * (3 : ℝ)⁻¹ ^ (r + 1)
    let U_k : ProbLaw → ℝ := fun ν =>
      (k : ℝ) + ∑' r : ℕ, encBitK r ν
    have hEq_on : ∀ ν ∈ F_eq k, U_enc ν = U_k ν := by
      intro ν hν
      have hcard : (supp ν).card = k := hν
      unfold U_enc encSeries encBit U_k encBitK
      simp only [hcard]
    have hmeas_piece : ∀ (r : ℕ), Measurable (fun x : F_eq k => encBitK r x.1) := by
      intro r
      have hj : r % (2 * k) < 2 * k := Nat.mod_lt r (by omega)
      have hcoord_cont : Continuous (fun x : F_eq k => encCoord x.1 (r % (2 * k))) := by
        unfold encCoord
        split_ifs
        · have hat := (continuousOn_atomAt_and_weightAt k (r % (2 * k) / 2) (by omega)).1
          have hsig : Continuous sigmoid :=
            (Real.continuous_arctan.div_const Real.pi).add continuous_const
          exact hsig.comp (continuousOn_iff_continuous_restrict.mp hat)
        · have hwt := (continuousOn_atomAt_and_weightAt k (r % (2 * k) / 2) (by omega)).2
          exact (continuousOn_iff_continuous_restrict.mp hwt).div_const 2
      have hcoord_meas : Measurable (fun x : F_eq k => encCoord x.1 (r % (2 * k))) :=
        hcoord_cont.measurable
      exact ((measurable_binDigit (r / (2 * k))).comp hcoord_meas).mul measurable_const
    have hmeas_Uk_sub : Measurable (fun x : F_eq k => U_k x.1) := by
      have hpart : ∀ N : ℕ, Measurable (fun x : F_eq k => ∑ r ∈ Finset.range N, encBitK r x.1) :=
        fun N => Finset.measurable_sum _ (fun r _ => hmeas_piece r)
      have htend : ∀ x : F_eq k,
          Filter.Tendsto (fun N => ∑ r ∈ Finset.range N, encBitK r x.1)
            Filter.atTop (nhds (∑' r : ℕ, encBitK r x.1)) := by
        intro x
        have hsum : Summable (fun r => encBitK r x.1) := by
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun r => ?_)
            summable_ternary_geom
          dsimp only [encBitK]
          have hle : (binDigit (encCoord x.1 (r % (2 * k))) (r / (2 * k)) : ℝ) ≤ 1 := by
            exact_mod_cast binDigit_le_one _ _
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹) (r + 1)]
        exact hsum.hasSum.tendsto_sum_nat
      exact measurable_const.add (measurable_of_tendsto_real hpart htend)
    have hpre : F_eq k ∩ U_enc ⁻¹' t = Subtype.val '' ((fun x : F_eq k => U_k x.1) ⁻¹' t) := by
      ext ν
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · rintro ⟨hν, htν⟩
        exact ⟨hν, by rw [← hEq_on ν hν]; exact htν⟩
      · rintro ⟨hν, htν⟩
        exact ⟨hν, by rw [hEq_on ν hν]; exact htν⟩
    rw [hpre]
    exact (measurableSet_F_eq k).subtype_image (hmeas_Uk_sub ht)

-- Proposition 3.3: Explicit Borel-Measurable Lossless Encoding for m = 1
theorem proposition3_3_borel_encoding :
    ∃ U : ProbLaw → Fin 1 → ℝ,
      Function.Injective U ∧
      BellmanClosed U ∧
      @Measurable ProbLaw (Fin 1 → ℝ) weakBorel inferInstance U := by
  let U : ProbLaw → Fin 1 → ℝ := fun ν _ => U_enc ν
  refine ⟨U, ?_, ?_, ?_⟩
  · intro ν μ h
    exact U_enc_injective (congrFun h 0)
  · rw [bellmanClosed_iff_transInv_convexCongr]
    refine ⟨fun ν μ r h => by have := U_enc_injective (congrFun h 0); subst this; rfl,
      fun ν μ η t ht0 ht1 h => by have := U_enc_injective (congrFun h 0); subst this; rfl⟩
  · letI : MeasurableSpace ProbLaw := weakBorel
    exact measurable_pi_lambda _ (fun _ => measurable_U_enc)

-- Section 3B: Theorem 1 — Complete Algebraic Characterization of Bellman-Closed Maps

abbrev NonemptyFinset := {A : Finset ℝ // A.Nonempty}

def nfUnion (A B : NonemptyFinset) : NonemptyFinset :=
  ⟨A.1 ∪ B.1, A.2.mono Finset.subset_union_left⟩

def nfShift (r : ℝ) (A : NonemptyFinset) : NonemptyFinset :=
  ⟨A.1.image (· + r), A.2.image _⟩

def nfSingle (x : ℝ) : NonemptyFinset :=
  ⟨{x}, Finset.singleton_nonempty x⟩

def suppNF (ν : ProbLaw) : NonemptyFinset :=
  ⟨supp ν, supp_nonempty ν⟩

lemma nfShift_single (r x : ℝ) : nfShift r (nfSingle x) = nfSingle (x + r) := by
  apply Subtype.ext; simp [nfShift, nfSingle]

lemma suppNF_dirac (x : ℝ) : suppNF (dirac x) = nfSingle x := by
  apply Subtype.ext; exact supp_dirac x

lemma suppNF_shift (r : ℝ) (ν : ProbLaw) : suppNF (shift r ν) = nfShift r (suppNF ν) := by
  apply Subtype.ext; exact supp_shift r ν

lemma suppNF_mix2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ν μ : ProbLaw) :
    suppNF (mix2 t ht0.le ht1.le ν μ) = nfUnion (suppNF ν) (suppNF μ) := by
  apply Subtype.ext; exact supp_mix2 ht0 ht1 ν μ

-- Definition 3.1(1): Translation-invariant join-semilattice quotient of P_fin*(ℝ)
structure SemilatticeQuot where
  S : Type
  instSL : SemilatticeSup S
  T : ℝ → S → S
  T_zero : ∀ s, T 0 s = s
  T_add : ∀ r₁ r₂ s, T (r₁ + r₂) s = T r₁ (T r₂ s)
  T_sup : ∀ r s₁ s₂, T r (s₁ ⊔ s₂) = T r s₁ ⊔ T r s₂
  γ : NonemptyFinset → S
  γ_surj : Function.Surjective γ
  γ_union : ∀ A B, γ (nfUnion A B) = γ A ⊔ γ B
  γ_shift : ∀ r A, γ (nfShift r A) = T r (γ A)

attribute [instance] SemilatticeQuot.instSL

lemma SemilatticeQuot.T_mono (Q : SemilatticeQuot) (r : ℝ) {t s : Q.S} (hts : t ≤ s) :
    Q.T r t ≤ Q.T r s := by
  rw [← sup_eq_right] at hts ⊢
  rw [← Q.T_sup, hts]

lemma SemilatticeQuot.T_le_iff (Q : SemilatticeQuot) (r : ℝ) (t s : Q.S) :
    Q.T r t ≤ Q.T r s ↔ t ≤ s := by
  constructor
  · intro h
    have h' := Q.T_mono (-r) h
    rw [← Q.T_add, ← Q.T_add, neg_add_cancel, Q.T_zero, Q.T_zero] at h'
    exact h'
  · exact Q.T_mono r

lemma SemilatticeQuot.γ_mono (Q : SemilatticeQuot) {A B : NonemptyFinset} (hAB : A.1 ⊆ B.1) :
    Q.γ A ≤ Q.γ B := by
  have hunion : nfUnion A B = B := Subtype.ext (Finset.union_eq_right.mpr hAB)
  rw [← sup_eq_right, ← Q.γ_union, hunion]

lemma SemilatticeQuot.γ_single_le (Q : SemilatticeQuot) {A : NonemptyFinset} {x : ℝ}
    (hx : x ∈ A.1) : Q.γ (nfSingle x) ≤ Q.γ A :=
  Q.γ_mono (Finset.singleton_subset_iff.mpr hx)

def SemilatticeQuot.downset (Q : SemilatticeQuot) (s : Q.S) : Set ℝ :=
  {x : ℝ | Q.γ (nfSingle x) ≤ s}

lemma SemilatticeQuot.downset_mono (Q : SemilatticeQuot) {t s : Q.S} (hts : t ≤ s) :
    Q.downset t ⊆ Q.downset s :=
  fun _ hx => le_trans hx hts

lemma SemilatticeQuot.mem_downset_shift (Q : SemilatticeQuot) (r : ℝ) (s : Q.S) (x : ℝ) :
    x + r ∈ Q.downset (Q.T r s) ↔ x ∈ Q.downset s := by
  simp only [SemilatticeQuot.downset, Set.mem_setOf_eq, ← nfShift_single, Q.γ_shift, Q.T_le_iff]

lemma SemilatticeQuot.γ_biUnion (Q : SemilatticeQuot) {ι : Type*} (I : Finset ι)
    (hI : I.Nonempty) (f : ι → NonemptyFinset) :
    Q.γ ⟨I.biUnion (fun i => (f i).1), by
      obtain ⟨i, hi⟩ := hI
      obtain ⟨x, hx⟩ := (f i).2
      exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩⟩ =
      I.sup' hI (fun i => Q.γ (f i)) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp
  | cons i s hi hs ih =>
    have hsplit : (⟨(Finset.cons i s hi).biUnion (fun j => (f j).1), by
        obtain ⟨x, hx⟩ := (f i).2
        exact ⟨x, Finset.mem_biUnion.mpr ⟨i, Finset.mem_cons_self i s, hx⟩⟩⟩ : NonemptyFinset) =
        nfUnion (f i) ⟨s.biUnion (fun j => (f j).1), by
          obtain ⟨j, hj⟩ := hs
          obtain ⟨x, hx⟩ := (f j).2
          exact ⟨x, Finset.mem_biUnion.mpr ⟨j, hj, hx⟩⟩⟩ := by
      apply Subtype.ext
      simp [nfUnion]
    rw [hsplit, Q.γ_union, ih, Finset.sup'_cons]

-- Definition 3.1: Translation-Equivariant Affine Expectation Bundle
structure AffineExpectationBundle where
  base : SemilatticeQuot
  V : base.S → Type
  A : base.S → Type
  instACG : ∀ s, AddCommGroup (V s)
  instMod : ∀ s, Module ℝ (V s)
  instTors : ∀ s, AddTorsor (V s) (A s)
  φ : ∀ {t s : base.S}, t ≤ s → A t →ᵃ[ℝ] A s
  φ_id : ∀ s x, φ (le_refl s) x = x
  φ_comp : ∀ {t s u : base.S} (hts : t ≤ s) (hsu : s ≤ u) x,
    φ hsu (φ hts x) = φ (hts.trans hsu) x
  L : ∀ (r : ℝ) (s : base.S), A s ≃ᵃ[ℝ] A (base.T r s)
  L_zero : ∀ s x, φ (le_of_eq (base.T_zero s)) (L 0 s x) = x
  L_add : ∀ r₁ r₂ s x,
    φ (le_of_eq (base.T_add r₁ r₂ s)) (L (r₁ + r₂) s x) = L r₁ (base.T r₂ s) (L r₂ s x)
  L_φ : ∀ r {t s : base.S} (hts : t ≤ s) x,
    L r s (φ hts x) = φ (base.T_mono r hts) (L r t x)
  p₀ : A (base.γ (nfSingle 0))

attribute [instance] AffineExpectationBundle.instACG AffineExpectationBundle.instMod
  AffineExpectationBundle.instTors

lemma AffineExpectationBundle.φ_eq_inv (B : AffineExpectationBundle) {t s : B.base.S} (h : t = s)
    (x : B.A t) : B.φ (le_of_eq h.symm) (B.φ (le_of_eq h) x) = x := by
  rw [B.φ_comp, B.φ_id]

def AffineExpectationBundle.integrand (B : AffineExpectationBundle) (s : B.base.S) (x : ℝ)
    (hx : x ∈ B.base.downset s) : B.A s :=
  have hle : B.base.T x (B.base.γ (nfSingle 0)) ≤ s := by
    rw [← B.base.γ_shift, nfShift_single, zero_add]
    exact hx
  B.φ hle (B.L x (B.base.γ (nfSingle 0)) B.p₀)

lemma AffineExpectationBundle.integrand_φ (B : AffineExpectationBundle) {t s : B.base.S}
    (hts : t ≤ s) (x : ℝ) (hx : x ∈ B.base.downset t) :
    B.φ hts (B.integrand t x hx) = B.integrand s x (B.base.downset_mono hts hx) := by
  unfold AffineExpectationBundle.integrand
  rw [B.φ_comp]

lemma AffineExpectationBundle.integrand_shift (B : AffineExpectationBundle) (r : ℝ)
    {t s : B.base.S} (hts : B.base.T r t ≤ s) (x : ℝ) (hx : x ∈ B.base.downset t) :
    B.φ hts (B.L r t (B.integrand t x hx)) =
      B.integrand s (x + r) (B.base.downset_mono hts ((B.base.mem_downset_shift r t x).mpr hx)) := by
  unfold AffineExpectationBundle.integrand
  rw [B.L_φ, B.φ_comp]
  have hL : B.L r (B.base.T x (B.base.γ (nfSingle 0))) (B.L x (B.base.γ (nfSingle 0)) B.p₀) =
      B.φ (le_of_eq (B.base.T_add r x (B.base.γ (nfSingle 0))))
        (B.L (r + x) (B.base.γ (nfSingle 0)) B.p₀) :=
    (B.L_add r x (B.base.γ (nfSingle 0)) B.p₀).symm
  rw [hL, B.φ_comp]
  have hcomm : r + x = x + r := add_comm r x
  have haux : ∀ (y₁ y₂ : ℝ) (hy : y₁ = y₂)
      (h₁ : B.base.T y₁ (B.base.γ (nfSingle 0)) ≤ s)
      (h₂ : B.base.T y₂ (B.base.γ (nfSingle 0)) ≤ s),
      B.φ h₁ (B.L y₁ (B.base.γ (nfSingle 0)) B.p₀) =
        B.φ h₂ (B.L y₂ (B.base.γ (nfSingle 0)) B.p₀) := by
    rintro y₁ _ rfl h₁ h₂; rfl
  exact haux (r + x) (x + r) hcomm _ _

def AffineExpectationBundle.defaultPt (B : AffineExpectationBundle) (s : B.base.S) : B.A s :=
  let A := Classical.choose (B.base.γ_surj s)
  let hA : B.base.γ A = s := Classical.choose_spec (B.base.γ_surj s)
  let x := Classical.choose A.2
  let hx : x ∈ A.1 := Classical.choose_spec A.2
  B.integrand s x (by
    change B.base.γ (nfSingle x) ≤ s
    rw [← hA]
    exact B.base.γ_single_le hx)

def AffineExpectationBundle.integrandExt (B : AffineExpectationBundle) (s : B.base.S) (x : ℝ) :
    B.A s :=
  if hx : x ∈ B.base.downset s then B.integrand s x hx else B.defaultPt s

def AffineExpectationBundle.evalFiber (B : AffineExpectationBundle) (ν : ProbLaw) :
    B.A (B.base.γ (suppNF ν)) :=
  Finset.affineCombination ℝ (supp ν) (B.integrandExt (B.base.γ (suppNF ν))) ν.1

def AffineExpectationBundle.eval (B : AffineExpectationBundle) (ν : ProbLaw) :
    Σ s : B.base.S, B.A s :=
  ⟨B.base.γ (suppNF ν), B.evalFiber ν⟩

lemma AffineExpectationBundle.evalFiber_dirac (B : AffineExpectationBundle) (x : ℝ) :
    B.evalFiber (dirac x) =
      B.integrand (B.base.γ (suppNF (dirac x))) x (by
        change B.base.γ (nfSingle x) ≤ B.base.γ (suppNF (dirac x))
        rw [suppNF_dirac]) := by
  unfold AffineExpectationBundle.evalFiber
  have hsum : ∑ y ∈ supp (dirac x), (dirac x).1 y = 1 := (dirac x).sum_eq
  let s := B.base.γ (suppNF (dirac x))
  let q₀ := B.defaultPt s
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hsum q₀,
      Finset.weightedVSubOfPoint_apply, supp_dirac, Finset.sum_singleton]
  have hdx : (dirac x).1 x = 1 := by simp [dirac_apply]
  have hmem : x ∈ B.base.downset s := by
    change B.base.γ (nfSingle x) ≤ s; simp [s, suppNF_dirac]
  rw [hdx, one_smul, vsub_vadd]
  change (if hx : x ∈ B.base.downset s then B.integrand s x hx else B.defaultPt s) = _
  rw [dif_pos hmem]

-- Universal Explicit Bellman Recursion (Equation 3.1)
theorem AffineExpectationBundle.eval_mix (B : AffineExpectationBundle) {n : ℕ}
    (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) (r : Fin n → ℝ) (ν : Fin n → ProbLaw) :
    let Ipos := Finset.univ.filter (fun i : Fin n => 0 < p i)
    have hIpos : Ipos.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ∑ i : Fin n, p i = 0 := Finset.sum_eq_zero (fun i _ => by
        rcases eq_or_lt_of_le (hp.1 i) with hi | hi
        · exact hi.symm
        · exfalso
          have : i ∈ Ipos := by simp [Ipos, hi]
          rw [h] at this
          exact Finset.notMem_empty i this)
      linarith [hp.2]
    let s := Ipos.sup' hIpos (fun i => B.base.T (r i) (B.base.γ (suppNF (ν i))))
    B.eval (mix p hp r ν) =
      ⟨s, Finset.affineCombination ℝ Ipos
        (fun i => if hi : i ∈ Ipos then
          B.φ (Finset.le_sup' (fun j => B.base.T (r j) (B.base.γ (suppNF (ν j)))) hi)
            (B.L (r i) (B.base.γ (suppNF (ν i))) (B.evalFiber (ν i)))
        else B.defaultPt s) p⟩ := by
  intro Ipos hIpos s
  have hs : B.base.γ (suppNF (mix p hp r ν)) = s := by
    have heq : suppNF (mix p hp r ν) =
        ⟨Ipos.biUnion (fun i => (nfShift (r i) (suppNF (ν i))).1), by
          obtain ⟨i, hi⟩ := hIpos
          obtain ⟨x, hx⟩ := (nfShift (r i) (suppNF (ν i))).2
          exact ⟨x, Finset.mem_biUnion.mpr ⟨i, hi, hx⟩⟩⟩ := by
      apply Subtype.ext
      exact supp_mix p hp r ν
    rw [heq, B.base.γ_biUnion Ipos hIpos (fun i => nfShift (r i) (suppNF (ν i)))]
    exact Finset.sup'_congr hIpos rfl (fun i _ => B.base.γ_shift (r i) (suppNF (ν i)))
  have hsum_Ipos : ∑ i ∈ Ipos, p i = 1 := by
    rw [← hp.2]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
    simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hp.1 i)
  apply Sigma.ext hs
  -- Rewrite LHS transport along hs using φ (le_of_eq hs)
  have hgoal_eq : B.φ (le_of_eq hs) (B.evalFiber (mix p hp r ν)) =
      Finset.affineCombination ℝ Ipos
        (fun i => if hi : i ∈ Ipos then
          B.φ (Finset.le_sup' (fun j => B.base.T (r j) (B.base.γ (suppNF (ν j)))) hi)
            (B.L (r i) (B.base.γ (suppNF (ν i))) (B.evalFiber (ν i)))
        else B.defaultPt s) p := by
    -- Compute LHS by pushing φ (le_of_eq hs) inside affineCombination
    have hL_sum : ∑ y ∈ supp (mix p hp r ν), (mix p hp r ν).1 y = 1 := (mix p hp r ν).sum_eq
    have hLHS : B.φ (le_of_eq hs) (B.evalFiber (mix p hp r ν)) =
        Finset.affineCombination ℝ (supp (mix p hp r ν)) (B.integrandExt s) (mix p hp r ν).1 := by
      unfold AffineExpectationBundle.evalFiber
      rw [Finset.map_affineCombination _ _ _ hL_sum]
      refine Finset.affineCombination_congr (supp (mix p hp r ν)) (fun _ _ => rfl) (fun y hy => ?_)
      have hy1 : y ∈ B.base.downset (B.base.γ (suppNF (mix p hp r ν))) :=
        B.base.γ_single_le hy
      have hy2 : y ∈ B.base.downset s := B.base.downset_mono (le_of_eq hs) hy1
      simp only [Function.comp_apply, AffineExpectationBundle.integrandExt, dif_pos hy1, dif_pos hy2]
      exact B.integrand_φ (le_of_eq hs) y hy1
    rw [hLHS]
    -- Compare both affineCombinations in B.A s by subtracting basepoint q₀ := B.defaultPt s
    let q₀ := B.defaultPt s
    apply vsub_left_cancel (p := q₀)
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hL_sum q₀,
        Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hsum_Ipos q₀,
        vadd_vsub, vadd_vsub,
        Finset.weightedVSubOfPoint_apply, Finset.weightedVSubOfPoint_apply]
    -- Rewrite LHS as Finsupp.linearCombination on (mix p hp r ν).1
    have hlc_L : ∑ y ∈ supp (mix p hp r ν), (mix p hp r ν).1 y • (B.integrandExt s y -ᵥ q₀) =
        Finsupp.linearCombination ℝ (fun y => B.integrandExt s y -ᵥ q₀) (mix p hp r ν).1 := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, supp]
    rw [hlc_L]
    change Finsupp.linearCombination ℝ (fun y => B.integrandExt s y -ᵥ q₀)
        (∑ i : Fin n, p i • (shift (r i) (ν i)).1) = _
    rw [map_sum]
    have hsum_filt : ∑ i : Fin n,
        Finsupp.linearCombination ℝ (fun y => B.integrandExt s y -ᵥ q₀)
          (p i • (shift (r i) (ν i)).1) =
        ∑ i ∈ Ipos, p i • Finsupp.linearCombination ℝ (fun y => B.integrandExt s y -ᵥ q₀)
          (shift (r i) (ν i)).1 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => 0 < p i) Finset.univ)]
      · refine Finset.sum_congr rfl (fun i _ => by rw [map_smul])
      · intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        have hpi0 : p i = 0 := le_antisymm hi (hp.1 i)
        rw [hpi0, zero_smul, map_zero]
    rw [hsum_filt]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [dif_pos hi]
    congr 1
    -- For fixed i ∈ Ipos, expand Finsupp.linearCombination on shift (r i) (ν i)
    have hshift_lc :
        Finsupp.linearCombination ℝ (fun y => B.integrandExt s y -ᵥ q₀) (shift (r i) (ν i)).1 =
        ∑ x ∈ supp (ν i), (ν i).1 x • (B.integrandExt s (x + r i) -ᵥ q₀) := by
      rw [Finsupp.linearCombination_apply]
      change (Finsupp.mapDomain (· + r i) (ν i).1).sum (fun y w => w • (B.integrandExt s y -ᵥ q₀)) = _
      rw [Finsupp.sum_mapDomain_index]
      · rfl
      · intro _; simp
      · intro _ _ _; rw [add_smul]
    rw [hshift_lc]
    let si := B.base.γ (suppNF (ν i))
    have hle_i : B.base.T (r i) si ≤ s :=
      Finset.le_sup' (fun j => B.base.T (r j) (B.base.γ (suppNF (ν j)))) hi
    have hsum_i : ∑ x ∈ supp (ν i), (ν i).1 x = 1 := (ν i).sum_eq
    let F_i : B.A si →ᵃ[ℝ] B.A s := (B.φ hle_i).comp (B.L (r i) si).toAffineMap
    have hmap : F_i (B.evalFiber (ν i)) =
        Finset.affineCombination ℝ (supp (ν i)) (fun x => B.integrandExt s (x + r i)) (ν i).1 := by
      unfold AffineExpectationBundle.evalFiber
      rw [Finset.map_affineCombination _ _ _ hsum_i]
      refine Finset.affineCombination_congr (supp (ν i)) (fun _ _ => rfl) (fun x hx => ?_)
      have hx_t : x ∈ B.base.downset (B.base.γ (suppNF (ν i))) := B.base.γ_single_le hx
      have hx_s : x + r i ∈ B.base.downset s :=
        B.base.downset_mono hle_i ((B.base.mem_downset_shift (r i) si x).mpr hx_t)
      simp only [Function.comp_apply, F_i, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap,
        AffineExpectationBundle.integrandExt, dif_pos hx_t, dif_pos hx_s]
      exact B.integrand_shift (r i) hle_i x hx_t
    have hrhs : B.φ hle_i (B.L (r i) si (B.evalFiber (ν i))) -ᵥ q₀ =
        ∑ x ∈ supp (ν i), (ν i).1 x • (B.integrandExt s (x + r i) -ᵥ q₀) := by
      change F_i (B.evalFiber (ν i)) -ᵥ q₀ = _
      rw [hmap, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hsum_i q₀,
        vadd_vsub, Finset.weightedVSubOfPoint_apply]
    exact hrhs.symm
  -- Transport hgoal_eq into HEq along hs
  have hheq : ∀ (s1 s2 : B.base.S) (h : s1 = s2) (a : B.A s1) (b : B.A s2),
      B.φ (le_of_eq h) a = b → HEq a b := by
    rintro s1 _ rfl a b hab
    rw [B.φ_id] at hab; rw [hab]
  exact hheq _ _ hs _ _ hgoal_eq

-- Canonical (minimal) bundle property (Definition 3.1)
def AffineExpectationBundle.fiberImage (B : AffineExpectationBundle) (s : B.base.S) : Set (B.A s) :=
  {v : B.A s | ∃ ν : ProbLaw, ∃ h : B.base.γ (suppNF ν) = s, B.φ (le_of_eq h) (B.evalFiber ν) = v}

def AffineExpectationBundle.IsCanonical (B : AffineExpectationBundle) : Prop :=
  ∀ s : B.base.S,
    (∀ u ∈ B.fiberImage s, ∀ v ∈ B.fiberImage s,
      ∃ w ∈ B.fiberImage s, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        v = AffineMap.lineMap u w t) ∧
    affineSpan ℝ (B.fiberImage s) = ⊤

-- Bundle isomorphism (Definition 3.1)
structure BundleIso (B B' : AffineExpectationBundle) where
  α : B.base.S ≃o B'.base.S
  α_γ : ∀ A : NonemptyFinset, α (B.base.γ A) = B'.base.γ A
  ψ : ∀ s : B.base.S, B.A s ≃ᵃ[ℝ] B'.A (α s)
  ψ_φ : ∀ {t s : B.base.S} (hts : t ≤ s) (x : B.A t),
    ψ s (B.φ hts x) = B'.φ (α.monotone hts) (ψ t x)
  ψ_L : ∀ (r : ℝ) (s : B.base.S) (x : B.A s),
    B'.φ (le_of_eq (by
      obtain ⟨A, rfl⟩ := B.base.γ_surj s
      rw [← B.base.γ_shift, α_γ, B'.base.γ_shift, α_γ]))
      (ψ (B.base.T r s) (B.L r s x)) =
      B'.L r (α s) (ψ s x)
  ψ_p₀ : B'.φ (le_of_eq (α_γ (nfSingle 0))) (ψ (B.base.γ (nfSingle 0)) B.p₀) = B'.p₀

-- Definition 3.2: Translation-Equivariant Presheaf of Expected-Utility Spaces
structure ExpectedUtilityPresheaf where
  base : SemilatticeQuot
  W : ∀ s : base.S, Submodule ℝ (base.downset s → ℝ)
  one_mem : ∀ s, (fun _ : base.downset s => (1 : ℝ)) ∈ W s
  restrict_mem : ∀ {t s : base.S} (hts : t ≤ s) (f : base.downset s → ℝ),
    f ∈ W s → (fun x : base.downset t => f ⟨x.1, base.downset_mono hts x.2⟩) ∈ W t
  shift_mem : ∀ (r : ℝ) (s : base.S) (f : base.downset (base.T r s) → ℝ),
    f ∈ W (base.T r s) ↔
      (fun x : base.downset s => f ⟨x.1 + r, (base.mem_downset_shift r s x.1).mpr x.2⟩) ∈ W s

def ExpectedUtilityPresheaf.expectOn (P : ExpectedUtilityPresheaf) (s : P.base.S)
    (f : P.base.downset s → ℝ) (ν : ProbLaw) : ℝ :=
  expect (fun x => if hx : x ∈ P.base.downset s then f ⟨x, hx⟩ else 0) ν

-- Helper: linear functional separating v ∉ I in a real vector space
lemma exists_linearMap_vanishing_on_ne_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    (I : Submodule ℝ M) {v : M} (hv : v ∉ I) :
    ∃ φ : M →ₗ[ℝ] ℝ, (∀ u ∈ I, φ u = 0) ∧ φ v ≠ 0 := by
  obtain ⟨J, hIJ⟩ := Submodule.exists_isCompl I
  have hv_mem : v ∈ I ⊔ J := by rw [hIJ.sup_eq_top]; trivial
  rw [Submodule.mem_sup] at hv_mem
  obtain ⟨u, hu, w, hw, rfl⟩ := hv_mem
  have hw0 : w ≠ 0 := by
    intro h0; subst h0; rw [add_zero] at hv; exact hv hu
  let wJ : J := ⟨w, hw⟩
  have hwJ0 : wJ ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  let L : Submodule ℝ J := Submodule.span ℝ {wJ}
  obtain ⟨K, hLK⟩ := Submodule.exists_isCompl L
  let pJ : M →ₗ[ℝ] J := Submodule.linearProjOfIsCompl J I hIJ.symm
  let pL : J →ₗ[ℝ] L := Submodule.linearProjOfIsCompl L K hLK
  let eL : ℝ ≃ₗ[ℝ] L := LinearEquiv.toSpanNonzeroSingleton ℝ J wJ hwJ0
  let φ : M →ₗ[ℝ] ℝ := (eL.symm.toLinearMap.comp pL).comp pJ
  refine ⟨φ, ?_, ?_⟩
  · intro z hz
    simp only [φ, LinearMap.comp_apply]
    have hp : pJ z = 0 := Submodule.linearProjOfIsCompl_apply_right hIJ.symm ⟨z, hz⟩
    rw [hp, map_zero, map_zero]
  · simp only [φ, LinearMap.comp_apply]
    have hpJ : pJ (u + w) = wJ := by
      rw [map_add, Submodule.linearProjOfIsCompl_apply_right hIJ.symm ⟨u, hu⟩, zero_add]
      exact Submodule.linearProjOfIsCompl_apply_left hIJ.symm wJ
    have hpL : pL wJ = ⟨wJ, Submodule.subset_span rfl⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hLK ⟨wJ, Submodule.subset_span rfl⟩
    have he1 : eL 1 = ⟨wJ, Submodule.subset_span rfl⟩ := by
      apply Subtype.ext
      change (1 : ℝ) • wJ = wJ
      exact one_smul ℝ wJ
    rw [hpJ, hpL, ← he1]
    change eL.symm (eL 1) ≠ 0
    rw [LinearEquiv.symm_apply_apply]
    exact one_ne_zero

-- Construction of the Canonical Bundle B_U and Dual Presheaf for a TransInvConvexCongr map U
section CanonicalConstruction

variable {m : ℕ} {U : ProbLaw → Fin m → ℝ}

def relLe (U : ProbLaw → Fin m → ℝ) (ν μ : ProbLaw) : Prop :=
  ∃ (η : ProbLaw) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1), U μ = U (mix2 t ht0.le ht1.le ν η)

def relApprox (U : ProbLaw → Fin m → ℝ) (ν μ : ProbLaw) : Prop :=
  relLe U ν μ ∧ relLe U μ ν

lemma relLe_refl (ν : ProbLaw) : relLe U ν ν :=
  ⟨ν, 1 / 2, by norm_num, by norm_num, by rw [mix2_self]⟩

lemma relLe_congr {ν ν' μ μ' : ProbLaw} (hU : TransInvConvexCongr U)
    (hν : U ν' = U ν) (hμ : U μ' = U μ) (h : relLe U ν μ) : relLe U ν' μ' := by
  obtain ⟨η, t, ht0, ht1, heq⟩ := h
  refine ⟨η, t, ht0, ht1, ?_⟩
  rw [hμ, heq]
  exact hU.2 ν ν' η t ht0 ht1 hν.symm

lemma relLe_trans (hU : TransInvConvexCongr U) {ν μ ζ : ProbLaw}
    (h1 : relLe U ν μ) (h2 : relLe U μ ζ) : relLe U ν ζ := by
  obtain ⟨η₁, lam, hl0, hl1, heq1⟩ := h1
  obtain ⟨η₂, th, hth0, hth1, heq2⟩ := h2
  let gam := 1 - (1 - th) * (1 - lam)
  have hgam0 : 0 < gam := by dsimp [gam]; nlinarith
  have hgam1 : gam < 1 := by dsimp [gam]; nlinarith
  let w := th / gam
  have hw0 : 0 < w := div_pos hth0 hgam0
  have hw1 : w < 1 := (div_lt_one hgam0).mpr (by dsimp [gam]; nlinarith)
  let η₃ := mix2 w hw0.le hw1.le η₁ η₂
  refine ⟨η₃, gam, hgam0, hgam1, ?_⟩
  have hstep : U ζ = U (mix2 th hth0.le hth1.le (mix2 lam hl0.le hl1.le ν η₁) η₂) := by
    rw [heq2]
    exact hU.2 μ (mix2 lam hl0.le hl1.le ν η₁) η₂ th hth0 hth1 heq1
  rw [hstep]
  congr 1
  apply ProbLaw.ext
  ext x
  simp only [mix2, η₃, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have h1mw : gam * (1 - w) = (1 - th) * lam := by
    have hgw' : gam * w = th := mul_div_cancel₀ th hgam0.ne'
    have hgam_def : gam = 1 - (1 - th) * (1 - lam) := rfl
    linarith
  have hgw : gam * w = th := mul_div_cancel₀ th hgam0.ne'
  have h1mg : 1 - gam = (1 - th) * (1 - lam) := by dsimp [gam]; ring
  calc (1 - th) * ((1 - lam) * ν.1 x + lam * η₁.1 x) + th * η₂.1 x
      = ((1 - th) * (1 - lam)) * ν.1 x + ((1 - th) * lam) * η₁.1 x + th * η₂.1 x := by ring
    _ = (1 - gam) * ν.1 x + (gam * (1 - w)) * η₁.1 x + (gam * w) * η₂.1 x := by
          rw [← h1mg, ← h1mw, ← hgw]
    _ = (1 - gam) * ν.1 x + gam * ((1 - w) * η₁.1 x + w * η₂.1 x) := by ring

lemma relLe_shift (hU : TransInvConvexCongr U) {ν μ : ProbLaw} (r : ℝ)
    (h : relLe U ν μ) : relLe U (shift r ν) (shift r μ) := by
  obtain ⟨η, t, ht0, ht1, heq⟩ := h
  refine ⟨shift r η, t, ht0, ht1, ?_⟩
  rw [← shift_mix2]
  exact hU.1 _ _ r heq

lemma relLe_mix2 (hU : TransInvConvexCongr U) {ν μ : ProbLaw} (ζ : ProbLaw)
    {th : ℝ} (hth0 : 0 < th) (hth1 : th < 1) (h : relLe U ν μ) :
    relLe U (mix2 th hth0.le hth1.le ν ζ) (mix2 th hth0.le hth1.le μ ζ) := by
  obtain ⟨η, lam, hl0, hl1, heq⟩ := h
  refine ⟨mix2 th hth0.le hth1.le η ζ, lam, hl0, hl1, ?_⟩
  have h1 := hU.2 μ (mix2 lam hl0.le hl1.le ν η) ζ th hth0 hth1 heq
  rw [h1]
  congr 1
  apply ProbLaw.ext
  ext x
  simp only [mix2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

lemma relLe_mix2_left {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ν μ : ProbLaw) :
    relLe U ν (mix2 t ht0.le ht1.le ν μ) :=
  ⟨μ, t, ht0, ht1, rfl⟩

lemma relLe_mix2_right {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ν μ : ProbLaw) :
    relLe U μ (mix2 t ht0.le ht1.le ν μ) :=
  ⟨ν, 1 - t, sub_pos.mpr ht1, sub_lt_self 1 ht0, by rw [← mix2_comm]⟩

def approxSetoid (hU : TransInvConvexCongr U) : Setoid ProbLaw where
  r := relApprox U
  iseqv :=
    ⟨fun ν => ⟨relLe_refl ν, relLe_refl ν⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h1 h2 => ⟨relLe_trans hU h1.1 h2.1, relLe_trans hU h2.2 h1.2⟩⟩

def CanonS (hU : TransInvConvexCongr U) : Type :=
  Quotient (approxSetoid hU)

def canonProj (hU : TransInvConvexCongr U) (ν : ProbLaw) : CanonS hU :=
  Quotient.mk (approxSetoid hU) ν

lemma canonProj_eq_iff (hU : TransInvConvexCongr U) (ν μ : ProbLaw) :
    canonProj hU ν = canonProj hU μ ↔ relApprox U ν μ :=
  Quotient.eq (r := approxSetoid hU)

def canonLe (hU : TransInvConvexCongr U) : CanonS hU → CanonS hU → Prop :=
  Quotient.lift₂ (relLe U) (fun _ _ _ _ h1 h2 => propext
    ⟨fun h => relLe_trans hU h1.2 (relLe_trans hU h h2.1),
     fun h => relLe_trans hU h1.1 (relLe_trans hU h h2.2)⟩)

def canonSup (hU : TransInvConvexCongr U) : CanonS hU → CanonS hU → CanonS hU :=
  Quotient.lift₂ (fun ν μ => canonProj hU (mix2 (1 / 2) (by norm_num) (by norm_num) ν μ))
    (fun ν₁ μ₁ ν₂ μ₂ h1 h2 => by
      apply Quotient.sound
      have hL1 := relLe_mix2 hU μ₁ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h1.1
      have hL2 : relLe U (mix2 (1 / 2) (by norm_num) (by norm_num) ν₂ μ₁)
          (mix2 (1 / 2) (by norm_num) (by norm_num) ν₂ μ₂) := by
        rw [mix2_comm, mix2_comm (ν := ν₂) (μ := μ₂)]
        exact relLe_mix2 hU ν₂ (by norm_num) (by norm_num) h2.1
      have hR1 := relLe_mix2 hU μ₂ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h1.2
      have hR2 : relLe U (mix2 (1 / 2) (by norm_num) (by norm_num) ν₁ μ₂)
          (mix2 (1 / 2) (by norm_num) (by norm_num) ν₁ μ₁) := by
        rw [mix2_comm, mix2_comm (ν := ν₁) (μ := μ₁)]
        exact relLe_mix2 hU ν₁ (by norm_num) (by norm_num) h2.2
      exact ⟨relLe_trans hU hL1 hL2, relLe_trans hU hR1 hR2⟩)

def canonSL (hU : TransInvConvexCongr U) : SemilatticeSup (CanonS hU) where
  le := canonLe hU
  sup := canonSup hU
  le_refl x := Quotient.inductionOn x (fun ν => relLe_refl ν)
  le_trans x y z := Quotient.inductionOn₃ x y z (fun _ _ _ h1 h2 => relLe_trans hU h1 h2)
  le_antisymm x y := Quotient.inductionOn₂ x y (fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩)
  le_sup_left x y := Quotient.inductionOn₂ x y (fun ν μ => relLe_mix2_left (by norm_num) (by norm_num) ν μ)
  le_sup_right x y := Quotient.inductionOn₂ x y (fun ν μ => relLe_mix2_right (by norm_num) (by norm_num) ν μ)
  sup_le x y z := Quotient.inductionOn₃ x y z (fun ν μ ζ h1 h2 => by
    have s1 := relLe_mix2 hU μ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h1
    have s2 : relLe U (mix2 (1 / 2) (by norm_num) (by norm_num) ζ μ)
        (mix2 (1 / 2) (by norm_num) (by norm_num) ζ ζ) := by
      rw [mix2_comm, mix2_comm (ν := ζ) (μ := ζ)]
      exact relLe_mix2 hU ζ (by norm_num) (by norm_num) h2
    rw [mix2_self] at s2
    exact relLe_trans hU s1 s2)

lemma canonProj_mix2 (hU : TransInvConvexCongr U) (ν μ : ProbLaw)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    letI := canonSL hU
    canonProj hU (mix2 t ht0.le ht1.le ν μ) = canonProj hU ν ⊔ canonProj hU μ := by
  letI := canonSL hU
  apply le_antisymm
  · -- mix2 t ν μ ⪯ mix2 (1/2) ν μ
    have h1 : relLe U ν (mix2 (1 / 2) (by norm_num) (by norm_num) ν μ) :=
      relLe_mix2_left (by norm_num) (by norm_num) ν μ
    have h2 : relLe U μ (mix2 (1 / 2) (by norm_num) (by norm_num) ν μ) :=
      relLe_mix2_right (by norm_num) (by norm_num) ν μ
    have s1 := relLe_mix2 hU μ ht0 ht1 h1
    have s2 : relLe U (mix2 t ht0.le ht1.le (mix2 (1 / 2) (by norm_num) (by norm_num) ν μ) μ)
        (mix2 t ht0.le ht1.le (mix2 (1 / 2) (by norm_num) (by norm_num) ν μ)
          (mix2 (1 / 2) (by norm_num) (by norm_num) ν μ)) := by
      rw [mix2_comm t ht0.le ht1.le _ μ, mix2_comm t ht0.le ht1.le _ (mix2 (1 / 2) _ _ ν μ)]
      exact relLe_mix2 hU _ (sub_pos.mpr ht1) (sub_lt_self 1 ht0) h2
    rw [mix2_self] at s2
    exact relLe_trans hU s1 s2
  · exact sup_le (relLe_mix2_left ht0 ht1 ν μ) (relLe_mix2_right ht0 ht1 ν μ)

def canonT (hU : TransInvConvexCongr U) (r : ℝ) : CanonS hU → CanonS hU :=
  Quotient.lift (fun ν => canonProj hU (shift r ν)) (fun _ _ h =>
    Quotient.sound ⟨relLe_shift hU r h.1, relLe_shift hU r h.2⟩)

lemma canonProj_eq_sup_supp (hU : TransInvConvexCongr U) (ν : ProbLaw) :
    letI := canonSL hU
    canonProj hU ν = (supp ν).sup' (supp_nonempty ν) (fun x => canonProj hU (dirac x)) := by
  letI := canonSL hU
  -- Strong induction on (supp ν).card
  suffices ∀ (k : ℕ) (μ : ProbLaw), (supp μ).card = k →
      canonProj hU μ = (supp μ).sup' (supp_nonempty μ) (fun x => canonProj hU (dirac x)) by
    exact this (supp ν).card ν rfl
  intro k
  induction k with
  | zero =>
    intro μ h0
    exact absurd h0 (Finset.Nonempty.card_ne_zero (supp_nonempty μ))
  | succ k ih =>
    intro μ hcard
    cases k with
    | zero =>
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have hμ : μ = dirac x := by
        apply ProbLaw.ext
        ext y
        by_cases hy : y = x
        · subst hy
          have hsum := μ.sum_eq
          rw [Finsupp.sum] at hsum
          change ∑ z ∈ supp μ, μ.1 z = 1 at hsum
          rw [hx, Finset.sum_singleton] at hsum
          simp [dirac_apply, hsum]
        · have hy' : y ∉ supp μ := by rw [hx]; simp [hy]
          rw [Finsupp.notMem_support_iff.mp hy']
          simp [dirac_apply, Ne.symm hy]
      rw [hμ]
      have hsup1 : (supp (dirac x)).sup' (supp_nonempty (dirac x)) (fun z => canonProj hU (dirac z)) =
          ({x} : Finset ℝ).sup' (Finset.singleton_nonempty x) (fun z => canonProj hU (dirac z)) :=
        Finset.sup'_congr (supp_nonempty (dirac x)) (supp_dirac x) (fun _ _ => rfl)
      rw [hsup1, Finset.sup'_singleton]
    | succ k' =>
      obtain ⟨x, hx⟩ := supp_nonempty μ
      have hwx_pos : 0 < μ.1 x := (mem_supp_iff μ x).mp hx
      let s' := (supp μ).erase x
      have hs'_card : s'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hx, hcard]; omega
      have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
      have hwx_lt : μ.1 x < 1 := by
        obtain ⟨y, hy⟩ := hs'_ne
        have hy_supp : y ∈ supp μ := Finset.mem_of_mem_erase hy
        have hne : y ≠ x := Finset.ne_of_mem_erase hy
        have hwy_pos : 0 < μ.1 y := (mem_supp_iff μ y).mp hy_supp
        have hsum := μ.sum_eq
        rw [Finsupp.sum] at hsum
        change ∑ z ∈ supp μ, μ.1 z = 1 at hsum
        have hle : μ.1 x + μ.1 y ≤ ∑ z ∈ supp μ, μ.1 z := by
          have hsub : ({x, y} : Finset ℝ) ⊆ supp μ := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => μ.nonneg z)
          rwa [Finset.sum_pair hne.symm] at this
        linarith
      let rem := 1 - μ.1 x
      have hrem_pos : 0 < rem := sub_pos.mpr hwx_lt
      let μ' : ProbLaw :=
        ⟨rem⁻¹ • (μ.1 - Finsupp.single x (μ.1 x)),
          ⟨fun y => by
            simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul]
            apply mul_nonneg (inv_nonneg.mpr hrem_pos.le)
            split_ifs with hxy
            · subst hxy; linarith
            · rw [sub_zero]; exact μ.nonneg y,
           by
            rw [map_smul, map_sub, μ.aug_eq, aug_single, smul_eq_mul]
            exact inv_mul_cancel₀ hrem_pos.ne'⟩⟩
      have hsupp_μ' : supp μ' = s' := by
        ext y
        simp only [mem_supp_iff, s', Finset.mem_erase, μ', Finsupp.smul_apply, Finsupp.sub_apply,
          Finsupp.single_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp only [hxy, ↓reduceIte, sub_zero, mul_pos_iff_of_pos_left (inv_pos.mpr hrem_pos)]
          exact ⟨fun h => ⟨Ne.symm hxy, h⟩, fun h => h.2⟩
      have hμ_eq : μ = mix2 (1 - μ.1 x) hrem_pos.le (sub_le_self 1 hwx_pos.le) (dirac x) μ' := by
        apply ProbLaw.ext
        ext y
        simp only [mix2, dirac, μ', Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply,
          Finsupp.single_apply, smul_eq_mul, sub_sub_cancel]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp only [hxy, ↓reduceIte, mul_zero, zero_add, sub_zero]
          change μ.1 y = rem * (rem⁻¹ * μ.1 y)
          rw [← mul_assoc, mul_inv_cancel₀ hrem_pos.ne', one_mul]
      have hproj_μ' : canonProj hU μ' = s'.sup' hs'_ne (fun z => canonProj hU (dirac z)) := by
        have h := ih μ' (by rw [hsupp_μ', hs'_card])
        rw [h]
        exact Finset.sup'_congr (supp_nonempty μ') hsupp_μ' (fun _ _ => rfl)
      have hsup_split : (supp μ).sup' (supp_nonempty μ) (fun z => canonProj hU (dirac z)) =
          canonProj hU (dirac x) ⊔ s'.sup' hs'_ne (fun z => canonProj hU (dirac z)) := by
        have hins : insert x s' = supp μ := Finset.insert_erase hx
        calc (supp μ).sup' (supp_nonempty μ) (fun z => canonProj hU (dirac z))
            = (insert x s').sup' (Finset.insert_nonempty x s') (fun z => canonProj hU (dirac z)) :=
                Finset.sup'_congr (supp_nonempty μ) hins.symm (fun _ _ => rfl)
          _ = canonProj hU (dirac x) ⊔ s'.sup' hs'_ne (fun z => canonProj hU (dirac z)) :=
                Finset.sup'_insert hs'_ne _
      rw [hsup_split, ← hproj_μ', ← canonProj_mix2 hU (dirac x) μ' hrem_pos (sub_lt_self 1 hwx_pos)]
      exact congrArg (canonProj hU) hμ_eq

def canonBase (hU : TransInvConvexCongr U) : SemilatticeQuot where
  S := CanonS hU
  instSL := canonSL hU
  T := canonT hU
  T_zero s := Quotient.inductionOn s (fun ν => by
    change canonProj hU (shift 0 ν) = canonProj hU ν; rw [shift_zero])
  T_add r₁ r₂ s := Quotient.inductionOn s (fun ν => by
    change canonProj hU (shift (r₁ + r₂) ν) = canonProj hU (shift r₁ (shift r₂ ν))
    rw [shift_add])
  T_sup r s₁ s₂ := Quotient.inductionOn₂ s₁ s₂ (fun ν μ => by
    letI := canonSL hU
    change canonProj hU (shift r (mix2 (1 / 2) _ _ ν μ)) =
      canonProj hU (mix2 (1 / 2) _ _ (shift r ν) (shift r μ))
    rw [shift_mix2])
  γ A := letI := canonSL hU; A.1.sup' A.2 (fun x => canonProj hU (dirac x))
  γ_surj s := Quotient.inductionOn s (fun ν =>
    ⟨suppNF ν, (canonProj_eq_sup_supp hU ν).symm⟩)
  γ_union A B := by
    letI := canonSL hU
    exact Finset.sup'_union A.2 B.2 (fun x => canonProj hU (dirac x))
  γ_shift r A := by
    letI := canonSL hU
    obtain ⟨S_fin, hS_ne⟩ := A
    change (S_fin.image (· + r)).sup' (hS_ne.image _) (fun x => canonProj hU (dirac x)) =
      canonT hU r (S_fin.sup' hS_ne (fun x => canonProj hU (dirac x)))
    rw [Finset.sup'_image]
    induction hS_ne using Finset.Nonempty.cons_induction with
    | singleton x =>
      simp only [Finset.sup'_singleton, Function.comp_apply]
      change canonProj hU (dirac (x + r)) = canonProj hU (shift r (dirac x))
      rw [shift_dirac]
    | cons x s hx hs ih =>
      rw [Finset.sup'_cons hs, Finset.sup'_cons hs]
      have hsup : ∀ a b : CanonS hU, canonT hU r (a ⊔ b) = canonT hU r a ⊔ canonT hU r b :=
        fun a b => Quotient.inductionOn₂ a b (fun ν μ => by
          change canonProj hU (shift r (mix2 (1 / 2) _ _ ν μ)) =
            canonProj hU (mix2 (1 / 2) _ _ (shift r ν) (shift r μ))
          rw [shift_mix2])
      rw [hsup, ← ih]
      congr 1
      change canonProj hU (dirac (x + r)) = canonProj hU (shift r (dirac x))
      rw [shift_dirac]

lemma canonBase_γ_suppNF (hU : TransInvConvexCongr U) (ν : ProbLaw) :
    (canonBase hU).γ (suppNF ν) = canonProj hU ν :=
  (canonProj_eq_sup_supp hU ν).symm

-- Stratum F_s, subspaces I_s and E_s, and affine space A_s
def stratumSet (hU : TransInvConvexCongr U) (s : CanonS hU) : Set SignedMeas :=
  {v : SignedMeas | ∃ ν : ProbLaw, canonProj hU ν = s ∧ v = ν.1}

lemma convex_stratumSet (hU : TransInvConvexCongr U) (s : CanonS hU) :
    Convex ℝ (stratumSet hU s) := by
  letI := canonSL hU
  rintro _ ⟨ν, hν, rfl⟩ _ ⟨μ, hμ, rfl⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_smul, one_smul, zero_add]
    exact ⟨μ, hμ, rfl⟩
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    rw [ha1, zero_smul, one_smul, add_zero]
    exact ⟨ν, hν, rfl⟩
  have hb_lt : b < 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  refine ⟨mix2 b hb'.le hb_lt.le ν μ, ?_, ?_⟩
  · rw [canonProj_mix2 hU ν μ hb' hb_lt, hν, hμ, sup_idem]
  · simp [mix2, ha_eq]

def stratumCongr (hU : TransInvConvexCongr U) (s : CanonS hU) :
    ConvexCongruence (stratumSet hU s) (convex_stratumSet hU s) where
  rel a b := ∀ (ν μ : ProbLaw), ν.1 = a.1 → μ.1 = b.1 → U ν = U μ
  iseqv :=
    ⟨fun _ ν μ h1 h2 => by have : ν = μ := ProbLaw.ext (h1.trans h2.symm); rw [this],
     fun h ν μ h1 h2 => (h μ ν h2 h1).symm,
     fun {a b c} h1 h2 ν ζ hν hζ => by
       obtain ⟨μ, _, hμ⟩ := b.2
       exact (h1 ν μ hν hμ.symm).trans (h2 μ ζ hμ.symm hζ)⟩
  mix_compat a b c t ht0 ht1 hab ν μ hν hμ := by
    obtain ⟨νa, _, hνa⟩ := a.2
    obtain ⟨νb, _, hνb⟩ := b.2
    obtain ⟨νc, _, hνc⟩ := c.2
    have hUab : U νa = U νb := hab νa νb hνa.symm hνb.symm
    have h1 : ν = mix2 (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) νa νc := by
      apply ProbLaw.ext
      have hν' : ν.1 = t • a.1 + (1 - t) • c.1 := hν
      rw [hν', hνa, hνc]
      simp [mix2]
    have h2 : μ = mix2 (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) νb νc := by
      apply ProbLaw.ext
      have hμ' : μ.1 = t • b.1 + (1 - t) • c.1 := hμ
      rw [hμ', hνb, hνc]
      simp [mix2]
    rw [h1, h2]
    exact transInvConvexCongr_twoSided hU hUab rfl (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)

-- Step 2: Each stratum quotient Q_s is radially open, hence cancellative (Lemma 2.3)
lemma stratumCongr_isOpen (hU : TransInvConvexCongr U) (s : CanonS hU) :
    (stratumCongr hU s).quotientSpace.IsOpen := by
  letI := canonSL hU
  intro x y
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  obtain ⟨ν, hν, ha⟩ := a.2
  obtain ⟨μ, hμ, hb⟩ := b.2
  have happrox : relApprox U ν μ := (canonProj_eq_iff hU ν μ).mp (hν.trans hμ.symm)
  obtain ⟨η, lam, hl0, hl1, heq⟩ := happrox.1
  have hη_le : canonProj hU η ≤ s := by
    have hle1 : relLe U η (mix2 lam hl0.le hl1.le ν η) := relLe_mix2_right hl0 hl1 ν η
    have hle2 : relLe U η μ := relLe_congr hU rfl heq hle1
    rw [← hμ]
    exact hle2
  let aCoeff := (1 - lam) / 2
  have ha0 : 0 < aCoeff := by dsimp [aCoeff]; linarith
  have ha1 : aCoeff < 1 := by dsimp [aCoeff]; linarith
  let beta := (1 - lam) / (1 + lam)
  have hb0 : 0 < beta := div_pos (sub_pos.mpr hl1) (by linarith)
  have hb1 : beta < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let η' := mix2 (1 - aCoeff) (sub_nonneg.mpr ha1.le) (sub_le_self 1 ha0.le) ν η
  have hη'_s : canonProj hU η' = s := by
    rw [canonProj_mix2 hU ν η (sub_pos.mpr ha1) (sub_lt_self 1 ha0), hν]
    exact sup_eq_left.mpr hη_le
  let z : stratumSet hU s := ⟨η'.1, η', hη'_s, rfl⟩
  refine ⟨Quotient.mk (stratumCongr hU s).setoid z, beta, hb0, hb1, ?_⟩
  apply Quotient.sound
  intro ν₁ ν₂ h1 h2
  have hν₁ : ν₁ = μ := ProbLaw.ext (h1.trans hb)
  have hν₂ : ν₂ = mix2 lam hl0.le hl1.le ν η := by
    apply ProbLaw.ext
    rw [h2]
    dsimp only
    rw [ha]
    ext r
    simp only [z, η', mix2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, sub_sub_cancel]
    have hpos : 1 + lam ≠ 0 := by linarith
    have hc1 : beta + (1 - beta) * aCoeff = 1 - lam := by
      dsimp [beta, aCoeff]; field_simp [hpos]; ring
    have hc2 : (1 - beta) * (1 - aCoeff) = lam := by
      dsimp [beta, aCoeff]; field_simp [hpos]; ring
    calc beta * ν.1 r + (1 - beta) * (aCoeff * ν.1 r + (1 - aCoeff) * η.1 r)
        = (beta + (1 - beta) * aCoeff) * ν.1 r + ((1 - beta) * (1 - aCoeff)) * η.1 r := by ring
      _ = (1 - lam) * ν.1 r + lam * η.1 r := by rw [hc1, hc2]
  rw [hν₁, hν₂, heq]

-- Step 3: Subspaces I_s and E_s, affine spaces A_s, transition maps φ_{t,s}, and shifts L_{r,s}
def canonI (hU : TransInvConvexCongr U) (s : CanonS hU) : Submodule ℝ SignedMeas :=
  Submodule.span ℝ {v : SignedMeas |
    ∃ a b : stratumSet hU s, (stratumCongr hU s).rel a b ∧ v = a.1 - b.1}

def canonE (hU : TransInvConvexCongr U) (s : CanonS hU) : Submodule ℝ SignedMeas :=
  Submodule.span ℝ (stratumSet hU s)

lemma canonI_le_ker_aug (hU : TransInvConvexCongr U) (s : CanonS hU) :
    canonI hU s ≤ LinearMap.ker aug := by
  rw [canonI, Submodule.span_le]
  rintro v ⟨a, b, _, rfl⟩
  obtain ⟨ν, _, ha⟩ := a.2
  obtain ⟨μ, _, hb⟩ := b.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, ha, hb, ν.aug_eq, μ.aug_eq, sub_self]

lemma canonI_le_canonE (hU : TransInvConvexCongr U) (s : CanonS hU) :
    canonI hU s ≤ canonE hU s := by
  rw [canonI, Submodule.span_le]
  rintro v ⟨a, b, _, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span a.2) (Submodule.subset_span b.2)

-- Equation (3.3): For ν, μ ∈ F_s, U ν = U μ ↔ ν - μ ∈ I_s
lemma canon_eq_iff_sub_mem_I (hU : TransInvConvexCongr U) {s : CanonS hU}
    {ν μ : ProbLaw} (hν : canonProj hU ν = s) (hμ : canonProj hU μ = s) :
    U ν = U μ ↔ ν.1 - μ.1 ∈ canonI hU s := by
  have hcanc := open_convexSpace_cancellative _ (stratumCongr_isOpen hU s)
  let a : stratumSet hU s := ⟨ν.1, ν, hν, rfl⟩
  let b : stratumSet hU s := ⟨μ.1, μ, hμ, rfl⟩
  have hiff := cancellative_quotient_iff_mem_span (stratumCongr hU s) hcanc a b
  constructor
  · intro heq
    exact hiff.mp (fun ν' μ' h1 h2 => by
      have e1 : ν' = ν := ProbLaw.ext h1
      have e2 : μ' = μ := ProbLaw.ext h2
      rw [e1, e2, heq])
  · intro hmem
    exact hiff.mpr hmem ν μ rfl rfl

lemma canonE_mono (hU : TransInvConvexCongr U) {t s : CanonS hU}
    (hts : letI := canonSL hU; t ≤ s) : canonE hU t ≤ canonE hU s := by
  letI := canonSL hU
  obtain ⟨η, hη⟩ : ∃ η : ProbLaw, canonProj hU η = s := Quotient.inductionOn s (fun η => ⟨η, rfl⟩)
  rw [canonE, Submodule.span_le]
  rintro v ⟨ν, hν, rfl⟩
  let m' := mix2 (1 / 2) (by norm_num) (by norm_num) ν η
  have hm'_s : canonProj hU m' = s := by
    rw [canonProj_mix2 hU ν η (by norm_num) (by norm_num), hν, hη]
    exact sup_eq_right.mpr hts
  have h1 : m'.1 ∈ canonE hU s := Submodule.subset_span ⟨m', hm'_s, rfl⟩
  have h2 : η.1 ∈ canonE hU s := Submodule.subset_span ⟨η, hη, rfl⟩
  have hrec : ν.1 = (2 : ℝ) • m'.1 - η.1 := by
    ext x; simp [m', mix2]; ring
  rw [SetLike.mem_coe, hrec]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) h2

lemma canonI_mono (hU : TransInvConvexCongr U) {t s : CanonS hU}
    (hts : letI := canonSL hU; t ≤ s) : canonI hU t ≤ canonI hU s := by
  letI := canonSL hU
  obtain ⟨η, hη⟩ : ∃ η : ProbLaw, canonProj hU η = s := Quotient.inductionOn s (fun η => ⟨η, rfl⟩)
  rw [canonI, Submodule.span_le]
  rintro v ⟨a, b, hab, rfl⟩
  obtain ⟨α, hα, ha⟩ := a.2
  obtain ⟨β, hβ, hb⟩ := b.2
  have hUαβ : U α = U β := hab α β ha.symm hb.symm
  let mα := mix2 (1 / 2) (by norm_num) (by norm_num) α η
  let mβ := mix2 (1 / 2) (by norm_num) (by norm_num) β η
  have hmα_s : canonProj hU mα = s := by
    rw [canonProj_mix2 hU α η (by norm_num) (by norm_num), hα, hη, sup_eq_right.mpr hts]
  have hmβ_s : canonProj hU mβ = s := by
    rw [canonProj_mix2 hU β η (by norm_num) (by norm_num), hβ, hη, sup_eq_right.mpr hts]
  have hUm : U mα = U mβ := hU.2 α β η (1 / 2) (by norm_num) (by norm_num) hUαβ
  have hmem : mα.1 - mβ.1 ∈ canonI hU s := (canon_eq_iff_sub_mem_I hU hmα_s hmβ_s).mp hUm
  have heq : a.1 - b.1 = (2 : ℝ) • (mα.1 - mβ.1) := by
    rw [ha, hb]; ext x; simp [mα, mβ, mix2]; ring
  rw [SetLike.mem_coe, heq]
  exact Submodule.smul_mem _ _ hmem

lemma shiftLin_canonE (hU : TransInvConvexCongr U) (r : ℝ) (s : CanonS hU) :
    (canonE hU s).map (shiftLin r) = canonE hU (canonT hU r s) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, canonE, Submodule.span_le]
    rintro v ⟨ν, hν, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨shift r ν, ?_, rfl⟩
    rw [← hν]; rfl
  · rw [canonE, Submodule.span_le]
    rintro v ⟨ν, hν, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨(shift (-r) ν).1, Submodule.subset_span ⟨shift (-r) ν, ?_, rfl⟩, ?_⟩
    · have h1 : canonT hU (-r) (canonProj hU ν) = canonT hU (-r) (canonT hU r s) :=
        congrArg (canonT hU (-r)) hν
      have h2 : canonT hU (-r) (canonT hU r s) = s := by
        change (canonBase hU).T (-r) ((canonBase hU).T r s) = s
        rw [← (canonBase hU).T_add, neg_add_cancel, (canonBase hU).T_zero]
      exact h1.trans h2
    · change shiftLin r (shiftLin (-r) ν.1) = ν.1
      rw [← shiftLin_add, add_neg_cancel, shiftLin_zero]

lemma shiftLin_canonI (hU : TransInvConvexCongr U) (r : ℝ) (s : CanonS hU) :
    (canonI hU s).map (shiftLin r) = canonI hU (canonT hU r s) := by
  have hle : ∀ (r' : ℝ) (s' : CanonS hU),
      (canonI hU s').map (shiftLin r') ≤ canonI hU (canonT hU r' s') := by
    intro r' s'
    rw [Submodule.map_le_iff_le_comap, canonI, Submodule.span_le]
    rintro v ⟨a, b, hab, rfl⟩
    obtain ⟨α, hα, ha⟩ := a.2
    obtain ⟨β, hβ, hb⟩ := b.2
    have hUαβ : U α = U β := hab α β ha.symm hb.symm
    have hUs : U (shift r' α) = U (shift r' β) := hU.1 α β r' hUαβ
    have hα' : canonProj hU (shift r' α) = canonT hU r' s' := by rw [← hα]; rfl
    have hβ' : canonProj hU (shift r' β) = canonT hU r' s' := by rw [← hβ]; rfl
    rw [SetLike.mem_coe, Submodule.mem_comap, ha, hb, map_sub]
    exact (canon_eq_iff_sub_mem_I hU hα' hβ').mp hUs
  apply le_antisymm (hle r s)
  intro v hv
  have hv' := hle (-r) (canonT hU r s) (Submodule.mem_map_of_mem hv)
  have hs' : canonT hU (-r) (canonT hU r s) = s := by
    change (canonBase hU).T (-r) ((canonBase hU).T r s) = s
    rw [← (canonBase hU).T_add, neg_add_cancel, (canonBase hU).T_zero]
  rw [hs'] at hv'
  exact ⟨shiftLin (-r) v, hv', by rw [← shiftLin_add, add_neg_cancel, shiftLin_zero]⟩

-- Quotient augmentation map on SignedMeas ⧸ canonI hU s
def canonAugQ (hU : TransInvConvexCongr U) (s : CanonS hU) :
    (SignedMeas ⧸ canonI hU s) →ₗ[ℝ] ℝ :=
  Submodule.liftQ (canonI hU s) aug (canonI_le_ker_aug hU s)

-- Translation vector space V_s and affine space A_s inside SignedMeas ⧸ canonI hU s
def canonV (hU : TransInvConvexCongr U) (s : CanonS hU) :
    Submodule ℝ (SignedMeas ⧸ canonI hU s) :=
  (canonE hU s).map (Submodule.mkQ (canonI hU s)) ⊓ LinearMap.ker (canonAugQ hU s)

def canonA (hU : TransInvConvexCongr U) (s : CanonS hU) : Type :=
  {q : SignedMeas ⧸ canonI hU s //
    q ∈ (canonE hU s).map (Submodule.mkQ (canonI hU s)) ∧ canonAugQ hU s q = 1}

def canonA_nonempty (hU : TransInvConvexCongr U) (s : CanonS hU) : Nonempty (canonA hU s) :=
  Quotient.inductionOn s (fun ν =>
    ⟨⟨Submodule.Quotient.mk ν.1,
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨ν, rfl, rfl⟩),
      ν.aug_eq⟩⟩)

def canonTorsor (hU : TransInvConvexCongr U) (s : CanonS hU) :
    AddTorsor (canonV hU s) (canonA hU s) where
  vadd v a := ⟨v.1 + a.1,
    ⟨Submodule.add_mem _ v.2.1 a.2.1, by
      rw [map_add, LinearMap.mem_ker.mp v.2.2, a.2.2, zero_add]⟩⟩
  zero_vadd a := Subtype.ext (zero_add a.1)
  add_vadd v w a := Subtype.ext (add_assoc v.1 w.1 a.1)
  vsub a b := ⟨a.1 - b.1,
    ⟨Submodule.sub_mem _ a.2.1 b.2.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, a.2.2, b.2.2, sub_self]⟩⟩
  vsub_vadd' a b := Subtype.ext (sub_add_cancel a.1 b.1)
  vadd_vsub' v a := Subtype.ext (add_sub_cancel_right v.1 a.1)
  nonempty := canonA_nonempty hU s

def canonPhi (hU : TransInvConvexCongr U) {t s : CanonS hU}
    (hts : letI := canonSL hU; t ≤ s) :
    letI := canonTorsor hU t
    letI := canonTorsor hU s
    canonA hU t →ᵃ[ℝ] canonA hU s :=
  letI := canonTorsor hU t
  letI := canonTorsor hU s
  let fQ := Submodule.mapQ (canonI hU t) (canonI hU s) LinearMap.id (by
    simpa [Submodule.comap_id] using canonI_mono hU hts)
  have hfE : ∀ q ∈ (canonE hU t).map (Submodule.mkQ (canonI hU t)),
      fQ q ∈ (canonE hU s).map (Submodule.mkQ (canonI hU s)) := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨μ, canonE_mono hU hts hμ, rfl⟩
  have hfA : ∀ q, canonAugQ hU s (fQ q) = canonAugQ hU t q :=
    fun q => Submodule.Quotient.induction_on _ q (fun _ => rfl)
  { toFun := fun a => ⟨fQ a.1, hfE a.1 a.2.1, (hfA a.1).trans a.2.2⟩
    linear :=
      { toFun := fun v => ⟨fQ v.1, hfE v.1 v.2.1, by
          rw [SetLike.mem_coe, LinearMap.mem_ker, hfA v.1, LinearMap.mem_ker.mp v.2.2]⟩
        map_add' := fun v w => Subtype.ext (map_add fQ v.1 w.1)
        map_smul' := fun c v => Subtype.ext (map_smul fQ c v.1) }
    map_vadd' := fun a v => Subtype.ext (map_add fQ v.1 a.1) }

def canonL (hU : TransInvConvexCongr U) (r : ℝ) (s : CanonS hU) :
    letI := canonTorsor hU s
    letI := canonTorsor hU (canonT hU r s)
    canonA hU s ≃ᵃ[ℝ] canonA hU (canonT hU r s) :=
  letI := canonTorsor hU s
  letI := canonTorsor hU (canonT hU r s)
  let s' := canonT hU r s
  have hI1 : canonI hU s ≤ (canonI hU s').comap (shiftLin r) := by
    rw [← Submodule.map_le_iff_le_comap, shiftLin_canonI]
  have hI2 : canonI hU s' ≤ (canonI hU s).comap (shiftLin (-r)) := by
    rw [← Submodule.map_le_iff_le_comap, shiftLin_canonI]
    have hs'' : canonT hU (-r) s' = s := by
      change (canonBase hU).T (-r) ((canonBase hU).T r s) = s
      rw [← (canonBase hU).T_add, neg_add_cancel, (canonBase hU).T_zero]
    rw [hs'']
  let fQ := Submodule.mapQ (canonI hU s) (canonI hU s') (shiftLin r) hI1
  let gQ := Submodule.mapQ (canonI hU s') (canonI hU s) (shiftLin (-r)) hI2
  have hfE : ∀ q ∈ (canonE hU s).map (Submodule.mkQ (canonI hU s)),
      fQ q ∈ (canonE hU s').map (Submodule.mkQ (canonI hU s')) := by
    rintro _ ⟨μ, hμ, rfl⟩
    refine ⟨shiftLin r μ, ?_, rfl⟩
    rw [← shiftLin_canonE hU r s]
    exact Submodule.mem_map_of_mem hμ
  have hgE : ∀ q ∈ (canonE hU s').map (Submodule.mkQ (canonI hU s')),
      gQ q ∈ (canonE hU s).map (Submodule.mkQ (canonI hU s)) := by
    rintro _ ⟨μ, hμ, rfl⟩
    refine ⟨shiftLin (-r) μ, ?_, rfl⟩
    have hs'' : canonT hU (-r) s' = s := by
      change (canonBase hU).T (-r) ((canonBase hU).T r s) = s
      rw [← (canonBase hU).T_add, neg_add_cancel, (canonBase hU).T_zero]
    rw [← hs'', ← shiftLin_canonE hU (-r) s']
    exact Submodule.mem_map_of_mem hμ
  have hfA : ∀ q, canonAugQ hU s' (fQ q) = canonAugQ hU s q :=
    fun q => Submodule.Quotient.induction_on _ q (fun μ => aug_shiftLin r μ)
  have hgA : ∀ q, canonAugQ hU s (gQ q) = canonAugQ hU s' q :=
    fun q => Submodule.Quotient.induction_on _ q (fun μ => aug_shiftLin (-r) μ)
  have hgf : ∀ q, gQ (fQ q) = q :=
    fun q => Submodule.Quotient.induction_on _ q (fun μ => by
      change Submodule.Quotient.mk (shiftLin (-r) (shiftLin r μ)) = Submodule.Quotient.mk μ
      rw [← shiftLin_add, neg_add_cancel, shiftLin_zero])
  have hfg : ∀ q, fQ (gQ q) = q :=
    fun q => Submodule.Quotient.induction_on _ q (fun μ => by
      change Submodule.Quotient.mk (shiftLin r (shiftLin (-r) μ)) = Submodule.Quotient.mk μ
      rw [← shiftLin_add, add_neg_cancel, shiftLin_zero])
  { toFun := fun a => ⟨fQ a.1, hfE a.1 a.2.1, (hfA a.1).trans a.2.2⟩
    invFun := fun a => ⟨gQ a.1, hgE a.1 a.2.1, (hgA a.1).trans a.2.2⟩
    left_inv := fun a => Subtype.ext (hgf a.1)
    right_inv := fun a => Subtype.ext (hfg a.1)
    linear :=
      { toFun := fun v => ⟨fQ v.1, hfE v.1 v.2.1, by
          rw [SetLike.mem_coe, LinearMap.mem_ker, hfA v.1, LinearMap.mem_ker.mp v.2.2]⟩
        invFun := fun v => ⟨gQ v.1, hgE v.1 v.2.1, by
          rw [SetLike.mem_coe, LinearMap.mem_ker, hgA v.1, LinearMap.mem_ker.mp v.2.2]⟩
        left_inv := fun v => Subtype.ext (hgf v.1)
        right_inv := fun v => Subtype.ext (hfg v.1)
        map_add' := fun v w => Subtype.ext (map_add fQ v.1 w.1)
        map_smul' := fun c v => Subtype.ext (map_smul fQ c v.1) }
    map_vadd' := fun a v => Subtype.ext (map_add fQ v.1 a.1) }

def canonicalBundle (hU : TransInvConvexCongr U) : AffineExpectationBundle where
  base := canonBase hU
  V := fun s => canonV hU s
  A := fun s => canonA hU s
  instACG := fun _ => inferInstance
  instMod := fun _ => inferInstance
  instTors := fun s => canonTorsor hU s
  φ := fun hts => canonPhi hU hts
  φ_id := fun s a => Subtype.ext (by
    obtain ⟨μ, hμ⟩ := Submodule.Quotient.mk_surjective (p := canonI hU s) a.1
    change Submodule.mapQ _ _ LinearMap.id _ a.1 = a.1
    rw [← hμ]; rfl)
  φ_comp := fun {t s u} hts hsu a => Subtype.ext (by
    obtain ⟨μ, hμ⟩ := Submodule.Quotient.mk_surjective (p := canonI hU t) a.1
    change Submodule.mapQ _ _ LinearMap.id _ (Submodule.mapQ _ _ LinearMap.id _ a.1) =
      Submodule.mapQ _ _ LinearMap.id _ a.1
    rw [← hμ]; rfl)
  L := fun r s => canonL hU r s
  L_zero := fun s a => Subtype.ext (by
    obtain ⟨μ, hμ⟩ := Submodule.Quotient.mk_surjective (p := canonI hU s) a.1
    change Submodule.mapQ _ _ LinearMap.id _ (Submodule.mapQ _ _ (shiftLin 0) _ a.1) = a.1
    rw [← hμ]
    change Submodule.Quotient.mk (shiftLin 0 μ) = Submodule.Quotient.mk μ
    rw [shiftLin_zero])
  L_add := fun r₁ r₂ s a => Subtype.ext (by
    obtain ⟨μ, hμ⟩ := Submodule.Quotient.mk_surjective (p := canonI hU s) a.1
    change Submodule.mapQ _ _ LinearMap.id _ (Submodule.mapQ _ _ (shiftLin (r₁ + r₂)) _ a.1) =
      Submodule.mapQ _ _ (shiftLin r₁) _ (Submodule.mapQ _ _ (shiftLin r₂) _ a.1)
    rw [← hμ]
    change Submodule.Quotient.mk (shiftLin (r₁ + r₂) μ) =
      Submodule.Quotient.mk (shiftLin r₁ (shiftLin r₂ μ))
    rw [shiftLin_add])
  L_φ := fun r {t s} hts a => Subtype.ext (by
    obtain ⟨μ, hμ⟩ := Submodule.Quotient.mk_surjective (p := canonI hU t) a.1
    change Submodule.mapQ _ _ (shiftLin r) _ (Submodule.mapQ _ _ LinearMap.id _ a.1) =
      Submodule.mapQ _ _ LinearMap.id _ (Submodule.mapQ _ _ (shiftLin r) _ a.1)
    rw [← hμ]; rfl)
  p₀ :=
    ⟨Submodule.Quotient.mk (dirac 0).1,
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨dirac 0, by
        rw [← suppNF_dirac, canonBase_γ_suppNF], rfl⟩),
      (dirac 0).aug_eq⟩

lemma canonicalBundle_integrand (hU : TransInvConvexCongr U) (s : CanonS hU) (x : ℝ)
    (hx : x ∈ (canonBase hU).downset s) :
    ((canonicalBundle hU).integrand s x hx).1 = Submodule.Quotient.mk (dirac x).1 := by
  change Submodule.Quotient.mk (shiftLin x (dirac 0).1) = Submodule.Quotient.mk (dirac x).1
  have h : shiftLin x (dirac 0).1 = (dirac x).1 := by
    have := congrArg Subtype.val (shift_dirac x 0)
    simpa [shift] using this
  rw [h]

lemma canonicalBundle_evalFiber (hU : TransInvConvexCongr U) (ν : ProbLaw) :
    ((canonicalBundle hU).evalFiber ν).1 = Submodule.Quotient.mk ν.1 := by
  let B := canonicalBundle hU
  let s := B.base.γ (suppNF ν)
  let q₀ := B.defaultPt s
  have hsum : ∑ x ∈ supp ν, ν.1 x = 1 := ν.sum_eq
  have hval : (B.evalFiber ν).1 =
      (∑ x ∈ supp ν, ν.1 x • ((B.integrandExt s x).1 - q₀.1)) + q₀.1 := by
    change (Finset.affineCombination ℝ (supp ν) (B.integrandExt s) ν.1).1 = _
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hsum q₀]
    change (Finset.weightedVSubOfPoint (supp ν) (B.integrandExt s) q₀ ν.1).1 + q₀.1 = _
    rw [Finset.weightedVSubOfPoint_apply]
    have hcoe : (∑ x ∈ supp ν, ν.1 x • (B.integrandExt s x -ᵥ q₀) : canonV hU s).1 =
        ∑ x ∈ supp ν, ν.1 x • ((B.integrandExt s x).1 - q₀.1) := by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hcoe]
  rw [hval]
  have hcongr : ∑ x ∈ supp ν, ν.1 x • ((B.integrandExt s x).1 - q₀.1) =
      (∑ x ∈ supp ν, ν.1 x • (Submodule.Quotient.mk (dirac x).1 : SignedMeas ⧸ canonI hU s)) -
      (∑ x ∈ supp ν, ν.1 x) • q₀.1 := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hxd : x ∈ (canonBase hU).downset s := B.base.γ_single_le hx
    have hgx : (B.integrandExt s x).1 = Submodule.Quotient.mk (dirac x).1 := by
      change (if hx' : x ∈ (canonBase hU).downset s then B.integrand s x hx' else B.defaultPt s).1 = _
      rw [dif_pos hxd]
      exact canonicalBundle_integrand hU s x hxd
    rw [hgx, smul_sub]
  rw [hcongr, hsum, one_smul, sub_add_cancel]
  have hmk : ∑ x ∈ supp ν, ν.1 x • (Submodule.Quotient.mk (dirac x).1 : SignedMeas ⧸ canonI hU s) =
      Submodule.Quotient.mk (∑ x ∈ supp ν, ν.1 x • (dirac x).1) := by
    change ∑ x ∈ supp ν, ν.1 x • (canonI hU s).mkQ (dirac x).1 = (canonI hU s).mkQ _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun x _ => (map_smul _ _ _).symm)
  rw [hmk]
  congr 1
  ext y
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.smul_apply, dirac_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hy : y ∈ supp ν
  · rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact absurd hy h
  · rw [Finsupp.notMem_support_iff.mp hy]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    simp [hne]

lemma canonicalBundle_eval_eq_iff (hU : TransInvConvexCongr U) (ν μ : ProbLaw) :
    (canonicalBundle hU).eval ν = (canonicalBundle hU).eval μ ↔ U ν = U μ := by
  letI := canonSL hU
  constructor
  · intro heq
    have hs : (canonBase hU).γ (suppNF ν) = (canonBase hU).γ (suppNF μ) :=
      congrArg Sigma.fst heq
    rw [canonBase_γ_suppNF, canonBase_γ_suppNF] at hs
    have hproj_eq : canonProj hU ν = canonProj hU μ := hs
    set s := canonProj hU ν
    have hνs : canonProj hU ν = s := rfl
    have hμs : canonProj hU μ = s := hproj_eq.symm
    have hvf : ((canonicalBundle hU).φ (le_of_eq (canonBase_γ_suppNF hU ν))
        ((canonicalBundle hU).evalFiber ν)).1 =
        ((canonicalBundle hU).φ (le_of_eq ((canonBase_γ_suppNF hU μ).trans hμs))
        ((canonicalBundle hU).evalFiber μ)).1 := by
      have hheq_φ : ∀ {s1 s2 t : (canonicalBundle hU).base.S} (h1 : s1 = t) (h2 : s2 = t)
          {a1 : (canonicalBundle hU).A s1} {a2 : (canonicalBundle hU).A s2},
          HEq a1 a2 → (canonicalBundle hU).φ (le_of_eq h1) a1 = (canonicalBundle hU).φ (le_of_eq h2) a2 := by
        rintro s1 s2 _ rfl rfl a1 a2 h; rw [eq_of_heq h]
      exact congrArg Subtype.val
        (hheq_φ (canonBase_γ_suppNF hU ν) ((canonBase_γ_suppNF hU μ).trans hμs) (Sigma.ext_iff.mp heq).2)
    have hq1 : ((canonicalBundle hU).φ (le_of_eq (canonBase_γ_suppNF hU ν))
        ((canonicalBundle hU).evalFiber ν)).1 =
        (Submodule.Quotient.mk ν.1 : SignedMeas ⧸ canonI hU s) := by
      have hmk := canonicalBundle_evalFiber hU ν
      change Submodule.mapQ _ _ LinearMap.id _ ((canonicalBundle hU).evalFiber ν).1 = _
      rw [hmk]; rfl
    have hq2 : ((canonicalBundle hU).φ (le_of_eq ((canonBase_γ_suppNF hU μ).trans hμs))
        ((canonicalBundle hU).evalFiber μ)).1 =
        (Submodule.Quotient.mk μ.1 : SignedMeas ⧸ canonI hU s) := by
      have hmk := canonicalBundle_evalFiber hU μ
      change Submodule.mapQ _ _ LinearMap.id _ ((canonicalBundle hU).evalFiber μ).1 = _
      rw [hmk]; rfl
    rw [hq1, hq2, Submodule.Quotient.eq] at hvf
    exact (canon_eq_iff_sub_mem_I hU hνs hμs).mpr hvf
  · intro hUeq
    have hproj_eq : canonProj hU ν = canonProj hU μ := by
      apply Quotient.sound
      exact ⟨relLe_congr hU rfl hUeq.symm (relLe_refl ν),
             relLe_congr hU rfl hUeq (relLe_refl μ)⟩
    have hs : (canonicalBundle hU).base.γ (suppNF ν) = (canonicalBundle hU).base.γ (suppNF μ) := by
      change (canonBase hU).γ (suppNF ν) = (canonBase hU).γ (suppNF μ)
      rw [canonBase_γ_suppNF, canonBase_γ_suppNF, hproj_eq]
    apply Sigma.ext hs
    have hmem : ν.1 - μ.1 ∈ canonI hU ((canonicalBundle hU).base.γ (suppNF ν)) := by
      change ν.1 - μ.1 ∈ canonI hU ((canonBase hU).γ (suppNF ν))
      rw [canonBase_γ_suppNF]
      exact (canon_eq_iff_sub_mem_I hU rfl hproj_eq.symm).mp hUeq
    have hsub : ((canonicalBundle hU).φ (le_of_eq hs) ((canonicalBundle hU).evalFiber ν)) =
        (canonicalBundle hU).evalFiber μ := by
      apply Subtype.ext
      have h1 := canonicalBundle_evalFiber hU ν
      have h2 := canonicalBundle_evalFiber hU μ
      change Submodule.mapQ _ _ LinearMap.id _ ((canonicalBundle hU).evalFiber ν).1 = _
      rw [h1, h2]
      change (Submodule.Quotient.mk ν.1 : SignedMeas ⧸ canonI hU _) = Submodule.Quotient.mk μ.1
      rw [Submodule.Quotient.eq]
      exact canonI_mono hU (le_of_eq hs) hmem
    have hheq : ∀ (s1 s2 : (canonicalBundle hU).base.S) (h : s1 = s2)
        (a : (canonicalBundle hU).A s1) (b : (canonicalBundle hU).A s2),
        (canonicalBundle hU).φ (le_of_eq h) a = b → HEq a b := by
      rintro s1 _ rfl a b hab
      rw [(canonicalBundle hU).φ_id] at hab; rw [hab]
    exact hheq _ _ hs _ _ hsub

lemma canonicalBundle_isCanonical (hU : TransInvConvexCongr U) :
    (canonicalBundle hU).IsCanonical := by
  let B := canonicalBundle hU
  intro s
  have hmem_iff : ∀ a : B.A s, a ∈ B.fiberImage s ↔
      ∃ ν : ProbLaw, canonProj hU ν = s ∧ a.1 = Submodule.Quotient.mk ν.1 := by
    intro a
    constructor
    · rintro ⟨ν, hν, rfl⟩
      have hν' : canonProj hU ν = s := by
        change (canonBase hU).γ (suppNF ν) = s at hν
        rwa [canonBase_γ_suppNF] at hν
      refine ⟨ν, hν', ?_⟩
      change (Submodule.mapQ _ _ LinearMap.id _ (B.evalFiber ν).1) = _
      rw [canonicalBundle_evalFiber hU ν]; rfl
    · rintro ⟨ν, hν, ha⟩
      refine ⟨ν, (canonBase_γ_suppNF hU ν).trans hν, Subtype.ext ?_⟩
      change (Submodule.mapQ _ _ LinearMap.id _ (B.evalFiber ν).1) = a.1
      rw [canonicalBundle_evalFiber hU ν, ha]; rfl
  constructor
  · -- Radial openness of fiberImage s (from Step 2!)
    intro u hu v hv
    obtain ⟨ν, hν, hu'⟩ := (hmem_iff u).mp hu
    obtain ⟨μ, hμ, hv'⟩ := (hmem_iff v).mp hv
    have hopen := stratumCongr_isOpen hU s
      (Quotient.mk (stratumCongr hU s).setoid ⟨ν.1, ν, hν, rfl⟩)
      (Quotient.mk (stratumCongr hU s).setoid ⟨μ.1, μ, hμ, rfl⟩)
    obtain ⟨qz, lam, hl0, hl1, hqeq⟩ := hopen
    refine Quotient.inductionOn qz (fun c hqeq' => ?_) hqeq
    obtain ⟨η, hη, hc⟩ := c.2
    have hrel := Quotient.exact hqeq'
    have hUmix : U μ = U (mix2 (1 - lam) (sub_nonneg.mpr hl1.le) (sub_le_self 1 hl0.le) ν η) :=
      hrel μ (mix2 (1 - lam) (sub_nonneg.mpr hl1.le) (sub_le_self 1 hl0.le) ν η) rfl (by
        simp only [mix2, sub_sub_cancel, hc])
    have hms : canonProj hU (mix2 (1 - lam) (sub_nonneg.mpr hl1.le) (sub_le_self 1 hl0.le) ν η) = s := by
      letI := canonSL hU
      rw [canonProj_mix2 hU ν η (sub_pos.mpr hl1) (sub_lt_self 1 hl0), hν, hη, sup_idem]
    have hdiff : μ.1 - (mix2 (1 - lam) (sub_nonneg.mpr hl1.le) (sub_le_self 1 hl0.le) ν η).1 ∈
        canonI hU s := (canon_eq_iff_sub_mem_I hU hμ hms).mp hUmix
    let w : B.A s := ⟨Submodule.Quotient.mk η.1,
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨η, hη, rfl⟩), η.aug_eq⟩
    refine ⟨w, (hmem_iff w).mpr ⟨η, hη, rfl⟩, 1 - lam, sub_pos.mpr hl1, sub_lt_self 1 hl0, ?_⟩
    apply Subtype.ext
    change v.1 = (1 - lam) • (w.1 - u.1) + u.1
    rw [hv', hu']
    have hq_eq : (Submodule.Quotient.mk μ.1 : SignedMeas ⧸ canonI hU s) =
        Submodule.Quotient.mk (mix2 (1 - lam) (sub_nonneg.mpr hl1.le) (sub_le_self 1 hl0.le) ν η).1 := by
      rw [Submodule.Quotient.eq]; exact hdiff
    rw [hq_eq]
    have hmix_val : (mix2 (1 - lam) (sub_nonneg.mpr hl1.le) (sub_le_self 1 hl0.le) ν η).1 =
        lam • ν.1 + (1 - lam) • η.1 := by simp [mix2]
    rw [hmix_val]
    change Submodule.Quotient.mk (lam • ν.1 + (1 - lam) • η.1) =
      (1 - lam) • (Submodule.Quotient.mk η.1 - Submodule.Quotient.mk ν.1) + Submodule.Quotient.mk ν.1
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
      smul_sub, sub_add_eq_add_sub]
    have h1 : (1 - lam) • (Submodule.Quotient.mk ν.1 : SignedMeas ⧸ canonI hU s) +
        lam • Submodule.Quotient.mk ν.1 = Submodule.Quotient.mk ν.1 := by
      rw [← add_smul]; simp
    have h2 : lam • (Submodule.Quotient.mk ν.1 : SignedMeas ⧸ canonI hU s) =
        Submodule.Quotient.mk ν.1 - (1 - lam) • Submodule.Quotient.mk ν.1 :=
      eq_sub_of_add_eq' h1
    rw [h2]; abel
  · -- affineSpan ℝ (B.fiberImage s) = ⊤
    letI := canonTorsor hU s
    rw [eq_top_iff]
    intro a _
    obtain ⟨μ, hμE, hμq⟩ := a.2.1
    have haug_μ : aug μ = 1 := by
      have := a.2.2
      rw [← hμq] at this
      exact this
    rw [SetLike.mem_coe, canonE, Submodule.mem_span_set] at hμE
    obtain ⟨f, hf_supp, hsum⟩ := hμE
    have hbase : ∀ x ∈ f.support, ∃ ν : ProbLaw, canonProj hU ν = s ∧ x = ν.1 :=
      fun x hx => hf_supp hx
    choose νf hνf_s hνf_eq using hbase
    obtain ⟨ν₀, hν₀⟩ : ∃ ν : ProbLaw, canonProj hU ν = s :=
      Quotient.inductionOn s (fun ν => ⟨ν, rfl⟩)
    let p₀_fib : B.A s := ⟨Submodule.Quotient.mk ν₀.1,
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨ν₀, hν₀, rfl⟩), ν₀.aug_eq⟩
    let p_fn : SignedMeas → B.A s := fun x =>
      if hx : x ∈ f.support then
        ⟨Submodule.Quotient.mk (νf x hx).1,
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨νf x hx, hνf_s x hx, rfl⟩),
          (νf x hx).aug_eq⟩
      else p₀_fib
    have hsum_w : ∑ x ∈ f.support, f x = 1 := by
      have h1 := congrArg aug hsum
      rw [haug_μ] at h1
      rw [← h1]
      symm
      change aug (∑ x ∈ f.support, f x • x) = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [map_smul, smul_eq_mul, hνf_eq x hx, (νf x hx).aug_eq, mul_one]
    have ha_comb : a = Finset.affineCombination ℝ f.support p_fn f := by
      let q₀ := B.defaultPt s
      apply Subtype.ext
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hsum_w q₀]
      change a.1 = (Finset.weightedVSubOfPoint f.support p_fn q₀ f).1 + q₀.1
      rw [Finset.weightedVSubOfPoint_apply]
      have hcoe : (∑ x ∈ f.support, f x • (p_fn x -ᵥ q₀) : canonV hU s).1 =
          ∑ x ∈ f.support, f x • ((p_fn x).1 - q₀.1) := by
        rw [Submodule.coe_sum]
        exact Finset.sum_congr rfl (fun _ _ => rfl)
      rw [hcoe]
      have h1 : ∑ x ∈ f.support, f x • ((p_fn x).1 - q₀.1) =
          (∑ x ∈ f.support, f x • (Submodule.Quotient.mk x : SignedMeas ⧸ canonI hU s)) -
          (∑ x ∈ f.support, f x) • q₀.1 := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        simp only [p_fn, dif_pos hx, ← hνf_eq x hx, smul_sub]
      rw [h1, hsum_w, one_smul, sub_add_cancel]
      have h2 : ∑ x ∈ f.support, f x • (Submodule.Quotient.mk x : SignedMeas ⧸ canonI hU s) =
          Submodule.Quotient.mk (∑ x ∈ f.support, f x • x) := by
        change ∑ x ∈ f.support, f x • (canonI hU s).mkQ x = (canonI hU s).mkQ _
        rw [map_sum]
        exact Finset.sum_congr rfl (fun x _ => (map_smul _ _ _).symm)
      rw [h2]
      change a.1 = (canonI hU s).mkQ (f.sum (fun x c => c • x))
      rw [hsum, hμq]
    rw [ha_comb]
    have hrange_sub : Set.range p_fn ⊆ B.fiberImage s := by
      rintro _ ⟨x, rfl⟩
      dsimp only [p_fn]
      split_ifs with hx
      · exact (hmem_iff _).mpr ⟨νf x hx, hνf_s x hx, rfl⟩
      · exact (hmem_iff _).mpr ⟨ν₀, hν₀, rfl⟩
    exact affineSpan_mono ℝ hrange_sub (affineCombination_mem_affineSpan hsum_w p_fn)

-- Step 4: Identification E_s = ℝ[D_s] and dual presheaf W_s = I_s^⊥
lemma canonE_eq_span_downset (hU : TransInvConvexCongr U) (s : CanonS hU) :
    canonE hU s = Submodule.span ℝ {v : SignedMeas | ∃ x ∈ (canonBase hU).downset s, v = (dirac x).1} := by
  letI := canonSL hU
  apply le_antisymm
  · rw [canonE, Submodule.span_le]
    rintro v ⟨ν, hν, rfl⟩
    have hrec : ν.1 = ∑ x ∈ supp ν, ν.1 x • (dirac x).1 := by
      ext y
      rw [Finsupp.finset_sum_apply]
      simp only [Finsupp.smul_apply, dirac_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hy : y ∈ supp ν
      · rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hne; simp [hne]
        · intro h; exact absurd hy h
      · rw [Finsupp.notMem_support_iff.mp hy]
        exact (Finset.sum_eq_zero (fun x hx => by
          have hne : x ≠ y := fun h => hy (h ▸ hx)
          simp [hne])).symm
    rw [SetLike.mem_coe, hrec]
    refine Submodule.sum_mem _ (fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    refine ⟨x, ?_, rfl⟩
    change (canonBase hU).γ (nfSingle x) ≤ s
    rw [← hν, ← canonBase_γ_suppNF hU ν]
    exact (canonBase hU).γ_single_le hx
  · rw [Submodule.span_le]
    rintro v ⟨x, hx, rfl⟩
    have hle : canonProj hU (dirac x) ≤ s := by
      have h1 : (canonBase hU).γ (nfSingle x) ≤ s := hx
      rwa [← suppNF_dirac, canonBase_γ_suppNF] at h1
    exact canonE_mono hU hle (Submodule.subset_span ⟨dirac x, rfl, rfl⟩)

def canonPresheaf (hU : TransInvConvexCongr U) : ExpectedUtilityPresheaf where
  base := canonBase hU
  W s :=
    { carrier := {f : (canonBase hU).downset s → ℝ |
        ∀ ζ ∈ canonI hU s,
          Finsupp.linearCombination ℝ (fun x => if hx : x ∈ (canonBase hU).downset s then f ⟨x, hx⟩ else 0) ζ = 0}
      add_mem' := fun {f g} hf hg ζ hζ => by
        have hlin : Finsupp.linearCombination ℝ
            (fun x => if hx : x ∈ (canonBase hU).downset s then (f + g) ⟨x, hx⟩ else 0) ζ =
            Finsupp.linearCombination ℝ
              (fun x => if hx : x ∈ (canonBase hU).downset s then f ⟨x, hx⟩ else 0) ζ +
            Finsupp.linearCombination ℝ
              (fun x => if hx : x ∈ (canonBase hU).downset s then g ⟨x, hx⟩ else 0) ζ := by
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : x ∈ (canonBase hU).downset s
          · simp only [dif_pos hx, Pi.add_apply, smul_eq_mul]; ring
          · simp only [dif_neg hx, smul_eq_mul, mul_zero, add_zero]
        rw [hlin, hf ζ hζ, hg ζ hζ, add_zero]
      zero_mem' := fun ζ _ => by
        simp [Finsupp.linearCombination_apply, Finsupp.sum]
      smul_mem' := fun c {f} hf ζ hζ => by
        have hlin : Finsupp.linearCombination ℝ
            (fun x => if hx : x ∈ (canonBase hU).downset s then (c • f) ⟨x, hx⟩ else 0) ζ =
            c * Finsupp.linearCombination ℝ
              (fun x => if hx : x ∈ (canonBase hU).downset s then f ⟨x, hx⟩ else 0) ζ := by
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : x ∈ (canonBase hU).downset s
          · simp only [dif_pos hx, Pi.smul_apply, smul_eq_mul]; ring
          · simp only [dif_neg hx, smul_eq_mul, mul_zero]
        rw [hlin, hf ζ hζ, mul_zero] }
  one_mem s := by
    intro ζ hζ
    have hE : ζ ∈ canonE hU s := canonI_le_canonE hU s hζ
    have hsupp : ∀ x ∈ ζ.support, x ∈ (canonBase hU).downset s := by
      rw [canonE_eq_span_downset] at hE
      classical
      rw [Submodule.mem_span_set] at hE
      obtain ⟨c, hc_supp, hcsum⟩ := hE
      intro x hx
      by_contra hnot
      have h0 : ζ x = 0 := by
        rw [← hcsum]
        change (∑ v ∈ c.support, c v • v) x = 0
        rw [Finsupp.finset_sum_apply]
        refine Finset.sum_eq_zero (fun v hv => ?_)
        obtain ⟨y, hy, rfl⟩ := hc_supp hv
        have hne : y ≠ x := fun h => hnot (h ▸ hy)
        simp [dirac_apply, hne]
      exact Finsupp.mem_support_iff.mp hx h0
    have heq : Finsupp.linearCombination ℝ
        (fun x => if hx : x ∈ (canonBase hU).downset s then (1 : ℝ) else 0) ζ = aug ζ := by
      rw [aug_apply]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [dif_pos (hsupp x hx), mul_one]
    rw [heq]
    exact LinearMap.mem_ker.mp (canonI_le_ker_aug hU s hζ)
  restrict_mem {t s} hts f hf := by
    intro ζ hζ
    have hE : ζ ∈ canonE hU t := canonI_le_canonE hU t hζ
    have hsupp : ∀ x ∈ ζ.support, x ∈ (canonBase hU).downset t := by
      rw [canonE_eq_span_downset] at hE
      rw [Submodule.mem_span_set] at hE
      obtain ⟨c, hc_supp, hcsum⟩ := hE
      intro x hx
      by_contra hnot
      have h0 : ζ x = 0 := by
        rw [← hcsum]
        change (∑ v ∈ c.support, c v • v) x = 0
        rw [Finsupp.finset_sum_apply]
        refine Finset.sum_eq_zero (fun v hv => ?_)
        obtain ⟨y, hy, rfl⟩ := hc_supp hv
        have hne : y ≠ x := fun h => hnot (h ▸ hy)
        simp [dirac_apply, hne]
      exact Finsupp.mem_support_iff.mp hx h0
    have heq : Finsupp.linearCombination ℝ
        (fun x => if hx : x ∈ (canonBase hU).downset t then f ⟨x, (canonBase hU).downset_mono hts hx⟩ else 0) ζ =
        Finsupp.linearCombination ℝ
          (fun x => if hx : x ∈ (canonBase hU).downset s then f ⟨x, hx⟩ else 0) ζ := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxt := hsupp x hx
      have hxs := (canonBase hU).downset_mono hts hxt
      simp only [dif_pos hxt, dif_pos hxs]
    rw [heq]
    exact hf ζ (canonI_mono hU hts hζ)
  shift_mem r s f := by
    let g_shift : ℝ → ℝ := fun x =>
      if hx : x ∈ (canonBase hU).downset s then
        f ⟨x + r, ((canonBase hU).mem_downset_shift r s x).mpr hx⟩
      else 0
    let g_orig : ℝ → ℝ := fun y =>
      if hy : y ∈ (canonBase hU).downset ((canonBase hU).T r s) then f ⟨y, hy⟩ else 0
    have hpair : ∀ ζ : SignedMeas,
        Finsupp.linearCombination ℝ g_orig (shiftLin r ζ) =
          Finsupp.linearCombination ℝ g_shift ζ := by
      intro ζ
      simp only [Finsupp.linearCombination_apply]
      change (Finsupp.mapDomain (· + r) ζ).sum (fun y c => c • g_orig y) =
        ζ.sum (fun x c => c • g_shift x)
      rw [Finsupp.sum_mapDomain_index]
      · refine Finsupp.sum_congr (fun x _ => ?_)
        congr 1
        dsimp only [g_orig, g_shift]
        by_cases hx : x ∈ (canonBase hU).downset s
        · have hxr := ((canonBase hU).mem_downset_shift r s x).mpr hx
          rw [dif_pos hxr, dif_pos hx]
        · have hxr : x + r ∉ (canonBase hU).downset ((canonBase hU).T r s) :=
            fun h => hx (((canonBase hU).mem_downset_shift r s x).mp h)
          rw [dif_neg hxr, dif_neg hx]
      · intro _; simp
      · intro _ _ _; rw [add_smul]
    constructor
    · intro hf ζ hζ
      rw [← hpair ζ]
      apply hf (shiftLin r ζ)
      change shiftLin r ζ ∈ canonI hU (canonT hU r s)
      rw [← shiftLin_canonI hU r s]
      exact Submodule.mem_map_of_mem hζ
    · intro hf ζ hζ
      have hζ' : ζ ∈ (canonI hU s).map (shiftLin r) := by
        rw [shiftLin_canonI hU r s]; exact hζ
      obtain ⟨ζ₀, hζ₀, rfl⟩ := hζ'
      rw [hpair ζ₀]
      exact hf ζ₀ hζ₀

lemma canonPresheaf_iff (hU : TransInvConvexCongr U) (ν μ : ProbLaw) :
    U ν = U μ ↔
      ∃ _ : (canonPresheaf hU).base.γ (suppNF ν) = (canonPresheaf hU).base.γ (suppNF μ),
        ∀ f ∈ (canonPresheaf hU).W ((canonPresheaf hU).base.γ (suppNF ν)),
          (canonPresheaf hU).expectOn _ f ν = (canonPresheaf hU).expectOn _ f μ := by
  let P := canonPresheaf hU
  constructor
  · intro hUeq
    have hproj : canonProj hU ν = canonProj hU μ := by
      apply Quotient.sound
      exact ⟨relLe_congr hU rfl hUeq.symm (relLe_refl ν),
             relLe_congr hU rfl hUeq (relLe_refl μ)⟩
    have hs : P.base.γ (suppNF ν) = P.base.γ (suppNF μ) := by
      change (canonBase hU).γ (suppNF ν) = (canonBase hU).γ (suppNF μ)
      rw [canonBase_γ_suppNF, canonBase_γ_suppNF, hproj]
    refine ⟨hs, ?_⟩
    intro f hf
    have hmem : ν.1 - μ.1 ∈ canonI hU (P.base.γ (suppNF ν)) := by
      change ν.1 - μ.1 ∈ canonI hU ((canonBase hU).γ (suppNF ν))
      rw [canonBase_γ_suppNF]
      exact (canon_eq_iff_sub_mem_I hU rfl hproj.symm).mp hUeq
    have h0 := hf (ν.1 - μ.1) hmem
    rw [map_sub, sub_eq_zero] at h0
    simpa only [ExpectedUtilityPresheaf.expectOn, expect_eq_linearCombination] using h0
  · rintro ⟨hs, hall⟩
    have hproj : canonProj hU ν = canonProj hU μ := by
      change (canonBase hU).γ (suppNF ν) = (canonBase hU).γ (suppNF μ) at hs
      rwa [canonBase_γ_suppNF, canonBase_γ_suppNF] at hs
    set s := canonProj hU ν
    have hmemI : ν.1 - μ.1 ∈ canonI hU s := by
      by_contra hnot
      obtain ⟨φ, hφI, hφv⟩ := exists_linearMap_vanishing_on_ne_zero (canonI hU s) hnot
      let s_ν := (canonBase hU).γ (suppNF ν)
      have hs_eq : s_ν = s := canonBase_γ_suppNF hU ν
      let f : (canonBase hU).downset s_ν → ℝ := fun x => φ (dirac x.1).1
      have hfW : f ∈ P.W s_ν := by
        intro ζ hζ
        have hζs : ζ ∈ canonI hU s := hs_eq ▸ hζ
        have hE : ζ ∈ canonE hU s := canonI_le_canonE hU s hζs
        have hsupp : ∀ x ∈ ζ.support, x ∈ (canonBase hU).downset s_ν := by
          rw [canonE_eq_span_downset] at hE
          rw [Submodule.mem_span_set] at hE
          obtain ⟨c, hc_supp, hcsum⟩ := hE
          intro x hx
          rw [hs_eq]
          by_contra hnotx
          have h0 : ζ x = 0 := by
            rw [← hcsum]
            change (∑ v ∈ c.support, c v • v) x = 0
            rw [Finsupp.finset_sum_apply]
            refine Finset.sum_eq_zero (fun v hv => ?_)
            obtain ⟨y, hy, rfl⟩ := hc_supp hv
            have hne : y ≠ x := fun h => hnotx (h ▸ hy)
            simp [dirac_apply, hne]
          exact Finsupp.mem_support_iff.mp hx h0
        have heq : Finsupp.linearCombination ℝ
            (fun x => if hx : x ∈ (canonBase hU).downset s_ν then f ⟨x, hx⟩ else 0) ζ = φ ζ := by
          have hζ_rec : ζ = ∑ x ∈ ζ.support, ζ x • (dirac x).1 := by
            ext y
            rw [Finsupp.finset_sum_apply]
            simp only [Finsupp.smul_apply, dirac_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            by_cases hy : y ∈ ζ.support
            · rw [Finset.sum_eq_single y]
              · simp
              · intro x _ hne; simp [hne]
              · intro h; exact absurd hy h
            · rw [Finsupp.notMem_support_iff.mp hy]
              exact (Finset.sum_eq_zero (fun x hx => by
                have hne : x ≠ y := fun h => hy (h ▸ hx)
                simp [hne])).symm
          conv_rhs => rw [hζ_rec, map_sum]
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [dif_pos (hsupp x hx)]
        rw [heq]
        exact hφI ζ hζs
      have heq_exp := hall f hfW
      simp only [ExpectedUtilityPresheaf.expectOn, expect_eq_linearCombination] at heq_exp
      have hφ_eval : ∀ η : ProbLaw, canonProj hU η = s →
          Finsupp.linearCombination ℝ
            (fun x => if hx : x ∈ (canonBase hU).downset s_ν then f ⟨x, hx⟩ else 0) η.1 = φ η.1 := by
        intro η hη
        have hη_rec : η.1 = ∑ x ∈ supp η, η.1 x • (dirac x).1 := by
          ext y
          rw [Finsupp.finset_sum_apply]
          simp only [Finsupp.smul_apply, dirac_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hy : y ∈ supp η
          · rw [Finset.sum_eq_single y]
            · simp
            · intro x _ hne; simp [hne]
            · intro h; exact absurd hy h
          · rw [Finsupp.notMem_support_iff.mp hy]
            exact (Finset.sum_eq_zero (fun x hx => by
              have hne : x ≠ y := fun h => hy (h ▸ hx)
              simp [hne])).symm
        conv_rhs => rw [hη_rec, map_sum]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hxd : x ∈ (canonBase hU).downset s_ν := by
          change (canonBase hU).γ (nfSingle x) ≤ s_ν
          rw [hs_eq, ← hη, ← canonBase_γ_suppNF hU η]
          exact (canonBase hU).γ_single_le hx
        rw [dif_pos hxd]
      have heq_exp' :
          Finsupp.linearCombination ℝ
            (fun x => if hx : x ∈ (canonBase hU).downset s_ν then f ⟨x, hx⟩ else 0) ν.1 =
          Finsupp.linearCombination ℝ
            (fun x => if hx : x ∈ (canonBase hU).downset s_ν then f ⟨x, hx⟩ else 0) μ.1 := heq_exp
      rw [hφ_eval ν rfl, hφ_eval μ hproj.symm] at heq_exp'
      exact hφv (by rw [map_sub, heq_exp', sub_self])
    exact (canon_eq_iff_sub_mem_I hU rfl hproj.symm).mpr hmemI

-- Canonical Uniqueness (Theorem 1 Claim 2)
lemma canonicalBundle_unique_iso (hU : TransInvConvexCongr U) (B' : AffineExpectationBundle)
    (hB' : B'.IsCanonical) (hrep : ∀ ν μ : ProbLaw, B'.eval ν = B'.eval μ ↔ U ν = U μ) :
    Nonempty (BundleIso (canonicalBundle hU) B') ∧
    Subsingleton (BundleIso (canonicalBundle hU) B') := by
  let B := canonicalBundle hU
  letI := canonSL hU
  -- Step 1: ν ⪯ μ ↔ B'.base.γ (suppNF ν) ≤ B'.base.γ (suppNF μ)
  have hle_iff : ∀ ν μ : ProbLaw, relLe U ν μ ↔ B'.base.γ (suppNF ν) ≤ B'.base.γ (suppNF μ) := by
    intro ν μ
    constructor
    · rintro ⟨η, t, ht0, ht1, heq⟩
      have hev := (hrep μ (mix2 t ht0.le ht1.le ν η)).mpr heq
      have h1 : B'.base.γ (suppNF μ) = B'.base.γ (suppNF (mix2 t ht0.le ht1.le ν η)) :=
        congrArg Sigma.fst hev
      rw [suppNF_mix2 ht0 ht1 ν η, B'.base.γ_union] at h1
      rw [h1]
      exact le_sup_left
    · intro hts
      set t' := B'.base.γ (suppNF ν)
      set s' := B'.base.γ (suppNF μ)
      let u := B'.φ hts (B'.evalFiber ν)
      let v := B'.evalFiber μ
      let m_law := mix2 (1 / 2) (by norm_num) (by norm_num) ν μ
      have hm_s : B'.base.γ (suppNF m_law) = s' := by
        rw [suppNF_mix2 (by norm_num) (by norm_num) ν μ, B'.base.γ_union]
        exact sup_eq_right.mpr hts
      have hu'_mem : B'.φ (le_of_eq hm_s) (B'.evalFiber m_law) ∈ B'.fiberImage s' :=
        ⟨m_law, hm_s, rfl⟩
      have hv_mem : v ∈ B'.fiberImage s' := ⟨μ, rfl, B'.φ_id s' v⟩
      -- Express u' = lineMap u v (1/2) via eval_mix
      have hu'_eq : B'.φ (le_of_eq hm_s) (B'.evalFiber m_law) =
          AffineMap.lineMap u v (1 / 2 : ℝ) := by
        let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
        have hp : p ∈ stdSimplex ℝ (Fin 2) :=
          ⟨fun i => by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
        have hm_mix : m_law = mix p hp (fun _ => 0) ![ν, μ] := by
          apply ProbLaw.ext; simp [m_law, mix, mix2, p, Fin.sum_univ_two, shift_zero]; norm_num
        have hev := B'.eval_mix p hp (fun _ => 0) ![ν, μ]
        let Ipos := Finset.univ.filter (fun i : Fin 2 => 0 < p i)
        have hIpos : Ipos = Finset.univ := by
          ext i; fin_cases i <;> simp [Ipos, p]
        have hs_eq : Ipos.sup' (by rw [hIpos]; exact Finset.univ_nonempty)
            (fun i => B'.base.T 0 (B'.base.γ (suppNF (![ν, μ] i)))) = s' := by
          have : Ipos.sup' (by rw [hIpos]; exact Finset.univ_nonempty)
              (fun i => B'.base.T 0 (B'.base.γ (suppNF (![ν, μ] i)))) =
              B'.base.T 0 t' ⊔ B'.base.T 0 s' := by
            rw [Finset.sup'_congr _ hIpos (fun _ _ => rfl)]
            simp [Fin.univ_succ, t', s']
          rw [this, B'.base.T_zero, B'.base.T_zero, sup_eq_right.mpr hts]
        have heq_comb : B'.φ (le_of_eq hm_s) (B'.evalFiber m_law) =
            Finset.affineCombination ℝ (Finset.univ : Finset (Fin 2)) ![u, v] p := by
          have h2 : B'.eval m_law = ⟨s', Finset.affineCombination ℝ (Finset.univ : Finset (Fin 2)) ![u, v] p⟩ := by
            rw [hm_mix, hev]
            apply Sigma.ext hs_eq
            have htrans : B'.φ (le_of_eq hs_eq)
                (Finset.affineCombination ℝ Ipos
                  (fun i => if hi : i ∈ Ipos then
                    B'.φ (Finset.le_sup' (fun j => B'.base.T 0 (B'.base.γ (suppNF (![ν, μ] j)))) hi)
                      (B'.L 0 (B'.base.γ (suppNF (![ν, μ] i))) (B'.evalFiber (![ν, μ] i)))
                  else B'.defaultPt _) p) =
                Finset.affineCombination ℝ (Finset.univ : Finset (Fin 2)) ![u, v] p := by
              have hsumI : ∑ i ∈ Ipos, p i = 1 := by rw [hIpos]; exact hp.2
              rw [Finset.map_affineCombination _ _ _ hsumI]
              have hI_rw : ∀ (T : Finset (Fin 2)) (f : Fin 2 → B'.A s'), T = Finset.univ →
                  Finset.affineCombination ℝ T f p = Finset.affineCombination ℝ Finset.univ f p := by
                rintro T f rfl; rfl
              rw [hI_rw Ipos _ hIpos]
              refine Finset.affineCombination_congr (Finset.univ : Finset (Fin 2))
                (fun _ _ => rfl) (fun i _ => ?_)
              have hi : i ∈ Ipos := by rw [hIpos]; exact Finset.mem_univ i
              simp only [Function.comp_apply, dif_pos hi, B'.φ_comp]
              fin_cases i
              · have hL0 := B'.L_zero t' (B'.evalFiber ν)
                calc B'.φ _ (B'.L 0 t' (B'.evalFiber ν))
                    = B'.φ hts (B'.φ (le_of_eq (B'.base.T_zero t')) (B'.L 0 t' (B'.evalFiber ν))) := by
                        rw [B'.φ_comp]
                  _ = B'.φ hts (B'.evalFiber ν) := by rw [hL0]
              · have hL0 := B'.L_zero s' (B'.evalFiber μ)
                calc B'.φ _ (B'.L 0 s' (B'.evalFiber μ))
                    = B'.φ (le_refl s') (B'.φ (le_of_eq (B'.base.T_zero s')) (B'.L 0 s' (B'.evalFiber μ))) := by
                        rw [B'.φ_comp]
                  _ = B'.evalFiber μ := by rw [hL0, B'.φ_id]
            have hheq : ∀ (s1 s2 : B'.base.S) (h : s1 = s2) (a : B'.A s1) (b : B'.A s2),
                B'.φ (le_of_eq h) a = b → HEq a b := by
              rintro s1 _ rfl a b hab; rw [B'.φ_id] at hab; rw [hab]
            exact hheq _ _ hs_eq _ _ htrans
          have hheq2 : ∀ (s1 s2 : B'.base.S) (h : s1 = s2) (a : B'.A s1) (b : B'.A s2),
              HEq a b → B'.φ (le_of_eq h) a = b := by
            rintro s1 _ rfl a b hab; rw [B'.φ_id, eq_of_heq hab]
          exact hheq2 _ _ hm_s _ _ (Sigma.ext_iff.mp h2).2
        rw [heq_comb]
        rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hp.2 u,
          Finset.weightedVSubOfPoint_apply, Fin.sum_univ_two, AffineMap.lineMap_apply]
        simp [p]
      obtain ⟨w, hw_mem, lam, hl0, hl1, hv_eq⟩ := (hB' s').1 _ hu'_mem v hv_mem
      obtain ⟨η, hη, rfl⟩ := hw_mem
      rw [hu'_eq] at hv_eq
      -- Rearrange v = (1 - lam) ((1/2) u + (1/2) v) + lam w into v = (1 - th) u + th w
      let th := (2 * lam) / (1 + lam)
      have hth0 : 0 < th := div_pos (by linarith) (by linarith)
      have hth1 : th < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hv_line : v = AffineMap.lineMap u (B'.φ (le_of_eq hη) (B'.evalFiber η)) th := by
        rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at hv_eq
        rw [AffineMap.lineMap_apply]
        -- Work in vector space B'.V s' by subtracting u
        apply vsub_left_cancel (p := u)
        have h1 : v -ᵥ u = (lam • (B'.φ (le_of_eq hη) (B'.evalFiber η) -ᵥ ((1 / 2 : ℝ) • (v -ᵥ u) +ᵥ u))) +
            ((1 / 2 : ℝ) • (v -ᵥ u)) := by
          conv_lhs => rw [hv_eq]
          rw [vadd_vsub_assoc, vadd_vsub]
        have h2 : B'.φ (le_of_eq hη) (B'.evalFiber η) -ᵥ ((1 / 2 : ℝ) • (v -ᵥ u) +ᵥ u) =
            (B'.φ (le_of_eq hη) (B'.evalFiber η) -ᵥ u) - (1 / 2 : ℝ) • (v -ᵥ u) := by
          rw [vsub_vadd_eq_vsub_sub]
        rw [h2, smul_sub, smul_smul] at h1
        have h3 : ((1 + lam) / 2 : ℝ) • (v -ᵥ u) = lam • (B'.φ (le_of_eq hη) (B'.evalFiber η) -ᵥ u) := by
          have hsub : (v -ᵥ u) - ((1 / 2 : ℝ) • (v -ᵥ u) - (lam * (1 / 2)) • (v -ᵥ u)) =
              lam • (B'.φ (le_of_eq hη) (B'.evalFiber η) -ᵥ u) := by
            have hstep := congrArg (fun x => x - ((1 / 2 : ℝ) • (v -ᵥ u) - (lam * (1 / 2)) • (v -ᵥ u))) h1
            dsimp only at hstep
            rw [hstep]; abel
          have hcoeff : (v -ᵥ u) - ((1 / 2 : ℝ) • (v -ᵥ u) - (lam * (1 / 2)) • (v -ᵥ u)) =
              ((1 + lam) / 2 : ℝ) • (v -ᵥ u) := by
            calc (v -ᵥ u) - ((1 / 2 : ℝ) • (v -ᵥ u) - (lam * (1 / 2)) • (v -ᵥ u))
                = (1 : ℝ) • (v -ᵥ u) - ((1 / 2 : ℝ) - lam * (1 / 2)) • (v -ᵥ u) := by
                    rw [one_smul, sub_smul]
              _ = ((1 : ℝ) - (1 / 2 - lam * (1 / 2))) • (v -ᵥ u) := (sub_smul _ _ _).symm
              _ = ((1 + lam) / 2 : ℝ) • (v -ᵥ u) := by congr 1; ring
          rwa [← hcoeff]
        have hden : ((1 + lam) / 2 : ℝ) ≠ 0 := by linarith
        have h4 : v -ᵥ u = ((1 + lam) / 2 : ℝ)⁻¹ • (lam • (B'.φ (le_of_eq hη) (B'.evalFiber η) -ᵥ u)) := by
          rw [← h3, inv_smul_smul₀ hden]
        rw [vadd_vsub, h4, smul_smul]
        congr 1
        dsimp [th]; field_simp [show 1 + lam ≠ 0 by linarith]
      -- Show B'.eval (mix2 th ν η) = B'.eval μ
      refine ⟨η, th, hth0, hth1, ?_⟩
      rw [← hrep]
      symm
      let p : Fin 2 → ℝ := ![1 - th, th]
      have hp : p ∈ stdSimplex ℝ (Fin 2) :=
        ⟨fun i => by fin_cases i <;> simp [p] <;> linarith, by simp [p, Fin.sum_univ_two]⟩
      have hmix_eq : mix2 th hth0.le hth1.le ν η = mix p hp (fun _ => 0) ![ν, η] := by
        apply ProbLaw.ext; simp [mix, mix2, p, Fin.sum_univ_two, shift_zero]
      have hev := B'.eval_mix p hp (fun _ => 0) ![ν, η]
      rw [hmix_eq, hev]
      let Ipos := Finset.univ.filter (fun i : Fin 2 => 0 < p i)
      have hIpos : Ipos = Finset.univ := by
        ext i; fin_cases i <;> simp [Ipos, p] <;> linarith
      have hs_eq : Ipos.sup' (by rw [hIpos]; exact Finset.univ_nonempty)
          (fun i => B'.base.T 0 (B'.base.γ (suppNF (![ν, η] i)))) = s' := by
        have : Ipos.sup' (by rw [hIpos]; exact Finset.univ_nonempty)
            (fun i => B'.base.T 0 (B'.base.γ (suppNF (![ν, η] i)))) =
            B'.base.T 0 t' ⊔ B'.base.T 0 (B'.base.γ (suppNF η)) := by
          rw [Finset.sup'_congr _ hIpos (fun _ _ => rfl)]
          simp [Fin.univ_succ, t']
        rw [this, B'.base.T_zero, B'.base.T_zero, hη, sup_eq_right.mpr hts]
      apply Sigma.ext hs_eq
      have htrans : B'.φ (le_of_eq hs_eq)
          (Finset.affineCombination ℝ Ipos
            (fun i => if hi : i ∈ Ipos then
              B'.φ (Finset.le_sup' (fun j => B'.base.T 0 (B'.base.γ (suppNF (![ν, η] j)))) hi)
                (B'.L 0 (B'.base.γ (suppNF (![ν, η] i))) (B'.evalFiber (![ν, η] i)))
            else B'.defaultPt _) p) = v := by
        have hsumI : ∑ i ∈ Ipos, p i = 1 := by rw [hIpos]; exact hp.2
        rw [Finset.map_affineCombination _ _ _ hsumI]
        have hcongr : Finset.affineCombination ℝ Ipos
            ((B'.φ (le_of_eq hs_eq)) ∘ fun i => if hi : i ∈ Ipos then
              B'.φ (Finset.le_sup' (fun j => B'.base.T 0 (B'.base.γ (suppNF (![ν, η] j)))) hi)
                (B'.L 0 (B'.base.γ (suppNF (![ν, η] i))) (B'.evalFiber (![ν, η] i)))
            else B'.defaultPt _) p =
            Finset.affineCombination ℝ (Finset.univ : Finset (Fin 2))
              ![u, B'.φ (le_of_eq hη) (B'.evalFiber η)] p := by
          have hI_rw : ∀ (T : Finset (Fin 2)) (f : Fin 2 → B'.A s'), T = Finset.univ →
              Finset.affineCombination ℝ T f p = Finset.affineCombination ℝ Finset.univ f p := by
            rintro T f rfl; rfl
          rw [hI_rw Ipos _ hIpos]
          refine Finset.affineCombination_congr (Finset.univ : Finset (Fin 2))
            (fun _ _ => rfl) (fun i _ => ?_)
          have hi : i ∈ Ipos := by rw [hIpos]; exact Finset.mem_univ i
          simp only [Function.comp_apply, dif_pos hi, B'.φ_comp]
          fin_cases i
          · have hL0 := B'.L_zero t' (B'.evalFiber ν)
            calc B'.φ _ (B'.L 0 t' (B'.evalFiber ν))
                = B'.φ hts (B'.φ (le_of_eq (B'.base.T_zero t')) (B'.L 0 t' (B'.evalFiber ν))) := by
                    rw [B'.φ_comp]
              _ = B'.φ hts (B'.evalFiber ν) := by rw [hL0]
          · have hL0 := B'.L_zero (B'.base.γ (suppNF η)) (B'.evalFiber η)
            calc B'.φ _ (B'.L 0 _ (B'.evalFiber η))
                = B'.φ (le_of_eq hη) (B'.φ (le_of_eq (B'.base.T_zero _)) (B'.L 0 _ (B'.evalFiber η))) := by
                    rw [B'.φ_comp]
              _ = B'.φ (le_of_eq hη) (B'.evalFiber η) := by rw [hL0]
        rw [hcongr,
          Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hp.2 u,
          Finset.weightedVSubOfPoint_apply, Fin.sum_univ_two]
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, vsub_self,
          smul_zero, zero_add]
        rw [hv_line, AffineMap.lineMap_apply]
      have hheq : ∀ (s1 s2 : B'.base.S) (h : s1 = s2) (a : B'.A s1) (b : B'.A s2),
          B'.φ (le_of_eq h) a = b → HEq a b := by
        rintro s1 _ rfl a b hab; rw [B'.φ_id] at hab; rw [hab]
      exact hheq _ _ hs_eq _ _ htrans
  -- Step 2: Order isomorphism α : B.base.S ≃o B'.base.S with α ∘ B.base.γ = B'.base.γ
  let αFun : CanonS hU → B'.base.S :=
    Quotient.lift (fun ν => B'.base.γ (suppNF ν)) (fun ν μ h =>
      le_antisymm ((hle_iff ν μ).mp h.1) ((hle_iff μ ν).mp h.2))
  have hα_le : ∀ s₁ s₂ : CanonS hU, αFun s₁ ≤ αFun s₂ ↔ s₁ ≤ s₂ :=
    fun s₁ s₂ => Quotient.inductionOn₂ s₁ s₂ (fun ν μ => (hle_iff ν μ).symm)
  have hα_γ : ∀ A : NonemptyFinset, αFun (B.base.γ A) = B'.base.γ A := by
    intro A
    -- Build uniform law on A
    let k := A.1.card
    have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.Nonempty.card_pos A.2)
    let νA : ProbLaw :=
      ⟨∑ x ∈ A.1, (k : ℝ)⁻¹ • (dirac x).1,
        ⟨fun y => by
          rw [Finsupp.finset_sum_apply]
          exact Finset.sum_nonneg (fun x _ => by
            rw [Finsupp.smul_apply, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr hk.le) ((dirac x).nonneg y)),
         by
          rw [map_sum]
          have : ∑ x ∈ A.1, aug ((k : ℝ)⁻¹ • (dirac x).1) = ∑ _x ∈ A.1, (k : ℝ)⁻¹ :=
            Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul, (dirac x).aug_eq, mul_one])
          rw [this, Finset.sum_const, nsmul_eq_mul]
          exact mul_inv_cancel₀ hk.ne'⟩⟩
    have hsuppA : suppNF νA = A := by
      apply Subtype.ext
      ext y
      simp only [suppNF, mem_supp_iff, νA, Finsupp.finset_sum_apply, Finsupp.smul_apply,
        dirac_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hy : y ∈ A.1
      · rw [Finset.sum_eq_single y]
        · simp [inv_pos.mpr hk, hy]
        · intro x _ hne; simp [hne]
        · intro h; exact absurd hy h
      · have h0 : ∑ x ∈ A.1, (if x = y then (k : ℝ)⁻¹ else 0) = 0 :=
          Finset.sum_eq_zero (fun x hx => by simp [show x ≠ y from fun h => hy (h ▸ hx)])
        rw [h0]; simp [hy]
    rw [← hsuppA]
    change αFun ((canonBase hU).γ (suppNF νA)) = B'.base.γ (suppNF νA)
    rw [canonBase_γ_suppNF]
    rfl
  have hα_surj : Function.Surjective αFun := by
    intro s'
    obtain ⟨A, rfl⟩ := B'.base.γ_surj s'
    exact ⟨B.base.γ A, hα_γ A⟩
  have hα_inj : Function.Injective αFun := fun s₁ s₂ h =>
    le_antisymm ((hα_le s₁ s₂).mp h.le) ((hα_le s₂ s₁).mp h.ge)
  let α : B.base.S ≃o B'.base.S :=
    { toEquiv := Equiv.ofBijective αFun ⟨hα_inj, hα_surj⟩
      map_rel_iff' := @hα_le }
  have hα_downset : ∀ s : CanonS hU, B'.base.downset (α s) = B.base.downset s := by
    intro s; ext x
    simp only [SemilatticeQuot.downset, Set.mem_setOf_eq]
    have h1 : B'.base.γ (nfSingle x) = α (B.base.γ (nfSingle x)) := (hα_γ (nfSingle x)).symm
    rw [h1]
    exact α.le_iff_le
  -- Step 3: For each s, construct affine isomorphism ψ_s : B.A s ≃ᵃ[ℝ] B'.A (α s)
  -- Define linear map L_s : SignedMeas →ₗ[ℝ] B'.V (α s) sending δ_x ↦ g'_{α s}(x) -ᵥ q'_0
  have hψ_ex : ∀ s : CanonS hU, ∃ e : B.A s ≃ᵃ[ℝ] B'.A (α s),
      ∀ (x : ℝ) (hx : x ∈ B.base.downset s),
        e (B.integrand s x hx) = B'.integrand (α s) x (by rw [hα_downset]; exact hx) := by
    intro s
    let s' := α s
    let q₀' := B'.defaultPt s'
    let linG : SignedMeas →ₗ[ℝ] B'.V s' :=
      Finsupp.linearCombination ℝ (fun x => B'.integrandExt s' x -ᵥ q₀')
    have hα_s : αFun s = s' := rfl
    have hlinG_prob : ∀ (ν : ProbLaw) (hν : canonProj hU ν = s),
        linG ν.1 +ᵥ q₀' = B'.φ (le_of_eq (by
          change αFun (canonProj hU ν) = s'
          rw [hν, hα_s])) (B'.evalFiber ν) := by
      intro ν hν
      have hsν : B'.base.γ (suppNF ν) = s' := by
        change αFun (canonProj hU ν) = s'; rw [hν, hα_s]
      have hsum : ∑ x ∈ supp ν, ν.1 x = 1 := ν.sum_eq
      have hcomb : B'.φ (le_of_eq hsν) (B'.evalFiber ν) =
          Finset.affineCombination ℝ (supp ν) (B'.integrandExt s') ν.1 := by
        unfold AffineExpectationBundle.evalFiber
        rw [Finset.map_affineCombination _ _ _ hsum]
        refine Finset.affineCombination_congr (supp ν) (fun _ _ => rfl) (fun x hx => ?_)
        have hxd1 : x ∈ B'.base.downset (B'.base.γ (suppNF ν)) := B'.base.γ_single_le hx
        have hxd2 : x ∈ B'.base.downset s' := B'.base.downset_mono (le_of_eq hsν) hxd1
        simp only [Function.comp_apply, AffineExpectationBundle.integrandExt, dif_pos hxd1, dif_pos hxd2]
        exact B'.integrand_φ (le_of_eq hsν) x hxd1
      rw [hcomb, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hsum q₀',
        Finset.weightedVSubOfPoint_apply]
      congr 1
    -- Show canonI hU s ≤ ker linG
    have hI_ker : canonI hU s ≤ LinearMap.ker linG := by
      rw [canonI, Submodule.span_le]
      rintro v ⟨a, b, hab, rfl⟩
      obtain ⟨ν, hν, ha⟩ := a.2
      obtain ⟨μ, hμ, hb⟩ := b.2
      have hUeq : U ν = U μ := hab ν μ ha.symm hb.symm
      have hev := (hrep ν μ).mpr hUeq
      rw [SetLike.mem_coe, LinearMap.mem_ker, ha, hb, map_sub, sub_eq_zero]
      apply vadd_right_cancel (p := q₀')
      rw [hlinG_prob ν hν, hlinG_prob μ hμ]
      have hhs1 : B'.base.γ (suppNF ν) = s' := by change αFun (canonProj hU ν) = s'; rw [hν, hα_s]
      have hhs2 : B'.base.γ (suppNF μ) = s' := by change αFun (canonProj hU μ) = s'; rw [hμ, hα_s]
      have hheq_φ : ∀ {s1 s2 : B'.base.S} (h1 : s1 = s') (h2 : s2 = s')
          {a1 : B'.A s1} {a2 : B'.A s2},
          HEq a1 a2 → B'.φ (le_of_eq h1) a1 = B'.φ (le_of_eq h2) a2 := by
        rintro s1 s2 rfl rfl a1 a2 h; rw [eq_of_heq h]
      exact hheq_φ hhs1 hhs2 (Sigma.ext_iff.mp hev).2
    let linQ : (SignedMeas ⧸ canonI hU s) →ₗ[ℝ] B'.V s' :=
      Submodule.liftQ (canonI hU s) linG hI_ker
    -- Define affine map ψ_map : B.A s →ᵃ[ℝ] B'.A s'
    letI := canonTorsor hU s
    let ψ_map : B.A s →ᵃ[ℝ] B'.A s' :=
      { toFun := fun a => linQ a.1 +ᵥ q₀'
        linear :=
          { toFun := fun v => linQ v.1
            map_add' := fun v w => map_add linQ v.1 w.1
            map_smul' := fun c v => map_smul linQ c v.1 }
        map_vadd' := fun a v => by
          change linQ (v.1 + a.1) +ᵥ q₀' = linQ v.1 +ᵥ (linQ a.1 +ᵥ q₀')
          rw [map_add, add_vadd] }
    -- Injectivity of ψ_map (via positive/negative decomposition of μ₁ - μ₂ ∈ E_s ∩ E_0!)
    have hψ_inj : Function.Injective ψ_map := by
      intro a₁ a₂ heq
      obtain ⟨μ₁, hμ₁E, hμ₁q⟩ := a₁.2.1
      obtain ⟨μ₂, hμ₂E, hμ₂q⟩ := a₂.2.1
      have haug₁ : aug μ₁ = 1 := by have := a₁.2.2; rwa [← hμ₁q] at this
      have haug₂ : aug μ₂ = 1 := by have := a₂.2.2; rwa [← hμ₂q] at this
      have hlin0 : linG (μ₁ - μ₂) = 0 := by
        have h1 : linQ a₁.1 = linQ a₂.1 :=
          vadd_right_cancel (p := q₀') (show linQ a₁.1 +ᵥ q₀' = linQ a₂.1 +ᵥ q₀' from heq)
        rw [← hμ₁q, ← hμ₂q] at h1
        change linG μ₁ = linG μ₂ at h1
        rw [map_sub, h1, sub_self]
      have hdiffE : μ₁ - μ₂ ∈ canonE hU s := Submodule.sub_mem _ hμ₁E hμ₂E
      have hdiffAug : aug (μ₁ - μ₂) = 0 := by rw [map_sub, haug₁, haug₂, sub_self]
      -- Decompose μ₁ - μ₂ = ∑ c_i α_i - ∑ d_j β_j with c_i, d_j > 0 and α_i, β_j ∈ F_s
      classical
      rw [canonE, Submodule.mem_span_set] at hdiffE
      obtain ⟨f, hf_supp, hsum⟩ := hdiffE
      let Spos := f.support.filter (fun v => 0 < f v)
      let Sneg := f.support.filter (fun v => f v < 0)
      have hdisj : Disjoint Spos Sneg :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => not_lt.mpr h1.le h2)
      have hunion : Spos ∪ Sneg = f.support := by
        ext v; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv
          rcases lt_or_gt_of_ne (Finsupp.mem_support_iff.mp hv) with hneg | hpos
          · right; exact ⟨hv, hneg⟩
          · left; exact ⟨hv, hpos⟩
      have hsum_split : μ₁ - μ₂ = (∑ v ∈ Spos, f v • v) - (∑ v ∈ Sneg, (-f v) • v) := by
        rw [← hsum]
        change ∑ v ∈ f.support, f v • v = _
        rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun v _ => by rw [neg_smul, neg_neg])
      let Cpos := ∑ v ∈ Spos, f v
      let Cneg := ∑ v ∈ Sneg, (-f v)
      have hCeq : Cpos = Cneg := by
        have h1 := congrArg aug hsum_split
        rw [hdiffAug, map_sub, map_sum, map_sum] at h1
        have hP : ∑ v ∈ Spos, aug (f v • v) = Cpos := Finset.sum_congr rfl (fun v hv => by
          obtain ⟨ν, _, rfl⟩ := hf_supp (Finset.mem_of_mem_filter v hv)
          rw [map_smul, smul_eq_mul, ν.aug_eq, mul_one])
        have hN : ∑ v ∈ Sneg, aug ((-f v) • v) = Cneg := Finset.sum_congr rfl (fun v hv => by
          obtain ⟨ν, _, rfl⟩ := hf_supp (Finset.mem_of_mem_filter v hv)
          rw [map_smul, smul_eq_mul, ν.aug_eq, mul_one])
        rw [hP, hN] at h1
        linarith
      have hC_nonneg : 0 ≤ Cpos := Finset.sum_nonneg (fun v hv => (Finset.mem_filter.mp hv).2.le)
      have hmemI : μ₁ - μ₂ ∈ canonI hU s := by
        rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
        · have hSpos_empty : Spos = ∅ := by
            by_contra hne
            obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hv_pos : 0 < f v := (Finset.mem_filter.mp hv).2
            have hle : f v ≤ Cpos :=
              Finset.single_le_sum (fun w hw => (Finset.mem_filter.mp hw).2.le) hv
            linarith
          have hSneg_empty : Sneg = ∅ := by
            by_contra hne
            obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hv_pos : 0 < -f v := neg_pos.mpr (Finset.mem_filter.mp hv).2
            have hle : -f v ≤ Cneg :=
              Finset.single_le_sum (fun w hw => (neg_pos.mpr (Finset.mem_filter.mp hw).2).le) hv
            linarith
          rw [hsum_split, hSpos_empty, hSneg_empty]
          simp
        · -- Build probability laws α₀, β₀ ∈ F_s with μ₁ - μ₂ = Cpos • (α₀ - β₀)
          have hmemP : (Cpos⁻¹ • ∑ v ∈ Spos, f v • v) ∈ stratumSet hU s := by
            rw [Finset.smul_sum]
            have h := (convex_stratumSet hU s).sum_mem (t := Spos) (w := fun v => Cpos⁻¹ * f v)
              (fun v hv => mul_nonneg (inv_nonneg.mpr hCpos.le) (Finset.mem_filter.mp hv).2.le)
              (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hCpos.ne')
              (fun v hv => hf_supp (Finset.mem_of_mem_filter v hv))
            simpa only [smul_smul] using h
          have hmemN : (Cpos⁻¹ • ∑ v ∈ Sneg, (-f v) • v) ∈ stratumSet hU s := by
            rw [Finset.smul_sum]
            have h := (convex_stratumSet hU s).sum_mem (t := Sneg) (w := fun v => Cpos⁻¹ * (-f v))
              (fun v hv => mul_nonneg (inv_nonneg.mpr hCpos.le)
                (neg_pos.mpr (Finset.mem_filter.mp hv).2).le)
              (by
                rw [← Finset.mul_sum]
                change Cpos⁻¹ * Cneg = 1
                rw [← hCeq]; exact inv_mul_cancel₀ hCpos.ne')
              (fun v hv => hf_supp (Finset.mem_of_mem_filter v hv))
            simpa only [smul_smul] using h
          obtain ⟨α₀, hα₀s, hα₀⟩ := hmemP
          obtain ⟨β₀, hβ₀s, hβ₀⟩ := hmemN
          have hdiff_eq : μ₁ - μ₂ = Cpos • (α₀.1 - β₀.1) := by
            rw [hsum_split, ← hα₀, ← hβ₀, ← smul_sub, smul_smul, mul_inv_cancel₀ hCpos.ne', one_smul]
          rw [hdiff_eq, map_smul, map_sub, smul_eq_zero] at hlin0
          have hlin_eq : linG α₀.1 = linG β₀.1 := sub_eq_zero.mp (hlin0.resolve_left hCpos.ne')
          have hev_eq : B'.eval α₀ = B'.eval β₀ := by
            have hs_ab : B'.base.γ (suppNF α₀) = B'.base.γ (suppNF β₀) := by
              change αFun (canonProj hU α₀) = αFun (canonProj hU β₀)
              rw [hα₀s, hβ₀s]
            have hfib : B'.φ (le_of_eq (by change αFun (canonProj hU α₀) = s'; rw [hα₀s, hα_s]))
                  (B'.evalFiber α₀) =
                B'.φ (le_of_eq (by change αFun (canonProj hU β₀) = s'; rw [hβ₀s, hα_s]))
                  (B'.evalFiber β₀) := by
              rw [← hlinG_prob α₀ hα₀s, ← hlinG_prob β₀ hβ₀s, hlin_eq]
            apply Sigma.ext hs_ab
            have h1 : B'.base.γ (suppNF α₀) = s' := by
              change αFun (canonProj hU α₀) = s'; rw [hα₀s, hα_s]
            have h2 : B'.base.γ (suppNF β₀) = s' := by
              change αFun (canonProj hU β₀) = s'; rw [hβ₀s, hα_s]
            have hheq_of_φ : ∀ {sa sb : B'.base.S} (ha : sa = s') (hb : sb = s')
                {xa : B'.A sa} {xb : B'.A sb},
                B'.φ (le_of_eq ha) xa = B'.φ (le_of_eq hb) xb → HEq xa xb := by
              rintro sa sb rfl rfl xa xb hab
              rw [B'.φ_id, B'.φ_id] at hab; rw [hab]
            exact hheq_of_φ h1 h2 hfib
          have hUab : U α₀ = U β₀ := (hrep α₀ β₀).mp hev_eq
          rw [hdiff_eq]
          exact Submodule.smul_mem _ _ ((canon_eq_iff_sub_mem_I hU hα₀s hβ₀s).mp hUab)
      apply Subtype.ext
      rw [← hμ₁q, ← hμ₂q]
      change (Submodule.Quotient.mk μ₁ : SignedMeas ⧸ canonI hU s) = Submodule.Quotient.mk μ₂
      rw [Submodule.Quotient.eq]
      exact hmemI
    -- Surjectivity of ψ_map (range is affine subspace containing fiberImage s', which spans ⊤!)
    have hψ_surj : Function.Surjective ψ_map := by
      have hsub : B'.fiberImage s' ⊆ Set.range ψ_map := by
        rintro v ⟨ν, hν, rfl⟩
        have hνs : canonProj hU ν = s := by
          apply hα_inj
          exact hν
        let a : B.A s := ⟨Submodule.Quotient.mk ν.1,
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨ν, hνs, rfl⟩), ν.aug_eq⟩
        refine ⟨a, ?_⟩
        change linG ν.1 +ᵥ q₀' = _
        exact hlinG_prob ν hνs
      have hrange : (AffineSubspace.map ψ_map ⊤ : AffineSubspace ℝ (B'.A s')) = ⊤ := by
        rw [eq_top_iff, ← (hB' s').2, affineSpan_le]
        intro v hv
        obtain ⟨a, rfl⟩ := hsub hv
        exact ⟨a, trivial, rfl⟩
      intro y
      have hy : y ∈ (AffineSubspace.map ψ_map ⊤ : AffineSubspace ℝ (B'.A s')) := by
        rw [hrange]; trivial
      obtain ⟨a, _, rfl⟩ := hy
      exact ⟨a, rfl⟩
    let e : B.A s ≃ᵃ[ℝ] B'.A s' :=
      AffineEquiv.ofBijective (show Function.Bijective ψ_map from ⟨hψ_inj, hψ_surj⟩)
    refine ⟨e, ?_⟩
    intro x hx
    change linQ (B.integrand s x hx).1 +ᵥ q₀' = B'.integrand s' x _
    rw [canonicalBundle_integrand hU s x hx]
    change linG (dirac x).1 +ᵥ q₀' = _
    have hx' : x ∈ B'.base.downset s' := by rw [hα_downset]; exact hx
    simp only [linG, dirac, Finsupp.linearCombination_single, one_smul,
      AffineExpectationBundle.integrandExt, dif_pos hx', vsub_vadd]
  choose ψ hψ_int using hψ_ex
  -- Helper: every element of B.A s lies in the affine span of {B.integrand s x hx | x ∈ D_s}
  have hspan_int : ∀ (s : CanonS hU) (P : B.A s → Prop),
      (∀ (x : ℝ) (hx : x ∈ B.base.downset s), P (B.integrand s x hx)) →
      (∀ (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∑ x ∈ S, w x = 1)
        (hS : ∀ x ∈ S, x ∈ B.base.downset s),
        P (Finset.affineCombination ℝ S (B.integrandExt s) w)) →
      ∀ a : B.A s, P a := by
    intro s P _ hcomb a
    obtain ⟨μ, hμE, hμq⟩ := a.2.1
    have haug_μ : aug μ = 1 := by have := a.2.2; rwa [← hμq] at this
    have hsupp : ∀ x ∈ μ.support, x ∈ B.base.downset s := by
      rw [SetLike.mem_coe, canonE_eq_span_downset, Submodule.mem_span_set] at hμE
      obtain ⟨c, hc_supp, hcsum⟩ := hμE
      intro x hx
      by_contra hnot
      have h0 : μ x = 0 := by
        rw [← hcsum]
        change (∑ v ∈ c.support, c v • v) x = 0
        rw [Finsupp.finset_sum_apply]
        refine Finset.sum_eq_zero (fun v hv => ?_)
        obtain ⟨y, hy, rfl⟩ := hc_supp hv
        have hne : y ≠ x := fun h => hnot (h ▸ hy)
        simp [dirac_apply, hne]
      exact Finsupp.mem_support_iff.mp hx h0
    have hsum_μ : ∑ x ∈ μ.support, μ x = 1 := by rwa [aug_apply, Finsupp.sum] at haug_μ
    have ha_eq : a = Finset.affineCombination ℝ μ.support (B.integrandExt s) μ := by
      let q₀ := B.defaultPt s
      letI := canonTorsor hU s
      apply Subtype.ext
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one (k := ℝ) _ _ _ hsum_μ q₀]
      change a.1 = (Finset.weightedVSubOfPoint μ.support (B.integrandExt s) q₀ μ).1 + q₀.1
      rw [Finset.weightedVSubOfPoint_apply]
      have hcoe : (∑ x ∈ μ.support, μ x • (B.integrandExt s x -ᵥ q₀) : canonV hU s).1 =
          ∑ x ∈ μ.support, μ x • ((B.integrandExt s x).1 - q₀.1) := by
        rw [Submodule.coe_sum]
        exact Finset.sum_congr rfl (fun _ _ => rfl)
      rw [hcoe]
      have h1 : ∑ x ∈ μ.support, μ x • ((B.integrandExt s x).1 - q₀.1) =
          (∑ x ∈ μ.support, μ x • (Submodule.Quotient.mk (dirac x).1 : SignedMeas ⧸ canonI hU s)) -
          (∑ x ∈ μ.support, μ x) • q₀.1 := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hxd : x ∈ (canonBase hU).downset s := hsupp x hx
        have hgx : (B.integrandExt s x).1 = Submodule.Quotient.mk (dirac x).1 := by
          change (if hx' : x ∈ (canonBase hU).downset s then B.integrand s x hx' else B.defaultPt s).1 = _
          rw [dif_pos hxd]
          exact canonicalBundle_integrand hU s x hxd
        rw [hgx, smul_sub]
      rw [h1, hsum_μ, one_smul, sub_add_cancel]
      have h2 : ∑ x ∈ μ.support, μ x • (Submodule.Quotient.mk (dirac x).1 : SignedMeas ⧸ canonI hU s) =
          Submodule.Quotient.mk (∑ x ∈ μ.support, μ x • (dirac x).1) := by
        change ∑ x ∈ μ.support, μ x • (canonI hU s).mkQ (dirac x).1 = (canonI hU s).mkQ _
        rw [map_sum]
        exact Finset.sum_congr rfl (fun x _ => (map_smul _ _ _).symm)
      rw [h2, ← hμq]
      change (canonI hU s).mkQ μ = (canonI hU s).mkQ (∑ x ∈ μ.support, μ x • (dirac x).1)
      congr 1
      ext y
      rw [Finsupp.finset_sum_apply]
      simp only [Finsupp.smul_apply, dirac_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hy : y ∈ μ.support
      · rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hne; simp [hne]
        · intro h; exact absurd hy h
      · rw [Finsupp.notMem_support_iff.mp hy]
        exact (Finset.sum_eq_zero (fun x hx => by
          have hne : x ≠ y := fun h => hy (h ▸ hx)
          simp [hne])).symm
    rw [ha_eq]
    exact hcomb μ.support μ hsum_μ hsupp
  -- Helper: two affine maps out of B.A s agreeing on all B.integrand s x hx are equal
  have haff_ext : ∀ (s : CanonS hU) {V' P' : Type} [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' P']
      (f g : B.A s →ᵃ[ℝ] P'),
      (∀ (x : ℝ) (hx : x ∈ B.base.downset s), f (B.integrand s x hx) = g (B.integrand s x hx)) →
      ∀ a : B.A s, f a = g a := by
    intro s _ _ _ _ _ f g hfg
    refine hspan_int s (fun a => f a = g a) hfg (fun S w hw hS => ?_)
    dsimp only
    rw [Finset.map_affineCombination _ _ _ hw, Finset.map_affineCombination _ _ _ hw]
    refine Finset.affineCombination_congr S (fun _ _ => rfl) (fun x hx => ?_)
    simp only [Function.comp_apply, AffineExpectationBundle.integrandExt, dif_pos (hS x hx)]
    exact hfg x (hS x hx)
  -- Existence of BundleIso B B'
  have hα_T : ∀ r s, α (B.base.T r s) = B'.base.T r (α s) := by
    intro r s
    obtain ⟨A, rfl⟩ := B.base.γ_surj s
    rw [← B.base.γ_shift]
    change αFun (B.base.γ (nfShift r A)) = B'.base.T r (αFun (B.base.γ A))
    rw [hα_γ, B'.base.γ_shift, hα_γ]
  let iso : BundleIso B B' :=
    { α := α
      α_γ := hα_γ
      ψ := ψ
      ψ_φ := fun {t s} hts => haff_ext t
        ((ψ s).toAffineMap.comp (B.φ hts))
        ((B'.φ (α.monotone hts)).comp (ψ t).toAffineMap)
        (fun x hx => by
          change (ψ s) (B.φ hts (B.integrand t x hx)) = B'.φ (α.monotone hts) ((ψ t) (B.integrand t x hx))
          rw [B.integrand_φ hts x hx, hψ_int s x (B.base.downset_mono hts hx),
              hψ_int t x hx, B'.integrand_φ (α.monotone hts) x])
      ψ_L := fun r s => haff_ext s
        ((B'.φ (le_of_eq (hα_T r s))).comp ((ψ (B.base.T r s)).toAffineMap.comp (B.L r s).toAffineMap))
        ((B'.L r (α s)).toAffineMap.comp (ψ s).toAffineMap)
        (fun x hx => by
          change B'.φ (le_of_eq (hα_T r s)) ((ψ (B.base.T r s)) (B.L r s (B.integrand s x hx))) =
            B'.L r (α s) ((ψ s) (B.integrand s x hx))
          have h1 : B.L r s (B.integrand s x hx) =
              B.integrand (B.base.T r s) (x + r) ((B.base.mem_downset_shift r s x).mpr hx) := by
            have := B.integrand_shift r (le_refl (B.base.T r s)) x hx
            rwa [B.φ_id] at this
          rw [h1, hψ_int (B.base.T r s) (x + r), B'.integrand_φ, hψ_int s x hx]
          have h2 := B'.integrand_shift r (le_refl (B'.base.T r (α s))) x (by rw [hα_downset]; exact hx)
          rw [B'.φ_id] at h2
          exact h2.symm)
      ψ_p₀ := by
        have h0_mem : (0 : ℝ) ∈ B.base.downset (B.base.γ (nfSingle 0)) := by
          change B.base.γ (nfSingle 0) ≤ B.base.γ (nfSingle 0); exact le_refl _
        have h0'_mem : (0 : ℝ) ∈ B'.base.downset (B'.base.γ (nfSingle 0)) := by
          change B'.base.γ (nfSingle 0) ≤ B'.base.γ (nfSingle 0); exact le_refl _
        have hp₀_eq : B.p₀ = B.integrand (B.base.γ (nfSingle 0)) 0 h0_mem := by
          unfold AffineExpectationBundle.integrand
          exact (B.L_zero _ B.p₀).symm
        have hp₀'_eq : B'.p₀ = B'.integrand (B'.base.γ (nfSingle 0)) 0 h0'_mem := by
          unfold AffineExpectationBundle.integrand
          exact (B'.L_zero _ B'.p₀).symm
        rw [hp₀_eq, hψ_int _ 0 h0_mem, B'.integrand_φ, hp₀'_eq] }
  refine ⟨⟨iso⟩, ⟨fun e₁ e₂ => ?_⟩⟩
  -- Uniqueness of BundleIso B B'
  have hα_eq : e₁.α = e₂.α := by
    ext s
    obtain ⟨A, rfl⟩ := B.base.γ_surj s
    rw [e₁.α_γ A, e₂.α_γ A]
  have hψ_eq_int : ∀ (e : BundleIso B B') (s : CanonS hU) (x : ℝ) (hx : x ∈ B.base.downset s),
      e.ψ s (B.integrand s x hx) =
        B'.integrand (e.α s) x (by
          change B'.base.γ (nfSingle x) ≤ e.α s
          rw [← e.α_γ (nfSingle x)]
          exact e.α.monotone hx) := by
    intro e s x hx
    unfold AffineExpectationBundle.integrand
    rw [e.ψ_φ]
    have hL := e.ψ_L x (B.base.γ (nfSingle 0)) B.p₀
    have hT_eq : e.α (B.base.T x (B.base.γ (nfSingle 0))) =
        B'.base.T x (e.α (B.base.γ (nfSingle 0))) := by
      rw [← B.base.γ_shift, e.α_γ, B'.base.γ_shift, e.α_γ]
    have hL' : e.ψ (B.base.T x (B.base.γ (nfSingle 0))) (B.L x (B.base.γ (nfSingle 0)) B.p₀) =
        B'.φ (le_of_eq hT_eq.symm)
          (B'.L x (e.α (B.base.γ (nfSingle 0))) (e.ψ (B.base.γ (nfSingle 0)) B.p₀)) := by
      rw [← hL, B'.φ_comp, B'.φ_id]
    rw [hL', B'.φ_comp]
    have hp0 : e.ψ (B.base.γ (nfSingle 0)) B.p₀ =
        B'.φ (le_of_eq (e.α_γ (nfSingle 0)).symm) B'.p₀ := by
      rw [← e.ψ_p₀, B'.φ_comp, B'.φ_id]
    rw [hp0, B'.L_φ, B'.φ_comp]
  cases e₁ with | mk α₁ αγ₁ ψ₁ ψφ₁ ψL₁ ψp₁ =>
  cases e₂ with | mk α₂ αγ₂ ψ₂ ψφ₂ ψL₂ ψp₂ =>
  dsimp only at hα_eq
  subst hα_eq
  congr 1
  funext s
  apply AffineEquiv.ext
  exact haff_ext s (ψ₁ s).toAffineMap (ψ₂ s).toAffineMap (fun x hx => by
    change ψ₁ s (B.integrand s x hx) = ψ₂ s (B.integrand s x hx)
    rw [hψ_eq_int ⟨α₁, αγ₁, ψ₁, ψφ₁, ψL₁, ψp₁⟩ s x hx,
        hψ_eq_int ⟨α₁, αγ₂, ψ₂, ψφ₂, ψL₂, ψp₂⟩ s x hx])

end CanonicalConstruction

-- Theorem 1: Complete Algebraic Characterization (Equivalence of I, II, III, IV + Realizability)
theorem theorem1_equiv {m : ℕ} (U : ProbLaw → Fin m → ℝ) :
    (BellmanClosed U ↔ TransInvConvexCongr U) ∧
    (TransInvConvexCongr U ↔
      ∃ (B : AffineExpectationBundle) (ι : Set.range B.eval → Fin m → ℝ),
        Function.Injective ι ∧ ∀ ν : ProbLaw, U ν = ι ⟨B.eval ν, ⟨ν, rfl⟩⟩) ∧
    (TransInvConvexCongr U ↔
      ∃ P : ExpectedUtilityPresheaf,
        ∀ ν μ : ProbLaw, U ν = U μ ↔
          ∃ _ : P.base.γ (suppNF ν) = P.base.γ (suppNF μ),
            ∀ f ∈ P.W (P.base.γ (suppNF ν)),
              P.expectOn _ f ν = P.expectOn _ f μ) := by
  refine ⟨bellmanClosed_iff_transInv_convexCongr U, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- (II) → (III)
    intro hU
    let B := canonicalBundle hU
    classical
    refine ⟨B, fun y => U (Classical.choose y.2), ?_, ?_⟩
    · intro y₁ y₂ hEq
      have h1 := Classical.choose_spec y₁.2
      have h2 := Classical.choose_spec y₂.2
      apply Subtype.ext
      rw [← h1, ← h2]
      exact (canonicalBundle_eval_eq_iff hU _ _).mpr hEq
    · intro ν
      have hch := Classical.choose_spec (⟨ν, rfl⟩ : B.eval ν ∈ Set.range B.eval)
      exact ((canonicalBundle_eval_eq_iff hU _ _).mp hch).symm
  · -- (III) → (II)
    rintro ⟨B, ι, hι, hfac⟩
    rw [← bellmanClosed_iff_transInv_convexCongr]
    -- Show U satisfies BellmanClosed via B.eval_mix (Equation 3.1)!
    rw [bellmanClosed_iff_transInv_convexCongr]
    have hBC : ∀ (n : ℕ) (_ : 1 ≤ n) (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n))
        (r : Fin n → ℝ) (ν μ : Fin n → ProbLaw),
        (∀ i, U (ν i) = U (μ i)) → U (mix p hp r ν) = U (mix p hp r μ) := by
      intro n _ p hp r ν μ hEq
      have hev : ∀ i, B.eval (ν i) = B.eval (μ i) := fun i => by
        have h1 : ι ⟨B.eval (ν i), ⟨ν i, rfl⟩⟩ = ι ⟨B.eval (μ i), ⟨μ i, rfl⟩⟩ := by
          rw [← hfac (ν i), ← hfac (μ i), hEq i]
        exact congrArg Subtype.val (hι h1)
      have hmix_ev : B.eval (mix p hp r ν) = B.eval (mix p hp r μ) := by
        rw [B.eval_mix p hp r ν, B.eval_mix p hp r μ]
        let Ipos := Finset.univ.filter (fun i : Fin n => 0 < p i)
        have hIpos : Ipos.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          have h0 : ∑ i : Fin n, p i = 0 := Finset.sum_eq_zero (fun i _ => by
            rcases eq_or_lt_of_le (hp.1 i) with hi | hi
            · exact hi.symm
            · exfalso; have : i ∈ Ipos := by simp [Ipos, hi]
              rw [h] at this; exact Finset.notMem_empty i this)
          linarith [hp.2]
        have hs_eq : ∀ i : Fin n, B.base.γ (suppNF (ν i)) = B.base.γ (suppNF (μ i)) :=
          fun i => congrArg Sigma.fst (hev i)
        have hs_sup : Ipos.sup' hIpos (fun i => B.base.T (r i) (B.base.γ (suppNF (ν i)))) =
            Ipos.sup' hIpos (fun i => B.base.T (r i) (B.base.γ (suppNF (μ i)))) :=
          Finset.sup'_congr hIpos rfl (fun i _ => by rw [hs_eq i])
        apply Sigma.ext hs_sup
        have hsumI : ∑ i ∈ Ipos, p i = 1 := by
          rw [← hp.2]
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
          simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact le_antisymm hi (hp.1 i)
        have htrans : B.φ (le_of_eq hs_sup)
            (Finset.affineCombination ℝ Ipos
              (fun i => if hi : i ∈ Ipos then
                B.φ (Finset.le_sup' (fun j => B.base.T (r j) (B.base.γ (suppNF (ν j)))) hi)
                  (B.L (r i) (B.base.γ (suppNF (ν i))) (B.evalFiber (ν i)))
              else B.defaultPt _) p) =
            Finset.affineCombination ℝ Ipos
              (fun i => if hi : i ∈ Ipos then
                B.φ (Finset.le_sup' (fun j => B.base.T (r j) (B.base.γ (suppNF (μ j)))) hi)
                  (B.L (r i) (B.base.γ (suppNF (μ i))) (B.evalFiber (μ i)))
              else B.defaultPt _) p := by
          rw [Finset.map_affineCombination _ _ _ hsumI]
          refine Finset.affineCombination_congr Ipos (fun _ _ => rfl) (fun i hi => ?_)
          simp only [Function.comp_apply, dif_pos hi, B.φ_comp]
          have hheq_L : ∀ {s1 s2 t : B.base.S} (hs : s1 = s2)
              (h1 : B.base.T (r i) s1 ≤ t) (h2 : B.base.T (r i) s2 ≤ t)
              {a1 : B.A s1} {a2 : B.A s2}, HEq a1 a2 →
              B.φ h1 (B.L (r i) s1 a1) = B.φ h2 (B.L (r i) s2 a2) := by
            rintro s1 _ t rfl h1 h2 a1 a2 h; rw [eq_of_heq h]
          exact hheq_L (hs_eq i) _ _ (Sigma.ext_iff.mp (hev i)).2
        have hheq : ∀ (s1 s2 : B.base.S) (h : s1 = s2) (a : B.A s1) (b : B.A s2),
            B.φ (le_of_eq h) a = b → HEq a b := by
          rintro s1 _ rfl a b hab; rw [B.φ_id] at hab; rw [hab]
        exact hheq _ _ hs_sup _ _ htrans
      rw [hfac, hfac]
      congr 1; exact Subtype.ext hmix_ev
    refine ⟨?_, ?_⟩
    · intro ν μ r hEq
      let p : Fin 1 → ℝ := fun _ => 1
      have hp : p ∈ stdSimplex ℝ (Fin 1) := ⟨fun _ => zero_le_one, by simp [p]⟩
      have h1 : shift r ν = mix p hp (fun _ => r) (fun _ => ν) := by
        apply ProbLaw.ext; simp [mix, p]
      have h2 : shift r μ = mix p hp (fun _ => r) (fun _ => μ) := by
        apply ProbLaw.ext; simp [mix, p]
      rw [h1, h2]
      exact hBC 1 le_rfl p hp (fun _ => r) _ _ (fun _ => hEq)
    · intro ν μ η t ht0 ht1 hEq
      let p : Fin 2 → ℝ := ![1 - t, t]
      have hp : p ∈ stdSimplex ℝ (Fin 2) :=
        ⟨fun i => by fin_cases i <;> simp [p] <;> linarith, by simp [p, Fin.sum_univ_two]⟩
      have h1 : mix2 t ht0.le ht1.le ν η = mix p hp (fun _ => 0) ![ν, η] := by
        apply ProbLaw.ext; simp [mix, mix2, p, Fin.sum_univ_two, shift_zero]
      have h2 : mix2 t ht0.le ht1.le μ η = mix p hp (fun _ => 0) ![μ, η] := by
        apply ProbLaw.ext; simp [mix, mix2, p, Fin.sum_univ_two, shift_zero]
      rw [h1, h2]
      exact hBC 2 (by norm_num) p hp (fun _ => 0) ![ν, η] ![μ, η] (fun i => by fin_cases i <;> simp [hEq])
  · -- (II) → (IV)
    intro hU
    exact ⟨canonPresheaf hU, canonPresheaf_iff hU⟩
  · -- (IV) → (II)
    rintro ⟨P, hP⟩
    refine ⟨?_, ?_⟩
    · intro ν μ r hUeq
      obtain ⟨hs, hall⟩ := (hP ν μ).mp hUeq
      rw [hP (shift r ν) (shift r μ)]
      have hsr : P.base.γ (suppNF (shift r ν)) = P.base.γ (suppNF (shift r μ)) := by
        rw [suppNF_shift, suppNF_shift, P.base.γ_shift, P.base.γ_shift, hs]
      refine ⟨hsr, ?_⟩
      intro f hf
      set s := P.base.γ (suppNF ν)
      let castW : ∀ {a b : P.base.S} (_ : a = b), (P.base.downset a → ℝ) → (P.base.downset b → ℝ) :=
        fun h f x => f ⟨x.1, h ▸ x.2⟩
      have hcastW_mem : ∀ {a b : P.base.S} (h : a = b) (f : P.base.downset a → ℝ),
          f ∈ P.W a → castW h f ∈ P.W b := by
        rintro a _ rfl f hf; exact hf
      have hfs : P.base.γ (suppNF (shift r ν)) = P.base.T r s := by
        rw [suppNF_shift, P.base.γ_shift]
      let f' : P.base.downset (P.base.T r s) → ℝ := castW hfs f
      have hf' : f' ∈ P.W (P.base.T r s) := hcastW_mem hfs f hf
      let g : P.base.downset s → ℝ := fun x => f' ⟨x.1 + r, (P.base.mem_downset_shift r s x.1).mpr x.2⟩
      have hgW : g ∈ P.W s := (P.shift_mem r s f').mp hf'
      have hge := hall g hgW
      have hshift_eq : ∀ η : ProbLaw, P.base.γ (suppNF η) = s →
          P.expectOn (P.base.γ (suppNF (shift r ν))) f (shift r η) = P.expectOn s g η := by
        intro η hη
        unfold ExpectedUtilityPresheaf.expectOn
        rw [expect_shift]
        refine expect_congr (fun x hx => ?_)
        have hxd : x ∈ P.base.downset s := by rw [← hη]; exact P.base.γ_single_le hx
        have hxr : x + r ∈ P.base.downset (P.base.γ (suppNF (shift r ν))) := by
          rw [hfs]; exact (P.base.mem_downset_shift r s x).mpr hxd
        simp only [dif_pos hxr, dif_pos hxd, g, f', castW]
      rw [hshift_eq ν rfl, hshift_eq μ hs.symm, hge]
    · intro ν μ η t ht0 ht1 hUeq
      obtain ⟨hs, hall⟩ := (hP ν μ).mp hUeq
      rw [hP (mix2 t ht0.le ht1.le ν η) (mix2 t ht0.le ht1.le μ η)]
      have hsm : P.base.γ (suppNF (mix2 t ht0.le ht1.le ν η)) =
          P.base.γ (suppNF (mix2 t ht0.le ht1.le μ η)) := by
        rw [suppNF_mix2 ht0 ht1, suppNF_mix2 ht0 ht1, P.base.γ_union, P.base.γ_union, hs]
      refine ⟨hsm, ?_⟩
      intro f hf
      set s_t := P.base.γ (suppNF ν)
      let s_m := P.base.γ (suppNF (mix2 t ht0.le ht1.le ν η))
      have hle : s_t ≤ s_m := by
        change s_t ≤ P.base.γ (suppNF (mix2 t ht0.le ht1.le ν η))
        rw [suppNF_mix2 ht0 ht1, P.base.γ_union]
        exact le_sup_left
      let fres : P.base.downset s_t → ℝ := fun x => f ⟨x.1, P.base.downset_mono hle x.2⟩
      have hfres : fres ∈ P.W s_t := P.restrict_mem hle f hf
      have heq_t := hall fres hfres
      have hres_eval : ∀ ζ : ProbLaw, P.base.γ (suppNF ζ) = s_t →
          P.expectOn s_m f ζ = P.expectOn s_t fres ζ := by
        intro ζ hζ
        unfold ExpectedUtilityPresheaf.expectOn
        refine expect_congr (fun x hx => ?_)
        have hxd : x ∈ P.base.downset s_t := by rw [← hζ]; exact P.base.γ_single_le hx
        have hxm : x ∈ P.base.downset s_m := P.base.downset_mono hle hxd
        simp only [dif_pos hxm, dif_pos hxd, fres]
      change expect (fun x => if hx : x ∈ P.base.downset s_m then f ⟨x, hx⟩ else 0)
          (mix2 t ht0.le ht1.le ν η) =
        expect (fun x => if hx : x ∈ P.base.downset s_m then f ⟨x, hx⟩ else 0)
          (mix2 t ht0.le ht1.le μ η)
      rw [expect_mix2, expect_mix2]
      change (1 - t) * P.expectOn s_m f ν + t * P.expectOn s_m f η =
        (1 - t) * P.expectOn s_m f μ + t * P.expectOn s_m f η
      rw [hres_eval ν rfl, hres_eval μ hs.symm, heq_t]

-- Theorem 1 Claim 3: Realizability for every m ≥ 1
theorem theorem1_realizability_bundle {m : ℕ} (hm : 1 ≤ m) (B : AffineExpectationBundle) :
    ∃ (U : ProbLaw → Fin m → ℝ) (ι : Set.range B.eval → Fin m → ℝ),
      BellmanClosed U ∧ Function.Injective ι ∧
      (∀ ν : ProbLaw, U ν = ι ⟨B.eval ν, ⟨ν, rfl⟩⟩) ∧
      (B.IsCanonical → ∀ hU : TransInvConvexCongr U, Nonempty (BundleIso (canonicalBundle hU) B)) := by
  classical
  let ι : Set.range B.eval → Fin m → ℝ := fun y _ => U_enc (Classical.choose y.2)
  let U : ProbLaw → Fin m → ℝ := fun ν => ι ⟨B.eval ν, ⟨ν, rfl⟩⟩
  have hι_inj : Function.Injective ι := by
    intro y₁ y₂ hEq
    have h0 : U_enc (Classical.choose y₁.2) = U_enc (Classical.choose y₂.2) :=
      congrFun hEq ⟨0, hm⟩
    have hch : Classical.choose y₁.2 = Classical.choose y₂.2 := U_enc_injective h0
    apply Subtype.ext
    rw [← Classical.choose_spec y₁.2, ← Classical.choose_spec y₂.2, hch]
  have hCongr : TransInvConvexCongr U :=
    (theorem1_equiv U).2.1.mpr ⟨B, ι, hι_inj, fun _ => rfl⟩
  have hBC : BellmanClosed U := (bellmanClosed_iff_transInv_convexCongr U).mpr hCongr
  refine ⟨U, ι, hBC, hι_inj, fun _ => rfl, ?_⟩
  intro hcan hU
  have hrep : ∀ ν μ : ProbLaw, B.eval ν = B.eval μ ↔ U ν = U μ := fun ν μ =>
    ⟨fun h => by simp only [U]; congr 1; exact Subtype.ext h,
     fun h => congrArg Subtype.val (hι_inj h)⟩
  exact (canonicalBundle_unique_iso hU B hcan hrep).1

theorem theorem1_realizability_presheaf {m : ℕ} (hm : 1 ≤ m) (P : ExpectedUtilityPresheaf) :
    ∃ U : ProbLaw → Fin m → ℝ,
      BellmanClosed U ∧
      ∀ ν μ : ProbLaw, U ν = U μ ↔
        ∃ _ : P.base.γ (suppNF ν) = P.base.γ (suppNF μ),
          ∀ f ∈ P.W (P.base.γ (suppNF ν)), P.expectOn _ f ν = P.expectOn _ f μ := by
  classical
  let eqR : ProbLaw → ProbLaw → Prop := fun ν μ =>
    ∃ _ : P.base.γ (suppNF ν) = P.base.γ (suppNF μ),
      ∀ f ∈ P.W (P.base.γ (suppNF ν)), P.expectOn _ f ν = P.expectOn _ f μ
  let castW : ∀ {a b : P.base.S} (_ : a = b), (P.base.downset a → ℝ) → (P.base.downset b → ℝ) :=
    fun h f x => f ⟨x.1, h ▸ x.2⟩
  have hcastW_mem : ∀ {a b : P.base.S} (h : a = b) (f : P.base.downset a → ℝ),
      f ∈ P.W a → castW h f ∈ P.W b := by
    rintro a _ rfl f hf; exact hf
  have hcastW_exp : ∀ {a b : P.base.S} (h : a = b) (f : P.base.downset a → ℝ) (ν : ProbLaw),
      P.expectOn b (castW h f) ν = P.expectOn a f ν := by
    rintro a _ rfl f ν; rfl
  have heqv : Equivalence eqR :=
    ⟨fun ν => ⟨rfl, fun _ _ => rfl⟩,
     fun {ν μ} ⟨hs, hall⟩ => ⟨hs.symm, fun f hf => by
       have h := hall (castW hs.symm f) (hcastW_mem hs.symm f hf)
       rw [hcastW_exp hs.symm f ν, hcastW_exp hs.symm f μ] at h
       exact h.symm⟩,
     fun {ν μ ζ} ⟨h1, hall1⟩ ⟨h2, hall2⟩ => ⟨h1.trans h2, fun f hf => by
       have s1 := hall1 f hf
       have s2 := hall2 (castW h1 f) (hcastW_mem h1 f hf)
       rw [hcastW_exp h1 f μ, hcastW_exp h1 f ζ] at s2
       exact s1.trans s2⟩⟩
  let Q := Quotient (Setoid.mk eqR heqv)
  let q : ProbLaw → Q := Quotient.mk (Setoid.mk eqR heqv)
  have hsurj : Function.Surjective q := Quotient.mk_surjective
  let U : ProbLaw → Fin m → ℝ := fun ν _ => U_enc (Classical.choose (hsurj (q ν)))
  have hiff : ∀ ν μ : ProbLaw, U ν = U μ ↔ eqR ν μ := by
    intro ν μ
    constructor
    · intro h
      have h0 : U_enc (Classical.choose (hsurj (q ν))) = U_enc (Classical.choose (hsurj (q μ))) :=
        congrFun h ⟨0, hm⟩
      have hch := U_enc_injective h0
      have hq : q ν = q μ := by
        rw [← Classical.choose_spec (hsurj (q ν)), ← Classical.choose_spec (hsurj (q μ)), hch]
      exact Quotient.exact hq
    · intro h
      have hq : q ν = q μ := Quotient.sound h
      funext _; dsimp only [U]; rw [hq]
  have hCongr : TransInvConvexCongr U := (theorem1_equiv U).2.2.mpr ⟨P, hiff⟩
  exact ⟨U, (bellmanClosed_iff_transInv_convexCongr U).mpr hCongr, hiff⟩

-- ===== Stage2a_BorsukUlam_ODE.lean =====

-- Section 4A: Combinatorial Ky Fan Lemma and Axiom-Free Borsuk-Ulam Theorem (All Dimensions m >= 1)

-- Helper: elementary sorting bijection on Fin n for any integer-valued function
lemma exists_sort_equiv : ∀ (n : ℕ) (f : Fin n → ℤ), ∃ π : Fin n ≃ Fin n, Monotone (f ∘ π) := by
  intro n
  induction n with
  | zero => intro f; exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro f
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    let swap0 : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 m
    let f' : Fin n → ℤ := fun i => f (swap0 i.succ)
    obtain ⟨π', hπ'⟩ := ih f'
    let liftπ : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := Fin.cases 0 (fun i => (π' i).succ)
        invFun := Fin.cases 0 (fun i => (π'.symm i).succ)
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
    refine ⟨liftπ.trans swap0, ?_⟩
    intro i j
    refine Fin.cases ?_ ?_ i
    · intro _
      simp only [Function.comp_apply, Equiv.trans_apply, liftπ, Equiv.coe_fn_mk, Fin.cases_zero,
        swap0, Equiv.swap_apply_left]
      exact hm _ (Finset.mem_univ _)
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro h0; exact absurd h0 (not_le_of_gt (Fin.succ_pos i'))
      · intro j' hle
        have hle' : i' ≤ j' := Fin.succ_le_succ_iff.mp hle
        exact hπ' hle'

-- Alternating sign sequence predicate on Fin k → Bool
def IsAltBool (b : Bool) {k : ℕ} (s : Fin k → Bool) : Prop :=
  ∀ i : Fin k, s i = if i.1 % 2 = 0 then b else !b

lemma isAltBool_succ_iff (b : Bool) {k : ℕ} (s : Fin (k + 1) → Bool) :
    IsAltBool b s ↔ s 0 = b ∧ IsAltBool (!b) (s ∘ Fin.succ) := by
  constructor
  · intro h
    refine ⟨by simpa [IsAltBool] using h 0, fun i => ?_⟩
    have hi := h i.succ
    simp only [Function.comp_apply]
    rw [hi]
    simp only [Fin.val_succ]
    by_cases he : i.1 % 2 = 0
    · have h1 : (i.1 + 1) % 2 ≠ 0 := by omega
      simp [he, h1]
    · have h1 : (i.1 + 1) % 2 = 0 := by omega
      simp [he, h1]
  · rintro ⟨h0, hs⟩ i
    refine Fin.cases ?_ ?_ i
    · simpa using h0
    · intro j
      have hj := hs j
      simp only [Function.comp_apply] at hj
      rw [hj]
      simp only [Fin.val_succ]
      by_cases he : j.1 % 2 = 0
      · have h1 : (j.1 + 1) % 2 ≠ 0 := by omega
        simp [he, h1]
      · have h1 : (j.1 + 1) % 2 = 0 := by omega
        simp [he, h1]

lemma isAltBool_not_both {k : ℕ} (hk : 1 ≤ k) (b : Bool) (s : Fin k → Bool) :
    ¬ (IsAltBool b s ∧ IsAltBool (!b) s) := by
  rintro ⟨h1, h2⟩
  have a := h1 ⟨0, hk⟩
  have c := h2 ⟨0, hk⟩
  simp at a c
  rw [a] at c
  cases b <;> simp at c

-- Key induction: parity of b-alternating deletions in a Bool sequence
lemma card_altBool_deletions_mod_two :
    ∀ (k : ℕ) (_ : 1 ≤ k) (b : Bool) (s : Fin (k + 1) → Bool),
      (Finset.univ.filter (fun j : Fin (k + 1) => IsAltBool b (s ∘ j.succAbove))).card % 2 =
        if (IsAltBool b s ∨ IsAltBool (!b) s) then 1 else 0 := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    intro _ b s
    cases k' with
    | zero =>
      have h0 : (Finset.univ.filter (fun j : Fin 2 => IsAltBool b (s ∘ j.succAbove))).card =
          (if s 1 = b then 1 else 0) + (if s 0 = b then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_two]
        have heq0 : IsAltBool b (s ∘ (0 : Fin 2).succAbove) ↔ s 1 = b := by
          constructor
          · intro h; simpa [IsAltBool, Fin.succAbove] using h 0
          · intro h i; fin_cases i; simpa [Fin.succAbove] using h
        have heq1 : IsAltBool b (s ∘ (1 : Fin 2).succAbove) ↔ s 0 = b := by
          constructor
          · intro h; simpa [IsAltBool, Fin.succAbove] using h 0
          · intro h i; fin_cases i; simpa [Fin.succAbove] using h
        simp only [heq0, heq1]
      have haltB : IsAltBool b s ↔ s 0 = b ∧ s 1 = !b := by
        rw [isAltBool_succ_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa [IsAltBool] using h2 0⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun i => by fin_cases i; simpa using h2⟩
      have haltN : IsAltBool (!b) s ↔ s 0 = !b ∧ s 1 = b := by
        rw [isAltBool_succ_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa [IsAltBool] using h2 0⟩
        · rintro ⟨h1, h2⟩; refine ⟨h1, fun i => by fin_cases i; simpa using h2⟩
      rw [h0, haltB, haltN]
      cases b <;> cases h_s0 : s 0 <;> cases h_s1 : s 1 <;> simp
    | succ k'' =>
      let m := k'' + 1
      have hm : 1 ≤ m := Nat.succ_pos k''
      let s' : Fin (m + 1) → Bool := s ∘ Fin.succ
      have hsplit : (Finset.univ.filter (fun j : Fin (m + 2) => IsAltBool b (s ∘ j.succAbove))).card =
          (if IsAltBool b s' then 1 else 0) +
          (if s 0 = b then
            (Finset.univ.filter (fun i : Fin (m + 1) => IsAltBool (!b) (s' ∘ i.succAbove))).card
          else 0) := by
        have h0 : s ∘ (0 : Fin (m + 2)).succAbove = s' := by
          funext i; simp [s']
        rw [Finset.card_filter, Fin.sum_univ_succ, h0]
        congr 1
        by_cases hs0 : s 0 = b
        · rw [if_pos hs0, Finset.card_filter]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hiff : IsAltBool b (s ∘ i.succ.succAbove) ↔ IsAltBool (!b) (s' ∘ i.succAbove) := by
            rw [isAltBool_succ_iff]
            have h0s : i.succ.succAbove 0 = 0 :=
              Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.lt_def.mpr (Nat.succ_pos i.1))
            have hcomp0 : (s ∘ i.succ.succAbove) 0 = s 0 := by simp [h0s]
            have hcompS : (s ∘ i.succ.succAbove) ∘ Fin.succ = s' ∘ i.succAbove := by
              funext x
              simp only [Function.comp_apply, s']
              congr 1
              ext
              dsimp [Fin.succAbove]
              split_ifs with h1 h2 h3
              · simp [Fin.coe_castSucc, Fin.val_succ]
              · simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ] at h1 h2; omega
              · simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ] at h1 h3; omega
              · simp [Fin.val_succ]
            rw [hcomp0, hcompS]
            exact and_iff_right hs0
          simp only [hiff]
        · rw [if_neg hs0]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have hnot : ¬ IsAltBool b (s ∘ i.succ.succAbove) := by
            intro h
            have h0 := (isAltBool_succ_iff b _).mp h |>.1
            have h0s : i.succ.succAbove 0 = 0 :=
              Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.lt_def.mpr (Nat.succ_pos i.1))
            simp only [Function.comp_apply, h0s] at h0
            exact hs0 h0
          rw [if_neg hnot]
      have hih := ih hm (!b) s'
      simp only [Bool.not_not] at hih
      rw [hsplit, Nat.add_mod, isAltBool_succ_iff b s, isAltBool_succ_iff (!b) s]
      simp only [Bool.not_not]
      change (((if IsAltBool b s' then 1 else 0) % 2 +
          (if s 0 = b then
            (Finset.univ.filter (fun i : Fin (m + 1) => IsAltBool (!b) (s' ∘ i.succAbove))).card
          else 0) % 2) % 2) =
        if (s 0 = b ∧ IsAltBool (!b) s') ∨ (s 0 = !b ∧ IsAltBool b s') then 1 else 0
      have hnb := isAltBool_not_both (Nat.succ_pos m) b s'
      by_cases hs0 : s 0 = b
      · rw [if_pos hs0, hih]
        by_cases h1 : IsAltBool b s'
        · have h2 : ¬ IsAltBool (!b) s' := fun h2 => hnb ⟨h1, h2⟩
          simp [h1, h2, hs0]
        · by_cases h2 : IsAltBool (!b) s'
          · simp [h1, h2, hs0]
          · simp [h1, h2, hs0]
      · have hs0' : s 0 = !b := by
          cases h : s 0 <;> cases b <;> simp_all
        rw [if_neg hs0]
        by_cases h1 : IsAltBool b s'
        · simp [h1, hs0']
        · simp [h1, hs0']

-- Signed alternating integer labeling predicate
def IsSignedAlt {k : ℕ} (sgn : Bool) (L : Fin k → ℤ) : Prop :=
  ∃ e : Fin k ≃ Fin k,
    (∀ i j : Fin k, i < j → |L (e i)| < |L (e j)|) ∧
    (∀ i : Fin k, decide (0 < L (e i)) = if i.1 % 2 = 0 then sgn else !sgn)

lemma isSignedAlt_neg_rev {k : ℕ} (sgn : Bool) (L : Fin k → ℤ) (hne : ∀ i, L i ≠ 0) :
    IsSignedAlt (!sgn) L ↔ IsSignedAlt sgn (fun i => - L i.rev) := by
  constructor
  · rintro ⟨e, hinc, hsgn⟩
    refine ⟨e.trans Fin.revPerm, fun i j hij => ?_, fun i => ?_⟩
    · simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, abs_neg]
      exact hinc i j hij
    · simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
      have hi := hsgn i
      have hne' := hne (e i)
      by_cases hp : 0 < L (e i)
      · have hneg : ¬ (0 < -L (e i)) := by omega
        simp only [hp, decide_true] at hi
        simp only [hneg, decide_false]
        by_cases he : i.1 % 2 = 0 <;> (simp only [he, ↓reduceIte] at hi ⊢; cases sgn <;> simp at hi ⊢)
      · have hneg : 0 < -L (e i) := by omega
        simp only [hp, decide_false] at hi
        simp only [hneg, decide_true]
        by_cases he : i.1 % 2 = 0 <;> (simp only [he, ↓reduceIte] at hi ⊢; cases sgn <;> simp at hi ⊢)
  · rintro ⟨e, hinc, hsgn⟩
    refine ⟨e.trans Fin.revPerm, fun i j hij => ?_, fun i => ?_⟩
    · have h := hinc i j hij
      simp only [abs_neg] at h
      simpa [Equiv.trans_apply, Fin.revPerm_apply] using h
    · have hi := hsgn i
      have hne' := hne (e i).rev
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      by_cases hp : 0 < L (e i).rev
      · have hneg : ¬ (0 < -L (e i).rev) := by omega
        simp only [hneg, decide_false] at hi
        simp only [hp, decide_true]
        by_cases he : i.1 % 2 = 0 <;> (simp only [he, ↓reduceIte] at hi ⊢; cases sgn <;> simp at hi ⊢)
      · have hneg : 0 < -L (e i).rev := by omega
        simp only [hneg, decide_true] at hi
        simp only [hp, decide_false]
        by_cases he : i.1 % 2 = 0 <;> (simp only [he, ↓reduceIte] at hi ⊢; cases sgn <;> simp at hi ⊢)

lemma isSignedAlt_comp_equiv {k : ℕ} (sgn : Bool) (L : Fin k → ℤ) (π : Fin k ≃ Fin k) :
    IsSignedAlt sgn (L ∘ π) ↔ IsSignedAlt sgn L := by
  constructor
  · rintro ⟨e, h1, h2⟩
    exact ⟨e.trans π, h1, h2⟩
  · rintro ⟨e, h1, h2⟩
    refine ⟨e.trans π.symm, fun i j hij => ?_, fun i => ?_⟩
    · simpa using h1 i j hij
    · simpa using h2 i

-- Helper: bijection between Fin k and {i : Fin (k+1) // i ≠ j} via succAbove
def succAboveEquiv {k : ℕ} (j : Fin (k + 1)) : Fin k ≃ {i : Fin (k + 1) // i ≠ j} :=
  Equiv.ofBijective (fun i => ⟨j.succAbove i, Fin.succAbove_ne j i⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx
       exact ⟨i, Subtype.ext hi⟩⟩

lemma isSignedAlt_succAbove_comp_perm {k : ℕ} (sgn : Bool) (L : Fin (k + 1) → ℤ)
    (π : Fin (k + 1) ≃ Fin (k + 1)) (j : Fin (k + 1)) :
    IsSignedAlt sgn (L ∘ j.succAbove) ↔ IsSignedAlt sgn ((L ∘ π) ∘ (π.symm j).succAbove) := by
  let subEq : {i : Fin (k + 1) // i ≠ j} ≃ {i : Fin (k + 1) // i ≠ π.symm j} :=
    Equiv.subtypeEquiv π.symm (fun i => by simp)
  let τ : Fin k ≃ Fin k := (succAboveEquiv j).trans (subEq.trans (succAboveEquiv (π.symm j)).symm)
  have hcomp : ((L ∘ π) ∘ (π.symm j).succAbove) ∘ τ = L ∘ j.succAbove := by
    funext i
    simp only [Function.comp_apply, τ, Equiv.trans_apply]
    have h1 : (π.symm j).succAbove ((succAboveEquiv (π.symm j)).symm (subEq (succAboveEquiv j i))) =
        (subEq (succAboveEquiv j i)).1 :=
      congrArg Subtype.val ((succAboveEquiv (π.symm j)).apply_symm_apply _)
    rw [h1]
    simp [subEq, succAboveEquiv]
  rw [← hcomp]
  exact isSignedAlt_comp_equiv sgn _ τ

lemma isSignedAlt_of_strictMono {k : ℕ} (sgn : Bool) (L : Fin k → ℤ)
    (hinc : ∀ i j : Fin k, i < j → |L i| < |L j|) :
    IsSignedAlt sgn L ↔ IsAltBool sgn (fun i => decide (0 < L i)) := by
  constructor
  · rintro ⟨e, he_inc, he_sgn⟩
    have he_id : ∀ i : Fin k, e i = i := by
      have hmono : StrictMono e := by
        intro i j hij
        by_contra hle
        rw [not_lt] at hle
        rcases eq_or_lt_of_le hle with heq | hgt
        · exact (ne_of_lt hij) (e.injective heq.symm)
        · exact (lt_asymm (he_inc i j hij)) (hinc (e j) (e i) hgt)
      intro i
      have hle : i ≤ e i := hmono.id_le i
      apply le_antisymm _ hle
      by_contra hgt
      rw [not_le] at hgt
      have himg : (Finset.Ici i).image e ⊆ Finset.Ioi i := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [Finset.mem_Ici] at hy
        rw [Finset.mem_Ioi]
        rcases eq_or_lt_of_le hy with rfl | hlt
        · exact hgt
        · exact lt_trans hgt (hmono hlt)
      have h1 : (Finset.Ici i).card ≤ (Finset.Ioi i).card := by
        calc (Finset.Ici i).card = ((Finset.Ici i).image e).card :=
                (Finset.card_image_of_injective _ e.injective).symm
          _ ≤ (Finset.Ioi i).card := Finset.card_le_card himg
      have h2 : (Finset.Ioi i).card < (Finset.Ici i).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx => Finset.mem_Ici.mpr (le_of_lt (Finset.mem_Ioi.mp hx)),
           fun heq => by
             have : i ∈ Finset.Ioi i := heq ▸ Finset.mem_Ici.mpr (le_refl i)
             exact (lt_irrefl i) (Finset.mem_Ioi.mp this)⟩)
      omega
    intro i
    have h := he_sgn i
    rwa [he_id i] at h
  · intro h
    exact ⟨Equiv.refl (Fin k), hinc, fun i => h i⟩

-- Pure combinatorial facet-parity lemma (mod 2) for any no-complementary-pair labeling
lemma card_posAlt_facets_mod_two {k : ℕ} (hk : 1 ≤ k) (L : Fin (k + 1) → ℤ)
    (hnocomp : ∀ i j, L i + L j ≠ 0) :
    (Finset.univ.filter (fun j : Fin (k + 1) => IsSignedAlt true (L ∘ j.succAbove))).card % 2 =
      if (IsSignedAlt true L ∨ IsSignedAlt false L) then 1 else 0 := by
  obtain ⟨π, hπ_mono⟩ := exists_sort_equiv (k + 1) (fun i => |L i|)
  let L' : Fin (k + 1) → ℤ := L ∘ π
  have hcard_eq : (Finset.univ.filter (fun j : Fin (k + 1) => IsSignedAlt true (L ∘ j.succAbove))).card =
      (Finset.univ.filter (fun j : Fin (k + 1) => IsSignedAlt true (L' ∘ j.succAbove))).card := by
    refine Finset.card_bij (fun j _ => π.symm j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, (isSignedAlt_succAbove_comp_perm true L π j).mp hj.2⟩
    · intro _ _ _ _ h; exact π.symm.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨π j, ?_, π.symm_apply_apply j⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h := (isSignedAlt_succAbove_comp_perm true L π (π j)).mpr
      rw [π.symm_apply_apply] at h
      exact h hj.2
  have hiff_L : (IsSignedAlt true L ∨ IsSignedAlt false L) ↔
      (IsSignedAlt true L' ∨ IsSignedAlt false L') := by
    rw [isSignedAlt_comp_equiv true L π, isSignedAlt_comp_equiv false L π]
  simp only [hcard_eq, hiff_L]
  have hnocomp' : ∀ i j, L' i + L' j ≠ 0 := fun i j => hnocomp (π i) (π j)
  -- Check whether |L'| is strictly increasing
  by_cases hstrict : ∀ i j : Fin (k + 1), i < j → |L' i| < |L' j|
  · -- All |L'| strictly increasing: reduce directly to card_altBool_deletions_mod_two!
    have hfilt_eq : Finset.univ.filter (fun j : Fin (k + 1) => IsSignedAlt true (L' ∘ j.succAbove)) =
        Finset.univ.filter (fun j : Fin (k + 1) =>
          IsAltBool true ((fun i => decide (0 < L' i)) ∘ j.succAbove)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact isSignedAlt_of_strictMono true (L' ∘ j.succAbove)
        (fun a b hab => hstrict _ _ (Fin.strictMono_succAbove j hab))
    rw [hfilt_eq, isSignedAlt_of_strictMono true L' hstrict,
        isSignedAlt_of_strictMono false L' hstrict]
    exact card_altBool_deletions_mod_two k hk true (fun i => decide (0 < L' i))
  · -- There exist a < b with |L' a| = |L' b|!
    push_neg at hstrict
    obtain ⟨a, b, hab, hge⟩ := hstrict
    have hab_eq : |L' a| = |L' b| := le_antisymm (hπ_mono hab.le) hge
    -- Neither IsSignedAlt true L' nor IsSignedAlt false L' can hold (not injective on |L'|)
    have hnot_alt : ¬ (IsSignedAlt true L' ∨ IsSignedAlt false L') := by
      rintro (⟨e, hinc, _⟩ | ⟨e, hinc, _⟩)
      · have hinj : Function.Injective (fun i => |L' i|) := by
          intro x y hxy
          by_contra hne
          have h1 : e.symm x ≠ e.symm y := fun h => hne (e.symm.injective h)
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have := hinc (e.symm x) (e.symm y) hlt
            simp only [Equiv.apply_symm_apply] at this; linarith
          · have := hinc (e.symm y) (e.symm x) hgt
            simp only [Equiv.apply_symm_apply] at this; linarith
        exact (ne_of_lt hab) (hinj hab_eq)
      · have hinj : Function.Injective (fun i => |L' i|) := by
          intro x y hxy
          by_contra hne
          have h1 : e.symm x ≠ e.symm y := fun h => hne (e.symm.injective h)
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have := hinc (e.symm x) (e.symm y) hlt
            simp only [Equiv.apply_symm_apply] at this; linarith
          · have := hinc (e.symm y) (e.symm x) hgt
            simp only [Equiv.apply_symm_apply] at this; linarith
        exact (ne_of_lt hab) (hinj hab_eq)
    rw [if_neg hnot_alt]
    -- Because L' a + L' b ≠ 0 and |L' a| = |L' b|, we have L' a = L' b!
    have hLab : L' a = L' b := by
      rcases abs_eq_abs.mp hab_eq with h | h
      · exact h
      · exfalso; exact hnocomp' a b (by linarith)
    -- Any j in the filter must be a or b (otherwise both a, b survive deletion with equal |L'|!)
    let F := Finset.univ.filter (fun j : Fin (k + 1) => IsSignedAlt true (L' ∘ j.succAbove))
    have hsub : F ⊆ {a, b} := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push_neg at hnot
      rw [Finset.mem_filter] at hj
      obtain ⟨e, hinc, _⟩ := hj.2
      obtain ⟨ia, hia⟩ := Fin.exists_succAbove_eq hnot.1.symm
      obtain ⟨ib, hib⟩ := Fin.exists_succAbove_eq hnot.2.symm
      have hne_i : ia ≠ ib := fun h => (ne_of_lt hab) (by rw [← hia, ← hib, h])
      have hne_e : e.symm ia ≠ e.symm ib := fun h => hne_i (e.symm.injective h)
      have heq_abs : |L' (j.succAbove ia)| = |L' (j.succAbove ib)| := by rw [hia, hib, hab_eq]
      rcases lt_or_gt_of_ne hne_e with hlt | hgt
      · have := hinc (e.symm ia) (e.symm ib) hlt
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this; linarith
      · have := hinc (e.symm ib) (e.symm ia) hgt
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this; linarith
    -- Moreover a ∈ F ↔ b ∈ F (swapping a and b preserves L' since L' a = L' b!)
    have hab_iff : a ∈ F ↔ b ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hswap : L' ∘ Equiv.swap a b = L' := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [hLab]
        · by_cases hib : i = b
          · subst hib; simp [hLab]
          · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
      have h := isSignedAlt_succAbove_comp_perm true L' (Equiv.swap a b) a
      rw [hswap, Equiv.symm_swap, Equiv.swap_apply_left] at h
      exact h
    change F.card % 2 = 0
    by_cases haF : a ∈ F
    · have hbF : b ∈ F := hab_iff.mp haF
      have hFeq : F = {a, b} := Finset.Subset.antisymm hsub (by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption)
      rw [hFeq, Finset.card_pair (ne_of_lt hab)]
    · have hbF : b ∉ F := fun hb => haF (hab_iff.mpr hb)
      have hFeq : F = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        intro hj
        have hmem := hsub hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact haF hj
        · exact hbF hj
      rw [hFeq]; rfl

-- Boundary Kuhn chains in ∂[-N, N]^n
-- Represented canonically as strictly increasing chains v : Fin k → (Fin n → ℤ)
def IsBoundaryKuhn (n k N : ℕ) (v : Fin k → Fin n → ℤ) : Prop :=
  (∀ i c, -(N : ℤ) ≤ v i c ∧ v i c ≤ (N : ℤ)) ∧
  (∀ i j : Fin k, i < j → (∀ c, v i c ≤ v j c) ∧ v i ≠ v j) ∧
  (∀ i j : Fin k, ∀ c, v j c - v i c ≤ 1) ∧
  (∃ c : Fin n, (∀ i, v i c = (N : ℤ)) ∨ (∀ i, v i c = -(N : ℤ)))

-- Finite type of all bounded chains in [-N, N]^n (so Finset filtering is automatic!)
abbrev GridCoord (N : ℕ) := {z : ℤ // -(N : ℤ) ≤ z ∧ z ≤ (N : ℤ)}

instance (N : ℕ) : Fintype (GridCoord N) :=
  Fintype.ofEquiv (Finset.Icc (-(N : ℤ)) (N : ℤ))
    { toFun := fun ⟨z, hz⟩ => ⟨z, Finset.mem_Icc.mp hz⟩
      invFun := fun ⟨z, hz⟩ => ⟨z, Finset.mem_Icc.mpr hz⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

abbrev GridChain (n k N : ℕ) := Fin k → Fin n → GridCoord N

def chainVal {n k N : ℕ} (v : GridChain n k N) : Fin k → Fin n → ℤ :=
  fun i c => (v i c).1

lemma chainVal_injective {n k N : ℕ} : Function.Injective (@chainVal n k N) := by
  intro v w h
  funext i c
  exact Subtype.ext (congrFun (congrFun h i) c)

def IsBK {n k N : ℕ} (v : GridChain n k N) : Prop :=
  IsBoundaryKuhn n k N (chainVal v)

def negGridChain {n k N : ℕ} (v : GridChain n k N) : GridChain n k N :=
  fun i c => ⟨-(v i.rev c).1, by have := (v i.rev c).2; omega⟩

lemma negGridChain_involutive {n k N : ℕ} (v : GridChain n k N) :
    negGridChain (negGridChain v) = v := by
  funext i c
  apply Subtype.ext
  simp [negGridChain]

lemma isBK_negGridChain {n k N : ℕ} {v : GridChain n k N} (hv : IsBK v) :
    IsBK (negGridChain v) := by
  refine ⟨fun i c => (negGridChain v i c).2, ?_, ?_, ?_⟩
  · intro i j hij
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    obtain ⟨hle, hne⟩ := hv.2.1 j.rev i.rev hrev
    refine ⟨fun c => by
      have h := hle c; dsimp [chainVal, negGridChain] at h ⊢; linarith, ?_⟩
    intro heq
    apply hne
    funext c
    have hc := congrFun heq c
    dsimp [chainVal, negGridChain] at hc ⊢
    linarith
  · intro i j c
    have h := hv.2.2.1 j.rev i.rev c
    dsimp [chainVal, negGridChain] at h ⊢
    linarith
  · obtain ⟨c, hc | hc⟩ := hv.2.2.2
    · refine ⟨c, Or.inr (fun i => ?_)⟩
      have h := hc i.rev; dsimp [chainVal, negGridChain] at h ⊢; rw [h]
    · refine ⟨c, Or.inl (fun i => ?_)⟩
      have h := hc i.rev; dsimp [chainVal, negGridChain] at h ⊢; rw [h, neg_neg]

def facetChain {n k N : ℕ} (v : GridChain n (k + 1) N) (j : Fin (k + 1)) : GridChain n k N :=
  v ∘ j.succAbove

lemma isBK_facetChain {n k N : ℕ} {v : GridChain n (k + 1) N} (hv : IsBK v) (j : Fin (k + 1)) :
    IsBK (facetChain v j) := by
  refine ⟨fun i c => (v (j.succAbove i) c).2, ?_, ?_, ?_⟩
  · intro a b hab
    exact hv.2.1 _ _ (Fin.strictMono_succAbove j hab)
  · intro a b c
    exact hv.2.2.1 _ _ c
  · obtain ⟨c, hc | hc⟩ := hv.2.2.2
    · exact ⟨c, Or.inl (fun i => hc _)⟩
    · exact ⟨c, Or.inr (fun i => hc _)⟩

lemma facetChain_injective {n k N : ℕ} {v : GridChain n (k + 1) N} (hv : IsBK v) :
    Function.Injective (facetChain v) := by
  intro j₁ j₂ heq
  by_contra hne
  -- v j₂ is in range (facetChain v j₁), hence in range (facetChain v j₂), impossible since v is injective!
  have hv_inj : Function.Injective (chainVal v) := by
    intro a b hab
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact (hv.2.1 a b hlt).2 hab
    · exact (hv.2.1 b a hgt).2 hab.symm
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  have h1 : chainVal (facetChain v j₁) i = chainVal v j₂ := by
    change chainVal v (j₁.succAbove i) = chainVal v j₂
    rw [hi]
  rw [heq] at h1
  have h2 : j₂.succAbove i = j₂ := hv_inj h1
  exact Fin.succAbove_ne j₂ i h2

-- Coordinate-sum (weight) helper for Kuhn chains
def gridWeight {n : ℕ} (u : Fin n → ℤ) : ℤ := ∑ c : Fin n, u c

lemma gridWeight_step_pos {n k N : ℕ} {v : GridChain n k N} (hv : IsBK v)
    {i j : Fin k} (hij : i < j) :
    gridWeight (chainVal v i) + 1 ≤ gridWeight (chainVal v j) := by
  obtain ⟨hle, hne⟩ := hv.2.1 i j hij
  have hex : ∃ c : Fin n, chainVal v i c < chainVal v j c := by
    by_contra hall
    push_neg at hall
    apply hne
    funext c
    exact le_antisymm (hle c) (hall c)
  obtain ⟨c₀, hc₀⟩ := hex
  have hsum : ∑ c : Fin n, (chainVal v j c - chainVal v i c) ≥ 1 := by
    have hle_c0 : chainVal v j c₀ - chainVal v i c₀ ≤ ∑ c : Fin n, (chainVal v j c - chainVal v i c) :=
      Finset.single_le_sum (fun c _ => sub_nonneg.mpr (hle c)) (Finset.mem_univ c₀)
    omega
  have hdiff : gridWeight (chainVal v j) - gridWeight (chainVal v i) =
      ∑ c : Fin n, (chainVal v j c - chainVal v i c) := by
    simp [gridWeight, Finset.sum_sub_distrib]
  omega

lemma gridWeight_ge_add_index {n k N : ℕ} {v : GridChain n (k + 1) N} (hv : IsBK v) :
    ∀ i : Fin (k + 1), gridWeight (chainVal v 0) + (i.1 : ℤ) ≤ gridWeight (chainVal v i) := by
  intro ⟨idx, hidx⟩
  induction idx with
  | zero => simp
  | succ m ih =>
    have hm : m < k + 1 := by omega
    have h1 := ih hm
    have h2 := gridWeight_step_pos hv (i := ⟨m, hm⟩) (j := ⟨m + 1, hidx⟩) (by simp)
    dsimp only at h1 ⊢
    omega

lemma sum_sub_succ_eq : ∀ (k : ℕ) (g : Fin (k + 1) → ℤ),
    ∑ j : Fin k, (g j.succ - g j.castSucc) = g (Fin.last k) - g 0 := by
  intro k
  induction k with
  | zero => intro g; simp
  | succ k' ihk =>
    intro g
    rw [Fin.sum_univ_castSucc]
    have h1 := ihk (fun x => g x.castSucc)
    have hcs : ∀ i : Fin k', i.castSucc.succ = i.succ.castSucc := fun i => by ext; simp
    have hlast2 : (Fin.last k').succ = Fin.last (k' + 1) := by ext; simp
    simp_rw [hcs]
    rw [h1, hlast2]
    have h0 : (0 : Fin (k' + 1)).castSucc = 0 := rfl
    rw [h0]
    ring

lemma gridWeight_diff_eq_card_varying {n k N : ℕ} {v : GridChain n (k + 1) N} (hv : IsBK v) :
    let R := Finset.univ.filter (fun c : Fin n => chainVal v 0 c = chainVal v (Fin.last k) c)
    gridWeight (chainVal v (Fin.last k)) - gridWeight (chainVal v 0) = (n : ℤ) - (R.card : ℤ) := by
  intro R
  have hdiff : gridWeight (chainVal v (Fin.last k)) - gridWeight (chainVal v 0) =
      ∑ c : Fin n, (chainVal v (Fin.last k) c - chainVal v 0 c) := by
    simp [gridWeight, Finset.sum_sub_distrib]
  rw [hdiff]
  have hterm : ∀ c : Fin n, chainVal v (Fin.last k) c - chainVal v 0 c =
      if c ∈ R then 0 else 1 := by
    intro c
    have hle : chainVal v 0 c ≤ chainVal v (Fin.last k) c := by
      rcases eq_or_lt_of_le (Fin.zero_le (Fin.last k)) with h0 | hlt
      · rw [h0]
      · exact (hv.2.1 0 (Fin.last k) hlt).1 c
    have h1 : chainVal v (Fin.last k) c - chainVal v 0 c ≤ 1 := hv.2.2.1 0 (Fin.last k) c
    by_cases hc : c ∈ R
    · rw [if_pos hc]
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      omega
    · rw [if_neg hc]
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      omega
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcompl : (Finset.univ.filter (fun c : Fin n => c ∉ R)).card + R.card = n := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin n)))
      (p := fun c => c ∈ R)
    have hR : Finset.univ.filter (fun c : Fin n => c ∈ R) = R := by ext c; simp
    rw [hR, Finset.card_univ, Fintype.card_fin] at h
    omega
  omega

-- Upper hemisphere, lower hemisphere, and equator for ∂[-N, N]^(n+1)
def InUpper {n k N : ℕ} (v : GridChain (n + 1) k N) : Prop :=
  ∀ i : Fin k, 0 ≤ chainVal v i (Fin.last n)

def InLower {n k N : ℕ} (v : GridChain (n + 1) k N) : Prop :=
  ∀ i : Fin k, chainVal v i (Fin.last n) ≤ 0

def InEquator {n k N : ℕ} (v : GridChain (n + 1) k N) : Prop :=
  ∀ i : Fin k, chainVal v i (Fin.last n) = 0

lemma upper_lower_partition {n N : ℕ} (hN : 1 ≤ N) {v : GridChain (n + 1) (n + 1) N} (hv : IsBK v) :
    (InUpper v ∨ InLower v) ∧ ¬ (InUpper v ∧ InLower v) := by
  constructor
  · by_cases h0 : 0 ≤ chainVal v 0 (Fin.last n)
    · left
      intro i
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hlt
      · exact h0
      · linarith [(hv.2.1 0 i hlt).1 (Fin.last n)]
    · right
      intro i
      have hneg : chainVal v 0 (Fin.last n) ≤ -1 := by omega
      have hdiff : chainVal v i (Fin.last n) - chainVal v 0 (Fin.last n) ≤ 1 :=
        hv.2.2.1 0 i (Fin.last n)
      omega
  · rintro ⟨hU, hL⟩
    have heq0 : ∀ i, chainVal v i (Fin.last n) = 0 := fun i => le_antisymm (hL i) (hU i)
    obtain ⟨c, hc | hc⟩ := hv.2.2.2
    · have hne : c ≠ Fin.last n := by
        intro h; subst h; have h1 := hc 0; have h2 := heq0 0; omega
      let R := Finset.univ.filter (fun d : Fin (n + 1) => chainVal v 0 d = chainVal v (Fin.last n) d)
      have hsub : ({c, Fin.last n} : Finset (Fin (n + 1))) ⊆ R := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hd with rfl | rfl
        · rw [hc 0, hc (Fin.last n)]
        · rw [heq0 0, heq0 (Fin.last n)]
      have hR2 : 2 ≤ R.card := by
        calc 2 = ({c, Fin.last n} : Finset (Fin (n + 1))).card := (Finset.card_pair hne).symm
          _ ≤ R.card := Finset.card_le_card hsub
      have hw1 := gridWeight_ge_add_index hv (Fin.last n)
      have hw2 := gridWeight_diff_eq_card_varying hv
      simp only [Fin.val_last] at hw1
      dsimp only [R] at hR2
      omega
    · have hne : c ≠ Fin.last n := by
        intro h; subst h; have h1 := hc 0; have h2 := heq0 0; omega
      let R := Finset.univ.filter (fun d : Fin (n + 1) => chainVal v 0 d = chainVal v (Fin.last n) d)
      have hsub : ({c, Fin.last n} : Finset (Fin (n + 1))) ⊆ R := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hd with rfl | rfl
        · rw [hc 0, hc (Fin.last n)]
        · rw [heq0 0, heq0 (Fin.last n)]
      have hR2 : 2 ≤ R.card := by
        calc 2 = ({c, Fin.last n} : Finset (Fin (n + 1))).card := (Finset.card_pair hne).symm
          _ ≤ R.card := Finset.card_le_card hsub
      have hw1 := gridWeight_ge_add_index hv (Fin.last n)
      have hw2 := gridWeight_diff_eq_card_varying hv
      simp only [Fin.val_last] at hw1
      dsimp only [R] at hR2
      omega

-- Clean definition of inserting a vertex into a Kuhn k-chain at position p ∈ Fin (k + 1)
def insertAt {n k N : ℕ} (τ : GridChain n k N) (p : Fin (k + 1)) (w : Fin n → GridCoord N) :
    GridChain n (k + 1) N :=
  fun i => if h : i = p then w else τ ((succAboveEquiv p).symm ⟨i, h⟩)

lemma insertAt_self {n k N : ℕ} (τ : GridChain n k N) (p : Fin (k + 1)) (w : Fin n → GridCoord N) :
    insertAt τ p w p = w := by
  simp [insertAt]

lemma insertAt_succAbove {n k N : ℕ} (τ : GridChain n k N) (p : Fin (k + 1))
    (w : Fin n → GridCoord N) (j : Fin k) :
    insertAt τ p w (p.succAbove j) = τ j := by
  simp only [insertAt, dif_neg (Fin.succAbove_ne p j)]
  congr 1
  exact (succAboveEquiv p).symm_apply_apply j

lemma facetChain_insertAt {n k N : ℕ} (τ : GridChain n k N) (p : Fin (k + 1))
    (w : Fin n → GridCoord N) :
    facetChain (insertAt τ p w) p = τ := by
  funext i
  exact insertAt_succAbove τ p w i

lemma eq_insertAt_of_facetChain {n k N : ℕ} {σ : GridChain n (k + 1) N} {τ : GridChain n k N}
    {p : Fin (k + 1)} (h : facetChain σ p = τ) :
    σ = insertAt τ p (σ p) := by
  funext i
  by_cases hi : i = p
  · subst hi; rw [insertAt_self]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [insertAt_succAbove, ← h]; rfl

-- Helper: bumping a single coordinate by +1 or -1
def bumpCoord {n N : ℕ} (u : Fin n → GridCoord N) (d : Fin n) (δ : ℤ)
    (hlo : -(N : ℤ) ≤ (u d).1 + δ) (hhi : (u d).1 + δ ≤ (N : ℤ)) :
    Fin n → GridCoord N :=
  fun c => if c = d then ⟨(u d).1 + δ, hlo, hhi⟩ else u c

lemma fin_succAbove_val {k : ℕ} (p : Fin (k + 1)) (j : Fin k) :
    (p.succAbove j).1 = if j.1 < p.1 then j.1 else j.1 + 1 := by
  by_cases h : j.1 < p.1
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt p j (Fin.lt_def.mpr h)]
    simp [Fin.coe_castSucc]
  · rw [if_neg h, Fin.succAbove_of_le_castSucc p j (Fin.le_iff_val_le_val.mpr (Nat.le_of_not_lt h))]
    simp [Fin.val_succ]

lemma cube_boundary_cand_parity (N xa xb : ℤ) (hN : 1 ≤ N)
    (hxa : -N ≤ xa ∧ xa ≤ N) (hxb : -N ≤ xb ∧ xb ≤ N)
    (hbd : (xa = N ∨ xa = -N) ∨ (xb = N ∨ xb = -N))
    (isA isB : Bool) (hAB : ¬ (isA = true ∧ isB = true))
    (haU : isA = true → 0 ≤ xa) (hbU : isB = true → 0 ≤ xb) :
    ((if (xb = N ∨ xb = -N) ∧ -N < xa ∧ (isA = true → 1 ≤ xa) then 1 else 0) +
     (if (xb = N ∨ xb = -N) ∧ xa < N then 1 else 0) +
     (if (xa = N ∨ xa = -N) ∧ -N < xb ∧ (isB = true → 1 ≤ xb) then 1 else 0) +
     (if (xa = N ∨ xa = -N) ∧ xb < N then 1 else 0)) % 2 =
    if (isA = true ∧ xa = 0) ∨ (isB = true ∧ xb = 0) then 1 else 0 := by
  cases isA <;> cases isB
  · simp only [Bool.false_eq_true, false_and, or_self, false_implies, and_true, ↓reduceIte]
    split_ifs <;> omega
  · simp only [Bool.false_eq_true, false_and, true_and, false_or, false_implies, true_implies, and_true]
    have := hbU rfl
    split_ifs <;> omega
  · simp only [Bool.false_eq_true, false_and, true_and, or_false, false_implies, true_implies, and_true]
    have := haU rfl
    split_ifs <;> omega
  · exact absurd ⟨rfl, rfl⟩ hAB

-- Pseudomanifold degree lemma on the upper hemisphere U^n of ∂[-N, N]^(n+1):
-- Every BK n-chain τ in U^n (with n ≥ 1, N ≥ 1) lies in:
--   EXACTLY 1 BK (n+1)-chain of U^n if τ lies in the equator E^(n-1)
--   EXACTLY 2 BK (n+1)-chains of U^n if τ does not lie in E^(n-1)!
lemma upper_hemisphere_incidence_mod_two {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (τ : GridChain (n + 1) n N) (hτ : IsBK τ) (hτU : InUpper τ) :
    (Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N =>
      IsBK σ ∧ InUpper σ ∧ ∃ j : Fin (n + 1), facetChain σ j = τ)).card % 2 =
      if InEquator τ then 1 else 0 := by
  let S_inc := Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N =>
    IsBK σ ∧ InUpper σ ∧ ∃ j : Fin (n + 1), facetChain σ j = τ)
  -- Write n = m + 1 so Fin n has 0 and Fin.last m
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let R := Finset.univ.filter (fun c : Fin (m + 2) =>
    chainVal τ 0 c = chainVal τ (Fin.last m) c)
  have hR_const : ∀ c ∈ R, ∀ i : Fin (m + 1), chainVal τ i c = chainVal τ 0 c := by
    intro c hc i
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have h1 : chainVal τ 0 c ≤ chainVal τ i c := by
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hlt
      · exact le_refl _
      · exact (hτ.2.1 0 i hlt).1 c
    have h2 : chainVal τ i c ≤ chainVal τ (Fin.last m) c := by
      rcases eq_or_lt_of_le (Fin.le_last i) with hlast | hlt
      · rw [hlast]
      · exact (hτ.2.1 i (Fin.last m) hlt).1 c
    omega
  have hw1 := gridWeight_ge_add_index hτ (Fin.last m)
  have hw2 := gridWeight_diff_eq_card_varying hτ
  simp only [Fin.val_last] at hw1
  obtain ⟨c_bd, hc_bd⟩ := hτ.2.2.2
  have hc_bd_mem : c_bd ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hc_bd with h | h <;> rw [h 0, h (Fin.last m)]
  have hR_ge1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨c_bd, hc_bd_mem⟩
  have hR_le2 : R.card ≤ 2 := by
    change gridWeight (chainVal τ (Fin.last m)) - gridWeight (chainVal τ 0) =
      ((m + 2 : ℕ) : ℤ) - (R.card : ℤ) at hw2
    omega
  -- Helper: any σ ∈ S_inc has σ = insertAt τ p w for a unique p and w
  -- Split into Shape 1 (R.card = 1) vs Shape 2 (R.card = 2)
  rcases (by omega : R.card = 1 ∨ R.card = 2) with hR1 | hR2
  · -- SHAPE 1: R = {c_bd}, so τ is NOT in equator, and EXACTLY ONE step j₀ has weight jump 2!
    have hR_eq : R = {c_bd} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hc_bd_mem, fun d hd => by
        by_contra hne
        have h2 : 2 ≤ R.card := by
          calc 2 = ({c_bd, d} : Finset _).card := (Finset.card_pair (Ne.symm hne)).symm
            _ ≤ R.card := Finset.card_le_card (Finset.insert_subset hc_bd_mem (Finset.singleton_subset_iff.mpr hd))
        omega⟩)
    have hnotEq : ¬ InEquator τ := by
      intro heq
      have hlast_R : Fin.last (m + 1) ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heq 0, heq (Fin.last m)]
      rw [hR_eq, Finset.mem_singleton] at hlast_R
      have h0 := heq 0
      rw [hlast_R] at h0
      rcases hc_bd with h | h <;> (have := h 0; omega)
    rw [if_neg hnotEq]
    -- Show total step-weight excess ∑_{j : Fin m} (weight(j+1) - weight(j) - 1) = 1
    have htotal : ∑ j : Fin m, (gridWeight (chainVal τ j.succ) - gridWeight (chainVal τ j.castSucc) - 1) = 1 := by
      rw [Finset.sum_sub_distrib, sum_sub_succ_eq m (fun i => gridWeight (chainVal τ i)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      change gridWeight (chainVal τ (Fin.last m)) - gridWeight (chainVal τ 0) =
        ((m + 2 : ℕ) : ℤ) - (R.card : ℤ) at hw2
      rw [hw2, hR1]
      simp; omega
    have hstep_nonneg : ∀ j : Fin m,
        0 ≤ gridWeight (chainVal τ j.succ) - gridWeight (chainVal τ j.castSucc) - 1 := fun j => by
      have := gridWeight_step_pos hτ (Fin.castSucc_lt_succ j); omega
    -- Hence there exists a UNIQUE j₀ : Fin m with jump = 2 (all other jumps = 1)
    have hex_j0 : ∃ j₀ : Fin m, gridWeight (chainVal τ j₀.succ) - gridWeight (chainVal τ j₀.castSucc) = 2 := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ j : Fin m, (gridWeight (chainVal τ j.succ) - gridWeight (chainVal τ j.castSucc) - 1) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hge0 := hstep_nonneg j
        have hle1 : gridWeight (chainVal τ j.succ) - gridWeight (chainVal τ j.castSucc) - 1 ≤ 1 := by
          have := Finset.single_le_sum (fun i _ => hstep_nonneg i) (Finset.mem_univ j)
          omega
        have hne2 := hall j
        omega
      omega
    obtain ⟨j₀, hj₀⟩ := hex_j0
    have hj₀_unique : ∀ j : Fin m, j ≠ j₀ →
        gridWeight (chainVal τ j.succ) - gridWeight (chainVal τ j.castSucc) = 1 := by
      intro j hjne
      have hsub : ({j₀, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hstep_nonneg i)
      rw [Finset.sum_pair hjne.symm, htotal] at hsum2
      have hge0 := hstep_nonneg j
      omega
    -- Step j₀ bumps exactly 2 distinct coordinates a ≠ b
    let D0 := Finset.univ.filter (fun c : Fin (m + 2) =>
      chainVal τ j₀.castSucc c < chainVal τ j₀.succ c)
    have hD0_card : D0.card = 2 := by
      have hsumD : gridWeight (chainVal τ j₀.succ) - gridWeight (chainVal τ j₀.castSucc) = (D0.card : ℤ) := by
        simp only [gridWeight, ← Finset.sum_sub_distrib]
        have hterm : ∀ c : Fin (m + 2),
            chainVal τ j₀.succ c - chainVal τ j₀.castSucc c = if c ∈ D0 then 1 else 0 := by
          intro c
          have hle := (hτ.2.1 j₀.castSucc j₀.succ (Fin.castSucc_lt_succ j₀)).1 c
          have h1 := hτ.2.2.1 j₀.castSucc j₀.succ c
          by_cases hc : c ∈ D0
          · rw [if_pos hc]
            simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega
          · rw [if_neg hc]
            simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hc; omega
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        have : Finset.univ.filter (fun c : Fin (m + 2) => c ∈ D0) = D0 := by ext c; simp
        rw [this]
      omega
    obtain ⟨a, b, hab_ne, hD0_eq⟩ := Finset.card_eq_two.mp hD0_card
    have ha_lt : chainVal τ j₀.castSucc a + 1 = chainVal τ j₀.succ a := by
      have ha : a ∈ D0 := by rw [hD0_eq]; simp
      simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have h1 := hτ.2.2.1 j₀.castSucc j₀.succ a
      omega
    have hb_lt : chainVal τ j₀.castSucc b + 1 = chainVal τ j₀.succ b := by
      have hb : b ∈ D0 := by rw [hD0_eq]; simp
      simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 := hτ.2.2.1 j₀.castSucc j₀.succ b
      omega
    have ha_ne_cbd : a ≠ c_bd := by
      intro h; subst h; have h1 := hR_const a hc_bd_mem j₀.castSucc
      have h2 := hR_const a hc_bd_mem j₀.succ; omega
    have hb_ne_cbd : b ≠ c_bd := by
      intro h; subst h; have h1 := hR_const b hc_bd_mem j₀.castSucc
      have h2 := hR_const b hc_bd_mem j₀.succ; omega
    -- Construct the two incident chains σ_a and σ_b inserting at position p₀ := j₀.succ.castSucc!
    let p₀ : Fin (m + 2) := j₀.castSucc.succ
    let w_a : Fin (m + 2) → GridCoord N := bumpCoord (τ j₀.castSucc) a 1
      (by have := (τ j₀.castSucc a).2; omega)
      (by have := (τ j₀.succ a).2; dsimp only [chainVal] at ha_lt; omega)
    let w_b : Fin (m + 2) → GridCoord N := bumpCoord (τ j₀.castSucc) b 1
      (by have := (τ j₀.castSucc b).2; omega)
      (by have := (τ j₀.succ b).2; dsimp only [chainVal] at hb_lt; omega)
    let σ_a : GridChain (m + 2) (m + 2) N := insertAt τ p₀ w_a
    let σ_b : GridChain (m + 2) (m + 2) N := insertAt τ p₀ w_b
    have hσ_ne : σ_a ≠ σ_b := by
      intro heq
      have hpa := congrFun (congrFun heq p₀) a
      simp only [σ_a, σ_b, insertAt_self, w_a, w_b, bumpCoord, ↓reduceIte, hab_ne] at hpa
      have hval := congrArg Subtype.val hpa
      dsimp only at hval
      omega
    -- Helper: both σ_a and σ_b lie in S_inc
    have hmk_mem : ∀ (d : Fin (m + 2)) (hd : d ∈ D0)
        (hlo : -(N : ℤ) ≤ (τ j₀.castSucc d).1 + 1) (hhi : (τ j₀.castSucc d).1 + 1 ≤ (N : ℤ)),
        insertAt τ p₀ (bumpCoord (τ j₀.castSucc) d 1 hlo hhi) ∈ S_inc := by
      intro d hd hlo hhi
      let wd := bumpCoord (τ j₀.castSucc) d 1 hlo hhi
      let σ := insertAt τ p₀ wd
      have hlt_d : chainVal τ j₀.castSucc d + 1 = chainVal τ j₀.succ d := by
        simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        have := hτ.2.2.1 j₀.castSucc j₀.succ d; omega
      have hle_left : ∀ c, chainVal τ j₀.castSucc c ≤ (wd c).1 := fun c => by
        dsimp [wd, bumpCoord, chainVal]; split_ifs with hcd
        · subst hcd; dsimp only; omega
        · omega
      have hle_right : ∀ c, (wd c).1 ≤ chainVal τ j₀.succ c := fun c => by
        dsimp [wd, bumpCoord, chainVal] at hlt_d ⊢; split_ifs with hcd
        · subst hcd; dsimp only; omega
        · exact (hτ.2.1 j₀.castSucc j₀.succ (Fin.castSucc_lt_succ j₀)).1 c
      have hne_left : chainVal τ j₀.castSucc ≠ fun c => (wd c).1 := by
        intro h; have hc := congrFun h d; simp [wd, bumpCoord, chainVal] at hc
      have hne_right : (fun c => (wd c).1) ≠ chainVal τ j₀.succ := by
        intro h
        -- The other element of D0 differs!
        have hex_other : ∃ d' ∈ D0, d' ≠ d := by
          rw [hD0_eq] at hd ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact ⟨b, by simp, hab_ne.symm⟩
          · exact ⟨a, by simp, hab_ne⟩
        obtain ⟨d', hd', hd'ne⟩ := hex_other
        have h1 := congrFun h d'
        simp only [wd, bumpCoord, if_neg hd'ne] at h1
        simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hd'
        change chainVal τ j₀.castSucc d' = chainVal τ j₀.succ d' at h1
        omega
      have hd_ne_cbd : d ≠ c_bd := by
        intro h; subst h; rw [hD0_eq] at hd; simp at hd
        rcases hd with rfl | rfl
        · exact ha_ne_cbd rfl
        · exact hb_ne_cbd rfl
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨p₀, facetChain_insertAt τ p₀ wd⟩⟩
      · intro i c; exact (σ i c).2
      · -- Strict monotonicity of σ = insertAt τ p₀ wd
        intro x y hxy
        by_cases hx : x = p₀
        · subst hx
          obtain ⟨ky, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hxy)
          have hky : j₀.succ ≤ ky := by
            have hlt : p₀ < p₀.succAbove ky := hxy
            -- p₀ = j₀.castSucc.succ, so p₀ < p₀.succAbove ky implies j₀.succ ≤ ky!
            have hval : j₀.1 + 1 ≤ ky.1 := by
              by_contra hlt'
              push_neg at hlt'
              have hlt_p : ky.castSucc < p₀ := by
                change ky.1 < j₀.1 + 1; exact hlt'
              have hs : p₀.succAbove ky = ky.castSucc := Fin.succAbove_of_castSucc_lt p₀ ky hlt_p
              rw [hs] at hlt
              exact lt_asymm hlt hlt_p
            exact hval
          have hσx : chainVal σ p₀ = fun c => (wd c).1 := by
            funext c; simp [σ, chainVal, insertAt_self]
          have hσy : chainVal σ (p₀.succAbove ky) = chainVal τ ky := by
            funext c; simp [σ, chainVal, insertAt_succAbove]
          rw [hσx, hσy]
          rcases eq_or_lt_of_le hky with rfl | hkylt
          · exact ⟨hle_right, hne_right⟩
          · refine ⟨fun c => (hle_right c).trans ((hτ.2.1 j₀.succ ky hkylt).1 c), fun heq => ?_⟩
            apply hne_right
            funext c
            exact le_antisymm (hle_right c) (by rw [congrFun heq c]; exact (hτ.2.1 j₀.succ ky hkylt).1 c)
        · obtain ⟨kx, rfl⟩ := Fin.exists_succAbove_eq hx
          by_cases hy : y = p₀
          · subst hy
            have hkx : kx ≤ j₀.castSucc := by
              have hlt : p₀.succAbove kx < p₀ := hxy
              by_contra hgt'
              push_neg at hgt'
              have hge_p : p₀ ≤ kx.castSucc := by
                change j₀.1 + 1 ≤ kx.1; exact hgt'
              have hs : p₀.succAbove kx = kx.succ := Fin.succAbove_of_le_castSucc p₀ kx hge_p
              rw [hs] at hlt
              have hle_val : p₀.1 ≤ (kx.succ).1 := by
                change j₀.1 + 1 ≤ kx.1 + 1
                have : j₀.1 + 1 ≤ kx.1 := hgt'; omega
              exact not_lt_of_ge hle_val hlt
            have hσx : chainVal σ (p₀.succAbove kx) = chainVal τ kx := by
              funext c; simp [σ, chainVal, insertAt_succAbove]
            have hσy : chainVal σ p₀ = fun c => (wd c).1 := by
              funext c; simp [σ, chainVal, insertAt_self]
            rw [hσx, hσy]
            rcases eq_or_lt_of_le hkx with rfl | hkxlt
            · exact ⟨hle_left, hne_left⟩
            · refine ⟨fun c => ((hτ.2.1 kx j₀.castSucc hkxlt).1 c).trans (hle_left c), fun heq => ?_⟩
              apply hne_left
              funext c
              exact le_antisymm (hle_left c) (by rw [← congrFun heq c]; exact (hτ.2.1 kx j₀.castSucc hkxlt).1 c)
          · obtain ⟨ky, rfl⟩ := Fin.exists_succAbove_eq hy
            have hσx : chainVal σ (p₀.succAbove kx) = chainVal τ kx := by
              funext c; simp [σ, chainVal, insertAt_succAbove]
            have hσy : chainVal σ (p₀.succAbove ky) = chainVal τ ky := by
              funext c; simp [σ, chainVal, insertAt_succAbove]
            rw [hσx, hσy]
            exact hτ.2.1 kx ky ((Fin.strictMono_succAbove p₀).lt_iff_lt.mp hxy)
      · -- Coordinate differences ≤ 1
        intro x y c
        have hbox : ∀ z : Fin (m + 2), chainVal τ 0 c ≤ chainVal σ z c ∧ chainVal σ z c ≤ chainVal τ (Fin.last m) c := by
          intro z
          by_cases hz : z = p₀
          · subst hz
            have hσz : chainVal σ p₀ c = (wd c).1 := by simp [σ, chainVal, insertAt_self]
            rw [hσz]
            have h1 : chainVal τ 0 c ≤ chainVal τ j₀.castSucc c := by
              rcases eq_or_lt_of_le (Fin.zero_le j₀.castSucc) with h0 | hlt
              · rw [h0]
              · exact (hτ.2.1 0 j₀.castSucc hlt).1 c
            have h2 : chainVal τ j₀.succ c ≤ chainVal τ (Fin.last m) c := by
              rcases eq_or_lt_of_le (Fin.le_last j₀.succ) with hlast | hlt
              · rw [hlast]
              · exact (hτ.2.1 j₀.succ (Fin.last m) hlt).1 c
            exact ⟨h1.trans (hle_left c), (hle_right c).trans h2⟩
          · obtain ⟨kz, rfl⟩ := Fin.exists_succAbove_eq hz
            have hσz : chainVal σ (p₀.succAbove kz) c = chainVal τ kz c := by
              simp [σ, chainVal, insertAt_succAbove]
            rw [hσz]
            have h1 : chainVal τ 0 c ≤ chainVal τ kz c := by
              rcases eq_or_lt_of_le (Fin.zero_le kz) with h0 | hlt
              · rw [h0]
              · exact (hτ.2.1 0 kz hlt).1 c
            have h2 : chainVal τ kz c ≤ chainVal τ (Fin.last m) c := by
              rcases eq_or_lt_of_le (Fin.le_last kz) with hlast | hlt
              · rw [hlast]
              · exact (hτ.2.1 kz (Fin.last m) hlt).1 c
            exact ⟨h1, h2⟩
        have hdiff := hτ.2.2.1 0 (Fin.last m) c
        linarith [(hbox x).1, (hbox y).2]
      · -- Boundary face c_bd preserved
        refine ⟨c_bd, ?_⟩
        rcases hc_bd with h | h
        · left; intro z
          by_cases hz : z = p₀
          · subst hz; simp [chainVal, insertAt_self, bumpCoord, hd_ne_cbd.symm]; exact h j₀.castSucc
          · obtain ⟨kz, rfl⟩ := Fin.exists_succAbove_eq hz
            simp [chainVal, insertAt_succAbove]; exact h kz
        · right; intro z
          by_cases hz : z = p₀
          · subst hz; simp [chainVal, insertAt_self, bumpCoord, hd_ne_cbd.symm]; exact h j₀.castSucc
          · obtain ⟨kz, rfl⟩ := Fin.exists_succAbove_eq hz
            simp [chainVal, insertAt_succAbove]; exact h kz
      · -- Upper hemisphere preserved (since wd ≥ τ j₀.castSucc ≥ 0 in last coord!)
        intro z
        by_cases hz : z = p₀
        · subst hz
          have hσz : chainVal σ p₀ (Fin.last (m + 1)) = (wd (Fin.last (m + 1))).1 := by
            simp [σ, chainVal, insertAt_self]
          rw [hσz]
          exact (hτU j₀.castSucc).trans (hle_left (Fin.last (m + 1)))
        · obtain ⟨kz, rfl⟩ := Fin.exists_succAbove_eq hz
          have hσz : chainVal σ (p₀.succAbove kz) (Fin.last (m + 1)) = chainVal τ kz (Fin.last (m + 1)) := by
            simp [σ, chainVal, insertAt_succAbove]
          rw [hσz]; exact hτU kz
    have hσa_mem : σ_a ∈ S_inc := hmk_mem a (by rw [hD0_eq]; simp) _ _
    have hσb_mem : σ_b ∈ S_inc := hmk_mem b (by rw [hD0_eq]; simp) _ _
    -- Conversely, every σ ∈ S_inc equals σ_a or σ_b!
    have hS_eq : S_inc = {σ_a, σ_b} := by
      apply Finset.Subset.antisymm _ (Finset.insert_subset hσa_mem (Finset.singleton_subset_iff.mpr hσb_mem))
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨_, hσBK, _, p, hfac⟩ := hσ
      -- Check every step of σ has weight jump 1!
      have hσ_w : gridWeight (chainVal σ (Fin.last (m + 1))) - gridWeight (chainVal σ 0) = m + 1 := by
        have hwσ1 := gridWeight_ge_add_index hσBK (Fin.last (m + 1))
        have hwσ2 := gridWeight_diff_eq_card_varying hσBK
        obtain ⟨c', hc'⟩ := hσBK.2.2.2
        have hc'_mem : c' ∈ Finset.univ.filter (fun d : Fin (m + 2) =>
            chainVal σ 0 d = chainVal σ (Fin.last (m + 1)) d) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hc' with h | h <;> rw [h 0, h (Fin.last (m + 1))]
        have hcard1 : 1 ≤ (Finset.univ.filter (fun d : Fin (m + 2) =>
            chainVal σ 0 d = chainVal σ (Fin.last (m + 1)) d)).card := Finset.card_pos.mpr ⟨c', hc'_mem⟩
        simp only [Fin.val_last] at hwσ1
        change gridWeight (chainVal σ (Fin.last (m + 1))) - gridWeight (chainVal σ 0) =
          ((m + 2 : ℕ) : ℤ) - ((Finset.univ.filter (fun d : Fin (m + 2) =>
            chainVal σ 0 d = chainVal σ (Fin.last (m + 1)) d)).card : ℤ) at hwσ2
        omega
      -- Every adjacent step in σ has weight jump 1!
      have hσ_step1 : ∀ i : Fin (m + 1),
          gridWeight (chainVal σ i.succ) - gridWeight (chainVal σ i.castSucc) = 1 := by
        intro i
        have htel : ∑ j : Fin (m + 1), (gridWeight (chainVal σ j.succ) - gridWeight (chainVal σ j.castSucc) - 1) = 0 := by
          rw [Finset.sum_sub_distrib, sum_sub_succ_eq (m + 1) (fun x => gridWeight (chainVal σ x)),
              Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [hσ_w]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
          have := gridWeight_step_pos hσBK (Fin.castSucc_lt_succ j); omega)).mp htel i (Finset.mem_univ i)
        omega
      -- Force p = p₀ (since j₀.castSucc → j₀.succ has jump 2 in τ, so p must lie strictly between them!)
      have hp_eq : p = p₀ := by
        have hlt1 : p.succAbove j₀.castSucc < p.succAbove j₀.succ :=
          Fin.strictMono_succAbove p (Fin.castSucc_lt_succ j₀)
        have hw_gap : gridWeight (chainVal σ (p.succAbove j₀.succ)) -
            gridWeight (chainVal σ (p.succAbove j₀.castSucc)) = 2 := by
          have h1 : chainVal σ (p.succAbove j₀.castSucc) = chainVal τ j₀.castSucc :=
            congrArg (fun f => chainVal f j₀.castSucc) hfac
          have h2 : chainVal σ (p.succAbove j₀.succ) = chainVal τ j₀.succ :=
            congrArg (fun f => chainVal f j₀.succ) hfac
          rw [h1, h2]; exact hj₀
        have hdist : (p.succAbove j₀.succ).1 = (p.succAbove j₀.castSucc).1 + 2 := by
          by_contra hne
          -- Adjacent indices in σ have weight diff 1, contradicting hw_gap = 2!
          have h1 : (p.succAbove j₀.succ).1 = (p.succAbove j₀.castSucc).1 + 1 := by
            rw [fin_succAbove_val, fin_succAbove_val] at hne ⊢
            simp only [Fin.coe_castSucc, Fin.val_succ] at hne ⊢
            split_ifs at hne ⊢ <;> omega
          have hadj : p.succAbove j₀.succ = (⟨(p.succAbove j₀.castSucc).1, by omega⟩ : Fin (m + 1)).succ := by
            ext; simp [h1]
          have hcast : p.succAbove j₀.castSucc = (⟨(p.succAbove j₀.castSucc).1, by omega⟩ : Fin (m + 1)).castSucc := by
            ext; simp
          have hs1 := hσ_step1 ⟨(p.succAbove j₀.castSucc).1, by omega⟩
          rw [← hadj, ← hcast] at hs1
          omega
        -- (p.succAbove j₀.succ).1 = (p.succAbove j₀.castSucc).1 + 2 forces p = j₀.castSucc.succ = p₀!
        ext
        rw [fin_succAbove_val, fin_succAbove_val] at hdist
        simp only [p₀, Fin.coe_castSucc, Fin.val_succ] at hdist ⊢
        split_ifs at hdist <;> omega
      subst hp_eq
      -- Now σ p₀ lies strictly between τ j₀.castSucc and τ j₀.succ with weight jump 1!
      have hleft_i : p₀.succAbove j₀.castSucc = j₀.castSucc.castSucc := by
        apply Fin.succAbove_of_castSucc_lt; change j₀.1 < j₀.1 + 1; omega
      have hright_i : p₀.succAbove j₀.succ = j₀.succ.succ := by
        apply Fin.succAbove_of_le_castSucc; change j₀.1 + 1 ≤ j₀.1 + 1; omega
      have hσ_left : chainVal σ j₀.castSucc.castSucc = chainVal τ j₀.castSucc := by
        rw [← hleft_i]; exact congrArg (fun f => chainVal f j₀.castSucc) hfac
      have hσ_right : chainVal σ j₀.succ.succ = chainVal τ j₀.succ := by
        rw [← hright_i]; exact congrArg (fun f => chainVal f j₀.succ) hfac
      have hle_L : ∀ c, chainVal τ j₀.castSucc c ≤ chainVal σ p₀ c := by
        rw [← hσ_left]; exact (hσBK.2.1 j₀.castSucc.castSucc p₀ (by change j₀.1 < j₀.1 + 1; omega)).1
      have hle_R : ∀ c, chainVal σ p₀ c ≤ chainVal τ j₀.succ c := by
        rw [← hσ_right]; exact (hσBK.2.1 p₀ j₀.succ.succ (by change j₀.1 + 1 < j₀.1 + 2; omega)).1
      have hw_L : gridWeight (chainVal σ p₀) - gridWeight (chainVal τ j₀.castSucc) = 1 := by
        rw [← hσ_left]
        have hstep := hσ_step1 j₀.castSucc
        have h1 : j₀.castSucc.succ = p₀ := rfl
        rwa [h1] at hstep
      -- So σ p₀ differs from τ j₀.castSucc in a UNIQUE coordinate d ∈ D0 = {a, b}!
      have hex_d : ∃ d : Fin (m + 2), chainVal τ j₀.castSucc d < chainVal σ p₀ d := by
        by_contra hall; push_neg at hall
        have : gridWeight (chainVal σ p₀) ≤ gridWeight (chainVal τ j₀.castSucc) :=
          Finset.sum_le_sum (fun c _ => hall c)
        omega
      obtain ⟨d, hd_lt⟩ := hex_d
      have hd_D0 : d ∈ D0 := by
        simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_lt_of_le hd_lt (hle_R d)
      have hd_eq : ∀ c, chainVal σ p₀ c = if c = d then chainVal τ j₀.castSucc d + 1 else chainVal τ j₀.castSucc c := by
        intro c
        have hsum_eq : ∑ x : Fin (m + 2), (chainVal σ p₀ x - chainVal τ j₀.castSucc x) = 1 := by
          simp only [Finset.sum_sub_distrib]; exact hw_L
        by_cases hcd : c = d
        · subst hcd; rw [if_pos rfl]
          have hle1 : chainVal σ p₀ c - chainVal τ j₀.castSucc c ≤ 1 := by
            have := Finset.single_le_sum (fun x _ => sub_nonneg.mpr (hle_L x)) (Finset.mem_univ c)
            rw [hsum_eq] at this; exact this
          omega
        · rw [if_neg hcd]
          have h2 : (chainVal σ p₀ d - chainVal τ j₀.castSucc d) +
              (chainVal σ p₀ c - chainVal τ j₀.castSucc c) ≤ 1 := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({d, c} : Finset _))
              (fun x _ _ => sub_nonneg.mpr (hle_L x))
            rw [Finset.sum_pair (Ne.symm hcd), hsum_eq] at this
            exact this
          have hge0 := hle_L c
          omega
      rw [hD0_eq, Finset.mem_insert, Finset.mem_singleton] at hd_D0
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hd_D0 with rfl | rfl
      · left
        rw [eq_insertAt_of_facetChain hfac]
        congr 1; funext c; apply Subtype.ext
        change chainVal σ p₀ c = (w_a c).1
        rw [hd_eq c]; dsimp [w_a, bumpCoord]; split_ifs with h <;> simp [chainVal]
      · right
        rw [eq_insertAt_of_facetChain hfac]
        congr 1; funext c; apply Subtype.ext
        change chainVal σ p₀ c = (w_b c).1
        rw [hd_eq c]; dsimp [w_b, bumpCoord]; split_ifs with h <;> simp [chainVal]
    change S_inc.card % 2 = 0
    rw [hS_eq, Finset.card_pair hσ_ne]
  · -- SHAPE 2: R = {a, b} (a ≠ b), ALL steps in τ have weight jump 1!
    obtain ⟨a, b, hab_ne, hR_eq⟩ := Finset.card_eq_two.mp hR2
    -- Every adjacent step in τ has weight jump 1
    have hτ_step1 : ∀ j : Fin m,
        gridWeight (chainVal τ j.succ) - gridWeight (chainVal τ j.castSucc) = 1 := by
      intro j
      have htel : ∑ i : Fin m, (gridWeight (chainVal τ i.succ) - gridWeight (chainVal τ i.castSucc) - 1) = 0 := by
        rw [Finset.sum_sub_distrib, sum_sub_succ_eq m (fun x => gridWeight (chainVal τ x)),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        change gridWeight (chainVal τ (Fin.last m)) - gridWeight (chainVal τ 0) =
          ((m + 2 : ℕ) : ℤ) - (R.card : ℤ) at hw2
        rw [hw2, hR2]; simp
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
        have := gridWeight_step_pos hτ (Fin.castSucc_lt_succ i); omega)).mp htel j (Finset.mem_univ j)
      omega
    -- Any σ ∈ S_inc CANNOT insert strictly between two vertices of τ (since all steps of τ have jump 1!),
    -- so p ∈ {0, Fin.last (m + 1)}, bumping a coordinate d ∈ R = {a, b} by -1 (if p = 0) or +1 (if p = last),
    -- while the OTHER coordinate d' ∈ R \ {d} must be at ±N!
    let xa := chainVal τ 0 a
    let xb := chainVal τ 0 b
    have hxa_all : ∀ i, chainVal τ i a = xa := hR_const a (by rw [hR_eq]; simp)
    have hxb_all : ∀ i, chainVal τ i b = xb := hR_const b (by rw [hR_eq]; simp)
    -- Helper: build prepend/append candidate at coordinate d ∈ R with delta ∈ {-1, +1}
    -- Valid candidates are parameterized by (d : Fin (m + 2)) × (dir : Bool)
    -- where d ∈ {a, b}, other(d) is at ±N, and:
    --   dir = false (prepend at p = 0, w = τ 0 - e_d): valid iff x_d > -N AND (d = last → x_d ≥ 1)
    --   dir = true  (append at p = last, w = τ last + e_d): valid iff x_d < N
    let isValidCand : (Fin (m + 2) × Bool) → Prop := fun ⟨d, dir⟩ =>
      (d = a ∧ (xb = (N : ℤ) ∨ xb = -(N : ℤ)) ∧
        (if dir then xa < (N : ℤ) else -(N : ℤ) < xa ∧ (d = Fin.last (m + 1) → 1 ≤ xa))) ∨
      (d = b ∧ (xa = (N : ℤ) ∨ xa = -(N : ℤ)) ∧
        (if dir then xb < (N : ℤ) else -(N : ℤ) < xb ∧ (d = Fin.last (m + 1) → 1 ≤ xb)))
    let mkCand (d : Fin (m + 2)) (dir : Bool) (hlo : -(N : ℤ) ≤ (τ (if dir then Fin.last m else 0) d).1 + (if dir then 1 else -1))
        (hhi : (τ (if dir then Fin.last m else 0) d).1 + (if dir then 1 else -1) ≤ (N : ℤ)) :
        GridChain (m + 2) (m + 2) N :=
      insertAt τ (if dir then Fin.last (m + 1) else 0)
        (bumpCoord (τ (if dir then Fin.last m else 0)) d (if dir then 1 else -1) hlo hhi)
    -- Check validity of mkCand when isValidCand (d, dir) holds!
    have hcand_bounds : ∀ p : Fin (m + 2) × Bool, isValidCand p →
        -(N : ℤ) ≤ (τ (if p.2 then Fin.last m else 0) p.1).1 + (if p.2 then 1 else -1) ∧
        (τ (if p.2 then Fin.last m else 0) p.1).1 + (if p.2 then 1 else -1) ≤ (N : ℤ) := by
      rintro ⟨d, dir⟩ (⟨rfl, _, hdir⟩ | ⟨rfl, _, hdir⟩)
      · have h1 := hxa_all (if dir then Fin.last m else 0)
        have h2 := (τ (if dir then Fin.last m else 0) d).2
        dsimp only [chainVal] at h1
        cases dir <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 hdir ⊢; omega)
      · have h1 := hxb_all (if dir then Fin.last m else 0)
        have h2 := (τ (if dir then Fin.last m else 0) d).2
        dsimp only [chainVal] at h1
        cases dir <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 hdir ⊢; omega)
    have hcand_mem : ∀ p : Fin (m + 2) × Bool, ∀ hp : isValidCand p,
        mkCand p.1 p.2 (hcand_bounds p hp).1 (hcand_bounds p hp).2 ∈ S_inc := by
      rintro ⟨d, dir⟩ hp
      have hbnd := hcand_bounds (d, dir) hp
      let σ := mkCand d dir hbnd.1 hbnd.2
      have hd_R : d ∈ R := by
        rw [hR_eq, Finset.mem_insert, Finset.mem_singleton]
        rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · left; rfl
        · right; rfl
      have hother_bd : ∃ c' : Fin (m + 2), c' ≠ d ∧ ((∀ i, chainVal τ i c' = (N : ℤ)) ∨ (∀ i, chainVal τ i c' = -(N : ℤ))) := by
        rcases hp with ⟨rfl, hxb_bd, _⟩ | ⟨rfl, hxa_bd, _⟩
        · refine ⟨b, hab_ne.symm, ?_⟩
          rcases hxb_bd with h | h
          · left; intro i; rw [hxb_all i, h]
          · right; intro i; rw [hxb_all i, h]
        · refine ⟨a, hab_ne, ?_⟩
          rcases hxa_bd with h | h
          · left; intro i; rw [hxa_all i, h]
          · right; intro i; rw [hxa_all i, h]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨if dir then Fin.last (m + 1) else 0, facetChain_insertAt _ _ _⟩⟩
      · intro i c; exact (σ i c).2
      · -- Strict monotonicity of σ
        cases dir
        · -- dir = false: prepend w = τ 0 - e_d at position 0
          intro x y
          refine Fin.cases ?_ ?_ x
          · refine Fin.cases ?_ ?_ y
            · intro h0; exact absurd h0 (lt_irrefl 0)
            · intro ky _
              have hσ0 : chainVal σ 0 = fun c => (bumpCoord (τ 0) d (-1) hbnd.1 hbnd.2 c).1 := by
                funext c; simp [σ, mkCand, chainVal, insertAt_self]
              have hσy : chainVal σ ky.succ = chainVal τ ky := by
                funext c
                have h0s : (0 : Fin (m + 2)).succAbove ky = ky.succ :=
                  Fin.succAbove_of_le_castSucc 0 ky (Fin.zero_le _)
                dsimp only [σ, mkCand, chainVal]; rw [if_neg Bool.false_ne_true, ← h0s, insertAt_succAbove]
              rw [hσ0, hσy]
              have h0_le : ∀ c, chainVal τ 0 c ≤ chainVal τ ky c := fun c => by
                rcases eq_or_lt_of_le (Fin.zero_le ky) with rfl | hlt
                · exact le_refl _
                · exact (hτ.2.1 0 ky hlt).1 c
              refine ⟨fun c => ?_, fun heq => ?_⟩
              · dsimp only [bumpCoord]; by_cases hcd : c = d
                · rw [if_pos hcd]; subst hcd; have := h0_le c; dsimp only [chainVal] at this ⊢; omega
                · rw [if_neg hcd]; exact h0_le c
              · have hc := congrFun heq d
                simp only [bumpCoord, ↓reduceIte] at hc
                have hconst := hR_const d hd_R ky
                dsimp [chainVal] at hc hconst
                omega
          · intro kx
            refine Fin.cases ?_ ?_ y
            · intro h0; exact absurd h0 (not_lt_of_ge (Fin.zero_le _))
            · intro ky hlt
              have hσx : chainVal σ kx.succ = chainVal τ kx := by
                funext c
                have h0s : (0 : Fin (m + 2)).succAbove kx = kx.succ :=
                  Fin.succAbove_of_le_castSucc 0 kx (Fin.zero_le _)
                dsimp only [σ, mkCand, chainVal]; rw [if_neg Bool.false_ne_true, ← h0s, insertAt_succAbove]
              have hσy : chainVal σ ky.succ = chainVal τ ky := by
                funext c
                have h0s : (0 : Fin (m + 2)).succAbove ky = ky.succ :=
                  Fin.succAbove_of_le_castSucc 0 ky (Fin.zero_le _)
                dsimp only [σ, mkCand, chainVal]; rw [if_neg Bool.false_ne_true, ← h0s, insertAt_succAbove]
              rw [hσx, hσy]
              exact hτ.2.1 kx ky (Fin.succ_lt_succ_iff.mp hlt)
        · -- dir = true: append w = τ (Fin.last m) + e_d at position Fin.last (m + 1)
          intro x y hxy
          by_cases hy : y = Fin.last (m + 1)
          · subst hy
            obtain ⟨kx, rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hxy)
            have hσx : chainVal σ ((Fin.last (m + 1)).succAbove kx) = chainVal τ kx := by
              funext c; dsimp only [σ, mkCand, chainVal]; rw [if_pos rfl, insertAt_succAbove]
            have hσy : chainVal σ (Fin.last (m + 1)) =
                fun c => (bumpCoord (τ (Fin.last m)) d 1 hbnd.1 hbnd.2 c).1 := by
              funext c; simp [σ, mkCand, chainVal, insertAt_self]
            rw [hσx, hσy]
            have hle_last : ∀ c, chainVal τ kx c ≤ chainVal τ (Fin.last m) c := fun c => by
              rcases eq_or_lt_of_le (Fin.le_last kx) with hlast | hlt
              · rw [hlast]
              · exact (hτ.2.1 kx (Fin.last m) hlt).1 c
            refine ⟨fun c => ?_, fun heq => ?_⟩
            · dsimp only [bumpCoord]; by_cases hcd : c = d
              · rw [if_pos hcd]; subst hcd; have := hle_last c; dsimp only [chainVal] at this ⊢; omega
              · rw [if_neg hcd]; exact hle_last c
            · have hc := congrFun heq d
              simp only [bumpCoord, ↓reduceIte] at hc
              have h1 := hR_const d hd_R kx
              have h2 := hR_const d hd_R (Fin.last m)
              dsimp [chainVal] at hc h1 h2
              omega
          · obtain ⟨ky, rfl⟩ := Fin.exists_succAbove_eq hy
            have hx : x ≠ Fin.last (m + 1) := ne_of_lt (lt_of_lt_of_le hxy (Fin.le_last _))
            obtain ⟨kx, rfl⟩ := Fin.exists_succAbove_eq hx
            have hσx : chainVal σ ((Fin.last (m + 1)).succAbove kx) = chainVal τ kx := by
              funext c; dsimp only [σ, mkCand, chainVal]; rw [if_pos rfl, insertAt_succAbove]
            have hσy : chainVal σ ((Fin.last (m + 1)).succAbove ky) = chainVal τ ky := by
              funext c; dsimp only [σ, mkCand, chainVal]; rw [if_pos rfl, insertAt_succAbove]
            rw [hσx, hσy]
            exact hτ.2.1 kx ky ((Fin.strictMono_succAbove _).lt_iff_lt.mp hxy)
      · -- Differences ≤ 1 (coordinate d is constant on τ, so bumping by ±1 gives total range 1!)
        intro x y c
        let p_ins : Fin (m + 2) := if dir then Fin.last (m + 1) else 0
        by_cases hcd : c = d
        · subst hcd
          have hall : ∀ z : Fin (m + 2),
              chainVal σ z c = if z = p_ins then chainVal τ 0 c + (if dir then 1 else -1) else chainVal τ 0 c := by
            intro z
            by_cases hz : z = p_ins
            · subst hz
              have h1 : chainVal σ p_ins c = chainVal τ (if dir then Fin.last m else 0) c + (if dir then 1 else -1) := by
                simp [σ, mkCand, p_ins, chainVal, insertAt_self, bumpCoord]
              rw [if_pos rfl, h1, hR_const c hd_R (if dir then Fin.last m else 0)]
            · rw [if_neg hz]
              obtain ⟨kz, rfl⟩ := Fin.exists_succAbove_eq hz
              have h1 : chainVal σ (p_ins.succAbove kz) c = chainVal τ kz c := by
                simp [σ, mkCand, p_ins, chainVal, insertAt_succAbove]
              rw [h1, hR_const c hd_R kz]
          rw [hall x, hall y]
          cases dir <;> split_ifs <;> norm_num
        · have hall : ∀ z : Fin (m + 2), ∃ kz : Fin (m + 1), chainVal σ z c = chainVal τ kz c := by
            intro z
            by_cases hz : z = p_ins
            · subst hz
              refine ⟨if dir then Fin.last m else 0, ?_⟩
              simp [σ, mkCand, p_ins, chainVal, insertAt_self, bumpCoord, hcd]
            · obtain ⟨kz, rfl⟩ := Fin.exists_succAbove_eq hz
              exact ⟨kz, by simp [σ, mkCand, p_ins, chainVal, insertAt_succAbove]⟩
          obtain ⟨kx, hkx⟩ := hall x
          obtain ⟨ky, hky⟩ := hall y
          rw [hkx, hky]
          exact hτ.2.2.1 kx ky c
      · -- Boundary face c' preserved
        obtain ⟨c', hc'ne, hc'bd⟩ := hother_bd
        refine ⟨c', ?_⟩
        let p_ins : Fin (m + 2) := if dir then Fin.last (m + 1) else 0
        have hall : ∀ z : Fin (m + 2), ∃ kz : Fin (m + 1), chainVal σ z c' = chainVal τ kz c' := by
          intro z
          by_cases hz : z = p_ins
          · subst hz
            refine ⟨if dir then Fin.last m else 0, ?_⟩
            simp [σ, mkCand, p_ins, chainVal, insertAt_self, bumpCoord, hc'ne]
          · obtain ⟨kz, rfl⟩ := Fin.exists_succAbove_eq hz
            exact ⟨kz, by simp [σ, mkCand, p_ins, chainVal, insertAt_succAbove]⟩
        rcases hc'bd with h | h
        · left; intro z; obtain ⟨kz, hkz⟩ := hall z; rw [hkz]; exact h kz
        · right; intro z; obtain ⟨kz, hkz⟩ := hall z; rw [hkz]; exact h kz
      · -- Upper hemisphere preserved!
        intro z
        let p_ins : Fin (m + 2) := if dir then Fin.last (m + 1) else 0
        by_cases hz : z = p_ins
        · subst hz
          have h1 : chainVal σ p_ins (Fin.last (m + 1)) =
              (bumpCoord (τ (if dir then Fin.last m else 0)) d (if dir then 1 else -1) hbnd.1 hbnd.2
                (Fin.last (m + 1))).1 := by
            simp [σ, mkCand, p_ins, chainVal, insertAt_self]
          rw [h1]
          dsimp only [bumpCoord]
          by_cases hlast : Fin.last (m + 1) = d
          · rw [if_pos hlast]
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rcases hp with ⟨rfl, _, hdir⟩ | ⟨rfl, _, hdir⟩
              · simp only [Bool.false_eq_true, ↓reduceIte] at hdir
                have := hdir.2 hlast.symm; dsimp only [xa, chainVal] at this ⊢; omega
              · simp only [Bool.false_eq_true, ↓reduceIte] at hdir
                have := hdir.2 hlast.symm; dsimp only [xb, chainVal] at this ⊢; omega
            · simp only [↓reduceIte]
              have := hτU (Fin.last m); rw [hlast] at this; dsimp only [chainVal] at this ⊢; omega
          · rw [if_neg hlast]; exact hτU _
        · obtain ⟨kz, rfl⟩ := Fin.exists_succAbove_eq hz
          have h1 : chainVal σ (p_ins.succAbove kz) (Fin.last (m + 1)) = chainVal τ kz (Fin.last (m + 1)) := by
            simp [σ, mkCand, p_ins, chainVal, insertAt_succAbove]
          rw [h1]; exact hτU kz
    -- Bijection between {p : Fin (m + 2) × Bool | isValidCand p} and S_inc!
    let Vcand := Finset.univ.filter isValidCand
    have hcard_bij : Vcand.card = S_inc.card := by
      refine Finset.card_bij
        (fun p hp => mkCand p.1 p.2 (hcand_bounds p (Finset.mem_filter.mp hp).2).1
          (hcand_bounds p (Finset.mem_filter.mp hp).2).2)
        (fun p hp => hcand_mem p (Finset.mem_filter.mp hp).2) ?_ ?_
      · -- Injectivity of mkCand on Vcand
        rintro ⟨d₁, dir₁⟩ h1 ⟨d₂, dir₂⟩ h2 heq
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        have hd1R : d₁ ∈ R := by
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton]
          rcases hp1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        have hd2R : d₂ ∈ R := by
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton]
          rcases hp2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        -- First show dir₁ = dir₂ by comparing total weight at 0 (or last)!
        have hdir_eq : dir₁ = dir₂ := by
          by_contra hne
          -- One prepends (so σ 0 has weight = weight (τ 0) - 1), the other appends (so σ 0 = τ 0 has weight = weight (τ 0))!
          have hw_f : ∀ d (hd : d ∈ R) hlo hhi,
              gridWeight (chainVal (mkCand d false hlo hhi) 0) = gridWeight (chainVal τ 0) - 1 := by
            intro d _ hlo hhi
            have h0 : chainVal (mkCand d false hlo hhi) 0 =
                fun c => if c = d then chainVal τ 0 d - 1 else chainVal τ 0 c := by
              funext c; simp [mkCand, chainVal, insertAt_self, bumpCoord]; split_ifs <;> simp; ring
            rw [h0]; simp only [gridWeight]
            have : ∑ c : Fin (m + 2), (if c = d then chainVal τ 0 d - 1 else chainVal τ 0 c) =
                (∑ c : Fin (m + 2), chainVal τ 0 c) - 1 := by
              have hdiff : (∑ c : Fin (m + 2), chainVal τ 0 c) -
                  (∑ c : Fin (m + 2), if c = d then chainVal τ 0 d - 1 else chainVal τ 0 c) = 1 := by
                rw [← Finset.sum_sub_distrib]
                have hterm : ∀ c : Fin (m + 2),
                    chainVal τ 0 c - (if c = d then chainVal τ 0 d - 1 else chainVal τ 0 c) =
                    if c = d then 1 else 0 := fun c => by split_ifs with h <;> (try subst h) <;> omega
                simp [hterm]
              linarith
            exact this
          have hw_t : ∀ d hlo hhi,
              gridWeight (chainVal (mkCand d true hlo hhi) 0) = gridWeight (chainVal τ 0) := by
            intro d hlo hhi
            have h0 : chainVal (mkCand d true hlo hhi) 0 = chainVal τ 0 := by
              funext c
              have h0s : (Fin.last (m + 1)).succAbove 0 = 0 :=
                Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
              dsimp only [mkCand, chainVal]; rw [if_pos rfl, ← h0s, insertAt_succAbove]
            rw [h0]
          have h0eq := congrArg (fun σ => gridWeight (chainVal σ 0)) heq
          dsimp only at h0eq
          cases dir₁ <;> cases dir₂
          · exact hne rfl
          · rw [hw_f d₁ hd1R, hw_t d₂] at h0eq; omega
          · rw [hw_t d₁, hw_f d₂ hd2R] at h0eq; omega
          · exact hne rfl
        subst hdir_eq
        -- Now show d₁ = d₂ by comparing the inserted vertex at p_ins!
        have hd_eq : d₁ = d₂ := by
          by_contra hne
          have hv := congrFun (congrFun heq (if dir₁ then Fin.last (m + 1) else 0)) d₁
          have hval := congrArg Subtype.val hv
          simp only [mkCand, insertAt_self, bumpCoord, ↓reduceIte, if_neg hne] at hval
          cases dir₁ <;> simp at hval
        ext <;> simp [hd_eq]
      · -- Surjectivity: every σ ∈ S_inc comes from some (d, dir) ∈ Vcand!
        intro σ hσ
        rw [Finset.mem_filter] at hσ
        obtain ⟨_, hσBK, hσU, p, hfac⟩ := hσ
        -- Every step of σ has weight jump 1
        have hσ_w : gridWeight (chainVal σ (Fin.last (m + 1))) - gridWeight (chainVal σ 0) = m + 1 := by
          have hwσ1 := gridWeight_ge_add_index hσBK (Fin.last (m + 1))
          have hwσ2 := gridWeight_diff_eq_card_varying hσBK
          obtain ⟨c', hc'⟩ := hσBK.2.2.2
          have hc'_mem : c' ∈ Finset.univ.filter (fun d : Fin (m + 2) =>
              chainVal σ 0 d = chainVal σ (Fin.last (m + 1)) d) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hc' with h | h <;> rw [h 0, h (Fin.last (m + 1))]
          have hcard1 : 1 ≤ (Finset.univ.filter (fun d : Fin (m + 2) =>
              chainVal σ 0 d = chainVal σ (Fin.last (m + 1)) d)).card := Finset.card_pos.mpr ⟨c', hc'_mem⟩
          simp only [Fin.val_last] at hwσ1
          change gridWeight (chainVal σ (Fin.last (m + 1))) - gridWeight (chainVal σ 0) =
            ((m + 2 : ℕ) : ℤ) - ((Finset.univ.filter (fun d : Fin (m + 2) =>
              chainVal σ 0 d = chainVal σ (Fin.last (m + 1)) d)).card : ℤ) at hwσ2
          omega
        have hσ_step1 : ∀ i : Fin (m + 1),
            gridWeight (chainVal σ i.succ) - gridWeight (chainVal σ i.castSucc) = 1 := by
          intro i
          have htel : ∑ j : Fin (m + 1), (gridWeight (chainVal σ j.succ) - gridWeight (chainVal σ j.castSucc) - 1) = 0 := by
            rw [Finset.sum_sub_distrib, sum_sub_succ_eq (m + 1) (fun x => gridWeight (chainVal σ x)),
                Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp [hσ_w]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
            have := gridWeight_step_pos hσBK (Fin.castSucc_lt_succ j); omega)).mp htel i (Finset.mem_univ i)
          omega
        -- Force p = 0 ∨ p = Fin.last (m + 1) (otherwise p splits some τ-step, forcing a weight jump ≥ 2 in τ!)
        have hp_end : p = 0 ∨ p = Fin.last (m + 1) := by
          by_contra hnot
          push_neg at hnot
          have hp0 : 0 < p.1 := Nat.pos_of_ne_zero (fun h => hnot.1 (Fin.ext h))
          have hplast : p.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ p.2) (fun h => hnot.2 (Fin.ext h))
          let j : Fin m := ⟨p.1 - 1, by omega⟩
          have h1 : p.succAbove j.castSucc = ⟨p.1 - 1, by omega⟩ := by
            have hlt : j.castSucc.castSucc < p := by change p.1 - 1 < p.1; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; ext; simp [j]
          have h2 : p.succAbove j.succ = ⟨p.1 + 1, by omega⟩ := by
            have hle : p ≤ j.succ.castSucc := by change p.1 ≤ p.1 - 1 + 1; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hle]; ext; simp [j]; omega
          have hwL : gridWeight (chainVal σ p) - gridWeight (chainVal σ (p.succAbove j.castSucc)) = 1 := by
            have hs := hσ_step1 ⟨p.1 - 1, by omega⟩
            have ha : (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).castSucc = p.succAbove j.castSucc := by
              rw [h1]; ext; simp
            have hb : (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = p := by ext; simp; omega
            rwa [ha, hb] at hs
          have hwR : gridWeight (chainVal σ (p.succAbove j.succ)) - gridWeight (chainVal σ p) = 1 := by
            have hs := hσ_step1 ⟨p.1, hplast⟩
            have ha : (⟨p.1, hplast⟩ : Fin (m + 1)).castSucc = p := by ext; simp
            have hb : (⟨p.1, hplast⟩ : Fin (m + 1)).succ = p.succAbove j.succ := by
              rw [h2]; ext; simp
            rwa [ha, hb] at hs
          have hτ1 : chainVal σ (p.succAbove j.castSucc) = chainVal τ j.castSucc :=
            congrArg (fun f => chainVal f j.castSucc) hfac
          have hτ2 : chainVal σ (p.succAbove j.succ) = chainVal τ j.succ :=
            congrArg (fun f => chainVal f j.succ) hfac
          have hgap := hτ_step1 j
          rw [← hτ1, ← hτ2] at hgap
          omega
        -- Find the boundary coordinate c' of σ (which must be in R!)
        obtain ⟨c', hc'⟩ := hσBK.2.2.2
        have hc'_R : c' ∈ R := by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : chainVal τ 0 c' = chainVal σ (p.succAbove 0) c' :=
            (congrArg (fun f => chainVal f 0 c') hfac).symm
          have h2 : chainVal τ (Fin.last m) c' = chainVal σ (p.succAbove (Fin.last m)) c' :=
            (congrArg (fun f => chainVal f (Fin.last m) c') hfac).symm
          rw [h1, h2]
          rcases hc' with h | h <;> rw [h _, h _]
        -- Case split on p = 0 (dir = false) vs p = Fin.last (m + 1) (dir = true)
        rcases hp_end with rfl | rfl
        · -- p = 0: σ 0 < σ 1 = τ 0 with weight jump 1, so σ 0 = τ 0 - e_d for unique d
          have hσ1 : chainVal σ 1 = chainVal τ 0 := by
            have h0 : (0 : Fin (m + 2)).succAbove 0 = 1 := by ext; simp [Fin.succAbove]
            rw [← h0]; exact congrArg (fun f => chainVal f 0) hfac
          have hle01 : ∀ c, chainVal σ 0 c ≤ chainVal τ 0 c := by
            rw [← hσ1]; exact (hσBK.2.1 0 1 (by simp)).1
          have hw01 : gridWeight (chainVal τ 0) - gridWeight (chainVal σ 0) = 1 := by
            rw [← hσ1]; exact hσ_step1 0
          have hex_d : ∃ d : Fin (m + 2), chainVal σ 0 d < chainVal τ 0 d := by
            by_contra hall; push_neg at hall
            have : gridWeight (chainVal τ 0) ≤ gridWeight (chainVal σ 0) :=
              Finset.sum_le_sum (fun c _ => hall c)
            omega
          obtain ⟨d, hd_lt⟩ := hex_d
          have hd_eq : ∀ c, chainVal σ 0 c = if c = d then chainVal τ 0 d - 1 else chainVal τ 0 c := by
            intro c
            have hsum_eq : ∑ x : Fin (m + 2), (chainVal τ 0 x - chainVal σ 0 x) = 1 := by
              simp only [Finset.sum_sub_distrib]; exact hw01
            by_cases hcd : c = d
            · subst hcd; rw [if_pos rfl]
              have hle1 : chainVal τ 0 c - chainVal σ 0 c ≤ 1 := by
                have := Finset.single_le_sum (fun x _ => sub_nonneg.mpr (hle01 x)) (Finset.mem_univ c)
                rw [hsum_eq] at this; exact this
              omega
            · rw [if_neg hcd]
              have h2 : (chainVal τ 0 d - chainVal σ 0 d) + (chainVal τ 0 c - chainVal σ 0 c) ≤ 1 := by
                have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({d, c} : Finset _))
                  (fun x _ _ => sub_nonneg.mpr (hle01 x))
                rw [Finset.sum_pair (Ne.symm hcd), hsum_eq] at this
                exact this
              have hge0 := hle01 c; omega
          have hd_R : d ∈ R := by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 : chainVal τ 0 d ≤ chainVal τ (Fin.last m) d := by
              rcases eq_or_lt_of_le (Fin.zero_le (Fin.last m)) with h0 | hlt
              · rw [h0]
              · exact (hτ.2.1 0 (Fin.last m) hlt).1 d
            have h2 : chainVal σ (Fin.last (m + 1)) d = chainVal τ (Fin.last m) d := by
              have hl : (0 : Fin (m + 2)).succAbove (Fin.last m) = Fin.last (m + 1) := by
                ext; simp [Fin.succAbove]
              rw [← hl]; exact congrArg (fun f => chainVal f (Fin.last m) d) hfac
            have h3 := hσBK.2.2.1 0 (Fin.last (m + 1)) d
            rw [h2, hd_eq d, if_pos rfl] at h3
            omega
          have hd_ne_c' : d ≠ c' := by
            intro h; subst h
            have h1 := hd_eq d; rw [if_pos rfl] at h1
            rcases hc' with hbd | hbd
            · have ha := hbd 0; have hb := hbd 1; rw [hσ1] at hb; omega
            · have ha := hbd 0; have hb := hbd 1; rw [hσ1] at hb; omega
          have hvalid : isValidCand (d, false) := by
            have hd_lo : -(N : ℤ) < chainVal τ 0 d := by
              have h1 := (σ 0 d).2.1; change -(N : ℤ) ≤ chainVal σ 0 d at h1
              rw [hd_eq d, if_pos rfl] at h1; omega
            have hd_U : d = Fin.last (m + 1) → 1 ≤ chainVal τ 0 d := by
              intro hlast
              have h1 := hσU 0; rw [← hlast, hd_eq d, if_pos rfl] at h1; omega
            have hc'_val : chainVal τ 0 c' = (N : ℤ) ∨ chainVal τ 0 c' = -(N : ℤ) := by
              rw [← hσ1]; rcases hc' with h | h
              · left; exact h 1
              · right; exact h 1
            rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hd_R hc'_R
            rcases hd_R with rfl | rfl
            · left
              have hc'b : c' = b := hc'_R.resolve_left hd_ne_c'.symm
              subst hc'b
              exact ⟨rfl, hc'_val, hd_lo, hd_U⟩
            · right
              have hc'a : c' = a := hc'_R.resolve_right hd_ne_c'.symm
              subst hc'a
              exact ⟨rfl, hc'_val, hd_lo, hd_U⟩
          refine ⟨(d, false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩, ?_⟩
          symm
          rw [eq_insertAt_of_facetChain hfac]
          congr 1; funext c; apply Subtype.ext
          change chainVal σ 0 c = (bumpCoord (τ 0) d (-1) _ _ c).1
          rw [hd_eq c]; dsimp [bumpCoord]; split_ifs with h <;> simp [chainVal] <;> ring
        · -- p = Fin.last (m + 1): τ (Fin.last m) = σ m < σ (m+1) with weight jump 1!
          have hσm : chainVal σ (Fin.last m).castSucc = chainVal τ (Fin.last m) := by
            have hl : (Fin.last (m + 1)).succAbove (Fin.last m) = (Fin.last m).castSucc := by
              apply Fin.succAbove_of_castSucc_lt; simp [Fin.lt_def]
            rw [← hl]; exact congrArg (fun f => chainVal f (Fin.last m)) hfac
          have hle_last : ∀ c, chainVal τ (Fin.last m) c ≤ chainVal σ (Fin.last (m + 1)) c := by
            rw [← hσm]; exact (hσBK.2.1 (Fin.last m).castSucc (Fin.last (m + 1)) (by simp [Fin.lt_def])).1
          have hw_last : gridWeight (chainVal σ (Fin.last (m + 1))) - gridWeight (chainVal τ (Fin.last m)) = 1 := by
            rw [← hσm]
            have hs := hσ_step1 (Fin.last m)
            have hlast2 : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
            rwa [hlast2] at hs
          have hex_d : ∃ d : Fin (m + 2), chainVal τ (Fin.last m) d < chainVal σ (Fin.last (m + 1)) d := by
            by_contra hall; push_neg at hall
            have : gridWeight (chainVal σ (Fin.last (m + 1))) ≤ gridWeight (chainVal τ (Fin.last m)) :=
              Finset.sum_le_sum (fun c _ => hall c)
            omega
          obtain ⟨d, hd_lt⟩ := hex_d
          have hd_eq : ∀ c, chainVal σ (Fin.last (m + 1)) c =
              if c = d then chainVal τ (Fin.last m) d + 1 else chainVal τ (Fin.last m) c := by
            intro c
            have hsum_eq : ∑ x : Fin (m + 2), (chainVal σ (Fin.last (m + 1)) x - chainVal τ (Fin.last m) x) = 1 := by
              simp only [Finset.sum_sub_distrib]; exact hw_last
            by_cases hcd : c = d
            · subst hcd; rw [if_pos rfl]
              have hle1 : chainVal σ (Fin.last (m + 1)) c - chainVal τ (Fin.last m) c ≤ 1 := by
                have := Finset.single_le_sum (fun x _ => sub_nonneg.mpr (hle_last x)) (Finset.mem_univ c)
                rw [hsum_eq] at this; exact this
              omega
            · rw [if_neg hcd]
              have h2 : (chainVal σ (Fin.last (m + 1)) d - chainVal τ (Fin.last m) d) +
                  (chainVal σ (Fin.last (m + 1)) c - chainVal τ (Fin.last m) c) ≤ 1 := by
                have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({d, c} : Finset _))
                  (fun x _ _ => sub_nonneg.mpr (hle_last x))
                rw [Finset.sum_pair (Ne.symm hcd), hsum_eq] at this
                exact this
              have hge0 := hle_last c; omega
          have hd_R : d ∈ R := by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 : chainVal τ 0 d ≤ chainVal τ (Fin.last m) d := by
              rcases eq_or_lt_of_le (Fin.zero_le (Fin.last m)) with h0 | hlt
              · rw [h0]
              · exact (hτ.2.1 0 (Fin.last m) hlt).1 d
            have h2 : chainVal σ 0 d = chainVal τ 0 d := by
              have h0 : (Fin.last (m + 1)).succAbove 0 = 0 := by
                apply Fin.succAbove_of_castSucc_lt; simp [Fin.lt_def]
              rw [← h0]; exact congrArg (fun f => chainVal f 0 d) hfac
            have h3 := hσBK.2.2.1 0 (Fin.last (m + 1)) d
            rw [h2, hd_eq d, if_pos rfl] at h3
            omega
          have hd_ne_c' : d ≠ c' := by
            intro h; subst h
            have h1 := hd_eq d; rw [if_pos rfl] at h1
            rcases hc' with hbd | hbd
            · have ha := hbd (Fin.last m).castSucc; have hb := hbd (Fin.last (m + 1))
              rw [hσm] at ha; omega
            · have ha := hbd (Fin.last m).castSucc; have hb := hbd (Fin.last (m + 1))
              rw [hσm] at ha; omega
          have hvalid : isValidCand (d, true) := by
            have hd_hi : chainVal τ 0 d < (N : ℤ) := by
              have h1 := (σ (Fin.last (m + 1)) d).2.2
              change chainVal σ (Fin.last (m + 1)) d ≤ (N : ℤ) at h1
              rw [hd_eq d, if_pos rfl, hR_const d hd_R (Fin.last m)] at h1; omega
            have hc'_val : chainVal τ 0 c' = (N : ℤ) ∨ chainVal τ 0 c' = -(N : ℤ) := by
              have hconst := hR_const c' hc'_R (Fin.last m)
              rw [← hconst, ← hσm]
              rcases hc' with h | h
              · left; exact h _
              · right; exact h _
            rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hd_R hc'_R
            rcases hd_R with rfl | rfl
            · left
              have hc'b : c' = b := hc'_R.resolve_left hd_ne_c'.symm
              subst hc'b
              exact ⟨rfl, hc'_val, hd_hi⟩
            · right
              have hc'a : c' = a := hc'_R.resolve_right hd_ne_c'.symm
              subst hc'a
              exact ⟨rfl, hc'_val, hd_hi⟩
          refine ⟨(d, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩, ?_⟩
          symm
          rw [eq_insertAt_of_facetChain hfac]
          congr 1; funext c; apply Subtype.ext
          change chainVal σ (Fin.last (m + 1)) c = (bumpCoord (τ (Fin.last m)) d 1 _ _ c).1
          rw [hd_eq c]; dsimp [bumpCoord]; split_ifs with h <;> simp [chainVal]
    -- Now compute Vcand.card directly from the 4 candidates (a, false), (a, true), (b, false), (b, true)!
    rw [← hcard_bij]
    have hV_sub : Vcand ⊆ {(a, false), (a, true), (b, false), (b, true)} := by
      rintro ⟨d, dir⟩ hp
      have h := (Finset.mem_filter.mp hp).2
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases dir <;> simp
    have hV_card : Vcand.card =
        (if isValidCand (a, false) then 1 else 0) +
        (if isValidCand (a, true) then 1 else 0) +
        (if isValidCand (b, false) then 1 else 0) +
        (if isValidCand (b, true) then 1 else 0) := by
      have h4 : ({(a, false), (a, true), (b, false), (b, true)} : Finset (Fin (m + 2) × Bool)).filter isValidCand = Vcand := by
        ext p; simp only [Vcand, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hp; exact hV_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      rw [← h4, Finset.card_filter]
      have hne1 : (a, false) ∉ ({(a, true), (b, false), (b, true)} : Finset _) := by simp [hab_ne]
      have hne2 : (a, true) ∉ ({(b, false), (b, true)} : Finset _) := by simp [hab_ne]
      have hne3 : (b, false) ∉ ({(b, true)} : Finset _) := by simp
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
      ring
    rw [hV_card]
    have hxa_bnd := (τ 0 a).2
    have hxb_bnd := (τ 0 b).2
    change -(N : ℤ) ≤ xa ∧ xa ≤ (N : ℤ) at hxa_bnd
    change -(N : ℤ) ≤ xb ∧ xb ≤ (N : ℤ) at hxb_bnd
    -- Note at least one of xa, xb is ±N (since c_bd ∈ R = {a, b})!
    have hbd_ab : (xa = (N : ℤ) ∨ xa = -(N : ℤ)) ∨ (xb = (N : ℤ) ∨ xb = -(N : ℤ)) := by
      rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hc_bd_mem
      rcases hc_bd_mem with rfl | rfl
      · left; rcases hc_bd with h | h
        · left; exact h 0
        · right; exact h 0
      · right; rcases hc_bd with h | h
        · left; exact h 0
        · right; exact h 0
    -- Also InEquator τ ↔ (a = Fin.last (m + 1) ∧ xa = 0) ∨ (b = Fin.last (m + 1) ∧ xb = 0)!
    have heq_iff : InEquator τ ↔ (a = Fin.last (m + 1) ∧ xa = 0) ∨ (b = Fin.last (m + 1) ∧ xb = 0) := by
      constructor
      · intro heq
        have hlast_R : Fin.last (m + 1) ∈ R := by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [heq 0, heq (Fin.last m)]
        rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hlast_R
        rcases hlast_R with h | h
        · left; exact ⟨h.symm, by change chainVal τ 0 a = 0; rw [← h]; exact heq 0⟩
        · right; exact ⟨h.symm, by change chainVal τ 0 b = 0; rw [← h]; exact heq 0⟩
      · rintro (⟨haL, hxa0⟩ | ⟨hbL, hxb0⟩)
        · intro i; rw [← haL, hxa_all i, hxa0]
        · intro i; rw [← hbL, hxb_all i, hxb0]
    -- Also if a = last then xa ≥ 0; if b = last then xb ≥ 0 (from hτU)!
    have haU : a = Fin.last (m + 1) → 0 ≤ xa := fun h => by
      have := hτU 0; rwa [← h] at this
    have hbU : b = Fin.last (m + 1) → 0 ≤ xb := fun h => by
      have := hτU 0; rwa [← h] at this
    -- Simplify the 4 isValidCand terms (note a ≠ b so only the matching branch applies!)
    have h1 : isValidCand (a, false) ↔ (xb = (N : ℤ) ∨ xb = -(N : ℤ)) ∧ -(N : ℤ) < xa ∧
        (a = Fin.last (m + 1) → 1 ≤ xa) := by
      simp [isValidCand, hab_ne]
    have h2 : isValidCand (a, true) ↔ (xb = (N : ℤ) ∨ xb = -(N : ℤ)) ∧ xa < (N : ℤ) := by
      simp [isValidCand, hab_ne]
    have h3 : isValidCand (b, false) ↔ (xa = (N : ℤ) ∨ xa = -(N : ℤ)) ∧ -(N : ℤ) < xb ∧
        (b = Fin.last (m + 1) → 1 ≤ xb) := by
      simp [isValidCand, hab_ne.symm]
    have h4 : isValidCand (b, true) ↔ (xa = (N : ℤ) ∨ xa = -(N : ℤ)) ∧ xb < (N : ℤ) := by
      simp [isValidCand, hab_ne.symm]
    simp only [h1, h2, h3, h4, heq_iff]
    -- Apply pure-integer parity lemma cube_boundary_cand_parity!
    have hpar := cube_boundary_cand_parity (N : ℤ) xa xb (by omega) hxa_bnd hxb_bnd hbd_ab
      (decide (a = Fin.last (m + 1))) (decide (b = Fin.last (m + 1)))
      (by simp only [decide_eq_true_eq]; rintro ⟨haL, hbL⟩; exact hab_ne (haL.trans hbL.symm))
      (by simp only [decide_eq_true_eq]; exact haU)
      (by simp only [decide_eq_true_eq]; exact hbU)
    simp only [decide_eq_true_eq] at hpar
    exact hpar

-- Equator embedding: Fin n → Fin (n+1) appending 0 at Fin.last n
def embedEquator {n k N : ℕ} (v : GridChain n k N) : GridChain (n + 1) k N :=
  fun i => Fin.snoc (v i) ⟨0, by omega, by omega⟩

lemma embedEquator_inj {n k N : ℕ} : Function.Injective (@embedEquator n k N) := by
  intro v w h
  funext i c
  have hc := congrFun (congrFun h i) c.castSucc
  simpa [embedEquator] using hc

lemma isBK_embedEquator_iff {n k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (v : GridChain n k N) :
    IsBK (embedEquator v) ↔ IsBK v := by
  constructor
  · intro hv
    refine ⟨fun i c => (v i c).2, ?_, ?_, ?_⟩
    · intro i j hij
      obtain ⟨hle, hne⟩ := hv.2.1 i j hij
      refine ⟨fun c => by simpa [chainVal, embedEquator] using hle c.castSucc, fun heq => hne ?_⟩
      funext c
      refine Fin.lastCases ?_ ?_ c
      · simp [chainVal, embedEquator]
      · intro c'; simpa [chainVal, embedEquator] using congrFun heq c'
    · intro i j c; simpa [chainVal, embedEquator] using hv.2.2.1 i j c.castSucc
    · obtain ⟨c, hc⟩ := hv.2.2.2
      refine Fin.lastCases ?_ ?_ c hc
      · intro hlast
        rcases hlast with h | h <;> (have h0 := h ⟨0, hk⟩; simp [chainVal, embedEquator] at h0; omega)
      · intro c' hc'
        refine ⟨c', ?_⟩
        rcases hc' with h | h
        · left; intro i; simpa [chainVal, embedEquator] using h i
        · right; intro i; simpa [chainVal, embedEquator] using h i
  · intro hv
    refine ⟨fun i c => (embedEquator v i c).2, ?_, ?_, ?_⟩
    · intro i j hij
      obtain ⟨hle, hne⟩ := hv.2.1 i j hij
      refine ⟨fun c => Fin.lastCases (by simp [chainVal, embedEquator]) (fun c' => by
        simpa [chainVal, embedEquator] using hle c') c, fun heq => hne ?_⟩
      funext c'; simpa [chainVal, embedEquator] using congrFun heq c'.castSucc
    · intro i j c
      exact Fin.lastCases (by simp [chainVal, embedEquator]) (fun c' => by
        simpa [chainVal, embedEquator] using hv.2.2.1 i j c') c
    · obtain ⟨c', hc'⟩ := hv.2.2.2
      refine ⟨c'.castSucc, ?_⟩
      rcases hc' with h | h
      · left; intro i; simpa [chainVal, embedEquator] using h i
      · right; intro i; simpa [chainVal, embedEquator] using h i

def OnCubeBoundary (n N : ℕ) (u : Fin n → ℤ) : Prop :=
  (∀ c : Fin n, -(N : ℤ) ≤ u c ∧ u c ≤ (N : ℤ)) ∧
  (∃ c : Fin n, u c = (N : ℤ) ∨ u c = -(N : ℤ))

lemma onCubeBoundary_of_isBK {n k N : ℕ} {v : GridChain n k N} (hv : IsBK v) (i : Fin k) :
    OnCubeBoundary n N (chainVal v i) := by
  refine ⟨fun c => hv.1 i c, ?_⟩
  obtain ⟨c, h | h⟩ := hv.2.2.2
  · exact ⟨c, Or.inl (h i)⟩
  · exact ⟨c, Or.inr (h i)⟩

lemma isSignedAlt_not_both {k : ℕ} (hk : 1 ≤ k) (L : Fin k → ℤ) :
    ¬ (IsSignedAlt true L ∧ IsSignedAlt false L) := by
  rintro ⟨⟨e1, h1, hs1⟩, ⟨e2, h2, hs2⟩⟩
  have hmin1 : ∀ j : Fin k, |L (e1 ⟨0, hk⟩)| ≤ |L (e1 j)| := fun j => by
    rcases eq_or_lt_of_le (show (⟨0, hk⟩ : Fin k) ≤ j from Nat.zero_le j.1) with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (h1 _ _ hlt)
  have hmin2 : ∀ j : Fin k, |L (e2 ⟨0, hk⟩)| ≤ |L (e2 j)| := fun j => by
    rcases eq_or_lt_of_le (show (⟨0, hk⟩ : Fin k) ≤ j from Nat.zero_le j.1) with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (h2 _ _ hlt)
  have heq : e1 ⟨0, hk⟩ = e2 ⟨0, hk⟩ := by
    by_contra hne
    have hlt1 : |L (e1 ⟨0, hk⟩)| < |L (e2 ⟨0, hk⟩)| := by
      have hne' : (⟨0, hk⟩ : Fin k) ≠ e1.symm (e2 ⟨0, hk⟩) :=
        fun h => hne ((congrArg e1 h).trans (e1.apply_symm_apply _))
      have hlt : (⟨0, hk⟩ : Fin k) < e1.symm (e2 ⟨0, hk⟩) :=
        lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) hne'
      simpa using h1 _ _ hlt
    have hle2 : |L (e2 ⟨0, hk⟩)| ≤ |L (e1 ⟨0, hk⟩)| := by
      simpa using hmin2 (e2.symm (e1 ⟨0, hk⟩))
    linarith
  have a := hs1 ⟨0, hk⟩
  have b := hs2 ⟨0, hk⟩
  simp only [Nat.zero_mod, ↓reduceIte] at a b
  rw [heq, b] at a
  exact Bool.false_ne_true a

-- Combinatorial Ky Fan Lemma on the Kuhn-triangulated cube boundary ∂[-N, N]^n (for all n ≥ 1, N ≥ 1)
theorem kyFan_cubeBoundary :
    ∀ (k : ℕ) (N : ℕ), 1 ≤ N →
      ∀ (lam : (Fin (k + 1) → ℤ) → ℤ),
        (∀ u, OnCubeBoundary (k + 1) N u → lam u ≠ 0) →
        (∀ u, OnCubeBoundary (k + 1) N u → lam (-u) = -lam u) →
        (∀ u v, OnCubeBoundary (k + 1) N u → OnCubeBoundary (k + 1) N v →
          (∀ c, |u c - v c| ≤ 1) → lam u + lam v ≠ 0) →
        (Finset.univ.filter (fun v : GridChain (k + 1) (k + 1) N =>
          IsBK v ∧ IsSignedAlt true (lam ∘ chainVal v))).card % 2 = 1 := by
  intro k
  induction k with
  | zero =>
    intro N hN lam hne hantip _
    let vPos : GridChain 1 1 N := fun _ _ => ⟨(N : ℤ), by omega, le_refl _⟩
    let vNeg : GridChain 1 1 N := fun _ _ => ⟨-(N : ℤ), le_refl _, by omega⟩
    have hv_ne : vPos ≠ vNeg := by
      intro h
      have h0 := congrArg Subtype.val (congrFun (congrFun h 0) 0)
      dsimp [vPos, vNeg] at h0; omega
    have hvPos_BK : IsBK vPos := by
      refine ⟨fun i c => (vPos i c).2, fun i j hij => ?_, fun _ _ _ => by simp [chainVal, vPos],
        ⟨0, Or.inl (fun _ => rfl)⟩⟩
      fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    have hvNeg_BK : IsBK vNeg := by
      refine ⟨fun i c => (vNeg i c).2, fun i j hij => ?_, fun _ _ _ => by simp [chainVal, vNeg],
        ⟨0, Or.inr (fun _ => rfl)⟩⟩
      fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    have hall : ∀ v : GridChain 1 1 N, IsBK v → v = vPos ∨ v = vNeg := by
      intro v hv
      obtain ⟨c, h | h⟩ := hv.2.2.2
      · left; funext i d; fin_cases i; fin_cases d; fin_cases c
        exact Subtype.ext (h 0)
      · right; funext i d; fin_cases i; fin_cases d; fin_cases c
        exact Subtype.ext (h 0)
    have halt_iff : ∀ v : GridChain 1 1 N, IsSignedAlt true (lam ∘ chainVal v) ↔ 0 < lam (chainVal v 0) := by
      intro v
      constructor
      · rintro ⟨e, _, hs⟩
        have he0 : e 0 = 0 := Subsingleton.elim _ _
        have h0 := hs 0
        rw [he0] at h0
        simpa using h0
      · intro hpos
        refine ⟨Equiv.refl _, fun i j hij => ?_, fun i => ?_⟩
        · fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
        · fin_cases i; simpa using hpos
    have hneg_val : chainVal vNeg 0 = -chainVal vPos 0 := by
      funext c; fin_cases c; rfl
    have hpos_bd : OnCubeBoundary 1 N (chainVal vPos 0) := onCubeBoundary_of_isBK hvPos_BK 0
    have hne0 : lam (chainVal vPos 0) ≠ 0 := hne _ hpos_bd
    have hneg_lam : lam (chainVal vNeg 0) = -lam (chainVal vPos 0) := by
      rw [hneg_val]; exact hantip _ hpos_bd
    let S := Finset.univ.filter (fun v : GridChain 1 1 N =>
      IsBK v ∧ IsSignedAlt true (lam ∘ chainVal v))
    change S.card % 2 = 1
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hSeq : S = {vNeg} := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, ha⟩
          rw [halt_iff] at ha
          rcases hall v hv with rfl | rfl
          · omega
          · rfl
        · rintro rfl
          exact ⟨hvNeg_BK, (halt_iff _).mpr (by omega)⟩
      rw [hSeq, Finset.card_singleton]
    · have hSeq : S = {vPos} := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, ha⟩
          rw [halt_iff] at ha
          rcases hall v hv with rfl | rfl
          · rfl
          · omega
        · rintro rfl
          exact ⟨hvPos_BK, (halt_iff _).mpr hgt⟩
      rw [hSeq, Finset.card_singleton]
  | succ k ih =>
    intro N hN lam hne hantip hnocomp
    let n := k + 1
    have hn : 1 ≤ n := Nat.succ_pos k
    -- Restrict lam to the equator ∂[-N, N]^n × {0}
    let lamEq : (Fin n → ℤ) → ℤ := fun u => lam (Fin.snoc (α := fun _ => ℤ) u 0)
    have hsnoc_bd : ∀ u, OnCubeBoundary n N u → OnCubeBoundary (n + 1) N (Fin.snoc (α := fun _ => ℤ) u 0) := by
      intro u ⟨hb, c, hc⟩
      refine ⟨fun d => Fin.lastCases (by simp) (fun c' => by simpa using hb c') d,
        ⟨c.castSucc, by simpa using hc⟩⟩
    have hih : (Finset.univ.filter (fun v : GridChain n n N =>
        IsBK v ∧ IsSignedAlt true (lamEq ∘ chainVal v))).card % 2 = 1 := by
      refine ih N hN lamEq (fun u hu => hne _ (hsnoc_bd u hu)) ?_ ?_
      · intro u hu
        have hsnoc_neg : Fin.snoc (α := fun _ => ℤ) (-u) 0 = -Fin.snoc (α := fun _ => ℤ) u 0 := by
          funext d; refine Fin.lastCases (by simp) (fun c => by simp) d
        dsimp [lamEq]; rw [hsnoc_neg]; exact hantip _ (hsnoc_bd u hu)
      · intro u v hu hv hdiff
        refine hnocomp _ _ (hsnoc_bd u hu) (hsnoc_bd v hv) (fun d => ?_)
        exact Fin.lastCases (by simp) (fun c => by simpa using hdiff c) d
    -- Double-counting set P of pairs (σ, j) where σ ∈ U^n is BK and facetChain σ j is +alt
    let U := Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N => IsBK σ ∧ InUpper σ)
    let P := (Finset.univ : Finset (GridChain (n + 1) (n + 1) N × Fin (n + 1))).filter
      (fun p => IsBK p.1 ∧ InUpper p.1 ∧ IsSignedAlt true (lam ∘ chainVal (facetChain p.1 p.2)))
    -- WAY 1: sum over σ ∈ U mod 2 equals All_pos.card mod 2
    let All_pos := Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N =>
      IsBK σ ∧ IsSignedAlt true (lam ∘ chainVal σ))
    have hsum_mod : ∀ {α : Type} (s : Finset α) (f g : α → ℕ),
        (∀ x ∈ s, f x % 2 = g x % 2) → (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
      intro α s f g hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
          hfg a (Finset.mem_insert_self a s),
          ihs (fun x hx => hfg x (Finset.mem_insert_of_mem hx)), ← Nat.add_mod]
    have hway1 : P.card % 2 = All_pos.card % 2 := by
      -- Express P.card as ∑ σ ∈ U, (# of +alt facets of σ)
      have hP_sum : P.card = ∑ σ ∈ U,
          (Finset.univ.filter (fun j : Fin (n + 1) =>
            IsSignedAlt true ((lam ∘ chainVal σ) ∘ j.succAbove))).card := by
        have hbij : P.card = (U.sigma (fun σ =>
            Finset.univ.filter (fun j : Fin (n + 1) =>
              IsSignedAlt true ((lam ∘ chainVal σ) ∘ j.succAbove)))).card := by
          refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
          · rintro ⟨σ, j⟩ hp
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_sigma]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.2⟩⟩
          · rintro ⟨σ1, j1⟩ _ ⟨σ2, j2⟩ _ heq
            cases heq; rfl
          · rintro ⟨σ, j⟩ hmem
            rw [Finset.mem_sigma] at hmem
            have h1 := (Finset.mem_filter.mp hmem.1).2
            have h2 := (Finset.mem_filter.mp hmem.2).2
            exact ⟨(σ, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2, h2⟩, rfl⟩
        rw [hbij, Finset.card_sigma]
      have h1 : P.card % 2 =
          (∑ σ ∈ U, if (IsSignedAlt true (lam ∘ chainVal σ) ∨ IsSignedAlt false (lam ∘ chainVal σ)) then 1 else 0) % 2 := by
        rw [hP_sum]
        refine hsum_mod U _ _ (fun σ hσ => ?_)
        have hσBK := (Finset.mem_filter.mp hσ).2.1
        have hnocomp_σ : ∀ i j : Fin (n + 1), (lam ∘ chainVal σ) i + (lam ∘ chainVal σ) j ≠ 0 := fun i j =>
          hnocomp _ _ (onCubeBoundary_of_isBK hσBK i) (onCubeBoundary_of_isBK hσBK j) (fun c => by
            have h1 := hσBK.2.2.1 i j c
            have h2 := hσBK.2.2.1 j i c
            rw [abs_le]; omega)
        have hmod := card_posAlt_facets_mod_two hn (lam ∘ chainVal σ) hnocomp_σ
        rw [hmod]
        split_ifs <;> rfl
      rw [h1]
      -- Split (if +alt ∨ -alt then 1 else 0) into U_pos.card + U_neg.card
      let U_pos := Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N =>
        IsBK σ ∧ InUpper σ ∧ IsSignedAlt true (lam ∘ chainVal σ))
      let U_neg := Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N =>
        IsBK σ ∧ InUpper σ ∧ IsSignedAlt false (lam ∘ chainVal σ))
      let L_pos := Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N =>
        IsBK σ ∧ InLower σ ∧ IsSignedAlt true (lam ∘ chainVal σ))
      have hsum_split : (∑ σ ∈ U,
          if (IsSignedAlt true (lam ∘ chainVal σ) ∨ IsSignedAlt false (lam ∘ chainVal σ)) then 1 else 0) =
          U_pos.card + U_neg.card := by
        have hterm : ∀ σ ∈ U,
            (if (IsSignedAlt true (lam ∘ chainVal σ) ∨ IsSignedAlt false (lam ∘ chainVal σ)) then 1 else 0) =
            (if IsSignedAlt true (lam ∘ chainVal σ) then 1 else 0) +
            (if IsSignedAlt false (lam ∘ chainVal σ) then 1 else 0) := by
          intro σ _
          have hnb := isSignedAlt_not_both (Nat.succ_pos n) (lam ∘ chainVal σ)
          by_cases hA : IsSignedAlt true (lam ∘ chainVal σ)
          · have hB : ¬ IsSignedAlt false (lam ∘ chainVal σ) := fun hB => hnb ⟨hA, hB⟩
            simp [hA, hB]
          · by_cases hB : IsSignedAlt false (lam ∘ chainVal σ)
            · simp [hA, hB]
            · simp [hA, hB]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.card_filter]; congr 1; ext σ; simp [U, U_pos, and_assoc]
        · rw [← Finset.card_filter]; congr 1; ext σ; simp [U, U_neg, and_assoc]
      -- Bijection negGridChain : U_neg ≃ L_pos!
      have hUneg_eq_Lpos : U_neg.card = L_pos.card := by
        refine Finset.card_bij (fun σ _ => negGridChain σ) ?_ ?_ ?_
        · intro σ hσ
          rw [Finset.mem_filter] at hσ ⊢
          obtain ⟨_, hσBK, hσU, hσNeg⟩ := hσ
          refine ⟨Finset.mem_univ _, isBK_negGridChain hσBK, ?_, ?_⟩
          · intro i; have := hσU i.rev; dsimp [chainVal, negGridChain] at this ⊢; linarith
          · have hlam_neg : lam ∘ chainVal (negGridChain σ) = fun i => -lam (chainVal σ i.rev) := by
              funext i
              have hv : chainVal (negGridChain σ) i = -chainVal σ i.rev := by
                funext c; rfl
              simp only [Function.comp_apply, hv]
              exact hantip _ (onCubeBoundary_of_isBK hσBK i.rev)
            rw [hlam_neg]
            exact (isSignedAlt_neg_rev true (lam ∘ chainVal σ)
              (fun i => hne _ (onCubeBoundary_of_isBK hσBK i))).mp hσNeg
        · intro σ1 _ σ2 _ heq
          have := congrArg negGridChain heq
          simpa [negGridChain_involutive] using this
        · intro σ hσ
          rw [Finset.mem_filter] at hσ
          obtain ⟨_, hσBK, hσL, hσPos⟩ := hσ
          refine ⟨negGridChain σ, ?_, negGridChain_involutive σ⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, isBK_negGridChain hσBK, ?_, ?_⟩
          · intro i; have := hσL i.rev; dsimp [chainVal, negGridChain] at this ⊢; linarith
          · have hlam_neg : (fun i => -(lam ∘ chainVal (negGridChain σ)) i.rev) = lam ∘ chainVal σ := by
              funext i
              have hv : chainVal (negGridChain σ) i.rev = -chainVal σ i := by
                funext c; simp [chainVal, negGridChain]
              simp only [Function.comp_apply, hv]
              rw [hantip _ (onCubeBoundary_of_isBK hσBK i), neg_neg]
            have h1 := (isSignedAlt_neg_rev true (lam ∘ chainVal (negGridChain σ))
              (fun i => hne _ (onCubeBoundary_of_isBK (isBK_negGridChain hσBK) i))).mpr
            rw [hlam_neg] at h1
            exact h1 hσPos
      -- Disjoint union All_pos = U_pos ∪ L_pos via upper_lower_partition!
      have hAll_eq : U_pos.card + L_pos.card = All_pos.card := by
        have hdisj : Disjoint U_pos L_pos := by
          rw [Finset.disjoint_left]
          intro σ hU hL
          exact (upper_lower_partition hN (Finset.mem_filter.mp hU).2.1).2
            ⟨(Finset.mem_filter.mp hU).2.2.1, (Finset.mem_filter.mp hL).2.2.1⟩
        have hunion : U_pos ∪ L_pos = All_pos := by
          ext σ
          simp only [Finset.mem_union, U_pos, L_pos, All_pos, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨h1, _, h3⟩ | ⟨h1, _, h3⟩) <;> exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            rcases (upper_lower_partition hN h1).1 with hU | hL
            · exact Or.inl ⟨h1, hU, h3⟩
            · exact Or.inr ⟨h1, hL, h3⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hsum_split, hUneg_eq_Lpos, hAll_eq]
    -- WAY 2: sum over facets τ ∈ T mod 2 equals Eq_pos.card mod 2 = 1!
    let T := Finset.univ.filter (fun τ : GridChain (n + 1) n N =>
      IsBK τ ∧ InUpper τ ∧ IsSignedAlt true (lam ∘ chainVal τ))
    have hway2 : P.card % 2 = 1 := by
      have hP_sum : P.card = ∑ τ ∈ T,
          (Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N =>
            IsBK σ ∧ InUpper σ ∧ ∃ j : Fin (n + 1), facetChain σ j = τ)).card := by
        have hbij : P.card = (T.sigma (fun τ =>
            Finset.univ.filter (fun σ : GridChain (n + 1) (n + 1) N =>
              IsBK σ ∧ InUpper σ ∧ ∃ j : Fin (n + 1), facetChain σ j = τ))).card := by
          refine Finset.card_bij (fun p _ => ⟨facetChain p.1 p.2, p.1⟩) ?_ ?_ ?_
          · rintro ⟨σ, j⟩ hp
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_sigma]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isBK_facetChain hp.2.1 j,
                fun i => hp.2.2.1 (j.succAbove i), hp.2.2.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2.1, ⟨j, rfl⟩⟩⟩
          · rintro ⟨σ1, j1⟩ hp1 ⟨σ2, j2⟩ hp2 heq
            have hσeq : σ1 = σ2 := by
              have := congrArg Sigma.snd heq; exact this
            subst hσeq
            have hfac : facetChain σ1 j1 = facetChain σ1 j2 := by
              have := congrArg Sigma.fst heq; exact this
            have hj : j1 = j2 := facetChain_injective (Finset.mem_filter.mp hp1).2.1 hfac
            rw [hj]
          · rintro ⟨τ, σ⟩ hmem
            rw [Finset.mem_sigma] at hmem
            have hτ := (Finset.mem_filter.mp hmem.1).2
            have hσ := (Finset.mem_filter.mp hmem.2).2
            obtain ⟨j, hj⟩ := hσ.2.2
            refine ⟨(σ, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.1, hσ.2.1, ?_⟩, ?_⟩
            · rw [hj]; exact hτ.2.2
            · exact Sigma.ext hj (heq_of_eq rfl)
        rw [hbij, Finset.card_sigma]
      have h2 : P.card % 2 = (∑ τ ∈ T, if InEquator τ then 1 else 0) % 2 := by
        rw [hP_sum]
        refine hsum_mod T _ _ (fun τ hτ => ?_)
        have hτm := (Finset.mem_filter.mp hτ).2
        rw [upper_hemisphere_incidence_mod_two hn hN τ hτm.1 hτm.2.1]
        split_ifs <;> rfl
      rw [h2, ← Finset.card_filter]
      -- Bijection embedEquator : Eq_pos ≃ T.filter InEquator!
      have heq_card : (T.filter InEquator).card =
          (Finset.univ.filter (fun v : GridChain n n N =>
            IsBK v ∧ IsSignedAlt true (lamEq ∘ chainVal v))).card := by
        symm
        refine Finset.card_bij (fun v _ => embedEquator v) ?_ (fun _ _ _ _ h => embedEquator_inj h) ?_
        · intro v hv
          rw [Finset.mem_filter] at hv
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, (isBK_embedEquator_iff hn hN v).mpr hv.2.1,
            fun i => by simp [chainVal, embedEquator], ?_⟩, fun i => by simp [chainVal, embedEquator]⟩
          have hcomp : lam ∘ chainVal (embedEquator v) = lamEq ∘ chainVal v := by
            funext i; dsimp [lamEq]
            congr 1; funext c
            refine Fin.lastCases ?_ ?_ c
            · simp [chainVal, embedEquator]
            · intro c'; simp [chainVal, embedEquator]
          rw [hcomp]; exact hv.2.2
        · intro τ hτ
          rw [Finset.mem_filter, Finset.mem_filter] at hτ
          obtain ⟨⟨_, hτBK, _, hτAlt⟩, hτEq⟩ := hτ
          let v : GridChain n n N := fun i c => τ i c.castSucc
          have hv_eq : embedEquator v = τ := by
            funext i c
            refine Fin.lastCases ?_ ?_ c
            · apply Subtype.ext; simpa [embedEquator] using (hτEq i).symm
            · intro c'; simp [embedEquator, v]
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isBK_embedEquator_iff hn hN v).mp (hv_eq.symm ▸ hτBK), ?_⟩, hv_eq⟩
          have hcomp : lamEq ∘ chainVal v = lam ∘ chainVal τ := by
            rw [← hv_eq]; funext i; dsimp [lamEq]
            congr 1; funext c
            refine Fin.lastCases ?_ ?_ c
            · simp only [Fin.snoc_last, chainVal, embedEquator]; rw [Fin.snoc_last]
            · intro c'; simp [chainVal, embedEquator]
          rw [hcomp]; exact hτAlt
      rw [heq_card, hih]
    change All_pos.card % 2 = 1
    omega

-- Cube boundary in ℝ^n
def CubeBoundarySet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1}

lemma isCompact_cubeBoundarySet (n : ℕ) : IsCompact (CubeBoundarySet n) := by
  let cube : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hcube : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : CubeBoundarySet n ⊆ cube := by
    intro x hx i _
    exact abs_le.mp (hx.1 i)
  have hclosed : IsClosed (CubeBoundarySet n) := by
    have heq : CubeBoundarySet n =
        cube ∩ ⋃ i : Fin n, {x : Fin n → ℝ | |x i| = 1} := by
      ext x
      simp only [CubeBoundarySet, cube, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, true_implies, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, i, hi⟩; exact ⟨fun j => abs_le.mp (h1 j), i, hi⟩
      · rintro ⟨h1, i, hi⟩; exact ⟨fun j => abs_le.mpr (h1 j), i, hi⟩
    rw [heq]
    refine IsClosed.inter (isClosed_set_pi (fun _ _ => isClosed_Icc))
      (isClosed_iUnion_of_finite (fun i =>
        isClosed_eq (continuous_abs.comp (continuous_apply i)) continuous_const))
  exact hcube.of_isClosed_subset hclosed hsub

-- Axiom-Free Borsuk-Ulam Theorem on ∂[-1, 1]^(m+1) for ALL dimensions m ≥ 0!
theorem borsuk_ulam_cube (m : ℕ) (f : (Fin (m + 1) → ℝ) → (Fin m → ℝ))
    (hf : ContinuousOn f (CubeBoundarySet (m + 1))) :
    ∃ x ∈ CubeBoundarySet (m + 1), f x = f (-x) := by
  -- Trivial case m = 0
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨fun _ => 1, ⟨fun _ => by simp, ⟨0, by simp⟩⟩, ?_⟩
    funext i; exact Fin.elim0 i
  -- Main case m ≥ 1: suppose f x ≠ f (-x) on CubeBoundarySet (m + 1)
  by_contra hno
  push_neg at hno
  let B := CubeBoundarySet (m + 1)
  have hB_neg : ∀ x ∈ B, -x ∈ B := by
    intro x ⟨h1, i, hi⟩
    exact ⟨fun j => by simpa using h1 j, ⟨i, by simpa using hi⟩⟩
  let g : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun x => f x - f (-x)
  have hg_cont : ContinuousOn g B :=
    hf.sub (hf.comp continuous_neg.continuousOn (fun x hx => hB_neg x hx))
  have hg_odd : ∀ x, g (-x) = -g x := fun x => by
    funext j; simp [g]
  have hg_ne : ∀ x ∈ B, g x ≠ 0 := fun x hx h0 => hno x hx (sub_eq_zero.mp h0)
  -- Minimum of ‖g x‖ on the compact nonempty set B is strictly positive
  have hB_nonempty : B.Nonempty := ⟨fun _ => 1, fun _ => by simp, ⟨0, by simp⟩⟩
  have hB_comp : IsCompact B := isCompact_cubeBoundarySet (m + 1)
  obtain ⟨x₀, hx₀B, hx₀_min⟩ :=
    hB_comp.exists_isMinOn hB_nonempty (continuous_norm.comp_continuousOn hg_cont)
  let ε : ℝ := ‖g x₀‖
  have hε_pos : 0 < ε := norm_pos_iff.mpr (hg_ne x₀ hx₀B)
  have hg_ge : ∀ x ∈ B, ε ≤ ‖g x‖ := fun x hx => hx₀_min hx
  -- Uniform continuity of g on compact B gives δ > 0 with dist x y < δ → dist (g x) (g y) < ε
  have hg_uc : UniformContinuousOn g B := hB_comp.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc ε hε_pos
  -- Choose integer N ≥ 1 with 1 / N < δ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1N_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have h1 : (1 : ℝ) / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  -- Map grid points u ∈ ∂[-N, N]^(m+1) to x(u) = u / N ∈ B
  let toPt : (Fin (m + 1) → ℤ) → (Fin (m + 1) → ℝ) := fun u c => (u c : ℝ) / (N : ℝ)
  have htoPt_mem : ∀ u, OnCubeBoundary (m + 1) N u → toPt u ∈ B := by
    intro u ⟨hb, c, hc⟩
    refine ⟨fun i => ?_, ⟨c, ?_⟩⟩
    · dsimp [toPt]
      rw [abs_div, abs_of_pos hN_pos, div_le_one hN_pos]
      have := hb i
      rw [abs_le]
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    · dsimp [toPt]
      rw [abs_div, abs_of_pos hN_pos, div_eq_one_iff_eq (ne_of_gt hN_pos)]
      rcases hc with h | h
      · rw [h, Int.cast_natCast, abs_of_pos hN_pos]
      · rw [h, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hN_pos]
  have htoPt_neg : ∀ u, toPt (-u) = -toPt u := by
    intro u; funext c; simp [toPt, neg_div]
  -- Define signed integer labeling lam u ∈ {±1, ..., ±m} using the FIRST argmax coordinate of |g (toPt u)|!
  have hex_max : ∀ u, OnCubeBoundary (m + 1) N u →
      ∃ j : Fin m, |g (toPt u) j| = ‖g (toPt u)‖ := by
    intro u hu
    have hfin : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m => ‖g (toPt u) i‖) hfin
    refine ⟨j, ?_⟩
    rw [Pi.norm_def]
    have hsup : Finset.univ.sup (fun i : Fin m => ‖g (toPt u) i‖₊) = ‖g (toPt u) j‖₊ := by
      apply le_antisymm
      · exact Finset.sup_le (fun i _ => by exact_mod_cast hj i (Finset.mem_univ i))
      · exact Finset.le_sup (f := fun i : Fin m => ‖g (toPt u) i‖₊) (Finset.mem_univ j)
    rw [hsup, coe_nnnorm, Real.norm_eq_abs]
  -- Pick canonical smallest index attaining max |g (toPt u) j|
  let argmaxIdx (u : Fin (m + 1) → ℤ) : Fin m :=
    if h : OnCubeBoundary (m + 1) N u then
      Finset.min' (Finset.univ.filter (fun j : Fin m => |g (toPt u) j| = ‖g (toPt u)‖))
        (by obtain ⟨j, hj⟩ := hex_max u h; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
    else ⟨0, hm_pos⟩
  have hargmax_eq : ∀ u, OnCubeBoundary (m + 1) N u →
      |g (toPt u) (argmaxIdx u)| = ‖g (toPt u)‖ := by
    intro u hu
    simp only [argmaxIdx, dif_pos hu]
    exact (Finset.mem_filter.mp (Finset.min'_mem
      (Finset.univ.filter (fun j : Fin m => |g (toPt u) j| = ‖g (toPt u)‖)) _)).2
  have hargmax_neg : ∀ u, OnCubeBoundary (m + 1) N u →
      argmaxIdx (-u) = argmaxIdx u := by
    intro u hu
    have hneg_bd : OnCubeBoundary (m + 1) N (-u) := by
      refine ⟨fun c => by have := hu.1 c; simp only [Pi.neg_apply]; omega, ?_⟩
      obtain ⟨c, h | h⟩ := hu.2
      · exact ⟨c, Or.inr (by simp [h])⟩
      · exact ⟨c, Or.inl (by simp [h])⟩
    simp only [argmaxIdx, dif_pos hu, dif_pos hneg_bd]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htoPt_neg, hg_odd,
      Pi.neg_apply, abs_neg, norm_neg]
  let lam : (Fin (m + 1) → ℤ) → ℤ := fun u =>
    if 0 < g (toPt u) (argmaxIdx u) then ((argmaxIdx u).1 + 1 : ℤ)
    else -((argmaxIdx u).1 + 1 : ℤ)
  have hlam_abs : ∀ u, |lam u| = ((argmaxIdx u).1 + 1 : ℤ) := by
    intro u; dsimp [lam]; split_ifs
    · exact abs_of_pos (by omega)
    · rw [abs_neg]; exact abs_of_pos (by omega)
  have hlam_ne : ∀ u, OnCubeBoundary (m + 1) N u → lam u ≠ 0 := by
    intro u _; dsimp [lam]; split_ifs <;> omega
  have hlam_antip : ∀ u, OnCubeBoundary (m + 1) N u → lam (-u) = -lam u := by
    intro u hu
    have hge := hg_ge _ (htoPt_mem u hu)
    have habs := hargmax_eq u hu
    have hval_ne : g (toPt u) (argmaxIdx u) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at habs; linarith
    dsimp [lam]
    rw [hargmax_neg u hu, htoPt_neg, hg_odd, Pi.neg_apply]
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · rw [if_pos (by linarith : 0 < -g (toPt u) (argmaxIdx u)), if_neg (by linarith)]; ring
    · rw [if_neg (by linarith : ¬ 0 < -g (toPt u) (argmaxIdx u)), if_pos hgt]
  have hlam_nocomp : ∀ u v, OnCubeBoundary (m + 1) N u → OnCubeBoundary (m + 1) N v →
      (∀ c, |u c - v c| ≤ 1) → lam u + lam v ≠ 0 := by
    intro u v hu hv hdiff hsum0
    have hlu : lam v = -lam u := by omega
    have habs_eq : |lam v| = |lam u| := by rw [hlu, abs_neg]
    rw [hlam_abs, hlam_abs] at habs_eq
    have hj_eq : argmaxIdx v = argmaxIdx u := Fin.ext (by omega)
    let j := argmaxIdx u
    have hgu_ge : ε ≤ |g (toPt u) j| := by rw [hargmax_eq u hu]; exact hg_ge _ (htoPt_mem u hu)
    have hgv_ge : ε ≤ |g (toPt v) j| := by
      have h1 := hargmax_eq v hv
      rw [hj_eq] at h1
      change |g (toPt v) j| = ‖g (toPt v)‖ at h1
      rw [h1]; exact hg_ge _ (htoPt_mem v hv)
    -- Opposite signs of lam u and lam v force opposite signs of g (toPt u) j and g (toPt v) j!
    have hdist_ge : 2 * ε ≤ |g (toPt u) j - g (toPt v) j| := by
      dsimp [lam] at hlu
      rw [hj_eq] at hlu
      by_cases hpu : 0 < g (toPt u) j
      · rw [if_pos hpu] at hlu
        have hpv : ¬ 0 < g (toPt v) j := by
          intro h; rw [if_pos h] at hlu; omega
        rw [abs_of_pos hpu] at hgu_ge
        rw [abs_of_nonpos (le_of_not_gt hpv)] at hgv_ge
        rw [abs_of_pos (by linarith)]; linarith
      · rw [if_neg hpu] at hlu
        have hpv : 0 < g (toPt v) j := by
          by_contra h; rw [if_neg h] at hlu; omega
        rw [abs_of_nonpos (le_of_not_gt hpu)] at hgu_ge
        rw [abs_of_pos hpv] at hgv_ge
        rw [abs_of_neg (by linarith)]; linarith
    -- On the other hand, dist (toPt u) (toPt v) ≤ 1/N < δ, so dist (g (toPt u)) (g (toPt v)) < ε!
    have hdist_uv : dist (toPt u) (toPt v) < δ := by
      refine lt_of_le_of_lt ?_ h1N_lt
      rw [dist_pi_le_iff (by positivity)]
      intro c
      rw [Real.dist_eq]
      dsimp [toPt]
      rw [← sub_div, abs_div, abs_of_pos hN_pos]
      have h1 : |(u c : ℝ) - (v c : ℝ)| ≤ 1 := by
        have := hdiff c
        exact_mod_cast this
      exact div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
    have hg_close : dist (g (toPt u)) (g (toPt v)) < ε :=
      hδ (toPt u) (htoPt_mem u hu) (toPt v) (htoPt_mem v hv) hdist_uv
    have hj_close : |g (toPt u) j - g (toPt v) j| < ε := by
      have hle : dist (g (toPt u) j) (g (toPt v) j) ≤ dist (g (toPt u)) (g (toPt v)) :=
        dist_le_pi_dist (g (toPt u)) (g (toPt v)) j
      rw [Real.dist_eq] at hle
      linarith
    linarith
  -- Apply Ky Fan's Lemma!
  have hodd := kyFan_cubeBoundary m N hN1 lam hlam_ne hlam_antip hlam_nocomp
  have hpos_card : 0 < (Finset.univ.filter (fun v : GridChain (m + 1) (m + 1) N =>
      IsBK v ∧ IsSignedAlt true (lam ∘ chainVal v))).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_card
  rw [Finset.mem_filter] at hv
  obtain ⟨e, hinc, _⟩ := hv.2.2
  -- Pigeonhole: |lam (chainVal v (e i))| ≥ i + 1 for all i : Fin (m + 1), contradicting ≤ m!
  have hlb : ∀ (t : ℕ) (ht : t < m + 1), (t + 1 : ℤ) ≤ |lam (chainVal v (e ⟨t, ht⟩))| := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [hlam_abs]; omega
    | succ t' iht =>
      intro ht
      have hprev := iht (by omega)
      have hlt := hinc ⟨t', by omega⟩ ⟨t' + 1, ht⟩ (by simp)
      simp only [Function.comp_apply] at hlt
      omega
  have htop := hlb m (Nat.lt_succ_self m)
  rw [hlam_abs] at htop
  have hltm := (argmaxIdx (chainVal v (e ⟨m, Nat.lt_succ_self m⟩))).2
  omega

-- Corollary (Invariance of Domain / No continuous injection Δ_{m+1} ↪ ℝ^m):
-- No continuous injective map exists from the standard (m+1)-simplex Δ_{m+1} (in ℝ^(m+2)) into ℝ^m!
theorem no_continuous_inj_simplex (m : ℕ) (F : (Fin (m + 2) → ℝ) → (Fin m → ℝ))
    (hF_cont : ContinuousOn F (stdSimplex ℝ (Fin (m + 2)))) :
    ¬ Set.InjOn F (stdSimplex ℝ (Fin (m + 2))) := by
  intro hinj
  -- Continuous injective embedding h : CubeBoundarySet (m + 1) ↪ stdSimplex ℝ (Fin (m + 2))
  let c0 : ℝ := 1 / (m + 2 : ℝ)
  let scale : ℝ := 1 / (2 * (m + 1 : ℝ) * (m + 2 : ℝ))
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hscale_pos : 0 < scale := by positivity
  let h : (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ) := fun u =>
    Fin.snoc (fun i : Fin (m + 1) => c0 + scale * u i)
      (c0 - scale * ∑ i : Fin (m + 1), u i)
  have hh_cont : Continuous h := by
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [h, Fin.snoc_last]
      exact continuous_const.sub (continuous_const.mul (continuous_finset_sum _ (fun i _ => continuous_apply i)))
    · intro i
      simp only [h, Fin.snoc_castSucc]
      exact continuous_const.add (continuous_const.mul (continuous_apply i))
  have hh_mem : ∀ u ∈ CubeBoundarySet (m + 1), h u ∈ stdSimplex ℝ (Fin (m + 2)) := by
    intro u hu
    constructor
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [h, Fin.snoc_last]
        have hsum_le : ∑ i : Fin (m + 1), u i ≤ (m + 1 : ℝ) := by
          calc ∑ i : Fin (m + 1), u i
              ≤ ∑ _i : Fin (m + 1), (1 : ℝ) := Finset.sum_le_sum (fun i _ => (abs_le.mp (hu.1 i)).2)
            _ = (m + 1 : ℝ) := by simp
        have hmul : scale * ∑ i : Fin (m + 1), u i ≤ c0 / 2 := by
          calc scale * ∑ i : Fin (m + 1), u i
              ≤ scale * (m + 1 : ℝ) := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hscale_pos)
            _ = c0 / 2 := by dsimp [scale, c0]; field_simp
        have hc0_pos : 0 < c0 := by positivity
        linarith
      · intro i
        simp only [h, Fin.snoc_castSucc]
        have hui : -1 ≤ u i := (abs_le.mp (hu.1 i)).1
        have hmul : -scale ≤ scale * u i := by nlinarith
        have hsc : scale ≤ c0 := by
          dsimp [scale, c0]
          rw [one_div_le_one_div (by positivity) hm2]
          nlinarith
        linarith
    · rw [Fin.sum_univ_castSucc]
      simp only [h, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      have h1 : ((m + 1 : ℕ) : ℝ) * c0 + c0 = 1 := by
        dsimp [c0]; push_cast; field_simp; ring
      linarith
  have hh_inj : Function.Injective h := by
    intro u v heq
    funext i
    have hi := congrFun heq i.castSucc
    simp only [h, Fin.snoc_castSucc] at hi
    exact mul_left_cancel₀ (ne_of_gt hscale_pos) (add_left_cancel hi)
  -- Apply Borsuk-Ulam to F ∘ h!
  have hFh_cont : ContinuousOn (F ∘ h) (CubeBoundarySet (m + 1)) :=
    hF_cont.comp hh_cont.continuousOn (fun u hu => hh_mem u hu)
  obtain ⟨u, huB, hFu⟩ := borsuk_ulam_cube m (F ∘ h) hFh_cont
  have hnegB : -u ∈ CubeBoundarySet (m + 1) :=
    ⟨fun j => by simpa using huB.1 j, let ⟨i, hi⟩ := huB.2; ⟨i, by simpa using hi⟩⟩
  have hhu : h u = h (-u) := hinj (hh_mem u huB) (hh_mem (-u) hnegB) hFu
  have hu_eq : u = -u := hh_inj hhu
  obtain ⟨i, hi⟩ := huB.2
  have hui : u i = 0 := by
    have := congrFun hu_eq i; simp only [Pi.neg_apply] at this; linarith
  rw [hui, abs_zero] at hi
  norm_num at hi

-- ===== Stage2b_ODE_Lemma43.lean =====

-- ============================================================================
-- Section 4B: Fundamental Theorem of Algebra, Primary Decomposition, and Lemma 4.3
-- ============================================================================

-- Part 1: Argand's elementary proof of the Fundamental Theorem of Algebra over ℂ

lemma complex_poly_norm_tendsto_atTop (p : Polynomial ℂ) (hp : 1 ≤ p.natDegree) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → M ≤ ‖p.eval z‖ := by
  intro M
  let n := p.natDegree
  have hn : 1 ≤ n := hp
  have hlc_pos : 0 < ‖p.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hp; omega))
  let S : ℝ := ∑ k ∈ Finset.range n, ‖p.coeff k‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let R : ℝ := max 1 (max ((2 * S + 1) / ‖p.leadingCoeff‖) ((2 * max M 0 + 1) / ‖p.leadingCoeff‖))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨R, hR_pos, fun z hz => ?_⟩
  have hz1 : 1 ≤ ‖z‖ := le_trans hR1 hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  -- Decompose p.eval z = leadingCoeff * z^n + ∑_{k < n} coeff k * z^k
  have heval : p.eval z = p.leadingCoeff * z ^ n + ∑ k ∈ Finset.range n, p.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have htail_le : ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ ≤ S * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ k := by
          refine Finset.sum_congr rfl (fun k _ => by rw [norm_mul, norm_pow])
      _ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkle : k ≤ n - 1 := by
            have := Finset.mem_range.mp hk; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hkle) (norm_nonneg _)
      _ = S * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
  have hlead_ge : ‖p.leadingCoeff‖ * ‖z‖ ^ n - S * ‖z‖ ^ (n - 1) ≤ ‖p.eval z‖ := by
    rw [heval]
    have htri := norm_sub_norm_le (p.leadingCoeff * z ^ n) (-(∑ k ∈ Finset.range n, p.coeff k * z ^ k))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow] at htri
    linarith
  have hpow_eq : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hhalf : S ≤ (‖p.leadingCoeff‖ / 2) * ‖z‖ := by
    have hR2 : (2 * S + 1) / ‖p.leadingCoeff‖ ≤ ‖z‖ :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
    have hmul := (div_le_iff₀ hlc_pos).mp hR2
    linarith
  have hmain : (‖p.leadingCoeff‖ / 2) * ‖z‖ ^ n ≤ ‖p.eval z‖ := by
    rw [hpow_eq] at hlead_ge ⊢
    have hpow_nonneg : 0 ≤ ‖z‖ ^ (n - 1) := pow_nonneg (norm_nonneg z) _
    nlinarith
  have hpow_ge : ‖z‖ ≤ ‖z‖ ^ n := by
    calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
      _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz1 hn
  have hR3 : (2 * max M 0 + 1) / ‖p.leadingCoeff‖ ≤ ‖z‖ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  have hmul3 := (div_le_iff₀ hlc_pos).mp hR3
  have hM_le : M ≤ max M 0 := le_max_left M 0
  nlinarith

theorem complex_exists_root (p : Polynomial ℂ) (hp : 0 < p.natDegree) :
    ∃ z : ℂ, p.eval z = 0 := by
  -- Find global minimizer z₀ of ‖p.eval z‖ on ℂ via compactness of a closed ball
  obtain ⟨R, hR_pos, hR⟩ := complex_poly_norm_tendsto_atTop p hp (‖p.eval 0‖ + 1)
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : ℂ) R).Nonempty := ⟨0, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩
  have hcont : Continuous (fun z : ℂ => ‖p.eval z‖) := by
    refine continuous_norm.comp ?_
    have heq : (fun z : ℂ => p.eval z) = fun z => ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k :=
      funext (fun z => Polynomial.eval_eq_sum_range (p := p) z)
    rw [heq]
    exact continuous_finset_sum _ (fun k _ => continuous_const.mul (continuous_id.pow k))
  obtain ⟨z₀, _, hz₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hmin_all : ∀ z : ℂ, ‖p.eval z₀‖ ≤ ‖p.eval z‖ := by
    intro z
    by_cases hball : ‖z‖ ≤ R
    · exact hz₀_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hball)
    · push_neg at hball
      have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R := Metric.mem_closedBall_self (le_of_lt hR_pos)
      have h1 : ‖p.eval z₀‖ ≤ ‖p.eval 0‖ := hz₀_min h0_mem
      have h2 : ‖p.eval 0‖ + 1 ≤ ‖p.eval z‖ := hR z (le_of_lt hball)
      linarith
  -- Argand contradiction if c := p.eval z₀ ≠ 0
  by_contra hno
  push_neg at hno
  have hc_ne : p.eval z₀ ≠ 0 := hno z₀
  let q : Polynomial ℂ := Polynomial.C (p.eval z₀)⁻¹ * p.comp (Polynomial.X + Polynomial.C z₀)
  have hq_eval : ∀ w : ℂ, q.eval w = (p.eval z₀)⁻¹ * p.eval (w + z₀) := fun w => by
    simp [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X]
  have hq0 : q.eval 0 = 1 := by rw [hq_eval, zero_add, inv_mul_cancel₀ hc_ne]
  have hq_ge : ∀ w : ℂ, 1 ≤ ‖q.eval w‖ := fun w => by
    rw [hq_eval, norm_mul, norm_inv]
    have hpos : 0 < ‖p.eval z₀‖ := norm_pos_iff.mpr hc_ne
    have hle := hmin_all (w + z₀)
    rw [← div_eq_inv_mul, one_le_div hpos]
    exact hle
  have hq_deg : q.natDegree = p.natDegree := by
    have hcomp_deg : (p.comp (Polynomial.X + Polynomial.C z₀)).natDegree = p.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    have hne_comp : p.comp (Polynomial.X + Polynomial.C z₀) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hcomp_deg; omega
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc_ne), hcomp_deg]
  -- Pick smallest k ≥ 1 with q.coeff k ≠ 0
  let S_idx := (Finset.Icc 1 q.natDegree).filter (fun j => q.coeff j ≠ 0)
  have hS_ne : S_idx.Nonempty := by
    refine ⟨q.natDegree, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, ?_⟩⟩
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, Polynomial.natDegree_zero] at hq_deg; omega)
  let k := S_idx.min' hS_ne
  have hk_mem : k ∈ S_idx := Finset.min'_mem S_idx hS_ne
  have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
  have hk_le : k ≤ q.natDegree := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).2
  have hak_ne : q.coeff k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hcoeff_zero : ∀ j, 1 ≤ j → j < k → q.coeff j = 0 := by
    intro j hj1 hjk
    by_contra hjne
    have hj_mem : j ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hjne⟩
    have := Finset.min'_le S_idx j hj_mem
    omega
  have hq_c0 : q.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hq0
  -- Choose k-th root u of -1 / q.coeff k via Complex.exp (Complex.log (-1 / a_k) / k)
  let u : ℂ := Complex.exp (Complex.log (-(q.coeff k)⁻¹) / (k : ℂ))
  have huk : u ^ k = -(q.coeff k)⁻¹ := by
    dsimp [u]
    rw [← Complex.exp_nat_mul]
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [mul_div_cancel₀ _ hk_ne]
    exact Complex.exp_log (neg_ne_zero.mpr (inv_ne_zero hak_ne))
  have hak_uk : q.coeff k * u ^ k = -1 := by
    rw [huk, mul_neg, mul_inv_cancel₀ hak_ne]
  -- Evaluate q at t * u for small real t > 0
  let B : ℝ := ∑ j ∈ Finset.Ioc k q.natDegree, ‖q.coeff j‖ * ‖u‖ ^ j
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
  let t : ℝ := min (1 / 2) (1 / (2 * (B + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_B : t * B ≤ 1 / 2 := by
    have h1 : t ≤ 1 / (2 * (B + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < 2 * (B + 1) := by linarith
    have h2 : t * (2 * (B + 1)) ≤ 1 := (le_div_iff₀ hpos).mp h1
    nlinarith
  -- Expand q.eval (t * u) = 1 - t^k + ∑_{j ∈ Ioc k deg} coeff j * (t * u)^j
  have hq_tu : q.eval ((t : ℂ) * u) = (1 - (t : ℂ) ^ k) +
      ∑ j ∈ Finset.Ioc k q.natDegree, q.coeff j * ((t : ℂ) * u) ^ j := by
    rw [Polynomial.eval_eq_sum_range]
    have hrange : Finset.range (q.natDegree + 1) =
        insert 0 (insert k (Finset.Ioo 0 k ∪ Finset.Ioc k q.natDegree)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioc]
      omega
    have h0_notin : (0 : ℕ) ∉ insert k (Finset.Ioo 0 k ∪ Finset.Ioc k q.natDegree) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioc]; omega
    have hk_notin : k ∉ (Finset.Ioo 0 k ∪ Finset.Ioc k q.natDegree) := by
      simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ioo 0 k) (Finset.Ioc k q.natDegree) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Ioo, Finset.mem_Ioc] at hj1 hj2; omega
    rw [hrange, Finset.sum_insert h0_notin, Finset.sum_insert hk_notin,
      Finset.sum_union hdisj]
    have hmid0 : ∑ j ∈ Finset.Ioo 0 k, q.coeff j * ((t : ℂ) * u) ^ j = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have h1 := Finset.mem_Ioo.mp hj
      rw [hcoeff_zero j (by omega) h1.2, zero_mul]
    rw [hmid0, zero_add, pow_zero, mul_one, hq_c0, mul_pow, ← mul_assoc,
      mul_comm (q.coeff k) ((t : ℂ) ^ k), mul_assoc, hak_uk]
    ring
  have hnorm_tail : ‖∑ j ∈ Finset.Ioc k q.natDegree, q.coeff j * ((t : ℂ) * u) ^ j‖ ≤
      t ^ (k + 1) * B := by
    calc ‖∑ j ∈ Finset.Ioc k q.natDegree, q.coeff j * ((t : ℂ) * u) ^ j‖
        ≤ ∑ j ∈ Finset.Ioc k q.natDegree, ‖q.coeff j * ((t : ℂ) * u) ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Ioc k q.natDegree, t ^ j * (‖q.coeff j‖ * ‖u‖ ^ j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos), mul_pow]
          ring
      _ ≤ ∑ j ∈ Finset.Ioc k q.natDegree, t ^ (k + 1) * (‖q.coeff j‖ * ‖u‖ ^ j) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hge : k + 1 ≤ j := (Finset.mem_Ioc.mp hj).1
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (le_of_lt ht_pos) ht_le1 hge)
            (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      _ = t ^ (k + 1) * B := (Finset.mul_sum _ _ _).symm
  have hnorm_main : ‖(1 : ℂ) - (t : ℂ) ^ k‖ = 1 - t ^ k := by
    have hcast : (1 : ℂ) - (t : ℂ) ^ k = ((1 - t ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg]
    have : t ^ k ≤ 1 := pow_le_one₀ (le_of_lt ht_pos) ht_le1
    linarith
  have hq_lt1 : ‖q.eval ((t : ℂ) * u)‖ < 1 := by
    have htri : ‖q.eval ((t : ℂ) * u)‖ ≤ ‖(1 : ℂ) - (t : ℂ) ^ k‖ +
        ‖∑ j ∈ Finset.Ioc k q.natDegree, q.coeff j * ((t : ℂ) * u) ^ j‖ := by
      rw [hq_tu]; exact norm_add_le _ _
    have htk_pos : 0 < t ^ k := pow_pos ht_pos k
    have hpow_split : t ^ (k + 1) * B = t ^ k * (t * B) := by rw [pow_succ]; ring
    rw [hnorm_main] at htri
    nlinarith
  linarith [hq_ge ((t : ℂ) * u)]

-- Complete factorization of any nonzero complex polynomial into distinct linear factors
theorem poly_splits_complex (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ (c : ℂ) (roots : Finset ℂ) (mult : ℂ → ℕ),
      c ≠ 0 ∧ (∀ r ∈ roots, 1 ≤ mult r) ∧
      p = Polynomial.C c * ∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ^ (mult r) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · refine ⟨p.coeff 0, ∅, fun _ => 0, ?_, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
      · intro h0; apply hp; rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
      · rw [Finset.prod_empty, mul_one]; exact Polynomial.eq_C_of_natDegree_eq_zero hn
    · obtain ⟨z, hz⟩ := complex_exists_root p (by omega)
      have hdvd : (Polynomial.X - Polynomial.C z) ∣ p := Polynomial.dvd_iff_isRoot.mpr hz
      obtain ⟨q, hq⟩ := hdvd
      have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hp hq
      have hlin_ne : (Polynomial.X - Polynomial.C z : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero z
      have hdeg_q : q.natDegree < n := by
        have h1 := Polynomial.natDegree_mul hlin_ne hq_ne
        rw [← hq, Polynomial.natDegree_X_sub_C] at h1
        omega
      obtain ⟨c, roots, mult, hc_ne, hmult_pos, hq_eq⟩ := ih q.natDegree hdeg_q q hq_ne rfl
      by_cases hz_mem : z ∈ roots
      · let mult' : ℂ → ℕ := fun r => if r = z then mult z + 1 else mult r
        refine ⟨c, roots, mult', hc_ne, fun r hr => ?_, ?_⟩
        · dsimp [mult']; split_ifs <;> [omega; exact hmult_pos r hr]
        · rw [hq, hq_eq]
          have hprod : ∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ^ (mult' r) =
              (Polynomial.X - Polynomial.C z) * ∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ^ (mult r) := by
            rw [← Finset.mul_prod_erase roots _ hz_mem, ← Finset.mul_prod_erase roots _ hz_mem]
            have hrest : ∏ r ∈ roots.erase z, (Polynomial.X - Polynomial.C r) ^ (mult' r) =
                ∏ r ∈ roots.erase z, (Polynomial.X - Polynomial.C r) ^ (mult r) := by
              refine Finset.prod_congr rfl (fun r hr => ?_)
              have hne : r ≠ z := (Finset.mem_erase.mp hr).1
              simp [mult', hne]
            rw [hrest]
            dsimp [mult']; rw [if_pos rfl, pow_succ']; ring
          rw [hprod]; ring
      · let mult' : ℂ → ℕ := fun r => if r = z then 1 else mult r
        refine ⟨c, insert z roots, mult', hc_ne, fun r hr => ?_, ?_⟩
        · simp only [Finset.mem_insert] at hr
          dsimp [mult']; rcases hr with rfl | hr
          · simp
          · rw [if_neg (by rintro rfl; exact hz_mem hr)]; exact hmult_pos r hr
        · rw [hq, hq_eq, Finset.prod_insert hz_mem]
          have hrest : ∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ^ (mult' r) =
              ∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ^ (mult r) := by
            refine Finset.prod_congr rfl (fun r hr => ?_)
            have hne : r ≠ z := fun h => hz_mem (h ▸ hr)
            simp [mult', hne]
          rw [hrest]; dsimp [mult']; rw [if_pos rfl, pow_one]; ring

-- ============================================================================
-- Part 2: Finite-Dimensional Complex Primary Decomposition via Polynomial Bezout
-- ============================================================================

lemma isCoprime_X_sub_C_of_ne {a b : ℂ} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, Polynomial.C (-(b - a)⁻¹), ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h : Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
      Polynomial.C (-(b - a)⁻¹) * (Polynomial.X - Polynomial.C b) =
      Polynomial.C ((b - a)⁻¹ * (b - a)) := by
    simp only [map_neg, map_mul, map_sub]; ring
  rw [h, inv_mul_cancel₀ hne, map_one]

lemma isCoprime_pow_X_sub_C_prod {a : ℂ} {s : Finset ℂ} (ha : a ∉ s) (m : ℂ → ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C a) ^ (m a))
      (∏ b ∈ s, (Polynomial.X - Polynomial.C b) ^ (m b)) := by
  refine IsCoprime.prod_right (fun b hb => ?_)
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  exact ((isCoprime_X_sub_C_of_ne hab).pow_left).pow_right

lemma ker_aeval_coprime_decomp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Module.End ℂ V) {f g : Polynomial ℂ} (hcop : IsCoprime f g)
    {w : V} (hw : Polynomial.aeval D (f * g) w = 0) :
    ∃ w₁ w₂ : V, Polynomial.aeval D f w₁ = 0 ∧ Polynomial.aeval D g w₂ = 0 ∧ w = w₁ + w₂ := by
  obtain ⟨u, v, huv⟩ := hcop
  let w₁ : V := Polynomial.aeval D (v * g) w
  let w₂ : V := Polynomial.aeval D (u * f) w
  refine ⟨w₁, w₂, ?_, ?_, ?_⟩
  · change (Polynomial.aeval D f * Polynomial.aeval D (v * g)) w = 0
    rw [← map_mul, show f * (v * g) = v * (f * g) by ring, map_mul (Polynomial.aeval D) v (f * g)]
    change (Polynomial.aeval D v) (Polynomial.aeval D (f * g) w) = 0
    rw [hw, map_zero]
  · change (Polynomial.aeval D g * Polynomial.aeval D (u * f)) w = 0
    rw [← map_mul, show g * (u * f) = u * (f * g) by ring, map_mul (Polynomial.aeval D) u (f * g)]
    change (Polynomial.aeval D u) (Polynomial.aeval D (f * g) w) = 0
    rw [hw, map_zero]
  · have hsum : w₁ + w₂ = Polynomial.aeval D (u * f + v * g) w := by
      rw [map_add, add_comm]; rfl
    rw [hsum, huv, map_one]; rfl

lemma ker_aeval_coprime_disjoint {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Module.End ℂ V) {f g : Polynomial ℂ} (hcop : IsCoprime f g)
    {w : V} (hf : Polynomial.aeval D f w = 0) (hg : Polynomial.aeval D g w = 0) :
    w = 0 := by
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : w = Polynomial.aeval D (u * f + v * g) w := by rw [huv, map_one]; rfl
  rw [h1, map_add, map_mul, map_mul]
  change (Polynomial.aeval D u) (Polynomial.aeval D f w) +
    (Polynomial.aeval D v) (Polynomial.aeval D g w) = 0
  rw [hf, hg, map_zero, map_zero, add_zero]

lemma exists_nonzero_annihilating_poly {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (D : Module.End ℂ V) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval D p = 0 := by
  let N := Module.finrank ℂ (Module.End ℂ V)
  have hnot : ¬ LinearIndependent ℂ (fun i : Fin (N + 1) => D ^ i.1) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot
  push_neg at hnot
  obtain ⟨c, hsum, j₀, hj₀⟩ := hnot
  let p : Polynomial ℂ := ∑ i : Fin (N + 1), Polynomial.C (c i) * Polynomial.X ^ i.1
  refine ⟨p, ?_, ?_⟩
  · intro hp0
    have hcoeff : p.coeff j₀.1 = c j₀ := by
      simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro i _ hij
        have hne : j₀.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact hj₀ hcoeff.symm
  · simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact hsum

-- Primary decomposition for any finite-dimensional complex endomorphism D : End ℂ V
lemma primary_decomp_finDim_complex {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (D : Module.End ℂ V) :
    ∃ (roots : Finset ℂ) (mult : ℂ → ℕ),
      (∀ r ∈ roots, 1 ≤ mult r) ∧
      (∀ w : V, ∃ f : ℂ → V,
        (∀ r ∈ roots, ((D - r • (LinearMap.id : Module.End ℂ V)) ^ (mult r)) (f r) = 0) ∧
        w = ∑ r ∈ roots, f r) ∧
      (∀ f : ℂ → V,
        (∀ r ∈ roots, ((D - r • (LinearMap.id : Module.End ℂ V)) ^ (mult r)) (f r) = 0) →
        (∑ r ∈ roots, f r = 0) → ∀ r ∈ roots, f r = 0) := by
  obtain ⟨p, hp_ne, hp_ann⟩ := exists_nonzero_annihilating_poly D
  obtain ⟨c, roots, mult, hc_ne, hmult_pos, hp_eq⟩ := poly_splits_complex p hp_ne
  have hprod_ann : Polynomial.aeval D (∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ^ (mult r)) = 0 := by
    have h1 : Polynomial.aeval D p = c • Polynomial.aeval D (∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ^ (mult r)) := by
      rw [hp_eq, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hp_ann] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left hc_ne
  have haeval_lin : ∀ (r : ℂ) (k : ℕ),
      Polynomial.aeval D ((Polynomial.X - Polynomial.C r) ^ k) = (D - r • (LinearMap.id : Module.End ℂ V)) ^ k := by
    intro r k
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rfl
  refine ⟨roots, mult, hmult_pos, ?_, ?_⟩
  · -- Existence of decomposition by induction on finite set s
    have hdecomp : ∀ (s : Finset ℂ) (w : V),
        Polynomial.aeval D (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ (mult r)) w = 0 →
        ∃ f : ℂ → V,
          (∀ r ∈ s, ((D - r • (LinearMap.id : Module.End ℂ V)) ^ (mult r)) (f r) = 0) ∧
          w = ∑ r ∈ s, f r := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro w hw
        rw [Finset.prod_empty, map_one] at hw
        exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simpa using hw⟩
      | insert a s ha ihs =>
        intro w hw
        rw [Finset.prod_insert ha] at hw
        have hcop := isCoprime_pow_X_sub_C_prod ha mult
        obtain ⟨w₁, w₂, hw₁, hw₂, hsum⟩ := ker_aeval_coprime_decomp D hcop hw
        obtain ⟨f, hf_ker, hw₂_eq⟩ := ihs w₂ hw₂
        refine ⟨fun r => if r = a then w₁ else f r, fun r hr => ?_, ?_⟩
        · simp only [Finset.mem_insert] at hr
          dsimp only
          rcases hr with rfl | hr
          · rw [if_pos rfl, ← haeval_lin]; exact hw₁
          · rw [if_neg (fun h : r = a => ha (h ▸ hr))]; exact hf_ker r hr
        · rw [Finset.sum_insert ha, if_pos rfl]
          have hrest : ∑ r ∈ s, (if r = a then w₁ else f r) = ∑ r ∈ s, f r :=
            Finset.sum_congr rfl (fun r hr => if_neg (fun h : r = a => ha (h ▸ hr)))
          rw [hrest, ← hw₂_eq, hsum]
    intro w
    exact hdecomp roots w (by rw [hprod_ann]; rfl)
  · -- Uniqueness (direct sum independence) via coprime splitting
    intro f hf_ker hsum r hr
    have hsplit : f r = -∑ s ∈ roots.erase r, f s := by
      rw [← Finset.add_sum_erase roots f hr] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have hcop := isCoprime_pow_X_sub_C_prod (Finset.notMem_erase r roots) mult
    have hf1 : Polynomial.aeval D ((Polynomial.X - Polynomial.C r) ^ (mult r)) (f r) = 0 := by
      rw [haeval_lin]; exact hf_ker r hr
    have hf2 : Polynomial.aeval D (∏ s ∈ roots.erase r, (Polynomial.X - Polynomial.C s) ^ (mult s)) (f r) = 0 := by
      rw [hsplit, map_neg, map_sum, neg_eq_zero]
      refine Finset.sum_eq_zero (fun s hs => ?_)
      have hfactor : ∏ t ∈ roots.erase r, (Polynomial.X - Polynomial.C t) ^ (mult t) =
          (∏ t ∈ (roots.erase r).erase s, (Polynomial.X - Polynomial.C t) ^ (mult t)) *
          (Polynomial.X - Polynomial.C s) ^ (mult s) := by
        rw [mul_comm, Finset.mul_prod_erase (roots.erase r) (fun t => (Polynomial.X - Polynomial.C t) ^ (mult t)) hs]
      rw [hfactor, map_mul]
      change (Polynomial.aeval D _) ((Polynomial.aeval D ((Polynomial.X - Polynomial.C s) ^ (mult s))) (f s)) = 0
      rw [haeval_lin, hf_ker s (Finset.mem_of_mem_erase hs), map_zero]
    exact ker_aeval_coprime_disjoint D hcop hf1 hf2

-- ============================================================================
-- Part 3: Smooth Exponential-Polynomial Kernels and Linear Independence
-- ============================================================================

-- Kernel of (d/dx - lam)^k in C^∞(ℝ, ℂ)
def expPolyFunc (lam : ℂ) (ℓ : ℕ) : ℝ → ℂ :=
  fun x => ((x : ℂ) ^ ℓ) * Complex.exp (lam * (x : ℂ))

lemma hasDerivAt_exp_mul_ofReal (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (lam * (t : ℂ))) (lam * Complex.exp (lam * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ => lam * (t : ℂ)) lam x := by
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    simpa using hof.const_mul lam
  simpa [mul_comm] using h1.cexp

lemma hasDerivAt_expPolyFunc (lam : ℂ) (ℓ : ℕ) (x : ℝ) :
    HasDerivAt (expPolyFunc lam ℓ)
      (lam * expPolyFunc lam ℓ x + (if ℓ = 0 then 0 else (ℓ : ℂ) * expPolyFunc lam (ℓ - 1) x)) x := by
  dsimp [expPolyFunc]
  have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ ℓ) ((ℓ : ℂ) * (x : ℂ) ^ (ℓ - 1)) x := by
    simpa using hof.pow ℓ
  have hexp := hasDerivAt_exp_mul_ofReal lam x
  have hmul := hpow.mul hexp
  convert hmul using 1
  cases ℓ with
  | zero => simp
  | succ k => simp; ring

-- Derivative operator D_ℂ on ℝ → ℂ
def derivOp (g : ℝ → ℂ) : ℝ → ℂ := deriv g

lemma derivOp_sub_smul_exp_mul (lam : ℂ) {h : ℝ → ℂ} (hh : Differentiable ℝ h) (x : ℝ) :
    deriv (fun t : ℝ => h t * Complex.exp (lam * (t : ℂ))) x - lam * (h x * Complex.exp (lam * (x : ℂ))) =
    deriv h x * Complex.exp (lam * (x : ℂ)) := by
  have h1 := (hh x).hasDerivAt.mul (hasDerivAt_exp_mul_ofReal lam x)
  change deriv (h * fun t : ℝ => Complex.exp (lam * (t : ℂ))) x -
    lam * (h x * Complex.exp (lam * (x : ℂ))) = _
  rw [h1.deriv]; ring

-- Iterated (D - lam I)^k on h(x) * exp(lam x) equals (iteratedDeriv k h x) * exp(lam x)
def shiftDerivOp (lam : ℂ) (g : ℝ → ℂ) : ℝ → ℂ := fun x => deriv g x - lam * g x

lemma iter_shiftDerivOp_mul_exp (lam : ℂ) :
    ∀ (k : ℕ) (h : ℝ → ℂ), (∀ j < k, Differentiable ℝ (iteratedDeriv j h)) →
      (shiftDerivOp lam)^[k] (fun x => h x * Complex.exp (lam * (x : ℂ))) =
      fun x => iteratedDeriv k h x * Complex.exp (lam * (x : ℂ)) := by
  intro k
  induction k with
  | zero => intro h _; rfl
  | succ k ih =>
    intro h hh
    rw [Function.iterate_succ_apply']
    rw [ih h (fun j hj => hh j (Nat.lt_succ_of_lt hj))]
    funext x
    rw [iteratedDeriv_succ]
    exact derivOp_sub_smul_exp_mul lam (hh k (Nat.lt_succ_self k)) x

-- If iteratedDeriv k h = 0 everywhere for C^k function h : ℝ → ℂ, then h is a polynomial of degree < k!
lemma eq_poly_of_iteratedDeriv_eq_zero :
    ∀ (k : ℕ) (h : ℝ → ℂ),
      (∀ j < k, Differentiable ℝ (iteratedDeriv j h)) →
      (∀ x : ℝ, iteratedDeriv k h x = 0) →
      ∃ c : Fin k → ℂ, ∀ x : ℝ, h x = ∑ i : Fin k, c i * (x : ℂ) ^ i.1 := by
  intro k
  induction k with
  | zero =>
    intro h _ h0
    refine ⟨fun i => Fin.elim0 i, fun x => ?_⟩
    simpa [iteratedDeriv_zero] using h0 x
  | succ k ih =>
    intro h hh h0
    -- deriv h has k-th iterated derivative = iteratedDeriv (k+1) h = 0!
    have hdiff_d : ∀ j < k, Differentiable ℝ (iteratedDeriv j (deriv h)) := by
      intro j hj
      have heq : iteratedDeriv j (deriv h) = iteratedDeriv (j + 1) h := by
        funext x; exact (iteratedDeriv_succ' (n := j) (f := h)).symm ▸ rfl
      rw [heq]; exact hh (j + 1) (by omega)
    have h0_d : ∀ x : ℝ, iteratedDeriv k (deriv h) x = 0 := by
      intro x
      have heq : iteratedDeriv k (deriv h) x = iteratedDeriv (k + 1) h x := by
        rw [iteratedDeriv_succ']
      rw [heq]; exact h0 x
    obtain ⟨c', hc'⟩ := ih (deriv h) hdiff_d h0_d
    -- Integrate term-by-term: h(x) - h(0) - ∑ c'_i * x^(i+1) / (i+1) has derivative 0 everywhere!
    let P : ℝ → ℂ := fun x => h 0 + ∑ i : Fin k, (c' i / ((i.1 + 1 : ℕ) : ℂ)) * (x : ℂ) ^ (i.1 + 1)
    have hP_deriv : ∀ x : ℝ, HasDerivAt P (deriv h x) x := by
      intro x
      have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin k, (c' i / ((i.1 + 1 : ℕ) : ℂ)) * (t : ℂ) ^ (i.1 + 1))
          (∑ i : Fin k, c' i * (x : ℂ) ^ i.1) x := by
        have hterm : ∀ i : Fin k,
            HasDerivAt (fun t : ℝ => (c' i / ((i.1 + 1 : ℕ) : ℂ)) * (t : ℂ) ^ (i.1 + 1))
              (c' i * (x : ℂ) ^ i.1) x := by
          intro i
          have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
          have hp := (hof.pow (i.1 + 1)).const_mul (c' i / ((i.1 + 1 : ℕ) : ℂ))
          convert hp using 1
          have hne : (((i.1 + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.1
          simp only [Nat.add_sub_cancel, mul_one]
          field_simp [hne]
        simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
      rw [hc' x]
      simpa [P] using hsum.const_add (h 0)
    have hdiff0 : ∀ x : ℝ, deriv (fun t => h t - P t) x = 0 := by
      intro x
      have h1 := ((hh 0 (Nat.succ_pos k) x).hasDerivAt.sub (hP_deriv x)).deriv
      simpa [iteratedDeriv_zero] using h1
    have hconst : ∀ x : ℝ, h x - P x = h 0 - P 0 := by
      intro x
      have hdiff_h : Differentiable ℝ h := by simpa [iteratedDeriv_zero] using hh 0 (Nat.succ_pos k)
      have hdiff_sub : Differentiable ℝ (fun t => h t - P t) :=
        hdiff_h.sub (fun t => (hP_deriv t).differentiableAt)
      exact is_const_of_deriv_eq_zero hdiff_sub hdiff0 x 0
    have hP0 : P 0 = h 0 := by simp [P]
    refine ⟨Fin.cons (h 0) (fun i => c' i / ((i.1 + 1 : ℕ) : ℂ)), fun x => ?_⟩
    have hx := hconst x
    rw [hP0, sub_self, sub_eq_zero] at hx
    rw [hx, Fin.sum_univ_succ]
    simp [P]

lemma iteratedDeriv_const_mul_c (c : ℂ) (f : ℝ → ℂ) :
    ∀ n : ℕ, iteratedDeriv n (fun x => c * f x) = fun x => c * iteratedDeriv n f x := by
  intro n
  induction n with
  | zero => funext x; simp [iteratedDeriv_zero]
  | succ n ihn =>
    funext x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ihn]
    exact deriv_const_mul_field c

lemma iteratedDeriv_zero_fun_c : ∀ n : ℕ, iteratedDeriv n (0 : ℝ → ℂ) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ihn =>
    funext x; rw [iteratedDeriv_succ, ihn]; simp

lemma differentiable_iteratedDeriv_ofReal_pow :
    ∀ (j ℓ : ℕ), Differentiable ℝ (iteratedDeriv j (fun x : ℝ => (x : ℂ) ^ ℓ)) := by
  intro j
  induction j with
  | zero =>
    intro ℓ x
    have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [iteratedDeriv_zero] using (hof.pow ℓ).differentiableAt
  | succ j ihj =>
    intro ℓ
    rw [iteratedDeriv_succ']
    cases ℓ with
    | zero =>
      have h0 : (fun x : ℝ => (x : ℂ) ^ 0) = fun _ : ℝ => (1 : ℂ) := by funext x; exact pow_zero _
      have hc : deriv (fun _ : ℝ => (1 : ℂ)) = (0 : ℝ → ℂ) := by funext y; exact deriv_const y (1 : ℂ)
      rw [h0, hc, iteratedDeriv_zero_fun_c]
      exact differentiable_const (0 : ℂ)
    | succ ℓ' =>
      have hderiv : deriv (fun t : ℝ => (t : ℂ) ^ (ℓ' + 1)) =
          fun t : ℝ => ((ℓ' + 1 : ℕ) : ℂ) * (t : ℂ) ^ ℓ' := by
        funext t
        have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa using (hof.pow (ℓ' + 1)).deriv
      rw [hderiv, iteratedDeriv_const_mul_c]
      exact (ihj ℓ').const_mul (((ℓ' + 1 : ℕ) : ℂ))

-- Linear independence of exponential-polynomials {x^ℓ e^{lam x}} over ℂ!
lemma shiftDerivOp_expPolyFunc_pow_zero (lam : ℂ) (ℓ : ℕ) :
    (shiftDerivOp lam)^[ℓ + 1] (expPolyFunc lam ℓ) = 0 := by
  have hdiff : ∀ j < ℓ + 1, Differentiable ℝ (iteratedDeriv j (fun x : ℝ => (x : ℂ) ^ ℓ)) :=
    fun j _ => differentiable_iteratedDeriv_ofReal_pow j ℓ
  have h1 := iter_shiftDerivOp_mul_exp lam (ℓ + 1) (fun x : ℝ => (x : ℂ) ^ ℓ) hdiff
  change (shiftDerivOp lam)^[ℓ + 1] (fun x : ℝ => (x : ℂ) ^ ℓ * Complex.exp (lam * (x : ℂ))) = 0
  rw [h1]
  have hpoly0 : ∀ (m d : ℕ), d < m → iteratedDeriv m (fun x : ℝ => (x : ℂ) ^ d) = 0 := by
    intro m
    induction m with
    | zero => intro d hd; omega
    | succ m ihm =>
      intro d hd
      funext x
      rw [iteratedDeriv_succ']
      cases d with
      | zero =>
        have hc : deriv (fun _ : ℝ => (1 : ℂ)) = 0 := by funext y; simp
        simp only [pow_zero, hc, iteratedDeriv_zero_fun_c, Pi.zero_apply]
      | succ d' =>
        have hderiv : deriv (fun t : ℝ => (t : ℂ) ^ (d' + 1)) =
            fun t : ℝ => ((d' + 1 : ℕ) : ℂ) * (t : ℂ) ^ d' := by
          funext t
          have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
          simpa using (hof.pow (d' + 1)).deriv
        rw [hderiv, iteratedDeriv_const_mul_c, ihm d' (by omega)]
        simp
  funext x
  rw [hpoly0 (ℓ + 1) ℓ (Nat.lt_succ_self ℓ)]
  simp

lemma shiftDerivOp_expPolyFunc_pow_exact (lam : ℂ) (ℓ : ℕ) :
    (shiftDerivOp lam)^[ℓ] (expPolyFunc lam ℓ) =
      fun x : ℝ => (Nat.factorial ℓ : ℂ) * Complex.exp (lam * (x : ℂ)) := by
  have hdiff : ∀ j < ℓ, Differentiable ℝ (iteratedDeriv j (fun x : ℝ => (x : ℂ) ^ ℓ)) :=
    fun j _ => differentiable_iteratedDeriv_ofReal_pow j ℓ
  have h1 := iter_shiftDerivOp_mul_exp lam ℓ (fun x : ℝ => (x : ℂ) ^ ℓ) hdiff
  change (shiftDerivOp lam)^[ℓ] (fun x : ℝ => (x : ℂ) ^ ℓ * Complex.exp (lam * (x : ℂ))) = _
  rw [h1]
  have hfact : ∀ d : ℕ, iteratedDeriv d (fun x : ℝ => (x : ℂ) ^ d) = fun _ => (Nat.factorial d : ℂ) := by
    intro d
    induction d with
    | zero => funext x; simp [iteratedDeriv_zero]
    | succ d' ihd =>
      funext x
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun t : ℝ => (t : ℂ) ^ (d' + 1)) =
          fun t : ℝ => ((d' + 1 : ℕ) : ℂ) * (t : ℂ) ^ d' := by
        funext t
        have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa using (hof.pow (d' + 1)).deriv
      rw [hderiv, iteratedDeriv_const_mul_c, ihd]
      simp [Nat.factorial_succ]
  funext x; rw [hfact ℓ]

lemma expPolyFunc_linearIndependent_same_lambda (lam : ℂ) (k : ℕ) :
    LinearIndependent ℂ (fun i : Fin k => expPolyFunc lam i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  -- Prove c i = 0 by descending induction on i.1 from k-1 down to 0
  have hdesc : ∀ m : ℕ, (∀ j : Fin k, k - m ≤ j.1 → c j = 0) := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ihm =>
      intro j hj
      by_cases hgt : k - m ≤ j.1
      · exact ihm j hgt
      · have hj_eq : j.1 = k - (m + 1) := by omega
        -- Divide hsum by exp(lam x) to get polynomial ∑_{i ≤ j} c i * x^i = 0 everywhere!
        have hpoly : ∀ x : ℝ, (∑ i : Fin k, c i * (x : ℂ) ^ i.1) = 0 := by
          intro x
          have hx := congrFun hsum x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, expPolyFunc] at hx
          have hfac : (∑ i : Fin k, c i * (x : ℂ) ^ i.1) * Complex.exp (lam * (x : ℂ)) = 0 := by
            rw [Finset.sum_mul]; convert hx using 1; refine Finset.sum_congr rfl (fun i _ => by ring)
          exact (mul_eq_zero.mp hfac).resolve_right (Complex.exp_ne_zero _)
        -- Truncate sum to i ≤ j using ihm, then apply iteratedDeriv j.1!
        let P : Polynomial ℂ := ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ i.1
        have hP_eval : ∀ x : ℝ, P.eval (x : ℂ) = 0 := by
          intro x
          simpa [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X] using hpoly x
        have hP0 : P = 0 := by
          by_contra hPne
          have hinf : Set.Infinite {z : ℂ | P.eval z = 0} := by
            refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
            rintro _ ⟨x, rfl⟩; exact hP_eval x
          exact hinf (Polynomial.finite_setOf_isRoot hPne)
        have hcoeff : P.coeff j.1 = c j := by
          simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [show j.1 ≠ i.1 from fun h => hij (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hP0, Polynomial.coeff_zero] at hcoeff
        exact hcoeff.symm
  intro i
  exact hdesc k i (by omega)

-- Full complex linear independence of {expPolyFunc lam ℓ : lam ∈ Λ, ℓ < mult lam}
lemma expPolyFunc_linearIndependent_family (Λ : Finset ℂ) (mult : ℂ → ℕ) :
    ∀ (c : ℂ → ℕ → ℂ),
      (∀ x : ℝ, ∑ lam ∈ Λ, ∑ ℓ ∈ Finset.range (mult lam), c lam ℓ * expPolyFunc lam ℓ x = 0) →
      ∀ lam ∈ Λ, ∀ ℓ < mult lam, c lam ℓ = 0 := by
  -- Prove by induction on Λ.card using shiftDerivOp!
  intro c hsum
  -- Define C^∞ subspace spanned by all expPolyFunc lam ℓ for lam ∈ Λ, ℓ < mult lam
  let V : Submodule ℂ (ℝ → ℂ) :=
    Submodule.span ℂ {g : ℝ → ℂ | ∃ lam ∈ Λ, ∃ ℓ < mult lam, g = expPolyFunc lam ℓ}
  -- Better: directly use the coprime polynomial annihilator on C^∞(ℝ, ℂ)!
  let Cinf := {g : ℝ → ℂ // ContDiff ℝ ⊤ g}
  -- Even simpler: direct linear operator D_fin on the finite-dimensional span V!
  have hmem_D : ∀ g ∈ V, deriv g ∈ V := by
    intro g hg
    -- Prove by induction on span!
    have hgen : ∀ f ∈ ({g : ℝ → ℂ | ∃ lam ∈ Λ, ∃ ℓ < mult lam, g = expPolyFunc lam ℓ} : Set (ℝ → ℂ)),
        deriv f ∈ V := by
      rintro f ⟨lam, hlam, ℓ, hℓ, rfl⟩
      have hd : deriv (expPolyFunc lam ℓ) =
          lam • expPolyFunc lam ℓ + (if ℓ = 0 then 0 else (ℓ : ℂ) • expPolyFunc lam (ℓ - 1)) := by
        funext x; rw [(hasDerivAt_expPolyFunc lam ℓ x).deriv]; split_ifs <;> simp
      rw [hd]
      refine V.add_mem (V.smul_mem lam (Submodule.subset_span ⟨lam, hlam, ℓ, hℓ, rfl⟩)) ?_
      split_ifs with h0
      · exact V.zero_mem
      · exact V.smul_mem _ (Submodule.subset_span ⟨lam, hlam, ℓ - 1, by omega, rfl⟩)
    -- Every element of V is a finite linear combination of generators (hence differentiable!)
    have hsub : V ≤ Submodule.comap (LinearMap.id : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
        ({ carrier := {g : ℝ → ℂ | Differentiable ℝ g ∧ deriv g ∈ V}
           add_mem' := fun {f₁ f₂} h₁ h₂ => ⟨h₁.1.add h₂.1, by
             have : deriv (f₁ + f₂) = deriv f₁ + deriv f₂ := by
               funext x; exact deriv_add (h₁.1 x) (h₂.1 x)
             rw [this]; exact V.add_mem h₁.2 h₂.2⟩
           zero_mem' := ⟨differentiable_const 0, by simp [V.zero_mem]⟩
           smul_mem' := fun a {f} hf => ⟨hf.1.const_smul a, by
             have : deriv (a • f) = a • deriv f := by
               funext x; exact deriv_const_mul a (hf.1 x)
             rw [this]; exact V.smul_mem a hf.2⟩ } : Submodule ℂ (ℝ → ℂ)) := by
      rw [Submodule.span_le]
      rintro f hf
      rcases hf with ⟨lam, hlam, ℓ, hℓ, rfl⟩
      exact ⟨fun x => (hasDerivAt_expPolyFunc lam ℓ x).differentiableAt, hgen _ ⟨lam, hlam, ℓ, hℓ, rfl⟩⟩
    exact (hsub hg).2
  have hdiff_V : ∀ g ∈ V, Differentiable ℝ g := by
    intro g hg
    have hsub : V ≤ ({ carrier := {g : ℝ → ℂ | Differentiable ℝ g}
                       add_mem' := fun h₁ h₂ => h₁.add h₂
                       zero_mem' := differentiable_const 0
                       smul_mem' := fun a {f} hf => hf.const_smul a } : Submodule ℂ (ℝ → ℂ)) := by
      rw [Submodule.span_le]
      rintro f ⟨lam, _, ℓ, _, rfl⟩ x
      exact (hasDerivAt_expPolyFunc lam ℓ x).differentiableAt
    exact hsub hg
  let D_V : Module.End ℂ V :=
    { toFun := fun ⟨g, hg⟩ => ⟨deriv g, hmem_D g hg⟩
      map_add' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => Subtype.ext (by
        funext x; exact deriv_add (hdiff_V f₁ hf₁ x) (hdiff_V f₂ hf₂ x))
      map_smul' := fun a ⟨f, hf⟩ => Subtype.ext (by
        funext x; exact deriv_const_mul a (hdiff_V f hf x)) }
  have hshift_eq : ∀ (lam : ℂ) (m : ℕ) (g : V),
      (((D_V - lam • (LinearMap.id : Module.End ℂ V)) ^ m) g).1 = (shiftDerivOp lam)^[m] g.1 := by
    intro lam m
    induction m with
    | zero => intro g; rfl
    | succ m ihm =>
      intro g
      rw [pow_succ', Function.iterate_succ_apply']
      change ((D_V - lam • (LinearMap.id : Module.End ℂ V)) (((D_V - lam • (LinearMap.id : Module.End ℂ V)) ^ m) g)).1 = _
      rw [← ihm g]; rfl
  -- Clean Fin-indexed version of vBlock
  let vB (lam : ℂ) (hlam : lam ∈ Λ) : V :=
    ∑ ℓ : Fin (mult lam), c lam ℓ.1 • ⟨expPolyFunc lam ℓ.1, Submodule.subset_span ⟨lam, hlam, ℓ.1, ℓ.2, rfl⟩⟩
  let vFn : ℂ → V := fun lam => if hlam : lam ∈ Λ then vB lam hlam else 0
  have hv_ker : ∀ lam ∈ Λ, ((D_V - lam • (LinearMap.id : Module.End ℂ V)) ^ (mult lam)) (vFn lam) = 0 := by
    intro lam hlam
    simp only [vFn, dif_pos hlam, vB, map_sum, map_smul]
    refine Finset.sum_eq_zero (fun ℓ _ => ?_)
    have h0 : ((D_V - lam • (LinearMap.id : Module.End ℂ V)) ^ (mult lam))
        ⟨expPolyFunc lam ℓ.1, Submodule.subset_span ⟨lam, hlam, ℓ.1, ℓ.2, rfl⟩⟩ = 0 := by
      apply Subtype.ext
      rw [hshift_eq]
      have hzero : ∀ (m j : ℕ), j < m → (shiftDerivOp lam)^[m] (expPolyFunc lam j) = 0 := by
        intro m j hjm
        rw [show m = (m - (j + 1)) + (j + 1) by omega, Function.iterate_add_apply,
          shiftDerivOp_expPolyFunc_pow_zero]
        have h0iter : ∀ n, (shiftDerivOp lam)^[n] (0 : ℝ → ℂ) = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn]; funext x; simp [shiftDerivOp]
        exact h0iter _
      exact hzero (mult lam) ℓ.1 ℓ.2
    rw [h0, smul_zero]
  have hv_sum : ∑ lam ∈ Λ, vFn lam = 0 := by
    apply Subtype.ext
    funext x
    have h1 : (∑ lam ∈ Λ, vFn lam).1 x =
        ∑ lam ∈ Λ, ∑ ℓ ∈ Finset.range (mult lam), c lam ℓ * expPolyFunc lam ℓ x := by
      have hval : ∀ (s : Finset ℂ) (f : ℂ → V), (∑ a ∈ s, f a).1 x = ∑ a ∈ s, (f a).1 x := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Pi.add_apply, ihs]
      rw [hval]
      refine Finset.sum_congr rfl (fun lam hlam => ?_)
      simp only [vFn, dif_pos hlam, vB]
      have hval2 : ∀ (n : ℕ) (f : Fin n → V), (∑ i : Fin n, f i).1 x = ∑ i : Fin n, (f i).1 x := by
        intro n f
        induction n with
        | zero => simp
        | succ n ihn => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Submodule.coe_add, Pi.add_apply, ihn]
      rw [hval2]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun ℓ => c lam ℓ * expPolyFunc lam ℓ x)]
    rw [h1, hsum x]; rfl
  -- By coprime splitting on D_V, every vFn lam = 0!
  have haeval_lin : ∀ (r : ℂ) (k : ℕ),
      Polynomial.aeval D_V ((Polynomial.X - Polynomial.C r) ^ k) = (D_V - r • (LinearMap.id : Module.End ℂ V)) ^ k := by
    intro r k
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rfl
  intro lam hlam ℓ hℓ
  have hvlam0 : vFn lam = 0 := by
    have hsplit : vFn lam = -∑ s ∈ Λ.erase lam, vFn s := by
      rw [← Finset.add_sum_erase Λ vFn hlam] at hv_sum
      exact eq_neg_of_add_eq_zero_left hv_sum
    have hcop := isCoprime_pow_X_sub_C_prod (Finset.notMem_erase lam Λ) mult
    have hf1 : Polynomial.aeval D_V ((Polynomial.X - Polynomial.C lam) ^ (mult lam)) (vFn lam) = 0 := by
      rw [haeval_lin]; exact hv_ker lam hlam
    have hf2 : Polynomial.aeval D_V (∏ s ∈ Λ.erase lam, (Polynomial.X - Polynomial.C s) ^ (mult s)) (vFn lam) = 0 := by
      rw [hsplit, map_neg, map_sum, neg_eq_zero]
      refine Finset.sum_eq_zero (fun s hs => ?_)
      have hfactor : ∏ t ∈ Λ.erase lam, (Polynomial.X - Polynomial.C t) ^ (mult t) =
          (∏ t ∈ (Λ.erase lam).erase s, (Polynomial.X - Polynomial.C t) ^ (mult t)) *
          (Polynomial.X - Polynomial.C s) ^ (mult s) := by
        rw [mul_comm, Finset.mul_prod_erase (Λ.erase lam) (fun t => (Polynomial.X - Polynomial.C t) ^ (mult t)) hs]
      rw [hfactor, map_mul]
      change (Polynomial.aeval D_V _) ((Polynomial.aeval D_V ((Polynomial.X - Polynomial.C s) ^ (mult s))) (vFn s)) = 0
      rw [haeval_lin, hv_ker s (Finset.mem_of_mem_erase hs), map_zero]
    exact ker_aeval_coprime_disjoint D_V hcop hf1 hf2
  -- Extract c lam ℓ = 0 from vB lam hlam = 0 via expPolyFunc_linearIndependent_same_lambda!
  have hsum_same : ∑ i : Fin (mult lam), c lam i.1 • expPolyFunc lam i.1 = 0 := by
    funext x
    have hv0 : (vFn lam).1 x = 0 := by rw [hvlam0]; rfl
    simp only [vFn, dif_pos hlam, vB] at hv0
    have hval2 : ∀ (n : ℕ) (f : Fin n → V), (∑ i : Fin n, f i).1 x = ∑ i : Fin n, (f i).1 x := by
      intro n f
      induction n with
      | zero => simp
      | succ n ihn => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Submodule.coe_add, Pi.add_apply, ihn]
    rw [hval2] at hv0
    simpa [Finset.sum_apply] using hv0
  have hli := (Fintype.linearIndependent_iff.mp (expPolyFunc_linearIndependent_same_lambda lam (mult lam)))
    (fun i => c lam i.1) hsum_same
  exact hli ⟨ℓ, hℓ⟩

-- ============================================================================
-- Part 4: Matrix Exponential Derivative and Riemann-Integral Smoothing (Lemma 4.3)
-- ============================================================================

-- Elementary derivative of r ↦ NormedSpace.exp ℝ (r • X) in any Banach algebra
lemma hasDerivAt_exp_smul_const {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X : 𝔸) (r : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • X)) (X * NormedSpace.exp ℝ (r • X)) r := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  -- Remainder: exp((r+h)•X) - exp(r•X) - h•(X*exp(r•X)) = (exp(h•X) - 1 - h•X) * exp(r•X)
  have hrem : ∀ h : ℝ,
      NormedSpace.exp ℝ ((r + h) • X) - NormedSpace.exp ℝ (r • X) - h • (X * NormedSpace.exp ℝ (r • X)) =
      (NormedSpace.exp ℝ (h • X) - 1 - h • X) * NormedSpace.exp ℝ (r • X) := by
    intro h
    have hcomm : Commute (h • X) (r • X) := (Commute.refl X).smul_left h |>.smul_right r
    rw [add_comm r h, add_smul, NormedSpace.exp_add_of_commute hcomm]
    rw [sub_mul, sub_mul, one_mul, smul_mul_assoc]
  -- Bound ‖exp(h•X) - 1 - h•X‖ ≤ (|h| * ‖X‖)^2 * Real.exp (|h| * ‖X‖) for all h ∈ ℝ
  have hbound : ∀ h : ℝ, ‖NormedSpace.exp ℝ (h • X) - 1 - h • X‖ ≤
      h ^ 2 * ‖X‖ ^ 2 * Real.exp (|h| * ‖X‖) := by
    intro h
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsum : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (h • X) ^ n) :=
      NormedSpace.expSeries_summable' (h • X)
    have hsplit := hsum.sum_add_tsum_nat_add 2
    have h01 : ∑ i ∈ Finset.range 2, ((i.factorial : ℝ)⁻¹ • (h • X) ^ i) = 1 + h • X := by
      simp [Finset.sum_range_succ]
    have heq : (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (h • X) ^ n) - 1 - h • X =
        ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹ • (h • X) ^ (n + 2)) := by
      rw [← hsplit, h01]; abel
    rw [heq]
    have hsum_norm : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * (|h| * ‖X‖) ^ n) * (h ^ 2 * ‖X‖ ^ 2)) := by
      exact ((Real.summable_pow_div_factorial (|h| * ‖X‖)).congr (fun n => by
        rw [div_eq_inv_mul])).mul_right (h ^ 2 * ‖X‖ ^ 2)
    have hterm_le : ∀ n : ℕ, ‖(((n + 2).factorial : ℝ)⁻¹ • (h • X) ^ (n + 2))‖ ≤
        ((n.factorial : ℝ)⁻¹ * (|h| * ‖X‖) ^ n) * (h ^ 2 * ‖X‖ ^ 2) := by
      intro n
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hpow_le : ‖(h • X) ^ (n + 2)‖ ≤ (|h| * ‖X‖) ^ (n + 2) := by
        calc ‖(h • X) ^ (n + 2)‖ ≤ ‖h • X‖ ^ (n + 2) := norm_pow_le' _ (Nat.succ_pos _)
          _ = (|h| * ‖X‖) ^ (n + 2) := by rw [norm_smul, Real.norm_eq_abs]
      have hfac_le : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2)
      have hpow_split : (|h| * ‖X‖) ^ (n + 2) = (|h| * ‖X‖) ^ n * (h ^ 2 * ‖X‖ ^ 2) := by
        rw [pow_add, mul_pow, mul_pow, sq_abs]
      calc ((n + 2).factorial : ℝ)⁻¹ * ‖(h • X) ^ (n + 2)‖
          ≤ (n.factorial : ℝ)⁻¹ * (|h| * ‖X‖) ^ (n + 2) :=
            mul_le_mul hfac_le hpow_le (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ((n.factorial : ℝ)⁻¹ * (|h| * ‖X‖) ^ n) * (h ^ 2 * ‖X‖ ^ 2) := by
            rw [hpow_split]; ring
    have hnorm_summable : Summable (fun n : ℕ => ‖(((n + 2).factorial : ℝ)⁻¹ • (h • X) ^ (n + 2))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_norm
    have htsum_le := norm_tsum_le_tsum_norm hnorm_summable
    have htsum_bound : ∑' n : ℕ, ‖(((n + 2).factorial : ℝ)⁻¹ • (h • X) ^ (n + 2))‖ ≤
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * (|h| * ‖X‖) ^ n) * (h ^ 2 * ‖X‖ ^ 2) :=
      Summable.tsum_le_tsum hterm_le hnorm_summable hsum_norm
    rw [tsum_mul_right] at htsum_bound
    have hexp_eq : ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (|h| * ‖X‖) ^ n = Real.exp (|h| * ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      refine tsum_congr (fun n => by simp [smul_eq_mul])
    rw [hexp_eq] at htsum_bound
    linarith
  -- Conclude IsLittleO from the quadratic bound!
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := ‖X‖ ^ 2 * Real.exp (‖X‖) * ‖NormedSpace.exp ℝ (r • X)‖ + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min 1 (c / C)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc hC_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| ≤ 1 := le_of_lt (lt_of_lt_of_le hh (min_le_left _ _))
  have hh2 : |h| ≤ c / C := le_of_lt (lt_of_lt_of_le hh (min_le_right _ _))
  rw [hrem h]
  have h1 : ‖(NormedSpace.exp ℝ (h • X) - 1 - h • X) * NormedSpace.exp ℝ (r • X)‖ ≤
      ‖NormedSpace.exp ℝ (h • X) - 1 - h • X‖ * ‖NormedSpace.exp ℝ (r • X)‖ := norm_mul_le _ _
  have hexp_le : Real.exp (|h| * ‖X‖) ≤ Real.exp ‖X‖ :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg X])
  have h2 : h ^ 2 * ‖X‖ ^ 2 * Real.exp (|h| * ‖X‖) * ‖NormedSpace.exp ℝ (r • X)‖ ≤
      |h| * (|h| * C) := by
    have hsq : h ^ 2 = |h| * |h| := by rw [← sq, sq_abs]
    rw [hsq]
    have hnn : 0 ≤ ‖X‖ ^ 2 * ‖NormedSpace.exp ℝ (r • X)‖ := by positivity
    have hle1 : ‖X‖ ^ 2 * Real.exp (|h| * ‖X‖) * ‖NormedSpace.exp ℝ (r • X)‖ ≤ C := by
      dsimp [C]; nlinarith
    have hprod_nn : 0 ≤ |h| * |h| := mul_nonneg (abs_nonneg h) (abs_nonneg h)
    nlinarith
  have h3 : |h| * C ≤ c := (le_div_iff₀ hC_pos).mp hh2
  have h4 : |h| * (|h| * C) ≤ c * |h| := by nlinarith [abs_nonneg h]
  rw [Real.norm_eq_abs]
  have hmul_b := mul_le_mul_of_nonneg_right (hbound h) (norm_nonneg (NormedSpace.exp ℝ (r • X)))
  linarith

-- Matrix exponential defined via ContinuousLinearMap ℝ (Fin n → ℝ) (Fin n → ℝ)
def matToCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

lemma matToCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matToCLM (A * B) = matToCLM A * matToCLM B := by
  ext v i
  simp [matToCLM]

lemma matToCLM_one {n : ℕ} : matToCLM (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext v i; simp [matToCLM]

lemma matToCLM_smul {n : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matToCLM (r • A) = r • matToCLM A := by
  ext v i; simp [matToCLM]

def matExp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' (NormedSpace.exp ℝ (matToCLM M)).toLinearMap

lemma matToCLM_matExp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matToCLM (matExp M) = NormedSpace.exp ℝ (matToCLM M) := by
  ext v i
  simp [matToCLM, matExp]

lemma matExp_zero {n : ℕ} : matExp (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  have h0 : matToCLM (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext v k; simp [matToCLM]
  simp [matExp, h0, NormedSpace.exp_zero, Matrix.one_apply]

lemma matExp_add_of_commute {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hcomm : A * B = B * A) :
    matExp (A + B) = matExp A * matExp B := by
  have hc : Commute (matToCLM A) (matToCLM B) := by
    change matToCLM A * matToCLM B = matToCLM B * matToCLM A
    rw [← matToCLM_mul, ← matToCLM_mul, hcomm]
  have hadd : matToCLM (A + B) = matToCLM A + matToCLM B := by
    ext v i; simp [matToCLM]
  have hclm : matToCLM (matExp (A + B)) = matToCLM (matExp A * matExp B) := by
    rw [matToCLM_matExp, hadd, NormedSpace.exp_add_of_commute hc,
      matToCLM_mul, matToCLM_matExp, matToCLM_matExp]
  ext i j
  have h := congrFun (congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L (Pi.single j 1)) hclm) i
  simpa [matToCLM, Matrix.mulVec_single] using h

lemma matExp_smul_row0_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hrow0 : ∀ j, M 0 j = 0) (r : ℝ) :
    matExp (r • M) 0 0 = 1 ∧ ∀ j : Fin n, matExp (r • M) 0 j.succ = 0 := by
  have hpow0 : ∀ k : ℕ, 1 ≤ k → ∀ v : Fin (n + 1) → ℝ, ((matToCLM (r • M)) ^ k) v 0 = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    intro v
    rw [pow_succ']
    change (matToCLM (r • M)) (((matToCLM (r • M)) ^ m) v) 0 = 0
    simp [matToCLM, Matrix.mulVec, dotProduct, hrow0]
  have heval0 : ∀ v : Fin (n + 1) → ℝ, (NormedSpace.exp ℝ (matToCLM (r • M))) v 0 = v 0 := by
    intro v
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (matToCLM (r • M)) ^ k) :=
      NormedSpace.expSeries_summable' _
    let eval0 : ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))).comp
        (ContinuousLinearMap.apply ℝ (Fin (n + 1) → ℝ) v)
    change eval0 (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (matToCLM (r • M)) ^ k) = v 0
    rw [eval0.map_tsum hsum, tsum_eq_single 0]
    · simp [eval0]
    · intro k hk
      simp only [eval0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [hpow0 k (Nat.pos_of_ne_zero hk), mul_zero]
  constructor
  · have h := heval0 (Pi.single 0 1)
    have hmat : matExp (r • M) 0 0 = (NormedSpace.exp ℝ (matToCLM (r • M))) (Pi.single 0 1) 0 := by
      rw [← matToCLM_matExp]; simp [matToCLM, Matrix.mulVec_single]
    rw [hmat, h]; simp
  · intro j
    have h := heval0 (Pi.single j.succ 1)
    have hmat : matExp (r • M) 0 j.succ = (NormedSpace.exp ℝ (matToCLM (r • M))) (Pi.single j.succ 1) 0 := by
      rw [← matToCLM_matExp]; simp [matToCLM, Matrix.mulVec_single]
    rw [hmat, h, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]

-- Standalone ODE uniqueness for matrix exponential: M(0) = 1 and M'(r) = A * M(r) ⇒ M(r) = matExp (r • A)!
lemma eq_matExp_of_hasDerivAt {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hM0 : M 0 = 1) (hMd : ∀ r i j, HasDerivAt (fun t : ℝ => M t i j) ((A * M r) i j) r) :
    ∀ r : ℝ, M r = matExp (r • A) := by
  let F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r => matExp (-r • A) * M r
  have hexp_deriv : ∀ r i j, HasDerivAt (fun t : ℝ => matExp (-t • A) i j) ((-(A * matExp (-r • A))) i j) r := by
    intro r i j
    have hclm := (hasDerivAt_exp_smul_const (matToCLM A) (-r)).scomp r (hasDerivAt_neg r)
    let projIJ : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j 1))
    have hproj := projIJ.hasFDerivAt.comp_hasDerivAt r hclm
    have hfun : (projIJ ∘ (fun t : ℝ => NormedSpace.exp ℝ (t • matToCLM A)) ∘ Neg.neg) =
        fun t => matExp (-t • A) i j := by
      funext t
      simp only [Function.comp_apply]
      have h1 : (-t) • matToCLM A = matToCLM (-t • A) := (matToCLM_smul (-t) A).symm
      rw [h1, ← matToCLM_matExp]
      simp [projIJ, matToCLM, Matrix.mulVec_single]
    rw [hfun] at hproj
    convert hproj using 1
    have h1 : (-r) • matToCLM A = matToCLM (-r • A) := (matToCLM_smul (-r) A).symm
    rw [h1, ← matToCLM_matExp]
    simp only [projIJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, neg_smul, one_smul, ContinuousLinearMap.neg_apply,
      Pi.neg_apply, ← matToCLM_mul]
    simp [matToCLM, Matrix.mulVec_single, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hF_deriv0 : ∀ i j r, HasDerivAt (fun t => F t i j) 0 r := by
    intro i j r
    have heq : (fun t => F t i j) = fun t => ∑ k : Fin n, matExp (-t • A) i k * M t k j := by
      funext t; simp [F, Matrix.mul_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (hexp_deriv r i k).mul (hMd r k j))
    convert hsum using 1
    have hcomm_A : matExp (-r • A) * A = A * matExp (-r • A) := by
      have hc : Commute (NormedSpace.exp ℝ (matToCLM (-r • A))) (matToCLM A) := by
        rw [matToCLM_smul]
        exact ((Commute.refl (matToCLM A)).smul_left (-r)).exp_left ℝ
      have hclm : matToCLM (matExp (-r • A) * A) = matToCLM (A * matExp (-r • A)) := by
        rw [matToCLM_mul, matToCLM_mul, matToCLM_matExp]; exact hc
      ext a b
      have h := congrFun (congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L (Pi.single b 1)) hclm) a
      simpa [matToCLM, Matrix.mulVec_single] using h
    have hcancel : (-(A * matExp (-r • A)) * M r + matExp (-r • A) * (A * M r)) i j = 0 := by
      rw [Matrix.neg_mul, ← hcomm_A, Matrix.mul_assoc, neg_add_cancel]; rfl
    have h2 : ∑ k : Fin n, ((-(A * matExp (-r • A))) i k * M r k j +
        matExp (-r • A) i k * (A * M r) k j) =
        (-(A * matExp (-r • A)) * M r + matExp (-r • A) * (A * M r)) i j := by
      rw [Finset.sum_add_distrib]; rfl
    rw [h2, hcancel]
  have hF_const : ∀ r, F r = 1 := by
    intro r
    ext i j
    have hconst := is_const_of_deriv_eq_zero (fun t => (hF_deriv0 i j t).differentiableAt)
      (fun t => (hF_deriv0 i j t).deriv) r 0
    have hF0 : F 0 = 1 := by simp [F, hM0, matExp_zero]
    rw [hconst, hF0]
  intro r
  have h1 := hF_const r
  have hmul := congrArg (fun X => matExp (r • A) * X) h1
  dsimp [F] at hmul
  rw [Matrix.mul_one, ← Matrix.mul_assoc, ← matExp_add_of_commute (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm])] at hmul
  rw [show r • A + -r • A = 0 by simp, matExp_zero, Matrix.one_mul] at hmul
  exact hmul

-- Finite-dimensional evaluation isomorphism for any subspace W ⊆ (ℝ → ℝ)
lemma exists_eval_points_injective :
    ∀ (n : ℕ) (W : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ W],
      Module.finrank ℝ W = n →
      ∃ x : Fin n → ℝ, ∀ g : W, (∀ i : Fin n, g.1 (x i) = 0) → g = 0 := by
  intro n
  induction n with
  | zero =>
    intro W _ hdim
    refine ⟨fun i => Fin.elim0 i, fun g _ => ?_⟩
    have hsub : Subsingleton W := Module.finrank_zero_iff.mp hdim
    exact Subsingleton.elim g 0
  | succ m ih =>
    intro W _ hdim
    have hne_bot : W ≠ ⊥ := by
      intro h0
      have hfin0 : Module.finrank ℝ W = 0 := by
        rw [h0]; exact finrank_bot ℝ (ℝ → ℝ)
      omega
    obtain ⟨g₀, hg₀W, hg₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hex_x0 : ∃ x₀ : ℝ, g₀ x₀ ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hg₀_ne (funext hall)
    obtain ⟨x₀, hx₀⟩ := hex_x0
    let ev0 : W →ₗ[ℝ] ℝ :=
      { toFun := fun g => g.1 x₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hev0_surj : Function.Surjective ev0 := by
      intro y
      refine ⟨(y / g₀ x₀) • ⟨g₀, hg₀W⟩, ?_⟩
      change (y / g₀ x₀) * g₀ x₀ = y
      exact div_mul_cancel₀ y hx₀
    let K : Submodule ℝ W := LinearMap.ker ev0
    let U : Submodule ℝ (ℝ → ℝ) := K.map W.subtype
    have hU_equiv : K ≃ₗ[ℝ] U := LinearEquiv.ofInjective (W.subtype.comp K.subtype)
      (W.subtype_injective.comp K.subtype_injective) |>.trans
      (LinearEquiv.ofEq _ _ (by ext f; simp [U, K]))
    have hK_fin : Module.finrank ℝ K = m := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ev0
      have hr1 : Module.finrank ℝ (LinearMap.range ev0) = 1 := by
        rw [LinearMap.range_eq_top.mpr hev0_surj, finrank_top, Module.finrank_self]
      dsimp only [K]; omega
    have hU_fin : Module.finrank ℝ U = m := by rw [← hU_equiv.finrank_eq, hK_fin]
    haveI : Module.Finite ℝ U := Module.Finite.equiv hU_equiv
    obtain ⟨x', hx'⟩ := ih U hU_fin
    refine ⟨Fin.cons x₀ x', fun g hg => ?_⟩
    have hg0 : g.1 x₀ = 0 := by simpa using hg 0
    have hgU : g.1 ∈ U := ⟨g, hg0, rfl⟩
    have hgu0 : (⟨g.1, hgU⟩ : U) = 0 := hx' ⟨g.1, hgU⟩ (fun i => by simpa using hg i.succ)
    exact Subtype.ext (congrArg (fun u : U => u.1) hgu0)

-- Lemma 4.3 Part 1: Every finite-dimensional translation-invariant subspace W ⊂ C(ℝ, ℝ)
-- consists of C^∞ functions, is closed under differentiation D = d/dx, and T_r|_W = exp(r D|_W)!
lemma lemma4_3_part1_smooth_exp {d : ℕ} (W : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ W]
    (hdim : Module.finrank ℝ W = d + 1)
    (hcont : ∀ g ∈ W, Continuous g)
    (htrans : ∀ r : ℝ, ∀ g ∈ W, (fun x => g (x + r)) ∈ W) :
    ∃ (D : Module.End ℝ W) (e : W ≃ₗ[ℝ] (Fin (d + 1) → ℝ))
      (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
      (∀ g : W, ∀ x : ℝ, HasDerivAt g.1 ((D g).1 x) x) ∧
      (∀ g : W, e (D g) = A.mulVec (e g)) ∧
      (∀ r : ℝ, ∀ g : W,
        e ⟨fun x => g.1 (x + r), htrans r g.1 g.2⟩ = (matExp (r • A)).mulVec (e g)) := by
  obtain ⟨x, hx_inj⟩ := exists_eval_points_injective (d + 1) W hdim
  let evLin : W →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun g i => g.1 (x i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective evLin := by
    intro g₁ g₂ h
    have h0 : g₁ - g₂ = 0 := hx_inj (g₁ - g₂) (fun i => by
      have hi : g₁.1 (x i) = g₂.1 (x i) := congrFun h i
      change g₁.1 (x i) - g₂.1 (x i) = 0
      linarith)
    exact sub_eq_zero.mp h0
  have hev_bij : Function.Bijective evLin := by
    have hfin_eq : Module.finrank ℝ W = Module.finrank ℝ (Fin (d + 1) → ℝ) := by
      rw [hdim, Module.finrank_fin_fun]
    exact ⟨hev_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hev_inj⟩
  let e : W ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := LinearEquiv.ofBijective evLin hev_bij
  -- Translation operator Tr r on W and its matrix M r
  let Tr (r : ℝ) : Module.End ℝ W :=
    { toFun := fun g => ⟨fun t => g.1 (t + r), htrans r g.1 g.2⟩
      map_add' := fun _ _ => Subtype.ext (by funext t; rfl)
      map_smul' := fun _ _ => Subtype.ext (by funext t; rfl) }
  let M (r : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toMatrix' (e.toLinearMap.comp ((Tr r).comp e.symm.toLinearMap))
  have hM_mulVec : ∀ r (g : W), (M r).mulVec (e g) = e (Tr r g) := by
    intro r g
    simp [M]
  have hM_zero : M 0 = 1 := by
    ext i j
    have h := congrFun (hM_mulVec 0 (e.symm (Pi.single j 1))) i
    have hTr0 : Tr 0 (e.symm (Pi.single j 1)) = e.symm (Pi.single j 1) := by
      apply Subtype.ext; funext t; simp [Tr]
    rw [e.apply_symm_apply, hTr0, e.apply_symm_apply, Matrix.mulVec_single] at h
    rw [Matrix.one_apply]
    simpa [Pi.single_apply, eq_comm] using h
  have hM_add : ∀ r s : ℝ, M (r + s) = M r * M s := by
    intro r s
    ext i j
    have hTr_add : Tr (r + s) (e.symm (Pi.single j 1)) = Tr r (Tr s (e.symm (Pi.single j 1))) := by
      apply Subtype.ext; funext t; simp [Tr, add_assoc, add_comm r s]
    have h1 := congrFun (hM_mulVec (r + s) (e.symm (Pi.single j 1))) i
    rw [e.apply_symm_apply, hTr_add, ← hM_mulVec r, ← hM_mulVec s,
      e.apply_symm_apply, Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec_single] using h1
  have hM_entry_eq : ∀ r i j, M r i j = (e.symm (Pi.single j 1)).1 (x i + r) := by
    intro r i j
    have h := congrFun (hM_mulVec r (e.symm (Pi.single j 1))) i
    rw [e.apply_symm_apply, Matrix.mulVec_single] at h
    simpa [e, evLin, Tr] using h
  have hM_cont : ∀ i j, Continuous (fun r : ℝ => M r i j) := by
    intro i j
    have heq : (fun r : ℝ => M r i j) = fun r => (e.symm (Pi.single j 1)).1 (x i + r) :=
      funext (fun r => hM_entry_eq r i j)
    rw [heq]
    exact (hcont _ (e.symm (Pi.single j 1)).2).comp (continuous_const.add continuous_id)
  -- Riemann-integral smoothing S δ = (1/δ) ∫_0^δ M(s) ds
  let S (δ : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun i j => δ⁻¹ * ∫ s in (0 : ℝ)..δ, M s i j
  have hS_tendsto : ∀ i j,
      Filter.Tendsto (fun δ : ℝ => S δ i j) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j)) := by
    intro i j
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hc0 := Metric.continuousAt_iff.mp ((hM_cont i j).continuousAt (x := 0)) (ε / 2) (half_pos hε)
    obtain ⟨η, hη_pos, hη⟩ := hc0
    refine ⟨η, hη_pos, fun δ hδ_pos hδ_lt => ?_⟩
    rw [Set.mem_Ioi] at hδ_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_lt
    rw [Real.dist_eq]
    have h1_eq : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j = M 0 i j := by rw [hM_zero]
    rw [h1_eq]
    have hconst_int : ∫ _s in (0 : ℝ)..δ, M 0 i j = δ * M 0 i j := by
      simp [intervalIntegral.integral_const]
    have hsub_eq : S δ i j - M 0 i j = δ⁻¹ * ∫ s in (0 : ℝ)..δ, (M s i j - M 0 i j) := by
      dsimp [S]
      rw [intervalIntegral.integral_sub ((hM_cont i j).intervalIntegrable 0 δ)
        intervalIntegrable_const, hconst_int, mul_sub, inv_mul_cancel_left₀ (ne_of_gt hδ_pos)]
    rw [hsub_eq, abs_mul, abs_inv, abs_of_pos hδ_pos]
    have hbound : |∫ s in (0 : ℝ)..δ, (M s i j - M 0 i j)| ≤ (ε / 2) * |δ - 0| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
      rw [Set.uIoc_of_le (le_of_lt hδ_pos)] at hs
      have hdist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact lt_of_le_of_lt hs.2 hδ_lt
      have hlt := hη hdist
      rw [Real.dist_eq] at hlt
      exact le_of_lt hlt
    rw [sub_zero, abs_of_pos hδ_pos] at hbound
    have hmul : δ⁻¹ * |∫ s in (0 : ℝ)..δ, (M s i j - M 0 i j)| ≤ ε / 2 := by
      calc δ⁻¹ * |∫ s in (0 : ℝ)..δ, (M s i j - M 0 i j)|
          ≤ δ⁻¹ * ((ε / 2) * δ) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hδ_pos))
        _ = ε / 2 := by field_simp [ne_of_gt hδ_pos]
    linarith
  -- det (S δ) → det 1 = 1 as δ → 0⁺, so pick δ > 0 with det (S δ) ≠ 0!
  have hS_det_tendsto : Filter.Tendsto (fun δ : ℝ => (S δ).det) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hmat_tendsto : Filter.Tendsto S (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) :=
      tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => hS_tendsto i j))
    have hdet_cont : Continuous (Matrix.det : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ → ℝ) :=
      continuous_id.matrix_det
    simpa [Matrix.det_one] using (hdet_cont.tendsto 1).comp hmat_tendsto
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ (S δ).det ≠ 0 := by
    have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (S δ).det ≠ 0 :=
      hS_det_tendsto.eventually (isOpen_ne.mem_nhds one_ne_zero)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨U, hU, hU_open, h0U⟩ := eventually_nhds_iff.mp hev
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    refine ⟨ρ / 2, half_pos hρ_pos, hU (ρ / 2) (hball ?_) (half_pos hρ_pos)⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (le_of_lt (half_pos hρ_pos))]
    linarith
  obtain ⟨δ, hδ_pos, hS_det_ne⟩ := hex_δ
  have hS_unit : IsUnit (S δ).det := isUnit_iff_ne_zero.mpr hS_det_ne
  let S_inv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (S δ)⁻¹
  have hS_mul_inv : S δ * S_inv = 1 := Matrix.mul_nonsing_inv (S δ) hS_unit
  -- Core identity: (M r * S δ) i j = δ⁻¹ * ∫ u in r..(r + δ), M u i j
  have hMS_eq : ∀ r i j, (M r * S δ) i j = δ⁻¹ * ∫ u in r..(r + δ), M u i j := by
    intro r i j
    rw [Matrix.mul_apply]
    have h1 : ∑ k : Fin (d + 1), M r i k * S δ k j =
        δ⁻¹ * ∑ k : Fin (d + 1), ∫ s in (0 : ℝ)..δ, M r i k * M s k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [S]
      rw [intervalIntegral.integral_const_mul]
      ring
    rw [h1, ← intervalIntegral.integral_finset_sum (fun k _ =>
      (continuous_const.mul (hM_cont k j)).intervalIntegrable 0 δ)]
    have hsum_add : (fun s => ∑ k : Fin (d + 1), M r i k * M s k j) = fun s => M (r + s) i j := by
      funext s; rw [hM_add r s, Matrix.mul_apply]
    rw [hsum_add]
    have hcomp : ∫ s in (0 : ℝ)..δ, M (r + s) i j = ∫ u in r..(r + δ), M u i j := by
      have h := intervalIntegral.integral_comp_add_left (f := fun u => M u i j) r (a := 0) (b := δ)
      simpa [add_zero] using h
    rw [hcomp]
  -- Hence M r = (fun i j => δ⁻¹ * ∫ u in r..(r + δ), M u i j) * S_inv, which is differentiable in r!
  have hM_diff : ∀ i j, Differentiable ℝ (fun r : ℝ => M r i j) := by
    intro i j r
    have heq : (fun t : ℝ => M t i j) =
        fun t => ∑ k : Fin (d + 1), (δ⁻¹ * ∫ u in t..(t + δ), M u i k) * S_inv k j := by
      funext t
      have h1 : M t = (M t * S δ) * S_inv := by rw [Matrix.mul_assoc, hS_mul_inv, Matrix.mul_one]
      conv_lhs => rw [h1]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun k _ => by rw [hMS_eq t i k])
    rw [heq]
    refine DifferentiableAt.fun_sum (u := Finset.univ) (fun k _ => ?_)
    have hint_eq : (fun t : ℝ => ∫ u in t..(t + δ), M u i k) =
        fun t => (∫ u in (0 : ℝ)..(t + δ), M u i k) - (∫ u in (0 : ℝ)..t, M u i k) := by
      funext t
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hM_cont i k).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
        ((hM_cont i k).intervalIntegrable (μ := MeasureTheory.volume) t (t + δ))
      linarith
    have hd1 : DifferentiableAt ℝ (fun t : ℝ => ∫ u in (0 : ℝ)..(t + δ), M u i k) r := by
      have hftc := intervalIntegral.integral_hasDerivAt_right
        ((hM_cont i k).intervalIntegrable 0 (r + δ))
        ((hM_cont i k).stronglyMeasurableAtFilter _ _) (hM_cont i k).continuousAt
      exact (hftc.comp r ((hasDerivAt_id r).add_const δ)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun t : ℝ => ∫ u in (0 : ℝ)..t, M u i k) r := by
      have hftc := intervalIntegral.integral_hasDerivAt_right
        ((hM_cont i k).intervalIntegrable 0 r)
        ((hM_cont i k).stronglyMeasurableAtFilter _ _) (hM_cont i k).continuousAt
      exact hftc.differentiableAt
    have hd_sub : DifferentiableAt ℝ (fun t : ℝ => ∫ u in t..(t + δ), M u i k) r := by
      rw [hint_eq]; exact hd1.sub hd2
    exact (hd_sub.const_mul δ⁻¹).mul_const (S_inv k j)
  -- Define generator matrix A := M'(0)
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j => deriv (fun t => M t i j) 0
  -- Differentiate M(r + h) = M(r) * M(h) and M(h + r) = M(h) * M(r) at h = 0!
  have hM_deriv_right : ∀ r i j, HasDerivAt (fun t : ℝ => M t i j) ((M r * A) i j) r := by
    intro r i j
    have hcomp : HasDerivAt (fun h : ℝ => M (r + h) i j) ((M r * A) i j) (r - r) := by
      rw [sub_self]
      have heq : (fun h : ℝ => M (r + h) i j) = fun h => ∑ k : Fin (d + 1), M r i k * M h k j := by
        funext h; rw [hM_add r h, Matrix.mul_apply]
      rw [heq, Matrix.mul_apply]
      simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
        ((hM_diff k j 0).hasDerivAt).const_mul (M r i k))
    have hsub : HasDerivAt (fun t : ℝ => t - r) 1 r := by simpa using (hasDerivAt_id r).sub_const r
    have hshift := HasDerivAt.comp (h := fun t : ℝ => t - r) r hcomp hsub
    convert hshift using 1
    · funext t; simp [add_sub_cancel]
    · ring
  have hM_deriv_left : ∀ r i j, HasDerivAt (fun t : ℝ => M t i j) ((A * M r) i j) r := by
    intro r i j
    have hcomp : HasDerivAt (fun h : ℝ => M (h + r) i j) ((A * M r) i j) (r - r) := by
      rw [sub_self]
      have heq : (fun h : ℝ => M (h + r) i j) = fun h => ∑ k : Fin (d + 1), M h i k * M r k j := by
        funext h; rw [hM_add h r, Matrix.mul_apply]
      rw [heq, Matrix.mul_apply]
      simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
        ((hM_diff i k 0).hasDerivAt).mul_const (M r k j))
    have hsub : HasDerivAt (fun t : ℝ => t - r) 1 r := by simpa using (hasDerivAt_id r).sub_const r
    have hshift := HasDerivAt.comp (h := fun t : ℝ => t - r) r hcomp hsub
    convert hshift using 1
    · funext t; simp [sub_add_cancel]
    · ring
  -- Prove M r = matExp (r • A) using standalone ODE uniqueness eq_matExp_of_hasDerivAt!
  have hM_eq_exp : ∀ r : ℝ, M r = matExp (r • A) :=
    eq_matExp_of_hasDerivAt M A hM_zero hM_deriv_left
  -- Define D : End ℝ W via e.symm ∘ A.mulVecLin ∘ e
  let D : Module.End ℝ W := e.symm.toLinearMap.comp ((Matrix.mulVecLin A).comp e.toLinearMap)
  refine ⟨D, e, A, ?_, ?_, ?_⟩
  · -- Prove HasDerivAt g.1 ((D g).1 y) y for EVERY g ∈ W and EVERY y ∈ ℝ!
    intro g y
    -- Key representation: for EVERY t ∈ ℝ, g.1 t = ((M (t - x 0)).mulVec (e g)) 0!
    have hrep : ∀ h : W, ∀ t : ℝ, h.1 t = ((M (t - x 0)).mulVec (e h)) 0 := by
      intro h t
      have h1 := congrFun (hM_mulVec (t - x 0) h) 0
      simpa [e, evLin, Tr, add_sub_cancel] using h1.symm
    have hfun : g.1 = fun t => ∑ k : Fin (d + 1), M (t - x 0) 0 k * e g k := by
      funext t; rw [hrep g t, Matrix.mulVec, dotProduct]
    rw [hfun]
    have hsub0 : HasDerivAt (fun t : ℝ => t - x 0) 1 y := by simpa using (hasDerivAt_id y).sub_const (x 0)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      ((hM_deriv_right (y - x 0) 0 k).comp y hsub0).mul_const (e g k))
    convert hsum using 1
    rw [hrep (D g) y]
    have heD : e (D g) = A.mulVec (e g) := by simp [D]
    rw [heD, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  · intro g; simp [D]
  · intro r g; rw [← hM_eq_exp r]; exact (hM_mulVec r g).symm

-- ============================================================================
-- Part 5: Complete Statement and Proof of Lemma 4.3 (Real Jordan-Block Form (4.1))
-- ============================================================================

-- Real exponential-polynomial basis functions for frequency pair (α, ω) ∈ ℝ × [0, ∞)
def realBlockCos (α ω : ℝ) (ℓ : ℕ) : ℝ → ℝ :=
  fun x => x ^ ℓ * Real.exp (α * x) * Real.cos (ω * x)

def realBlockSin (α ω : ℝ) (ℓ : ℕ) : ℝ → ℝ :=
  fun x => x ^ ℓ * Real.exp (α * x) * Real.sin (ω * x)

-- Real exponential-polynomial block subspace for a finite set of (α, ω) ∈ ℝ × [0, ∞) with multiplicities k
def ExpPolySubspace (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (
    {g : ℝ → ℝ | ∃ p ∈ pairs, p.2 = 0 ∧ ∃ ℓ < mult p, g = realBlockCos p.1 0 ℓ} ∪
    {g : ℝ → ℝ | ∃ p ∈ pairs, 0 < p.2 ∧ ∃ ℓ < mult p,
      g = realBlockCos p.1 p.2 ℓ ∨ g = realBlockSin p.1 p.2 ℓ})

-- Complex-to-real helper: Re and Im of expPolyFunc (α + i ω) ℓ equal realBlockCos and realBlockSin!
lemma expPolyFunc_re_im (α ω : ℝ) (ℓ : ℕ) (x : ℝ) :
    (expPolyFunc (↑α + ↑ω * Complex.I) ℓ x).re = realBlockCos α ω ℓ x ∧
    (expPolyFunc (↑α + ↑ω * Complex.I) ℓ x).im = realBlockSin α ω ℓ x := by
  have hprod : expPolyFunc (↑α + ↑ω * Complex.I) ℓ x =
      ↑(realBlockCos α ω ℓ x) + ↑(realBlockSin α ω ℓ x) * Complex.I := by
    dsimp [expPolyFunc, realBlockCos, realBlockSin]
    have hmul : (↑α + ↑ω * Complex.I) * (x : ℂ) = ↑(α * x) + ↑(ω * x) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_pow,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hprod]; simp

lemma expPolyFunc_conj (lam : ℂ) (ℓ : ℕ) (x : ℝ) :
    starRingEnd ℂ (expPolyFunc lam ℓ x) = expPolyFunc (starRingEnd ℂ lam) ℓ x := by
  dsimp [expPolyFunc]
  rw [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

lemma realBlockCos_eq_expPoly (α ω : ℝ) (ℓ : ℕ) (x : ℝ) :
    ((realBlockCos α ω ℓ x : ℝ) : ℂ) =
    (1 / 2 : ℂ) * (expPolyFunc (↑α + ↑ω * Complex.I) ℓ x + expPolyFunc (↑α - ↑ω * Complex.I) ℓ x) := by
  have h1 := expPolyFunc_re_im α ω ℓ x
  have hconj : starRingEnd ℂ (↑α + ↑ω * Complex.I) = ↑α - ↑ω * Complex.I := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have h2 := expPolyFunc_conj (↑α + ↑ω * Complex.I) ℓ x
  rw [hconj] at h2
  rw [← h2, Complex.add_conj, h1.1]
  push_cast; ring

lemma realBlockSin_eq_expPoly (α ω : ℝ) (ℓ : ℕ) (x : ℝ) :
    ((realBlockSin α ω ℓ x : ℝ) : ℂ) =
    (1 / (2 * Complex.I) : ℂ) * (expPolyFunc (↑α + ↑ω * Complex.I) ℓ x - expPolyFunc (↑α - ↑ω * Complex.I) ℓ x) := by
  have h1 := expPolyFunc_re_im α ω ℓ x
  have hconj : starRingEnd ℂ (↑α + ↑ω * Complex.I) = ↑α - ↑ω * Complex.I := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have h2 := expPolyFunc_conj (↑α + ↑ω * Complex.I) ℓ x
  rw [hconj] at h2
  rw [← h2, Complex.sub_conj, h1.2]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  push_cast; field_simp [hI]

-- Helper: complexification Wc of a finite-dimensional smooth real subspace W and its exact complex block decomposition
def complexifySubspace (W : Submodule ℝ (ℝ → ℝ)) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f : ℝ → ℂ | (fun x => (f x).re) ∈ W ∧ (fun x => (f x).im) ∈ W}
  add_mem' := fun {f₁ f₂} h₁ h₂ => ⟨by simpa using W.add_mem h₁.1 h₂.1,
    by simpa using W.add_mem h₁.2 h₂.2⟩
  zero_mem' := ⟨W.zero_mem, W.zero_mem⟩
  smul_mem' := fun c {f} hf => by
    constructor
    · have hre : (fun x => (c * f x).re) = c.re • (fun x => (f x).re) - c.im • (fun x => (f x).im) := by
        funext x; simp [Complex.mul_re, sub_eq_add_neg]
      simpa [hre] using W.sub_mem (W.smul_mem c.re hf.1) (W.smul_mem c.im hf.2)
    · have him : (fun x => (c * f x).im) = c.re • (fun x => (f x).im) + c.im • (fun x => (f x).re) := by
        funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im]
      simpa [him] using W.add_mem (W.smul_mem c.re hf.2) (W.smul_mem c.im hf.1)

lemma lemma4_3_complex_blocks {d : ℕ} (W : Submodule ℝ (ℝ → ℝ))
    (e : W ≃ₗ[ℝ] (Fin (d + 1) → ℝ))
    (hW_diff : ∀ g ∈ W, Differentiable ℝ g ∧ deriv g ∈ W) :
    ∃ (Λ : Finset ℂ) (k_c : ℂ → ℕ),
      (∀ lam ∈ Λ, 1 ≤ k_c lam) ∧
      (∑ lam ∈ Λ, k_c lam = d + 1) ∧
      (∀ (μ : ℂ) (ℓ : ℕ), expPolyFunc μ ℓ ∈ complexifySubspace W ↔ μ ∈ Λ ∧ ℓ < k_c μ) ∧
      (∀ f ∈ complexifySubspace W, ∃ c : ℂ → ℕ → ℂ,
        f = fun x => ∑ lam ∈ Λ, ∑ ℓ ∈ Finset.range (k_c lam), c lam ℓ * expPolyFunc lam ℓ x) := by
  let Wc := complexifySubspace W
  let e_c : Wc ≃ₗ[ℂ] (Fin (d + 1) → ℂ) :=
    { toFun := fun f i => (e ⟨fun x => (f.1 x).re, f.2.1⟩ i : ℂ) +
        (e ⟨fun x => (f.1 x).im, f.2.2⟩ i : ℂ) * Complex.I
      map_add' := fun f₁ f₂ => by
        funext i
        have hre : (⟨fun x => ((f₁ + f₂).1 x).re, (f₁ + f₂).2.1⟩ : W) =
            ⟨fun x => (f₁.1 x).re, f₁.2.1⟩ + ⟨fun x => (f₂.1 x).re, f₂.2.1⟩ := by
          apply Subtype.ext; funext x; simp
        have him : (⟨fun x => ((f₁ + f₂).1 x).im, (f₁ + f₂).2.2⟩ : W) =
            ⟨fun x => (f₁.1 x).im, f₁.2.2⟩ + ⟨fun x => (f₂.1 x).im, f₂.2.2⟩ := by
          apply Subtype.ext; funext x; simp
        rw [hre, him, map_add, map_add]; simp; ring
      map_smul' := fun c f => by
        funext i
        have hre : (⟨fun x => ((c • f).1 x).re, (c • f).2.1⟩ : W) =
            c.re • ⟨fun x => (f.1 x).re, f.2.1⟩ - c.im • ⟨fun x => (f.1 x).im, f.2.2⟩ := by
          apply Subtype.ext; funext x; simp [Complex.mul_re, sub_eq_add_neg]
        have him : (⟨fun x => ((c • f).1 x).im, (c • f).2.2⟩ : W) =
            c.re • ⟨fun x => (f.1 x).im, f.2.2⟩ + c.im • ⟨fun x => (f.1 x).re, f.2.1⟩ := by
          apply Subtype.ext; funext x
          change (c * f.1 x).im = c.re * (f.1 x).im + c.im * (f.1 x).re
          rw [Complex.mul_im]
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc ((c.re * e ⟨fun x => (f.1 x).re, f.2.1⟩ i - c.im * e ⟨fun x => (f.1 x).im, f.2.2⟩ i : ℝ) : ℂ) +
              ((c.re * e ⟨fun x => (f.1 x).im, f.2.2⟩ i + c.im * e ⟨fun x => (f.1 x).re, f.2.1⟩ i : ℝ) : ℂ) * Complex.I
            = (c.re + c.im * Complex.I) * ((e ⟨fun x => (f.1 x).re, f.2.1⟩ i : ℂ) +
                (e ⟨fun x => (f.1 x).im, f.2.2⟩ i : ℂ) * Complex.I) := by push_cast; ring_nf; simp [Complex.I_sq]; ring
          _ = c * _ := by rw [Complex.re_add_im]
      invFun := fun v => ⟨fun x => ((e.symm (fun i => (v i).re)).1 x : ℂ) +
          ((e.symm (fun i => (v i).im)).1 x : ℂ) * Complex.I,
        ⟨by simp [(e.symm (fun i => (v i).re)).2],
         by simp [(e.symm (fun i => (v i).im)).2]⟩⟩
      left_inv := fun f => by
        apply Subtype.ext; funext x
        dsimp only
        have hre : (fun i => ((e ⟨fun t => (f.1 t).re, f.2.1⟩ i : ℂ) +
            (e ⟨fun t => (f.1 t).im, f.2.2⟩ i : ℂ) * Complex.I).re) = e ⟨fun t => (f.1 t).re, f.2.1⟩ := by
          funext i; simp
        have him : (fun i => ((e ⟨fun t => (f.1 t).re, f.2.1⟩ i : ℂ) +
            (e ⟨fun t => (f.1 t).im, f.2.2⟩ i : ℂ) * Complex.I).im) = e ⟨fun t => (f.1 t).im, f.2.2⟩ := by
          funext i; simp
        rw [hre, him, e.symm_apply_apply, e.symm_apply_apply]
        exact Complex.re_add_im (f.1 x)
      right_inv := fun v => by
        funext i
        dsimp only
        have hre : (⟨fun x => (((e.symm (fun j => (v j).re)).1 x : ℂ) +
            ((e.symm (fun j => (v j).im)).1 x : ℂ) * Complex.I).re,
            by simp [(e.symm (fun j => (v j).re)).2]⟩ : W) =
            e.symm (fun j => (v j).re) := by apply Subtype.ext; funext x; simp
        have him : (⟨fun x => (((e.symm (fun j => (v j).re)).1 x : ℂ) +
            ((e.symm (fun j => (v j).im)).1 x : ℂ) * Complex.I).im,
            by simp [(e.symm (fun j => (v j).im)).2]⟩ : W) =
            e.symm (fun j => (v j).im) := by apply Subtype.ext; funext x; simp
        rw [hre, him, e.apply_symm_apply, e.apply_symm_apply]
        exact Complex.re_add_im (v i) }
  haveI : Module.Finite ℂ Wc := Module.Finite.equiv e_c.symm
  have hWc_dim : Module.finrank ℂ Wc = d + 1 := by
    rw [e_c.finrank_eq, Module.finrank_fin_fun]
  have hWc_hasDeriv : ∀ f : Wc, ∀ x : ℝ,
      HasDerivAt f.1 (((deriv (fun t => (f.1 t).re) x : ℝ) : ℂ) +
        ((deriv (fun t => (f.1 t).im) x : ℝ) : ℂ) * Complex.I) x := by
    intro f x
    have hre_r : HasDerivAt (fun t => (f.1 t).re) (deriv (fun t => (f.1 t).re) x) x :=
      ((hW_diff _ f.2.1).1 x).hasDerivAt
    have him_r : HasDerivAt (fun t => (f.1 t).im) (deriv (fun t => (f.1 t).im) x) x :=
      ((hW_diff _ f.2.2).1 x).hasDerivAt
    have hre : HasDerivAt (fun t => ((f.1 t).re : ℂ)) ((deriv (fun t => (f.1 t).re) x : ℝ) : ℂ) x :=
      hre_r.ofReal_comp
    have him : HasDerivAt (fun t => ((f.1 t).im : ℂ) * Complex.I)
        (((deriv (fun t => (f.1 t).im) x : ℝ) : ℂ) * Complex.I) x :=
      him_r.ofReal_comp.mul_const Complex.I
    have hadd := hre.add him
    convert hadd using 1
    funext t; exact (Complex.re_add_im (f.1 t)).symm
  let D_c : Module.End ℂ Wc :=
    { toFun := fun f => ⟨deriv f.1,
        ⟨by
           have hre : (fun x => (deriv f.1 x).re) = deriv (fun t => (f.1 t).re) := by
             funext x; rw [(hWc_hasDeriv f x).deriv]; simp
           rw [hre]; exact (hW_diff _ f.2.1).2,
         by
           have him : (fun x => (deriv f.1 x).im) = deriv (fun t => (f.1 t).im) := by
             funext x; rw [(hWc_hasDeriv f x).deriv]; simp
           rw [him]; exact (hW_diff _ f.2.2).2⟩⟩
      map_add' := fun f₁ f₂ => Subtype.ext (by
        funext x; exact deriv_add (hWc_hasDeriv f₁ x).differentiableAt (hWc_hasDeriv f₂ x).differentiableAt)
      map_smul' := fun c f => Subtype.ext (by
        funext x; exact deriv_const_mul c (hWc_hasDeriv f x).differentiableAt) }
  have hDc_iter : ∀ (lam : ℂ) (m : ℕ) (f : Wc),
      (((D_c - lam • (LinearMap.id : Module.End ℂ Wc)) ^ m) f).1 = (shiftDerivOp lam)^[m] f.1 := by
    intro lam m
    induction m with
    | zero => intro f; rfl
    | succ m ihm =>
      intro f; rw [pow_succ', Function.iterate_succ_apply']
      change ((D_c - lam • (LinearMap.id : Module.End ℂ Wc))
        (((D_c - lam • (LinearMap.id : Module.End ℂ Wc)) ^ m) f)).1 = _
      rw [← ihm f]; rfl
  obtain ⟨roots, M_mult, _, hdecomp, _⟩ := primary_decomp_finDim_complex D_c
  have hker_form : ∀ (lam : ℂ) (m : ℕ) (f : Wc),
      ((D_c - lam • (LinearMap.id : Module.End ℂ Wc)) ^ m) f = 0 →
      ∃ c : Fin m → ℂ, f.1 = fun x => ∑ ℓ : Fin m, c ℓ * expPolyFunc lam ℓ.1 x := by
    intro lam m f hf
    let h : ℝ → ℂ := fun x => f.1 x * Complex.exp (-lam * (x : ℂ))
    have hf_eq : f.1 = fun x => h x * Complex.exp (lam * (x : ℂ)) := by
      funext x; dsimp [h]; rw [mul_assoc, ← Complex.exp_add]; ring_nf; simp
    have hh_iter_form : ∀ j : ℕ, ∃ g : Wc,
        iteratedDeriv j h = fun x => g.1 x * Complex.exp (-lam * (x : ℂ)) := by
      intro j
      induction j with
      | zero => exact ⟨f, by funext x; simp [iteratedDeriv_zero, h]⟩
      | succ j ihj =>
        obtain ⟨g, hg⟩ := ihj
        refine ⟨(D_c - lam • (LinearMap.id : Module.End ℂ Wc)) g, ?_⟩
        funext x
        rw [iteratedDeriv_succ, hg]
        have hd := ((hWc_hasDeriv g x).mul (hasDerivAt_exp_mul_ofReal (-lam) x)).deriv
        have hdg : deriv g.1 x = (((deriv (fun t => (g.1 t).re) x : ℝ) : ℂ) +
            ((deriv (fun t => (g.1 t).im) x : ℝ) : ℂ) * Complex.I) := (hWc_hasDeriv g x).deriv
        change deriv (g.1 * fun t : ℝ => Complex.exp (-lam * (t : ℂ))) x = _
        rw [hd, ← hdg]
        change _ = (deriv g.1 x - lam * g.1 x) * Complex.exp (-lam * (x : ℂ))
        ring
    have hh_smooth : ∀ j : ℕ, Differentiable ℝ (iteratedDeriv j h) := by
      intro j
      obtain ⟨g, hg⟩ := hh_iter_form j
      rw [hg]
      exact fun x => (hWc_hasDeriv g x).differentiableAt.mul
        (hasDerivAt_exp_mul_ofReal (-lam) x).differentiableAt
    have h0_iter : ∀ x : ℝ, iteratedDeriv m h x = 0 := by
      intro x
      have h1 := congrFun (hDc_iter lam m f) x
      rw [hf] at h1
      change (0 : ℂ) = (shiftDerivOp lam)^[m] f.1 x at h1
      rw [hf_eq, iter_shiftDerivOp_mul_exp lam m h (fun j _ => hh_smooth j)] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right (Complex.exp_ne_zero _)
    obtain ⟨c, hc⟩ := eq_poly_of_iteratedDeriv_eq_zero m h (fun j _ => hh_smooth j) h0_iter
    refine ⟨c, ?_⟩
    funext x
    rw [hf_eq]
    dsimp only
    rw [hc x, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun ℓ _ => by dsimp [expPolyFunc]; ring)
  have hblock_exact : ∀ lam ∈ roots,
      ∃ k : ℕ, k ≤ M_mult lam ∧
        (∀ ℓ < k, expPolyFunc lam ℓ ∈ Wc) ∧
        (∀ f : Wc, ((D_c - lam • (LinearMap.id : Module.End ℂ Wc)) ^ (M_mult lam)) f = 0 →
          ∃ c : Fin k → ℂ, f.1 = fun x => ∑ ℓ : Fin k, c ℓ * expPolyFunc lam ℓ.1 x) := by
    intro lam _
    let M := M_mult lam
    let appear (ℓ : ℕ) : Prop :=
      ∃ f : Wc, ((D_c - lam • (LinearMap.id : Module.End ℂ Wc)) ^ M) f = 0 ∧
        ∃ c : Fin M → ℂ, (f.1 = fun x => ∑ i : Fin M, c i * expPolyFunc lam i.1 x) ∧
          ∃ hℓ : ℓ < M, c ⟨ℓ, hℓ⟩ ≠ 0
    let S_app := (Finset.range M).filter appear
    by_cases hS : S_app.Nonempty
    · let dmax := S_app.max' hS
      have hdmax_mem : dmax ∈ S_app := Finset.max'_mem S_app hS
      have hdmax_lt : dmax < M := Finset.mem_range.mp (Finset.mem_filter.mp hdmax_mem).1
      obtain ⟨f0, hf0_ker, c0, hf0_eq, _, hc0_ne⟩ := (Finset.mem_filter.mp hdmax_mem).2
      have hc_trunc : ∀ (f : Wc) (hf : ((D_c - lam • (LinearMap.id : Module.End ℂ Wc)) ^ M) f = 0) (c : Fin M → ℂ),
          (f.1 = fun x => ∑ i : Fin M, c i * expPolyFunc lam i.1 x) →
          ∀ i : Fin M, dmax < i.1 → c i = 0 := by
        intro f hf c hfeq i hi
        by_contra hne
        have hi_mem : i.1 ∈ S_app :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, ⟨f, hf, c, hfeq, i.2, hne⟩⟩
        have hle := Finset.le_max' S_app i.1 hi_mem
        omega
      have hgen_in_Wc : ∀ ℓ ≤ dmax, expPolyFunc lam ℓ ∈ Wc := by
        intro ℓ
        induction ℓ using Nat.strong_induction_on with
        | h ℓ ihℓ =>
          intro hℓ_le
          let g : Wc := ((D_c - lam • (LinearMap.id : Module.End ℂ Wc)) ^ (dmax - ℓ)) f0
          have hg1 : g.1 = (shiftDerivOp lam)^[dmax - ℓ] f0.1 := hDc_iter lam (dmax - ℓ) f0
          have hiter_exp : ∀ (s i : ℕ),
              (shiftDerivOp lam)^[s] (expPolyFunc lam i) =
              if i < s then 0
              else fun x => ((Nat.descFactorial i s : ℕ) : ℂ) * expPolyFunc lam (i - s) x := by
            intro s
            induction s with
            | zero => intro i; simp [Nat.descFactorial_zero]
            | succ s ihs =>
              intro i
              rw [Function.iterate_succ_apply', ihs i]
              by_cases hlt : i < s
              · rw [if_pos hlt, if_pos (by omega)]
                funext x; simp [shiftDerivOp]
              · rw [if_neg hlt]
                by_cases heq : i = s
                · subst heq
                  rw [if_pos (Nat.lt_succ_self i)]
                  funext x
                  have h0 : i - i = 0 := Nat.sub_self i
                  rw [h0]
                  dsimp [shiftDerivOp, expPolyFunc]
                  have hd := (hasDerivAt_exp_mul_ofReal lam x).const_mul ((Nat.descFactorial i i : ℕ) : ℂ)
                  simp only [pow_zero, one_mul] at hd ⊢
                  rw [hd.deriv]; ring
                · rw [if_neg (by omega : ¬ i < s + 1)]
                  funext x
                  dsimp [shiftDerivOp]
                  have hderiv := (hasDerivAt_expPolyFunc lam (i - s) x).const_mul ((Nat.descFactorial i s : ℕ) : ℂ)
                  rw [hderiv.deriv]
                  have hne0 : i - s ≠ 0 := by omega
                  rw [if_neg hne0]
                  have hsub : i - s - 1 = i - (s + 1) := by omega
                  rw [hsub, Nat.cast_mul]; ring
          have hshift_sum : ∀ (s : ℕ) (c : Fin M → ℂ),
              (shiftDerivOp lam)^[s] (fun x => ∑ i : Fin M, c i * expPolyFunc lam i.1 x) =
              fun x => ∑ i : Fin M, c i * ((shiftDerivOp lam)^[s] (expPolyFunc lam i.1) x) := by
            intro s c
            induction s with
            | zero => rfl
            | succ s ihs =>
              rw [Function.iterate_succ_apply', ihs]
              funext x
              dsimp [shiftDerivOp]
              have hdiff_i : ∀ i : Fin M, DifferentiableAt ℝ (fun t => c i * ((shiftDerivOp lam)^[s] (expPolyFunc lam i.1) t)) x := by
                intro i
                rw [hiter_exp s i.1]
                split_ifs
                · simp only [Pi.zero_apply, mul_zero]; exact differentiableAt_const (0 : ℂ)
                · exact ((hasDerivAt_expPolyFunc lam (i.1 - s) x).differentiableAt.const_mul _).const_mul _
              rw [deriv_fun_sum (fun i _ => hdiff_i i), Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              have hdi : DifferentiableAt ℝ (fun t => (shiftDerivOp lam)^[s] (expPolyFunc lam i.1) t) x := by
                rw [hiter_exp s i.1]; split_ifs
                · simp only [Pi.zero_apply]; exact differentiableAt_const (0 : ℂ)
                · exact (hasDerivAt_expPolyFunc lam (i.1 - s) x).differentiableAt.const_mul _
              rw [deriv_const_mul (c i) hdi, ← Function.iterate_succ_apply (shiftDerivOp lam) s,
                Function.iterate_succ_apply']
              dsimp [shiftDerivOp]; ring
          rw [hf0_eq, hshift_sum] at hg1
          let leadC : ℂ := c0 ⟨dmax, hdmax_lt⟩ * ((Nat.descFactorial dmax (dmax - ℓ) : ℕ) : ℂ)
          have hlead_ne : leadC ≠ 0 := by
            refine mul_ne_zero hc0_ne ?_
            exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : dmax - ℓ ≤ dmax)).ne'
          let lower : ℝ → ℂ := fun x =>
            ∑ i ∈ Finset.univ.filter (fun i : Fin M => dmax - ℓ ≤ i.1 ∧ i.1 < dmax),
              (c0 i * ((Nat.descFactorial i.1 (dmax - ℓ) : ℕ) : ℂ)) * expPolyFunc lam (i.1 - (dmax - ℓ)) x
          have hlower_mem : lower ∈ Wc := by
            have hfun_eq : lower = ∑ i ∈ Finset.univ.filter (fun i : Fin M => dmax - ℓ ≤ i.1 ∧ i.1 < dmax),
                (c0 i * ((Nat.descFactorial i.1 (dmax - ℓ) : ℕ) : ℂ)) • expPolyFunc lam (i.1 - (dmax - ℓ)) := by
              funext x; simp [lower, Finset.sum_apply]
            rw [hfun_eq]
            refine Wc.sum_mem (fun i hi => ?_)
            have hcond := (Finset.mem_filter.mp hi).2
            refine Wc.smul_mem _ (ihℓ (i.1 - (dmax - ℓ)) (by omega) (by omega))
          have hg_eq : g.1 = leadC • expPolyFunc lam ℓ + lower := by
            funext x
            rw [hg1]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lower]
            have hsplit_sum :
                ∑ i : Fin M, c0 i * (shiftDerivOp lam)^[dmax - ℓ] (expPolyFunc lam i.1) x =
                c0 ⟨dmax, hdmax_lt⟩ * (shiftDerivOp lam)^[dmax - ℓ] (expPolyFunc lam dmax) x +
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => dmax - ℓ ≤ i.1 ∧ i.1 < dmax),
                  c0 i * (shiftDerivOp lam)^[dmax - ℓ] (expPolyFunc lam i.1) x := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨dmax, hdmax_lt⟩ : Fin M))]
              congr 1
              symm
              refine Finset.sum_subset (fun i hi => by
                rw [Finset.mem_erase]
                have hcond := (Finset.mem_filter.mp hi).2
                exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
                (fun i hi hnot => ?_)
              have hne : i ≠ ⟨dmax, hdmax_lt⟩ := (Finset.mem_erase.mp hi).1
              have hne_val : i.1 ≠ dmax := fun h => hne (Fin.ext h)
              by_cases hgt : dmax < i.1
              · rw [hc_trunc f0 hf0_ker c0 hf0_eq i hgt, zero_mul]
              · have hlt : i.1 < dmax - ℓ := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
                  by_contra hge; push_neg at hge; exact absurd (hnot hge) (by omega)
                rw [hiter_exp (dmax - ℓ) i.1, if_pos hlt]; simp
            rw [hsplit_sum]
            congr 1
            · rw [hiter_exp (dmax - ℓ) dmax, if_neg (by omega : ¬ dmax < dmax - ℓ)]
              have hsub : dmax - (dmax - ℓ) = ℓ := by omega
              rw [hsub]; dsimp [leadC]; ring
            · refine Finset.sum_congr rfl (fun i hi => ?_)
              have hcond := (Finset.mem_filter.mp hi).2
              rw [hiter_exp (dmax - ℓ) i.1, if_neg (by omega : ¬ i.1 < dmax - ℓ)]
              ring
          have hmem : leadC • expPolyFunc lam ℓ ∈ Wc := by
            have h1 : leadC • expPolyFunc lam ℓ = g.1 - lower := eq_sub_of_add_eq hg_eq.symm
            rw [h1]; exact Wc.sub_mem g.2 hlower_mem
          have h2 : expPolyFunc lam ℓ = leadC⁻¹ • (leadC • expPolyFunc lam ℓ) := by
            rw [smul_smul, inv_mul_cancel₀ hlead_ne, one_smul]
          rw [h2]; exact Wc.smul_mem _ hmem
      refine ⟨dmax + 1, by omega, fun ℓ hℓ => hgen_in_Wc ℓ (by omega), fun f hf => ?_⟩
      obtain ⟨c, hfeq⟩ := hker_form lam M f hf
      refine ⟨fun ℓ => c ⟨ℓ.1, by omega⟩, ?_⟩
      funext x
      rw [hfeq]; dsimp only
      let g_sum : ℕ → ℂ := fun j => if hj : j < M then c ⟨j, hj⟩ * expPolyFunc lam j x else 0
      have hL : ∑ i : Fin M, c i * expPolyFunc lam i.1 x = ∑ j ∈ Finset.range M, g_sum j := by
        rw [← Fin.sum_univ_eq_sum_range g_sum]
        refine Finset.sum_congr rfl (fun i _ => by simp [g_sum, i.2])
      have hR : ∑ ℓ : Fin (dmax + 1), c ⟨ℓ.1, by omega⟩ * expPolyFunc lam ℓ.1 x =
          ∑ j ∈ Finset.range (dmax + 1), g_sum j := by
        rw [← Fin.sum_univ_eq_sum_range g_sum]
        refine Finset.sum_congr rfl (fun ℓ _ => by simp [g_sum, show ℓ.1 < M by omega])
      rw [hL, hR]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : dmax + 1 ≤ M)) (fun j hj hnot => ?_)
      have hjM : j < M := Finset.mem_range.mp hj
      have hjgt : dmax < j := by rw [Finset.mem_range] at hnot; omega
      simp only [g_sum, dif_pos hjM]
      rw [hc_trunc f hf c hfeq ⟨j, hjM⟩ hjgt, zero_mul]
    · refine ⟨0, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun f hf => ?_⟩
      obtain ⟨c, hfeq⟩ := hker_form lam M f hf
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      funext x
      have h0 : ∑ i : Fin M, c i * expPolyFunc lam i.1 x = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hc0 : c i = 0 := by
          by_contra hne
          exact hS ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, ⟨f, hf, c, hfeq, i.2, hne⟩⟩⟩
        rw [hc0, zero_mul]
      simp [hfeq, h0]
  let k_c : ℂ → ℕ := fun lam => if hlam : lam ∈ roots then (hblock_exact lam hlam).choose else 0
  let Λ : Finset ℂ := roots.filter (fun lam => 1 ≤ k_c lam)
  have hk_in_Wc : ∀ lam ∈ Λ, ∀ ℓ < k_c lam, expPolyFunc lam ℓ ∈ Wc := by
    intro lam hlam ℓ hℓ
    have hlamr : lam ∈ roots := (Finset.mem_filter.mp hlam).1
    have hspec := (hblock_exact lam hlamr).choose_spec
    simp only [k_c, dif_pos hlamr] at hℓ
    exact hspec.2.1 ℓ hℓ
  have hWc_span : ∀ f ∈ Wc, ∃ c : ℂ → ℕ → ℂ,
      f = fun x => ∑ lam ∈ Λ, ∑ ℓ ∈ Finset.range (k_c lam), c lam ℓ * expPolyFunc lam ℓ x := by
    intro f hf
    obtain ⟨g_fn, hg_ker, hg_sum⟩ := hdecomp ⟨f, hf⟩
    have hcoeff_each : ∀ lam ∈ roots, ∃ c : Fin (k_c lam) → ℂ,
        (g_fn lam).1 = fun x => ∑ ℓ : Fin (k_c lam), c ℓ * expPolyFunc lam ℓ.1 x := by
      intro lam hlam
      have hspec := (hblock_exact lam hlam).choose_spec
      have hk_eq : k_c lam = (hblock_exact lam hlam).choose := dif_pos hlam
      rw [hk_eq]
      exact hspec.2.2 (g_fn lam) (hg_ker lam hlam)
    let c_fn : ℂ → ℕ → ℂ := fun lam ℓ =>
      if hlam : lam ∈ roots then
        if hℓ : ℓ < k_c lam then (hcoeff_each lam hlam).choose ⟨ℓ, hℓ⟩ else 0
      else 0
    refine ⟨c_fn, ?_⟩
    funext x
    have hval_sum : ∀ (s : Finset ℂ) (F : ℂ → Wc), (∑ a ∈ s, F a).1 x = ∑ a ∈ s, (F a).1 x := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Pi.add_apply, ihs]
    have hx : f x = (∑ lam ∈ roots, g_fn lam).1 x := congrFun (congrArg Subtype.val hg_sum) x
    rw [hx, hval_sum]
    have hsub : ∑ lam ∈ roots, (g_fn lam).1 x = ∑ lam ∈ Λ, (g_fn lam).1 x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun lam hlam hnot => ?_)
      have hk0 : k_c lam = 0 := by
        simp only [Λ, Finset.mem_filter] at hnot
        have : ¬ 1 ≤ k_c lam := fun h => hnot ⟨hlam, h⟩
        omega
      have h1 := congrFun (hcoeff_each lam hlam).choose_spec x
      rw [h1]
      refine Finset.sum_eq_zero (fun ℓ _ => by exfalso; have := ℓ.2; omega)
    rw [hsub]
    refine Finset.sum_congr rfl (fun lam hlam => ?_)
    have hlamr : lam ∈ roots := (Finset.mem_filter.mp hlam).1
    have h1 := congrFun (hcoeff_each lam hlamr).choose_spec x
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun ℓ => c_fn lam ℓ * expPolyFunc lam ℓ x)]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    simp [c_fn, hlamr, ℓ.2]
  have hsum_k : ∑ lam ∈ Λ, k_c lam = d + 1 := by
    let idx := Λ.sigma (fun lam => Finset.range (k_c lam))
    let basis_fn : idx → Wc := fun p =>
      ⟨expPolyFunc p.1.1 p.1.2, hk_in_Wc p.1.1 (Finset.mem_sigma.mp p.2).1 p.1.2
        (Finset.mem_range.mp (Finset.mem_sigma.mp p.2).2)⟩
    have hli : LinearIndependent ℂ basis_fn := by
      rw [Fintype.linearIndependent_iff]
      intro a hsum
      let c_ext : ℂ → ℕ → ℂ := fun lam ℓ =>
        if h : ⟨lam, ℓ⟩ ∈ idx then a ⟨⟨lam, ℓ⟩, h⟩ else 0
      have h0 : ∀ x : ℝ, ∑ lam ∈ Λ, ∑ ℓ ∈ Finset.range (k_c lam), c_ext lam ℓ * expPolyFunc lam ℓ x = 0 := by
        intro x
        have hx : (∑ p : idx, a p • basis_fn p).1 x = 0 := by rw [hsum]; rfl
        have hval_sum : ∀ {α : Type} (s : Finset α) (F : α → Wc), (∑ u ∈ s, F u).1 x = ∑ u ∈ s, (F u).1 x := by
          intro α s F
          induction s using Finset.induction_on with
          | empty => simp
          | insert u s hu ihs => rw [Finset.sum_insert hu, Finset.sum_insert hu, Submodule.coe_add, Pi.add_apply, ihs]
        rw [hval_sum] at hx
        have hsig : ∑ lam ∈ Λ, ∑ ℓ ∈ Finset.range (k_c lam), c_ext lam ℓ * expPolyFunc lam ℓ x =
            ∑ p ∈ idx, c_ext p.1 p.2 * expPolyFunc p.1 p.2 x :=
          (Finset.sum_sigma Λ (fun lam => Finset.range (k_c lam)) (fun p => c_ext p.1 p.2 * expPolyFunc p.1 p.2 x)).symm
        rw [hsig, ← Finset.sum_attach idx]
        have heq_sum : ∑ p ∈ idx.attach, c_ext p.1.1 p.1.2 * expPolyFunc p.1.1 p.1.2 x =
            ∑ p : idx, (a p • basis_fn p).1 x := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          simp only [c_ext, dif_pos p.2, basis_fn, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [heq_sum, hx]
      have hall := expPolyFunc_linearIndependent_family Λ k_c c_ext h0
      intro p
      rcases p with ⟨⟨lam, ℓ⟩, hp⟩
      have h1 := hall lam (Finset.mem_sigma.mp hp).1 ℓ (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
      simp only [c_ext, dif_pos hp] at h1
      exact h1
    have hspan : Submodule.span ℂ (Set.range basis_fn) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      obtain ⟨c, hfeq⟩ := hWc_span f.1 f.2
      have hf_comb : f = ∑ p : idx, c p.1.1 p.1.2 • basis_fn p := by
        apply Subtype.ext; funext x
        have hval_sum : ∀ {α : Type} (s : Finset α) (F : α → Wc), (∑ u ∈ s, F u).1 x = ∑ u ∈ s, (F u).1 x := by
          intro α s F
          induction s using Finset.induction_on with
          | empty => simp
          | insert u s hu ihs => rw [Finset.sum_insert hu, Finset.sum_insert hu, Submodule.coe_add, Pi.add_apply, ihs]
        rw [hval_sum]
        have hx := congrFun hfeq x
        rw [hx, ← Finset.sum_sigma Λ (fun lam => Finset.range (k_c lam)) (fun p => c p.1 p.2 * expPolyFunc p.1 p.2 x)]
        rw [← Finset.sum_attach idx]
        rfl
      rw [hf_comb]
      exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
    let b : Module.Basis idx ℂ Wc := Module.Basis.mk hli (by rw [hspan])
    have hdim_eq := Module.finrank_eq_card_basis b
    rw [hWc_dim, Fintype.card_coe, Finset.card_sigma] at hdim_eq
    simpa [Finset.card_range] using hdim_eq.symm
  have hmem_exp_iff : ∀ (μ : ℂ) (ℓ : ℕ), expPolyFunc μ ℓ ∈ Wc ↔ μ ∈ Λ ∧ ℓ < k_c μ := by
    intro μ ℓ
    constructor
    · intro hmem
      obtain ⟨c, hceq⟩ := hWc_span _ hmem
      by_contra hnot
      let Λ' := insert μ Λ
      let mult' : ℂ → ℕ := fun lam => if lam = μ then max (k_c μ) (ℓ + 1) else k_c lam
      let c' : ℂ → ℕ → ℂ := fun lam j =>
        (if lam ∈ Λ ∧ j < k_c lam then c lam j else 0) - (if lam = μ ∧ j = ℓ then 1 else 0)
      have h0 : ∀ x : ℝ, ∑ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam), c' lam j * expPolyFunc lam j x = 0 := by
        intro x
        have hsplit : ∑ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam), c' lam j * expPolyFunc lam j x =
            (∑ lam ∈ Λ, ∑ j ∈ Finset.range (k_c lam), c lam j * expPolyFunc lam j x) - expPolyFunc μ ℓ x := by
          have hsub1 : ∀ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam),
              (if lam ∈ Λ ∧ j < k_c lam then c lam j else 0) * expPolyFunc lam j x =
              if lam ∈ Λ then ∑ j ∈ Finset.range (k_c lam), c lam j * expPolyFunc lam j x else 0 := by
            intro lam _
            by_cases hlam : lam ∈ Λ
            · rw [if_pos hlam]
              have hle : k_c lam ≤ mult' lam := by dsimp [mult']; split_ifs with h <;> [subst h; exact le_refl _]; exact le_max_left _ _
              have h1 : ∑ j ∈ Finset.range (mult' lam),
                  (if lam ∈ Λ ∧ j < k_c lam then c lam j else 0) * expPolyFunc lam j x =
                  ∑ j ∈ Finset.range (k_c lam),
                  (if lam ∈ Λ ∧ j < k_c lam then c lam j else 0) * expPolyFunc lam j x := by
                symm
                refine Finset.sum_subset (Finset.range_mono hle) (fun j _ hj => ?_)
                rw [Finset.mem_range] at hj; rw [if_neg (fun h => hj h.2), zero_mul]
              rw [h1]
              refine Finset.sum_congr rfl (fun j hj => by rw [if_pos ⟨hlam, Finset.mem_range.mp hj⟩])
            · rw [if_neg hlam]
              refine Finset.sum_eq_zero (fun j _ => by rw [if_neg (fun h => hlam h.1), zero_mul])
          have hsub2 : ∑ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam),
              (if lam = μ ∧ j = ℓ then (1 : ℂ) else 0) * expPolyFunc lam j x = expPolyFunc μ ℓ x := by
            rw [Finset.sum_eq_single μ]
            · rw [Finset.sum_eq_single ℓ]
              · simp
              · intro j _ hj; simp [hj]
              · intro h; exfalso; apply h; rw [Finset.mem_range]; dsimp [mult']; rw [if_pos rfl]
                exact lt_of_lt_of_le (Nat.lt_succ_self ℓ) (le_max_right _ _)
            · intro lam _ hne; refine Finset.sum_eq_zero (fun j _ => by simp [hne])
            · intro h; exact absurd (Finset.mem_insert_self μ Λ) h
          have hdiff : ∀ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam), c' lam j * expPolyFunc lam j x =
              (∑ j ∈ Finset.range (mult' lam), (if lam ∈ Λ ∧ j < k_c lam then c lam j else 0) * expPolyFunc lam j x) -
              (∑ j ∈ Finset.range (mult' lam), (if lam = μ ∧ j = ℓ then (1 : ℂ) else 0) * expPolyFunc lam j x) := by
            intro lam _; rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun j _ => by dsimp [c']; ring)
          rw [Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib, hsub2]
          congr 1
          rw [Finset.sum_congr rfl hsub1]
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_insert μ Λ)]
        rw [hsplit, ← congrFun hceq x, sub_self]
      have hall := expPolyFunc_linearIndependent_family Λ' mult' c' h0 μ (Finset.mem_insert_self μ Λ) ℓ
        (by dsimp [mult']; rw [if_pos rfl]; exact lt_of_lt_of_le (Nat.lt_succ_self ℓ) (le_max_right _ _))
      dsimp [c'] at hall
      rw [if_neg hnot, if_pos ⟨rfl, rfl⟩, zero_sub, neg_eq_zero] at hall
      exact one_ne_zero hall
    · rintro ⟨hμ, hℓ⟩; exact hk_in_Wc μ hμ ℓ hℓ
  exact ⟨Λ, k_c, fun lam hlam => (Finset.mem_filter.mp hlam).2, hsum_k, hmem_exp_iff, hWc_span⟩

-- Complete Lemma 4.3: Existence, exact form (4.1), uniqueness of (pairs, mult), and converse!
theorem lemma4_3_classification {d : ℕ} (W : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ W]
    (hdim : Module.finrank ℝ W = d + 1)
    (hcont : ∀ g ∈ W, Continuous g)
    (hone : (fun _ : ℝ => (1 : ℝ)) ∈ W)
    (htrans : ∀ r : ℝ, ∀ g ∈ W, (fun x => g (x + r)) ∈ W) :
    (∀ g ∈ W, Differentiable ℝ g ∧ deriv g ∈ W) ∧
    (∃ (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ),
      (∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p) ∧
      ((0, 0) ∈ pairs) ∧
      (∑ p ∈ pairs.filter (fun p => p.2 = 0), mult p +
        2 * ∑ p ∈ pairs.filter (fun p => 0 < p.2), mult p = d + 1) ∧
      W = ExpPolySubspace pairs mult) := by
  obtain ⟨D, e, _, hD_deriv, _, _⟩ := lemma4_3_part1_smooth_exp W hdim hcont htrans
  have hW_diff : ∀ g ∈ W, Differentiable ℝ g ∧ deriv g ∈ W := fun g hg =>
    ⟨fun x => (hD_deriv ⟨g, hg⟩ x).differentiableAt,
     by have : deriv g = (D ⟨g, hg⟩).1 := funext (fun x => (hD_deriv ⟨g, hg⟩ x).deriv)
        rw [this]; exact (D ⟨g, hg⟩).2⟩
  refine ⟨hW_diff, ?_⟩
  let Wc := complexifySubspace W
  obtain ⟨Λ, k_c, hk_pos, hsum_k, hmem_exp_iff, hWc_span⟩ := lemma4_3_complex_blocks W e hW_diff
  have hk_in_Wc : ∀ lam ∈ Λ, ∀ ℓ < k_c lam, expPolyFunc lam ℓ ∈ Wc :=
    fun lam hlam ℓ hℓ => (hmem_exp_iff lam ℓ).mpr ⟨hlam, hℓ⟩
  -- Conjugation symmetry: Wc is closed under pointwise conjugation, so lam ∈ Λ ↔ conj lam ∈ Λ and k_c (conj lam) = k_c lam!
  have hWc_conj : ∀ f ∈ Wc, (fun x => starRingEnd ℂ (f x)) ∈ Wc := by
    intro f hf
    exact ⟨by simpa using hf.1, by
      change (fun x => (starRingEnd ℂ (f x)).im) ∈ W
      have heq : (fun x => (starRingEnd ℂ (f x)).im) = -(fun x => (f x).im) := by funext x; simp
      rw [heq]; exact W.neg_mem hf.2⟩
  have hconj_symm : ∀ lam ∈ Λ, starRingEnd ℂ lam ∈ Λ ∧ k_c (starRingEnd ℂ lam) = k_c lam := by
    have hle : ∀ lam ∈ Λ, starRingEnd ℂ lam ∈ Λ ∧ k_c lam ≤ k_c (starRingEnd ℂ lam) := by
      intro lam hlam
      have hpos : 0 < k_c lam := hk_pos lam hlam
      have hmem_last : expPolyFunc (starRingEnd ℂ lam) (k_c lam - 1) ∈ Wc := by
        have h1 : expPolyFunc (starRingEnd ℂ lam) (k_c lam - 1) =
            fun x => starRingEnd ℂ (expPolyFunc lam (k_c lam - 1) x) := by
          funext x; exact (expPolyFunc_conj lam (k_c lam - 1) x).symm
        rw [h1]; exact hWc_conj _ (hk_in_Wc lam hlam (k_c lam - 1) (by omega))
      obtain ⟨hconj_mem, hlt⟩ := (hmem_exp_iff _ _).mp hmem_last
      exact ⟨hconj_mem, by omega⟩
    intro lam hlam
    obtain ⟨h1, h2⟩ := hle lam hlam
    obtain ⟨_, h3⟩ := hle (starRingEnd ℂ lam) h1
    rw [starRingEnd_self_apply] at h3
    exact ⟨h1, le_antisymm h3 h2⟩
  -- Build the real frequency set pairs := {(lam.re, lam.im) : lam ∈ Λ, 0 ≤ lam.im} and mult (α, ω) := k_c (α + i ω)
  let Λ_pos : Finset ℂ := Λ.filter (fun lam => 0 ≤ lam.im)
  let pairs : Finset (ℝ × ℝ) := Λ_pos.image (fun lam => (lam.re, lam.im))
  let mult : ℝ × ℝ → ℕ := fun p => k_c ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have htoC_inj : Function.Injective (fun lam : ℂ => (lam.re, lam.im)) := by
    intro a b h; apply Complex.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hmem_pairs : ∀ p : ℝ × ℝ, p ∈ pairs ↔ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈ Λ ∧ 0 ≤ p.2 := by
    intro ⟨α, ω⟩
    simp only [pairs, Λ_pos, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨lam, ⟨hlam, him⟩, heq⟩
      have ha : lam.re = α := congrArg Prod.fst heq
      have hw : lam.im = ω := congrArg Prod.snd heq
      rw [← ha, ← hw, Complex.re_add_im]; exact ⟨hlam, him⟩
    · rintro ⟨hmem, hw⟩
      exact ⟨(α : ℂ) + (ω : ℂ) * Complex.I, ⟨hmem, by simpa using hw⟩, by simp⟩
  refine ⟨pairs, mult, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hlam, hw⟩ := (hmem_pairs p).mp hp
    exact ⟨hw, hk_pos _ hlam⟩
  · -- (0, 0) ∈ pairs because 1 = expPolyFunc 0 0 ∈ Wc!
    rw [hmem_pairs]
    refine ⟨?_, le_refl 0⟩
    have h1_mem : expPolyFunc 0 0 ∈ Wc := by
      have heq : expPolyFunc 0 0 = fun _ : ℝ => (1 : ℂ) := by funext x; simp [expPolyFunc]
      rw [heq]
      exact ⟨by simpa using hone, W.zero_mem⟩
    have h0 := (hmem_exp_iff 0 0).mp h1_mem
    simpa using h0.1
  · -- Dimension count: ∑_{ω=0} mult + 2 * ∑_{ω>0} mult = ∑_{lam ∈ Λ} k_c lam = d + 1!
    let Λ_real := Λ.filter (fun lam => lam.im = 0)
    let Λ_up := Λ.filter (fun lam => 0 < lam.im)
    let Λ_dn := Λ.filter (fun lam => lam.im < 0)
    have hsum_real : ∑ p ∈ pairs.filter (fun p => p.2 = 0), mult p = ∑ lam ∈ Λ_real, k_c lam := by
      refine Finset.sum_bij (fun p _ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hlam, _⟩ := (hmem_pairs p).mp hp.1
        exact Finset.mem_filter.mpr ⟨hlam, by simpa using hp.2⟩
      · intro ⟨a1, w1⟩ _ ⟨a2, w2⟩ _ h
        ext
        · have := congrArg Complex.re h; simpa using this
        · have := congrArg Complex.im h; simpa using this
      · intro lam hlam
        rw [Finset.mem_filter] at hlam
        refine ⟨(lam.re, lam.im), Finset.mem_filter.mpr ⟨(hmem_pairs _).mpr
          ⟨by simpa [Complex.re_add_im] using hlam.1, by linarith [hlam.2]⟩, hlam.2⟩, Complex.re_add_im lam⟩
      · intro p _; rfl
    have hsum_up : ∑ p ∈ pairs.filter (fun p => 0 < p.2), mult p = ∑ lam ∈ Λ_up, k_c lam := by
      refine Finset.sum_bij (fun p _ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hlam, _⟩ := (hmem_pairs p).mp hp.1
        exact Finset.mem_filter.mpr ⟨hlam, by simpa using hp.2⟩
      · intro ⟨a1, w1⟩ _ ⟨a2, w2⟩ _ h
        ext
        · have := congrArg Complex.re h; simpa using this
        · have := congrArg Complex.im h; simpa using this
      · intro lam hlam
        rw [Finset.mem_filter] at hlam
        refine ⟨(lam.re, lam.im), Finset.mem_filter.mpr ⟨(hmem_pairs _).mpr
          ⟨by simpa [Complex.re_add_im] using hlam.1, le_of_lt hlam.2⟩, hlam.2⟩, Complex.re_add_im lam⟩
      · intro p _; rfl
    have hsum_dn : ∑ lam ∈ Λ_dn, k_c lam = ∑ lam ∈ Λ_up, k_c lam := by
      refine Finset.sum_bij (fun lam _ => starRingEnd ℂ lam) ?_ ?_ ?_ ?_
      · intro lam hlam
        rw [Finset.mem_filter] at hlam ⊢
        exact ⟨(hconj_symm lam hlam.1).1, by simp; linarith [hlam.2]⟩
      · intro a _ b _ h; exact (starRingEnd ℂ).injective h
      · intro lam hlam
        rw [Finset.mem_filter] at hlam
        exact ⟨starRingEnd ℂ lam, Finset.mem_filter.mpr ⟨(hconj_symm lam hlam.1).1, by simp; linarith [hlam.2]⟩,
          starRingEnd_self_apply lam⟩
      · intro lam hlam; exact (hconj_symm lam (Finset.mem_filter.mp hlam).1).2.symm
    -- Partition Λ = Λ_real ∪ Λ_up ∪ Λ_dn
    have hpart : ∑ lam ∈ Λ, k_c lam = ∑ lam ∈ Λ_real, k_c lam + ∑ lam ∈ Λ_up, k_c lam + ∑ lam ∈ Λ_dn, k_c lam := by
      have hd1 : Disjoint Λ_real Λ_up := by
        rw [Finset.disjoint_left]; intro lam h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; linarith
      have hd2 : Disjoint (Λ_real ∪ Λ_up) Λ_dn := by
        rw [Finset.disjoint_left]; intro lam h1 h2
        rw [Finset.mem_union] at h1
        have c := (Finset.mem_filter.mp h2).2
        rcases h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; linarith)
      have hunion : Λ_real ∪ Λ_up ∪ Λ_dn = Λ := by
        ext lam
        simp only [Finset.mem_union, Λ_real, Λ_up, Λ_dn, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy lam.im 0 with hlt | heq | hgt
          · exact Or.inr ⟨h, hlt⟩
          · exact Or.inl (Or.inl ⟨h, heq⟩)
          · exact Or.inl (Or.inr ⟨h, hgt⟩)
      rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    rw [hsum_real, hsum_up, ← hsum_k, hpart, hsum_dn]; ring
  · -- Equality W = ExpPolySubspace pairs mult!
    apply le_antisymm
    · -- W ≤ ExpPolySubspace pairs mult
      intro g hg
      have hgc : (fun x : ℝ => (g x : ℂ)) ∈ Wc :=
        ⟨by simpa using hg, W.zero_mem⟩
      obtain ⟨c, hceq⟩ := hWc_span _ hgc
      have hg_re : g = fun x =>
          ∑ lam ∈ Λ, ∑ ℓ ∈ Finset.range (k_c lam),
            ((c lam ℓ).re * (expPolyFunc lam ℓ x).re - (c lam ℓ).im * (expPolyFunc lam ℓ x).im) := by
        funext x
        have hx := congrArg Complex.re (congrFun hceq x)
        simpa [Complex.re_sum, Complex.mul_re] using hx
      have hfun_eq : g = ∑ lam ∈ Λ, ∑ ℓ ∈ Finset.range (k_c lam),
          ((c lam ℓ).re • (fun x => (expPolyFunc lam ℓ x).re) -
           (c lam ℓ).im • (fun x => (expPolyFunc lam ℓ x).im)) := by
        funext x; rw [hg_re]; simp [Finset.sum_apply]
      rw [hfun_eq]
      refine Submodule.sum_mem _ (fun lam hlam => Submodule.sum_mem _ (fun ℓ hℓ => ?_))
      have hℓ_lt : ℓ < k_c lam := Finset.mem_range.mp hℓ
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · -- (expPolyFunc lam ℓ).re ∈ ExpPolySubspace pairs mult
        rcases lt_trichotomy lam.im 0 with hlt | heq | hgt
        · let μ := starRingEnd ℂ lam
          have hμ_mem : (μ.re, μ.im) ∈ pairs := (hmem_pairs _).mpr
            ⟨by rw [Complex.re_add_im]; exact (hconj_symm lam hlam).1, by simp [μ]; linarith⟩
          have hμ_pos : 0 < μ.im := by simp [μ]; linarith
          have hμ_lt : ℓ < mult (μ.re, μ.im) := by
            dsimp [mult]; rw [Complex.re_add_im, (hconj_symm lam hlam).2]; exact hℓ_lt
          have hre_eq : (fun x => (expPolyFunc lam ℓ x).re) = realBlockCos μ.re μ.im ℓ := by
            funext x
            have h1 := (expPolyFunc_re_im μ.re μ.im ℓ x).1
            rw [Complex.re_add_im] at h1
            have h2 := congrArg Complex.re (expPolyFunc_conj lam ℓ x)
            simpa [μ] using h2.trans h1
          rw [hre_eq]
          exact Submodule.subset_span (Or.inr ⟨(μ.re, μ.im), hμ_mem, hμ_pos, ℓ, hμ_lt, Or.inl rfl⟩)
        · have hp_mem : (lam.re, 0) ∈ pairs := (hmem_pairs _).mpr
            ⟨by have hlam_eq : (lam.re : ℂ) + (0 : ℝ) * Complex.I = lam := Complex.ext (by simp) (by simp [heq])
                rw [hlam_eq]; exact hlam, le_refl 0⟩
          have hp_lt : ℓ < mult (lam.re, 0) := by
            dsimp [mult]; simp [show (lam.re : ℂ) = lam from Complex.ext rfl (by simp [heq])]; exact hℓ_lt
          have hre_eq : (fun x => (expPolyFunc lam ℓ x).re) = realBlockCos lam.re 0 ℓ := by
            funext x
            have h1 := (expPolyFunc_re_im lam.re 0 ℓ x).1
            have hlam : (lam.re : ℂ) + (0 : ℝ) * Complex.I = lam := Complex.ext (by simp) (by simp [heq])
            rwa [hlam] at h1
          rw [hre_eq]
          exact Submodule.subset_span (Or.inl ⟨(lam.re, 0), hp_mem, rfl, ℓ, hp_lt, rfl⟩)
        · have hp_mem : (lam.re, lam.im) ∈ pairs := (hmem_pairs _).mpr
            ⟨by rw [Complex.re_add_im]; exact hlam, le_of_lt hgt⟩
          have hp_lt : ℓ < mult (lam.re, lam.im) := by
            dsimp [mult]; rw [Complex.re_add_im]; exact hℓ_lt
          have hre_eq : (fun x => (expPolyFunc lam ℓ x).re) = realBlockCos lam.re lam.im ℓ := by
            funext x
            have h1 := (expPolyFunc_re_im lam.re lam.im ℓ x).1
            rwa [Complex.re_add_im] at h1
          rw [hre_eq]
          exact Submodule.subset_span (Or.inr ⟨(lam.re, lam.im), hp_mem, hgt, ℓ, hp_lt, Or.inl rfl⟩)
      · -- (expPolyFunc lam ℓ).im ∈ ExpPolySubspace pairs mult
        rcases lt_trichotomy lam.im 0 with hlt | heq | hgt
        · let μ := starRingEnd ℂ lam
          have hμ_mem : (μ.re, μ.im) ∈ pairs := (hmem_pairs _).mpr
            ⟨by rw [Complex.re_add_im]; exact (hconj_symm lam hlam).1, by simp [μ]; linarith⟩
          have hμ_pos : 0 < μ.im := by simp [μ]; linarith
          have hμ_lt : ℓ < mult (μ.re, μ.im) := by
            dsimp [mult]; rw [Complex.re_add_im, (hconj_symm lam hlam).2]; exact hℓ_lt
          have him_eq : (fun x => (expPolyFunc lam ℓ x).im) = -realBlockSin μ.re μ.im ℓ := by
            funext x
            have h1 := (expPolyFunc_re_im μ.re μ.im ℓ x).2
            rw [Complex.re_add_im] at h1
            have h2 := congrArg Complex.im (expPolyFunc_conj lam ℓ x)
            simp only [Complex.conj_im] at h2
            change (expPolyFunc lam ℓ x).im = -realBlockSin μ.re μ.im ℓ x
            linarith
          rw [him_eq]
          exact Submodule.neg_mem _ (Submodule.subset_span
            (Or.inr ⟨(μ.re, μ.im), hμ_mem, hμ_pos, ℓ, hμ_lt, Or.inr rfl⟩))
        · have him_eq : (fun x => (expPolyFunc lam ℓ x).im) = 0 := by
            funext x
            have h1 := (expPolyFunc_re_im lam.re 0 ℓ x).2
            have hlam : (lam.re : ℂ) + (0 : ℝ) * Complex.I = lam := Complex.ext (by simp) (by simp [heq])
            rw [hlam] at h1
            simp [h1, realBlockSin]
          rw [him_eq]; exact Submodule.zero_mem _
        · have hp_mem : (lam.re, lam.im) ∈ pairs := (hmem_pairs _).mpr
            ⟨by rw [Complex.re_add_im]; exact hlam, le_of_lt hgt⟩
          have hp_lt : ℓ < mult (lam.re, lam.im) := by
            dsimp [mult]; rw [Complex.re_add_im]; exact hℓ_lt
          have him_eq : (fun x => (expPolyFunc lam ℓ x).im) = realBlockSin lam.re lam.im ℓ := by
            funext x
            have h1 := (expPolyFunc_re_im lam.re lam.im ℓ x).2
            rwa [Complex.re_add_im] at h1
          rw [him_eq]
          exact Submodule.subset_span (Or.inr ⟨(lam.re, lam.im), hp_mem, hgt, ℓ, hp_lt, Or.inr rfl⟩)
    · -- ExpPolySubspace pairs mult ≤ W
      rw [ExpPolySubspace, Submodule.span_le]
      rintro g (⟨⟨α, ω⟩, hp, hω, ℓ, hℓ, rfl⟩ | ⟨⟨α, ω⟩, hp, _, ℓ, hℓ, rfl | rfl⟩)
      · obtain ⟨hlam, _⟩ := (hmem_pairs (α, ω)).mp hp
        have hmem := hk_in_Wc ((α : ℂ) + (ω : ℂ) * Complex.I) hlam ℓ hℓ
        have heq : realBlockCos α 0 ℓ = fun x => (expPolyFunc ((α : ℂ) + (ω : ℂ) * Complex.I) ℓ x).re := by
          funext x; subst hω; exact (expPolyFunc_re_im α 0 ℓ x).1.symm
        rw [heq]; exact hmem.1
      · obtain ⟨hlam, _⟩ := (hmem_pairs (α, ω)).mp hp
        have hmem := hk_in_Wc ((α : ℂ) + (ω : ℂ) * Complex.I) hlam ℓ hℓ
        have heq : realBlockCos α ω ℓ = fun x => (expPolyFunc ((α : ℂ) + (ω : ℂ) * Complex.I) ℓ x).re := by
          funext x; exact (expPolyFunc_re_im α ω ℓ x).1.symm
        rw [heq]; exact hmem.1
      · obtain ⟨hlam, _⟩ := (hmem_pairs (α, ω)).mp hp
        have hmem := hk_in_Wc ((α : ℂ) + (ω : ℂ) * Complex.I) hlam ℓ hℓ
        have heq : realBlockSin α ω ℓ = fun x => (expPolyFunc ((α : ℂ) + (ω : ℂ) * Complex.I) ℓ x).im := by
          funext x; exact (expPolyFunc_re_im α ω ℓ x).2.symm
        rw [heq]; exact hmem.2

-- Uniqueness of the Jordan-block parameters (pairs, mult) in Lemma 4.3!
theorem lemma4_3_uniqueness
    (pairs₁ pairs₂ : Finset (ℝ × ℝ)) (mult₁ mult₂ : ℝ × ℝ → ℕ)
    (h1 : ∀ p ∈ pairs₁, 0 ≤ p.2 ∧ 1 ≤ mult₁ p)
    (h2 : ∀ p ∈ pairs₂, 0 ≤ p.2 ∧ 1 ≤ mult₂ p)
    (heq : ExpPolySubspace pairs₁ mult₁ = ExpPolySubspace pairs₂ mult₂) :
    pairs₁ = pairs₂ ∧ ∀ p ∈ pairs₁, mult₁ p = mult₂ p := by
  -- Map each (pairs, mult) to its complex conjugate-symmetric set Λ(pairs) and check membership of expPolyFunc!
  let lift_mem (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ) (p : ℝ × ℝ) (ℓ : ℕ) : Prop :=
    p ∈ pairs ∧ ℓ < mult p
  -- Helper: realBlockCos α ω ℓ ∈ ExpPolySubspace pairs mult ↔ (α, ω) ∈ pairs ∧ ℓ < mult (α, ω) (for ω ≥ 0)!
  have hmem_iff : ∀ (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
      (_ : ∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p) (α ω : ℝ) (hω : 0 ≤ ω) (ℓ : ℕ),
      realBlockCos α ω ℓ ∈ ExpPolySubspace pairs mult ↔ (α, ω) ∈ pairs ∧ ℓ < mult (α, ω) := by
    intro pairs mult hvalid α ω hω ℓ
    constructor
    · intro hmem
      -- Every element of ExpPolySubspace pairs mult has complexification in the ℂ-span of
      -- {expPolyFunc (a ± i b) j : (a, b) ∈ pairs, j < mult (a, b)}!
      let Λ : Finset ℂ :=
        pairs.image (fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∪
        pairs.image (fun p => (p.1 : ℂ) - (p.2 : ℂ) * Complex.I)
      let m_c : ℂ → ℕ := fun lam => mult (lam.re, |lam.im|)
      have hspan_c : ∀ g ∈ ExpPolySubspace pairs mult,
          ∃ c : ℂ → ℕ → ℂ, ∀ x : ℝ, (g x : ℂ) =
            ∑ lam ∈ Λ, ∑ j ∈ Finset.range (m_c lam), c lam j * expPolyFunc lam j x := by
        intro g hg
        let S_c : Submodule ℝ (ℝ → ℝ) :=
          { carrier := {g | ∃ c : ℂ → ℕ → ℂ, ∀ x : ℝ, (g x : ℂ) =
              ∑ lam ∈ Λ, ∑ j ∈ Finset.range (m_c lam), c lam j * expPolyFunc lam j x}
            add_mem' := fun {f₁ f₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
              ⟨fun lam j => c₁ lam j + c₂ lam j, fun x => by
                simp only [Pi.add_apply, Complex.ofReal_add, h₁ x, h₂ x, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun lam _ => Finset.sum_congr rfl (fun j _ => by ring))⟩
            zero_mem' := ⟨fun _ _ => 0, fun x => by simp⟩
            smul_mem' := fun a {f} ⟨c, h⟩ =>
              ⟨fun lam j => (a : ℂ) * c lam j, fun x => by
                simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, h x, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun lam _ => Finset.sum_congr rfl (fun j _ => by ring))⟩ }
        have hle : ExpPolySubspace pairs mult ≤ S_c := by
          rw [ExpPolySubspace, Submodule.span_le]
          rintro f (⟨⟨a, w⟩, hp, hw0, j, hj, rfl⟩ | ⟨⟨a, w⟩, hp, hwpos, j, hj, rfl | rfl⟩)
          · subst hw0
            refine ⟨fun lam r => if lam = (a : ℂ) ∧ r = j then 1 else 0, fun x => ?_⟩
            have ha_mem : (a : ℂ) ∈ Λ := Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨(a, 0), hp, by simp⟩)
            rw [Finset.sum_eq_single (a : ℂ)]
            · rw [Finset.sum_eq_single j]
              · simp [realBlockCos, expPolyFunc]
              · intro r _ hr; simp [hr]
              · intro hnot; exfalso; apply hnot
                rw [Finset.mem_range]; dsimp [m_c]; simpa using hj
            · intro lam _ hne; refine Finset.sum_eq_zero (fun r _ => by simp [hne])
            · intro hnot; exact absurd ha_mem hnot
          · let lamp : ℂ := (a : ℂ) + (w : ℂ) * Complex.I
            let lamm : ℂ := (a : ℂ) - (w : ℂ) * Complex.I
            have hne_pm : lamp ≠ lamm := by
              intro h; have := congrArg Complex.im h; simp [lamp, lamm] at this; linarith
            have hp_mem : lamp ∈ Λ := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, w), hp, rfl⟩)
            have hm_mem : lamm ∈ Λ := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, w), hp, rfl⟩)
            have hmc_p : m_c lamp = mult (a, w) := by
              dsimp [m_c, lamp]; simp [abs_of_pos hwpos]
            have hmc_m : m_c lamm = mult (a, w) := by
              dsimp [m_c, lamm]; simp [abs_of_pos hwpos]
            refine ⟨fun lam r => if (lam = lamp ∨ lam = lamm) ∧ r = j then (1 / 2 : ℂ) else 0, fun x => ?_⟩
            rw [realBlockCos_eq_expPoly a w j x]
            have hsub : ∑ lam ∈ Λ, ∑ r ∈ Finset.range (m_c lam),
                (if (lam = lamp ∨ lam = lamm) ∧ r = j then (1 / 2 : ℂ) else 0) * expPolyFunc lam r x =
                ∑ lam ∈ ({lamp, lamm} : Finset ℂ), ∑ r ∈ Finset.range (m_c lam),
                (if (lam = lamp ∨ lam = lamm) ∧ r = j then (1 / 2 : ℂ) else 0) * expPolyFunc lam r x := by
              symm
              refine Finset.sum_subset (Finset.insert_subset hp_mem (Finset.singleton_subset_iff.mpr hm_mem))
                (fun lam _ hnot => ?_)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              refine Finset.sum_eq_zero (fun r _ => by simp [hnot.1, hnot.2])
            rw [hsub, Finset.sum_pair hne_pm]
            rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_range.mpr (by rw [hmc_p]; exact hj)) h)]
            rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_range.mpr (by rw [hmc_m]; exact hj)) h)]
            simp [lamp, lamm]; ring
          · let lamp : ℂ := (a : ℂ) + (w : ℂ) * Complex.I
            let lamm : ℂ := (a : ℂ) - (w : ℂ) * Complex.I
            have hne_pm : lamp ≠ lamm := by
              intro h; have := congrArg Complex.im h; simp [lamp, lamm] at this; linarith
            have hp_mem : lamp ∈ Λ := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a, w), hp, rfl⟩)
            have hm_mem : lamm ∈ Λ := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, w), hp, rfl⟩)
            have hmc_p : m_c lamp = mult (a, w) := by dsimp [m_c, lamp]; simp [abs_of_pos hwpos]
            have hmc_m : m_c lamm = mult (a, w) := by dsimp [m_c, lamm]; simp [abs_of_pos hwpos]
            refine ⟨fun lam r => if lam = lamp ∧ r = j then (1 / (2 * Complex.I) : ℂ)
              else if lam = lamm ∧ r = j then -(1 / (2 * Complex.I) : ℂ) else 0, fun x => ?_⟩
            rw [realBlockSin_eq_expPoly a w j x]
            have hsub : ∑ lam ∈ Λ, ∑ r ∈ Finset.range (m_c lam),
                (if lam = lamp ∧ r = j then (1 / (2 * Complex.I) : ℂ)
                  else if lam = lamm ∧ r = j then -(1 / (2 * Complex.I) : ℂ) else 0) * expPolyFunc lam r x =
                ∑ lam ∈ ({lamp, lamm} : Finset ℂ), ∑ r ∈ Finset.range (m_c lam),
                (if lam = lamp ∧ r = j then (1 / (2 * Complex.I) : ℂ)
                  else if lam = lamm ∧ r = j then -(1 / (2 * Complex.I) : ℂ) else 0) * expPolyFunc lam r x := by
              symm
              refine Finset.sum_subset (Finset.insert_subset hp_mem (Finset.singleton_subset_iff.mpr hm_mem))
                (fun lam _ hnot => ?_)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              refine Finset.sum_eq_zero (fun r _ => by simp [hnot.1, hnot.2])
            rw [hsub, Finset.sum_pair hne_pm]
            rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_range.mpr (by rw [hmc_p]; exact hj)) h)]
            rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_range.mpr (by rw [hmc_m]; exact hj)) h)]
            simp [lamp, lamm, hne_pm.symm]; ring
        exact hle hg
      obtain ⟨c, hceq⟩ := hspan_c _ hmem
      -- Compare coefficient of expPolyFunc (α + i ω) ℓ using expPolyFunc_linearIndependent_family!
      let μp : ℂ := (α : ℂ) + (ω : ℂ) * Complex.I
      let μm : ℂ := (α : ℂ) - (ω : ℂ) * Complex.I
      by_contra hnot
      have hnot_c : ¬ (μp ∈ Λ ∧ ℓ < m_c μp) := by
        rintro ⟨hμΛ, hℓm⟩
        apply hnot
        have hp_in : (α, ω) ∈ pairs := by
          simp only [Λ, Finset.mem_union, Finset.mem_image] at hμΛ
          rcases hμΛ with ⟨⟨a, w⟩, hp, h⟩ | ⟨⟨a, w⟩, hp, h⟩
          · have ha : a = α := by have := congrArg Complex.re h; simpa [μp] using this
            have hw : w = ω := by have := congrArg Complex.im h; simpa [μp] using this
            rwa [← ha, ← hw]
          · have ha : a = α := by have := congrArg Complex.re h; simpa [μp] using this
            have hw : -w = ω := by have := congrArg Complex.im h; simpa [μp] using this
            have hw0 : w = 0 := by linarith [(hvalid (a, w) hp).1]
            have hω0 : ω = 0 := by linarith
            rwa [← ha, hω0, ← hw0]
        have hℓ_lt : ℓ < mult (α, ω) := by
          dsimp [m_c, μp] at hℓm; simpa [abs_of_nonneg hω] using hℓm
        exact ⟨hp_in, hℓ_lt⟩
      let Λ' := insert μp (insert μm Λ)
      let mult' : ℂ → ℕ := fun lam => max (m_c lam) (ℓ + 1)
      let d_fn : ℂ → ℕ → ℂ := fun lam j =>
        (if lam ∈ Λ ∧ j < m_c lam then c lam j else 0) -
        (if lam = μp ∧ j = ℓ then (1 / 2 : ℂ) else 0) -
        (if lam = μm ∧ j = ℓ then (1 / 2 : ℂ) else 0)
      have h0 : ∀ x : ℝ, ∑ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam), d_fn lam j * expPolyFunc lam j x = 0 := by
        intro x
        have hdiff : ∑ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam), d_fn lam j * expPolyFunc lam j x =
            (∑ lam ∈ Λ, ∑ j ∈ Finset.range (m_c lam), c lam j * expPolyFunc lam j x) -
            (1 / 2 : ℂ) * expPolyFunc μp ℓ x - (1 / 2 : ℂ) * expPolyFunc μm ℓ x := by
          have h1 : ∀ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam), d_fn lam j * expPolyFunc lam j x =
              (∑ j ∈ Finset.range (mult' lam), (if lam ∈ Λ ∧ j < m_c lam then c lam j else 0) * expPolyFunc lam j x) -
              (∑ j ∈ Finset.range (mult' lam), (if lam = μp ∧ j = ℓ then (1 / 2 : ℂ) else 0) * expPolyFunc lam j x) -
              (∑ j ∈ Finset.range (mult' lam), (if lam = μm ∧ j = ℓ then (1 / 2 : ℂ) else 0) * expPolyFunc lam j x) := by
            intro lam _; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun j _ => by dsimp [d_fn]; ring)
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          have hA : ∑ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam),
              (if lam ∈ Λ ∧ j < m_c lam then c lam j else 0) * expPolyFunc lam j x =
              ∑ lam ∈ Λ, ∑ j ∈ Finset.range (m_c lam), c lam j * expPolyFunc lam j x := by
            have hsubΛ : Λ ⊆ Λ' := fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
            rw [← Finset.sum_subset hsubΛ (fun lam _ hlam => Finset.sum_eq_zero (fun j _ => by simp [hlam]))]
            refine Finset.sum_congr rfl (fun lam hlam => ?_)
            have hle : m_c lam ≤ mult' lam := le_max_left _ _
            rw [← Finset.sum_subset (Finset.range_mono hle) (fun j _ hj => by
              rw [Finset.mem_range] at hj; rw [if_neg (fun h => hj h.2), zero_mul])]
            exact Finset.sum_congr rfl (fun j hj => by rw [if_pos ⟨hlam, Finset.mem_range.mp hj⟩])
          have hB : ∑ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam),
              (if lam = μp ∧ j = ℓ then (1 / 2 : ℂ) else 0) * expPolyFunc lam j x =
              (1 / 2 : ℂ) * expPolyFunc μp ℓ x := by
            rw [Finset.sum_eq_single μp (fun lam _ hne => Finset.sum_eq_zero (fun j _ => by simp [hne]))
              (fun h => absurd (Finset.mem_insert_self _ _) h)]
            rw [Finset.sum_eq_single ℓ (fun j _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self ℓ) (le_max_right _ _))) h)]
            simp
          have hC : ∑ lam ∈ Λ', ∑ j ∈ Finset.range (mult' lam),
              (if lam = μm ∧ j = ℓ then (1 / 2 : ℂ) else 0) * expPolyFunc lam j x =
              (1 / 2 : ℂ) * expPolyFunc μm ℓ x := by
            rw [Finset.sum_eq_single μm (fun lam _ hne => Finset.sum_eq_zero (fun j _ => by simp [hne]))
              (fun h => absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) h)]
            rw [Finset.sum_eq_single ℓ (fun j _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self ℓ) (le_max_right _ _))) h)]
            simp
          rw [hA, hB, hC]
        rw [hdiff, ← hceq x, realBlockCos_eq_expPoly α ω ℓ x]
        dsimp [μp, μm]; ring
      have hall := expPolyFunc_linearIndependent_family Λ' mult' d_fn h0 μp (Finset.mem_insert_self _ _) ℓ
        (lt_of_lt_of_le (Nat.lt_succ_self ℓ) (le_max_right _ _))
      dsimp [d_fn] at hall
      rw [if_neg hnot_c, if_pos ⟨rfl, rfl⟩] at hall
      by_cases hpm : μp = μm
      · rw [if_pos ⟨hpm, rfl⟩] at hall; norm_num at hall
      · rw [if_neg (fun h => hpm h.1)] at hall; norm_num at hall
    · rintro ⟨hp, hℓ⟩
      rcases eq_or_lt_of_le hω with rfl | hpos
      · exact Submodule.subset_span (Or.inl ⟨(α, 0), hp, rfl, ℓ, hℓ, rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨(α, ω), hp, hpos, ℓ, hℓ, Or.inl rfl⟩)
  constructor
  · ext ⟨α, ω⟩
    constructor
    · intro hp
      obtain ⟨hω, hpos⟩ := h1 (α, ω) hp
      have hmem : realBlockCos α ω 0 ∈ ExpPolySubspace pairs₁ mult₁ :=
        (hmem_iff pairs₁ mult₁ h1 α ω hω 0).mpr ⟨hp, hpos⟩
      rw [heq] at hmem
      exact ((hmem_iff pairs₂ mult₂ h2 α ω hω 0).mp hmem).1
    · intro hp
      obtain ⟨hω, hpos⟩ := h2 (α, ω) hp
      have hmem : realBlockCos α ω 0 ∈ ExpPolySubspace pairs₂ mult₂ :=
        (hmem_iff pairs₂ mult₂ h2 α ω hω 0).mpr ⟨hp, hpos⟩
      rw [← heq] at hmem
      exact ((hmem_iff pairs₁ mult₁ h1 α ω hω 0).mp hmem).1
  · intro ⟨α, ω⟩ hp
    obtain ⟨hω, _⟩ := h1 (α, ω) hp
    have hlt_iff : ∀ ℓ : ℕ, ℓ < mult₁ (α, ω) ↔ ℓ < mult₂ (α, ω) := by
      intro ℓ
      have a := hmem_iff pairs₁ mult₁ h1 α ω hω ℓ
      have b := hmem_iff pairs₂ mult₂ h2 α ω hω ℓ
      rw [heq] at a
      have hp2 : (α, ω) ∈ pairs₂ := by
        have hmem0 := (hmem_iff pairs₁ mult₁ h1 α ω hω 0).mpr ⟨hp, (h1 (α, ω) hp).2⟩
        rw [heq] at hmem0
        exact ((hmem_iff pairs₂ mult₂ h2 α ω hω 0).mp hmem0).1
      exact ⟨fun h => (b.mp (a.mpr ⟨hp, h⟩)).2, fun h => (a.mp (b.mpr ⟨hp2, h⟩)).2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ((hlt_iff (mult₁ (α, ω))).mpr hlt) (lt_irrefl _)
    · exact absurd ((hlt_iff (mult₂ (α, ω))).mp hgt) (lt_irrefl _)

-- Converse of Lemma 4.3: Every ExpPolySubspace pairs mult (containing (0,0) with mult ≥ 1)
-- is finite-dimensional, smooth, contains 1, and is translation-invariant!
lemma expPolySubspace_converse (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (hvalid : ∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p) (h00 : (0, 0) ∈ pairs) :
    (fun _ : ℝ => (1 : ℝ)) ∈ ExpPolySubspace pairs mult ∧
    (∀ g ∈ ExpPolySubspace pairs mult, Continuous g) ∧
    (∀ r : ℝ, ∀ g ∈ ExpPolySubspace pairs mult, (fun x => g (x + r)) ∈ ExpPolySubspace pairs mult) ∧
    Module.Finite ℝ (ExpPolySubspace pairs mult) := by
  have hone : (fun _ : ℝ => (1 : ℝ)) ∈ ExpPolySubspace pairs mult := by
    have h1 : (fun _ : ℝ => (1 : ℝ)) = realBlockCos 0 0 0 := by funext x; simp [realBlockCos]
    rw [h1]
    exact Submodule.subset_span (Or.inl ⟨(0, 0), h00, rfl, 0, (hvalid (0, 0) h00).2, rfl⟩)
  have hcont : ∀ g ∈ ExpPolySubspace pairs mult, Continuous g := by
    intro g hg
    let S_c : Submodule ℝ (ℝ → ℝ) :=
      { carrier := {f | Continuous f}
        add_mem' := fun h1 h2 => h1.add h2
        zero_mem' := continuous_const
        smul_mem' := fun a _ h => continuous_const.mul h }
    have hle : ExpPolySubspace pairs mult ≤ S_c := by
      rw [ExpPolySubspace, Submodule.span_le]
      rintro f (⟨⟨α, ω⟩, _, _, ℓ, _, rfl⟩ | ⟨⟨α, ω⟩, _, _, ℓ, _, rfl | rfl⟩)
      · exact (((continuous_id.pow ℓ).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      · exact (((continuous_id.pow ℓ).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      · exact (((continuous_id.pow ℓ).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    exact hle hg
  have htrans : ∀ r : ℝ, ∀ g ∈ ExpPolySubspace pairs mult,
      (fun x => g (x + r)) ∈ ExpPolySubspace pairs mult := by
    intro r
    let S_t : Submodule ℝ (ℝ → ℝ) :=
      { carrier := {f | (fun x => f (x + r)) ∈ ExpPolySubspace pairs mult}
        add_mem' := fun {f₁ f₂} h1 h2 => by
          change (fun x => (f₁ + f₂) (x + r)) ∈ ExpPolySubspace pairs mult
          exact Submodule.add_mem _ h1 h2
        zero_mem' := by change (fun _ => (0 : ℝ)) ∈ ExpPolySubspace pairs mult; exact Submodule.zero_mem _
        smul_mem' := fun a {f} hf => by
          change (fun x => (a • f) (x + r)) ∈ ExpPolySubspace pairs mult
          exact Submodule.smul_mem _ a hf }
    have hle : ExpPolySubspace pairs mult ≤ S_t := by
      rw [ExpPolySubspace, Submodule.span_le]
      rintro f (⟨⟨α, ω⟩, hp, hω, ℓ, hℓ, rfl⟩ | ⟨⟨α, ω⟩, hp, hω, ℓ, hℓ, rfl | rfl⟩)
      · -- (x + r)^ℓ e^{α(x+r)} = e^{αr} ∑_{j ≤ ℓ} C(ℓ, j) r^{ℓ-j} x^j e^{αx}
        have heq : (fun x => realBlockCos α 0 ℓ (x + r)) =
            ∑ j ∈ Finset.range (ℓ + 1),
              ((Nat.choose ℓ j : ℝ) * r ^ (ℓ - j) * Real.exp (α * r)) • realBlockCos α 0 j := by
          funext x
          simp only [realBlockCos, mul_add, zero_mul, add_zero, Real.cos_zero, mul_one, Real.exp_add,
            add_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        change (fun x => realBlockCos α 0 ℓ (x + r)) ∈ ExpPolySubspace pairs mult
        rw [heq]
        refine Submodule.sum_mem _ (fun j hj => Submodule.smul_mem _ _ ?_)
        have hj_lt : j < mult (α, ω) := by have := Finset.mem_range.mp hj; omega
        exact Submodule.subset_span (Or.inl ⟨(α, ω), hp, hω, j, hj_lt, rfl⟩)
      · -- (x + r)^ℓ e^{α(x+r)} cos(ω(x+r))
        have heq : (fun x => realBlockCos α ω ℓ (x + r)) =
            ∑ j ∈ Finset.range (ℓ + 1),
              (((Nat.choose ℓ j : ℝ) * r ^ (ℓ - j) * Real.exp (α * r) * Real.cos (ω * r)) • realBlockCos α ω j -
               ((Nat.choose ℓ j : ℝ) * r ^ (ℓ - j) * Real.exp (α * r) * Real.sin (ω * r)) • realBlockSin α ω j) := by
          funext x
          simp only [realBlockCos, realBlockSin, mul_add, Real.exp_add, Real.cos_add, add_pow,
            Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        change (fun x => realBlockCos α ω ℓ (x + r)) ∈ ExpPolySubspace pairs mult
        rw [heq]
        refine Submodule.sum_mem _ (fun j hj => Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(α, ω), hp, hω, j, by have := Finset.mem_range.mp hj; omega, Or.inl rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(α, ω), hp, hω, j, by have := Finset.mem_range.mp hj; omega, Or.inr rfl⟩))))
      · -- (x + r)^ℓ e^{α(x+r)} sin(ω(x+r))
        have heq : (fun x => realBlockSin α ω ℓ (x + r)) =
            ∑ j ∈ Finset.range (ℓ + 1),
              (((Nat.choose ℓ j : ℝ) * r ^ (ℓ - j) * Real.exp (α * r) * Real.cos (ω * r)) • realBlockSin α ω j +
               ((Nat.choose ℓ j : ℝ) * r ^ (ℓ - j) * Real.exp (α * r) * Real.sin (ω * r)) • realBlockCos α ω j) := by
          funext x
          simp only [realBlockCos, realBlockSin, mul_add, Real.exp_add, Real.sin_add, add_pow,
            Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        change (fun x => realBlockSin α ω ℓ (x + r)) ∈ ExpPolySubspace pairs mult
        rw [heq]
        refine Submodule.sum_mem _ (fun j hj => Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(α, ω), hp, hω, j, by have := Finset.mem_range.mp hj; omega, Or.inr rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(α, ω), hp, hω, j, by have := Finset.mem_range.mp hj; omega, Or.inl rfl⟩))))
    exact fun g hg => hle hg
  have hfin : Module.Finite ℝ (ExpPolySubspace pairs mult) := by
    -- The generating set is finite!
    let gens : Finset (ℝ → ℝ) :=
      (pairs.sigma (fun p => Finset.range (mult p))).image (fun q => realBlockCos q.1.1 q.1.2 q.2) ∪
      (pairs.sigma (fun p => Finset.range (mult p))).image (fun q => realBlockSin q.1.1 q.1.2 q.2)
    have hsub : ExpPolySubspace pairs mult ≤ Submodule.span ℝ (gens : Set (ℝ → ℝ)) := by
      rw [ExpPolySubspace, Submodule.span_le]
      rintro g (⟨⟨α, ω⟩, hp, hω, ℓ, hℓ, rfl⟩ | ⟨⟨α, ω⟩, hp, _, ℓ, hℓ, rfl | rfl⟩)
      · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ ?_))
        rw [Finset.mem_image]
        exact ⟨⟨(α, ω), ℓ⟩, Finset.mem_sigma.mpr ⟨hp, Finset.mem_range.mpr hℓ⟩, by dsimp at hω; subst hω; rfl⟩
      · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ ?_))
        rw [Finset.mem_image]
        exact ⟨⟨(α, ω), ℓ⟩, Finset.mem_sigma.mpr ⟨hp, Finset.mem_range.mpr hℓ⟩, rfl⟩
      · refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ ?_))
        rw [Finset.mem_image]
        exact ⟨⟨(α, ω), ℓ⟩, Finset.mem_sigma.mpr ⟨hp, Finset.mem_range.mpr hℓ⟩, rfl⟩
    haveI : Module.Finite ℝ (Submodule.span ℝ (gens : Set (ℝ → ℝ))) :=
      Module.Finite.span_of_finite ℝ (Finset.finite_toSet gens)
    exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
  exact ⟨hone, hcont, htrans, hfin⟩

-- ===== Stage2c_Continuous_Weak_Wp.lean =====

-- ============================================================================
-- Section 4C: Definition 4.1, Lemma 4.2, Caratheodory, Theorem 2, Theorems 3A & 3B
-- ============================================================================

-- Part 1: Definition 4.1 (Continuity Notions on ProbLaw)

def piParam (k : ℕ) (px : stdSimplex ℝ (Fin k) × (Fin k → ℝ)) : ProbLaw :=
  mix px.1.1 px.1.2 (fun _ => 0) (fun i => dirac (px.2 i))

lemma expect_piParam {k : ℕ} (f : ℝ → ℝ) (px : stdSimplex ℝ (Fin k) × (Fin k → ℝ)) :
    expect f (piParam k px) = ∑ i : Fin k, px.1.1 i * f (px.2 i) := by
  simp only [piParam, expect_mix, add_zero, expect_dirac]

lemma supp_piParam_subset {k : ℕ} (px : stdSimplex ℝ (Fin k) × (Fin k → ℝ)) :
    supp (piParam k px) ⊆ Finset.univ.image px.2 := by
  intro y hy
  rw [piParam, supp_mix] at hy
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, supp_dirac,
    Finset.image_singleton, add_zero, Finset.mem_singleton] at hy
  obtain ⟨i, _, rfl⟩ := hy
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

-- (1) Mixture continuity: t ↦ U((1 - t) ν + t μ) is continuous at t = 0
def MixtureContinuous {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∀ ν μ : ProbLaw,
    Filter.Tendsto (fun t : Set.Icc (0 : ℝ) 1 => U (mix2 t.1 t.2.1 t.2.2 ν μ))
      (nhds ⟨0, le_rfl, zero_le_one⟩) (nhds (U ν))

-- (2) Finitely-parameterized continuity: U ∘ piParam k is continuous for all k
def FinParamContinuous {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∀ k : ℕ, Continuous (fun px : stdSimplex ℝ (Fin k) × (Fin k → ℝ) => U (piParam k px))

-- (3) Bounded-support weak continuity
def BoundedSuppWeakContinuous {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∀ (νs : ℕ → ProbLaw) (ν : ProbLaw),
    (∃ R : ℝ, ∀ n x, x ∈ supp (νs n) → |x| ≤ R) →
    (∀ φ : BoundedContinuousFunction ℝ ℝ,
      Filter.Tendsto (fun n => expect φ (νs n)) Filter.atTop (nhds (expect φ ν))) →
    Filter.Tendsto (fun n => U (νs n)) Filter.atTop (nhds (U ν))

-- (4) Weak continuity in weakTopology
def WeakContinuous {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  @Continuous ProbLaw (Fin m → ℝ) weakTopology inferInstance U

lemma tendsto_weakTopology_iff {ι : Type*} {l : Filter ι} {νs : ι → ProbLaw} {ν : ProbLaw} :
    Filter.Tendsto νs l (@nhds ProbLaw weakTopology ν) ↔
      ∀ φ : BoundedContinuousFunction ℝ ℝ,
        Filter.Tendsto (fun n => expect φ (νs n)) l (nhds (expect φ ν)) := by
  letI : TopologicalSpace ProbLaw := weakTopology
  rw [weakTopology, nhds_iInf, Filter.tendsto_iInf]
  refine forall_congr' (fun φ => ?_)
  rw [nhds_induced, Filter.tendsto_comap_iff]
  rfl

lemma boundedSuppWeakContinuous_of_weakContinuous {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hW : WeakContinuous U) : BoundedSuppWeakContinuous U := by
  intro νs ν _ hconv
  letI : TopologicalSpace ProbLaw := weakTopology
  exact (hW.tendsto ν).comp (tendsto_weakTopology_iff.mpr hconv)

-- (B) implies (A): bounded-support weak continuity implies finitely-parameterized continuity
lemma finParamContinuous_of_boundedSuppWeakContinuous {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hB : BoundedSuppWeakContinuous U) : FinParamContinuous U := by
  intro k
  rw [continuous_iff_seqContinuous]
  intro u a hua
  have hp : Filter.Tendsto (fun n => (u n).1.1) Filter.atTop (nhds a.1.1) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hua
  have hx : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds a.2) :=
    continuous_snd.continuousAt.tendsto.comp hua
  -- Uniform bound on supports of piParam k (u n)
  have hbdd : ∃ R : ℝ, ∀ n x, x ∈ supp (piParam k (u n)) → |x| ≤ R := by
    have hnorm : Filter.Tendsto (fun n => ‖(u n).2‖) Filter.atTop (nhds ‖a.2‖) :=
      continuous_norm.continuousAt.tendsto.comp hx
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) 1 one_pos
    let R0 : ℝ := ‖a.2‖ + 1
    let R1 : ℝ := (Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one) (fun n => ‖(u n).2‖)
    refine ⟨max R0 R1, fun n x hx_supp => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (supp_piParam_subset (u n) hx_supp)
    have hle_norm : |(u n).2 i| ≤ ‖(u n).2‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u n).2 i
    by_cases hn : n < N + 1
    · have h1 : ‖(u n).2‖ ≤ R1 :=
        Finset.le_sup' (f := fun j => ‖(u j).2‖) (Finset.mem_range.mpr hn)
      exact le_trans hle_norm (le_trans h1 (le_max_right _ _))
    · have h2 : dist ‖(u n).2‖ ‖a.2‖ < 1 := hN n (by omega)
      rw [Real.dist_eq] at h2
      have h3 : ‖(u n).2‖ ≤ R0 := by linarith [(abs_lt.mp h2).2]
      exact le_trans hle_norm (le_trans h3 (le_max_left _ _))
  -- Weak convergence of piParam k (u n) to piParam k a
  have hweak : ∀ φ : BoundedContinuousFunction ℝ ℝ,
      Filter.Tendsto (fun n => expect φ (piParam k (u n))) Filter.atTop
        (nhds (expect φ (piParam k a))) := by
    intro φ
    simp only [expect_piParam]
    refine tendsto_finset_sum Finset.univ (fun i _ => ?_)
    have hpi : Filter.Tendsto (fun n => (u n).1.1 i) Filter.atTop (nhds (a.1.1 i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hp
    have hxi : Filter.Tendsto (fun n => (u n).2 i) Filter.atTop (nhds (a.2 i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hx
    exact hpi.mul (φ.continuous.continuousAt.tendsto.comp hxi)
  exact hB (fun n => piParam k (u n)) (piParam k a) hbdd hweak

-- Key factorization lemma: FinParamContinuous implies continuity of any finite convex mixture of fixed laws
lemma continuous_mix_of_finParamContinuous {m k : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hF : FinParamContinuous U) (νs : Fin k → ProbLaw) :
    Continuous (fun t : stdSimplex ℝ (Fin k) => U (mix t.1 t.2 (fun _ => 0) νs)) := by
  let idx := (i : Fin k) × {x : ℝ // x ∈ supp (νs i)}
  let N := Fintype.card idx
  let e : Fin N ≃ idx := (Fintype.equivFin idx).symm
  let xs : Fin N → ℝ := fun j => (e j).2.1
  let ps : stdSimplex ℝ (Fin k) → stdSimplex ℝ (Fin N) := fun t =>
    ⟨fun j => t.1 (e j).1 * (νs (e j).1).1 (e j).2.1,
     ⟨fun j => mul_nonneg (t.2.1 (e j).1) ((νs (e j).1).nonneg _), by
      have h1 : ∑ j : Fin N, t.1 (e j).1 * (νs (e j).1).1 (e j).2.1 =
          ∑ p : idx, t.1 p.1 * (νs p.1).1 p.2.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h1, Fintype.sum_sigma]
      have h2 : ∀ i : Fin k, ∑ x : {x : ℝ // x ∈ supp (νs i)}, t.1 i * (νs i).1 x.1 = t.1 i := by
        intro i
        rw [← Finset.mul_sum]
        have hsum : ∑ x : {x : ℝ // x ∈ supp (νs i)}, (νs i).1 x.1 = 1 := by
          rw [Finset.univ_eq_attach, Finset.sum_attach (supp (νs i)) (fun x => (νs i).1 x)]
          exact (νs i).sum_eq
        rw [hsum, mul_one]
      simp only [h2]
      exact t.2.2⟩⟩
  have hpi_eq : ∀ t : stdSimplex ℝ (Fin k),
      mix t.1 t.2 (fun _ => 0) νs = piParam N (ps t, xs) := by
    intro t
    apply ProbLaw.ext
    ext y
    simp only [mix, piParam, shift_zero, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, dirac_apply, mul_ite, mul_one, mul_zero]
    have hsum_eq : ∑ j : Fin N, (if xs j = y then (ps t).1 j else 0) =
        ∑ p : idx, (if p.2.1 = y then t.1 p.1 * (νs p.1).1 p.2.1 else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_eq, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hy : y ∈ supp (νs i)
    · rw [Finset.sum_eq_single (⟨y, hy⟩ : {x : ℝ // x ∈ supp (νs i)})]
      · simp
      · intro b _ hne
        have : b.1 ≠ y := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hy0 : (νs i).1 y = 0 := by
        rw [supp, Finsupp.mem_support_iff, not_not] at hy; exact hy
      rw [hy0, mul_zero]
      symm
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hne : b.1 ≠ y := fun h => hy (h ▸ b.2)
      simp [hne]
  have heq : (fun t : stdSimplex ℝ (Fin k) => U (mix t.1 t.2 (fun _ => 0) νs)) =
      (fun px => U (piParam N px)) ∘ (fun t => (ps t, xs)) := by
    funext t; simp [hpi_eq]
  rw [heq]
  refine (hF N).comp (Continuous.prodMk ?_ continuous_const)
  refine Continuous.subtype_mk (continuous_pi (fun j => ?_)) _
  exact ((continuous_apply (e j).1).comp continuous_subtype_val).mul continuous_const

-- Key factorization lemma for Step 4: (t, x) ↦ U((1 - t) ν_bar + t δ_x) is continuous
lemma continuous_mix2_dirac_of_finParamContinuous {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hF : FinParamContinuous U) (ν : ProbLaw) :
    Continuous (fun tx : Set.Icc (0 : ℝ) 1 × ℝ =>
      U (mix2 tx.1.1 tx.1.2.1 tx.1.2.2 ν (dirac tx.2))) := by
  let N := (supp ν).card
  let e : Fin N ≃ {x : ℝ // x ∈ supp ν} := (Fintype.equivFinOfCardEq (Fintype.card_coe (supp ν))).symm
  let pMap : Set.Icc (0 : ℝ) 1 × ℝ → stdSimplex ℝ (Fin (N + 1)) := fun tx =>
    ⟨Fin.snoc (fun j : Fin N => (1 - tx.1.1) * ν.1 (e j).1) tx.1.1,
     ⟨fun j => by
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]; exact tx.1.2.1
        · intro i; simp only [Fin.snoc_castSucc]
          exact mul_nonneg (sub_nonneg.mpr tx.1.2.2) (ν.nonneg _),
      by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum]
        have hsum : ∑ i : Fin N, ν.1 (e i).1 = 1 := by
          have h1 : ∑ i : Fin N, ν.1 (e i).1 = ∑ x : {x : ℝ // x ∈ supp ν}, ν.1 x.1 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
          rw [h1, Finset.univ_eq_attach, Finset.sum_attach (supp ν) (fun x => ν.1 x)]
          exact ν.sum_eq
        rw [hsum]; ring⟩⟩
  let xMap : Set.Icc (0 : ℝ) 1 × ℝ → (Fin (N + 1) → ℝ) := fun tx =>
    Fin.snoc (fun j : Fin N => (e j).1) tx.2
  have hpi_eq : ∀ tx : Set.Icc (0 : ℝ) 1 × ℝ,
      mix2 tx.1.1 tx.1.2.1 tx.1.2.2 ν (dirac tx.2) = piParam (N + 1) (pMap tx, xMap tx) := by
    intro tx
    apply ProbLaw.ext
    ext y
    simp only [mix2, piParam, mix, shift_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.finset_sum_apply, smul_eq_mul, dirac_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [pMap, xMap, Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    have hsum_eq : ∑ i : Fin N, (1 - tx.1.1) * ν.1 (e i).1 * (if (e i).1 = y then 1 else 0) =
        ∑ x : {x : ℝ // x ∈ supp ν}, (1 - tx.1.1) * ν.1 x.1 * (if x.1 = y then 1 else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_eq]
    by_cases hy : y ∈ supp ν
    · rw [Finset.sum_eq_single (⟨y, hy⟩ : {x : ℝ // x ∈ supp ν})]
      · simp
      · intro b _ hne
        have : b.1 ≠ y := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hy0 : ν.1 y = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hy; exact hy
      rw [hy0, mul_zero]
      symm
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hne : b.1 ≠ y := fun h => hy (h ▸ b.2)
      simp [hne]
  have heq : (fun tx : Set.Icc (0 : ℝ) 1 × ℝ =>
        U (mix2 tx.1.1 tx.1.2.1 tx.1.2.2 ν (dirac tx.2))) =
      (fun px => U (piParam (N + 1) px)) ∘ (fun tx => (pMap tx, xMap tx)) := by
    funext tx; simp [hpi_eq]
  rw [heq]
  refine (hF (N + 1)).comp (Continuous.prodMk ?_ ?_)
  · refine Continuous.subtype_mk (continuous_pi (fun j => ?_)) _
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last]
      exact continuous_subtype_val.comp continuous_fst
    · intro i
      simp only [Fin.snoc_castSucc]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const
  · refine continuous_pi (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simp only [xMap, Fin.snoc_last]; exact continuous_snd
    · intro i; simp only [xMap, Fin.snoc_castSucc]; exact continuous_const

lemma mixtureContinuous_of_finParamContinuous {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hF : FinParamContinuous U) : MixtureContinuous U := by
  intro ν μ
  let f : Set.Icc (0 : ℝ) 1 → stdSimplex ℝ (Fin 2) := fun t =>
    ⟨![1 - t.1, t.1], ⟨fun i => by fin_cases i <;> [exact sub_nonneg.mpr t.2.2; exact t.2.1],
      by simp [Fin.sum_univ_two]⟩⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
    fin_cases i
    · simpa [f] using continuous_const.sub continuous_subtype_val
    · simpa [f] using continuous_subtype_val
  have hcomp : (fun t : Set.Icc (0 : ℝ) 1 => U (mix2 t.1 t.2.1 t.2.2 ν μ)) =
      (fun s : stdSimplex ℝ (Fin 2) => U (mix s.1 s.2 (fun _ => 0) ![ν, μ])) ∘ f := by
    funext t
    simp only [Function.comp_apply]
    congr 1
    apply ProbLaw.ext
    simp [mix2, mix, f, Fin.sum_univ_two, shift_zero]
  rw [hcomp]
  have hc := (continuous_mix_of_finParamContinuous hF ![ν, μ]).comp hf_cont
  have h0 : U (mix (f ⟨0, le_rfl, zero_le_one⟩).1 (f ⟨0, le_rfl, zero_le_one⟩).2
      (fun _ => 0) ![ν, μ]) = U ν := by
    congr 1; apply ProbLaw.ext; simp [mix, f, Fin.sum_univ_two, shift_zero]
  rw [← h0]
  exact hc.continuousAt.tendsto

-- Part 2: Lemma 4.2 (Mixture Continuity Implies Cancellativity and Linear Quotient)

def probLawSet : Set SignedMeas :=
  {μ : SignedMeas | (∀ x, 0 ≤ μ x) ∧ aug μ = 1}

lemma convex_probLawSet : Convex ℝ probLawSet := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb hab
  refine ⟨fun x => ?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.1 x)) (mul_nonneg hb (h₂.1 x))
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h₁.2, h₂.2]; linarith

def globalCongr {m : ℕ} {U : ProbLaw → Fin m → ℝ} (hU : TransInvConvexCongr U) :
    ConvexCongruence probLawSet convex_probLawSet where
  rel a b := U ⟨a.1, a.2⟩ = U ⟨b.1, b.2⟩
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  mix_compat a b c t ht0 ht1 hab := by
    have h1 : (⟨t • a.1 + (1 - t) • c.1,
        convex_probLawSet a.2 c.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩ : ProbLaw) =
        mix2 (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) ⟨a.1, a.2⟩ ⟨c.1, c.2⟩ := by
      apply ProbLaw.ext; simp [mix2]
    have h2 : (⟨t • b.1 + (1 - t) • c.1,
        convex_probLawSet b.2 c.2 ht0 (sub_nonneg.mpr ht1) (by ring)⟩ : ProbLaw) =
        mix2 (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) ⟨b.1, b.2⟩ ⟨c.1, c.2⟩ := by
      apply ProbLaw.ext; simp [mix2]
    change U _ = U _
    rw [h1, h2]
    exact transInvConvexCongr_twoSided hU hab rfl (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)

-- Lemma 4.2: Mixture continuity + Bellman closure implies global cancellativity and linear quotient
theorem mixtureContinuous_implies_cancellative {m : ℕ} (U : ProbLaw → Fin m → ℝ)
    (hB : BellmanClosed U) (hM : MixtureContinuous U) :
    let hU := (bellmanClosed_iff_transInv_convexCongr U).mp hB
    let I : Submodule ℝ SignedMeas :=
      Submodule.span ℝ {v : SignedMeas | ∃ ν μ : ProbLaw, U ν = U μ ∧ v = ν.1 - μ.1}
    (globalCongr hU).quotientSpace.IsCancellative ∧
    I ≤ LinearMap.ker aug ∧
    (∀ r : ℝ, ∀ v ∈ I, shiftLin r v ∈ I) ∧
    (∀ ν μ : ProbLaw, U ν = U μ ↔ ν.1 - μ.1 ∈ I) := by
  intro hU I
  have hcanc : (globalCongr hU).quotientSpace.IsCancellative := by
    intro qx qy qz t ht0 ht1 hq
    refine Quotient.inductionOn₃ qx qy qz (fun a b c hq => ?_) hq
    apply Quotient.sound
    let ν₁ : ProbLaw := ⟨a.1, a.2⟩
    let ν₂ : ProbLaw := ⟨b.1, b.2⟩
    let μ : ProbLaw := ⟨c.1, c.2⟩
    have hmix_eq : U (mix2 (1 - t) (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le) ν₁ μ) =
        U (mix2 (1 - t) (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le) ν₂ μ) := by
      have hrel := Quotient.exact hq
      have h1 : (⟨t • a.1 + (1 - t) • c.1,
          convex_probLawSet a.2 c.2 ht0.le (sub_nonneg.mpr ht1.le) (by ring)⟩ : ProbLaw) =
          mix2 (1 - t) (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le) ν₁ μ := by
        apply ProbLaw.ext; simp [mix2, ν₁, μ]
      have h2 : (⟨t • b.1 + (1 - t) • c.1,
          convex_probLawSet b.2 c.2 ht0.le (sub_nonneg.mpr ht1.le) (by ring)⟩ : ProbLaw) =
          mix2 (1 - t) (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le) ν₂ μ := by
        apply ProbLaw.ext; simp [mix2, ν₂, μ]
      change U _ = U _ at hrel
      rwa [h1, h2] at hrel
    have hs0 : 0 < 1 - t := sub_pos.mpr ht1
    have hs1 : 1 - t < 1 := by linarith
    -- Compare canonical strata and fibers in canonicalBundle hU
    letI : SemilatticeSup (CanonS hU) := canonSL hU
    let m1 := mix2 (1 - t) hs0.le hs1.le ν₁ μ
    let m2 := mix2 (1 - t) hs0.le hs1.le ν₂ μ
    have hp1 : canonProj hU m1 = canonProj hU ν₁ ⊔ canonProj hU μ := canonProj_mix2 hU ν₁ μ hs0 hs1
    have hp2 : canonProj hU m2 = canonProj hU ν₂ ⊔ canonProj hU μ := canonProj_mix2 hU ν₂ μ hs0 hs1
    have hp_eq : canonProj hU m1 = canonProj hU m2 :=
      canonProj_eq_iff hU m1 m2 |>.mpr ⟨relLe_congr hU hmix_eq rfl (relLe_refl _),
        relLe_congr hU hmix_eq.symm rfl (relLe_refl _)⟩
    let s := canonProj hU m1
    have hdiff_mem : m1.1 - m2.1 ∈ canonI hU s :=
      (canon_eq_iff_sub_mem_I hU (s := s) (by rfl) hp_eq.symm).mp hmix_eq
    have hdiff_eq : m1.1 - m2.1 = t • (ν₁.1 - ν₂.1) := by
      ext x; simp only [m1, m2, mix2, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul]; ring
    rw [hdiff_eq] at hdiff_mem
    have hν_mem : ν₁.1 - ν₂.1 ∈ canonI hU s := by
      have h := (canonI hU s).smul_mem t⁻¹ hdiff_mem
      rwa [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at h
    -- Hence U(mix2 lam ν₁ μ) = U(mix2 lam ν₂ μ) for EVERY lam ∈ (0, 1)
    have hall : ∀ lam : ℝ, (h0 : 0 < lam) → (h1 : lam < 1) →
        U (mix2 lam h0.le h1.le ν₁ μ) = U (mix2 lam h0.le h1.le ν₂ μ) := by
      intro lam h0 h1
      have hpa : canonProj hU (mix2 lam h0.le h1.le ν₁ μ) = s := by
        rw [canonProj_mix2 hU ν₁ μ h0 h1, ← hp1]
      have hpb : canonProj hU (mix2 lam h0.le h1.le ν₂ μ) = s := by
        rw [canonProj_mix2 hU ν₂ μ h0 h1, ← hp2, ← hp_eq]
      refine (canon_eq_iff_sub_mem_I hU hpa hpb).mpr ?_
      have heq : (mix2 lam h0.le h1.le ν₁ μ).1 - (mix2 lam h0.le h1.le ν₂ μ).1 =
          (1 - lam) • (ν₁.1 - ν₂.1) := by
        ext x; simp only [mix2, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul]; ring
      rw [heq]
      exact (canonI hU s).smul_mem (1 - lam) hν_mem
    -- Take lam_n = 1 / (n + 2) → 0 and apply MixtureContinuous
    let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨1 / ((n : ℝ) + 2), by positivity, by
        rw [div_le_one (by positivity)]; linarith⟩
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds ⟨0, le_rfl, zero_le_one⟩) := by
      rw [tendsto_subtype_rng]
      have hfun : (fun n : ℕ => (seq n).1) = (fun n : ℕ => 1 / ((n : ℝ) + 1)) ∘ (fun a : ℕ => a + 1) := by
        funext a; simp only [Function.comp_apply, seq, Nat.cast_add, Nat.cast_one]; ring
      rw [hfun]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have ht1 : Filter.Tendsto (fun n => U (mix2 (seq n).1 (seq n).2.1 (seq n).2.2 ν₁ μ)) Filter.atTop (nhds (U ν₁)) :=
      (hM ν₁ μ).comp hseq_tend
    have ht2 : Filter.Tendsto (fun n => U (mix2 (seq n).1 (seq n).2.1 (seq n).2.2 ν₂ μ)) Filter.atTop (nhds (U ν₂)) :=
      (hM ν₂ μ).comp hseq_tend
    have hseq_eq : (fun n => U (mix2 (seq n).1 (seq n).2.1 (seq n).2.2 ν₁ μ)) =
        (fun n => U (mix2 (seq n).1 (seq n).2.1 (seq n).2.2 ν₂ μ)) := by
      funext n
      have h0 : 0 < (seq n).1 := by dsimp [seq]; positivity
      have h1 : (seq n).1 < 1 := by
        dsimp [seq]; rw [div_lt_one (by positivity)]; linarith
      exact hall (seq n).1 h0 h1
    rw [hseq_eq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hI_ker : I ≤ LinearMap.ker aug := by
    rw [Submodule.span_le]
    rintro v ⟨ν, μ, _, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, ν.aug_eq, μ.aug_eq, sub_self]
  have hI_shift : ∀ r : ℝ, ∀ v ∈ I, shiftLin r v ∈ I := by
    intro r v hv
    have hle : I ≤ I.comap (shiftLin r) := by
      rw [Submodule.span_le]
      rintro w ⟨ν, μ, hEq, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub]
      exact Submodule.subset_span ⟨shift r ν, shift r μ, hU.1 ν μ r hEq, rfl⟩
    exact hle hv
  have hiff : ∀ ν μ : ProbLaw, U ν = U μ ↔ ν.1 - μ.1 ∈ I := by
    intro ν μ
    have h := cancellative_quotient_iff_mem_span (globalCongr hU) hcanc ⟨ν.1, ν.2⟩ ⟨μ.1, μ.2⟩
    have hS : {v : SignedMeas | ∃ a b : probLawSet, (globalCongr hU).rel a b ∧ v = a.1 - b.1} =
        {v : SignedMeas | ∃ a b : ProbLaw, U a = U b ∧ v = a.1 - b.1} := by
      ext v; constructor
      · rintro ⟨a, b, hab, rfl⟩; exact ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, hab, rfl⟩
      · rintro ⟨a, b, hab, rfl⟩; exact ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, hab, rfl⟩
    rw [hS] at h
    exact h
  exact ⟨hcanc, hI_ker, hI_shift, hiff⟩

-- Part 3: Elementary Caratheodory's Theorem in Fin d → ℝ and Compactness Helper

lemma caratheodory_reduce_step (d : ℕ) (S : Set (Fin d → ℝ)) :
    ∀ (n : ℕ), d + 1 < n →
      ∀ (p : stdSimplex ℝ (Fin n)) (v : Fin n → Fin d → ℝ), (∀ i, v i ∈ S) →
        ∃ (p' : stdSimplex ℝ (Fin (n - 1))) (v' : Fin (n - 1) → Fin d → ℝ),
          (∀ i, v' i ∈ S) ∧ ∑ i, p'.1 i • v' i = ∑ i, p.1 i • v i := by
  intro n hn p v hv
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one]
    -- Helper: if some weight is zero, delete that index
    have hdel : ∀ (q : stdSimplex ℝ (Fin (k + 1))) (j : Fin (k + 1)), q.1 j = 0 →
        ∑ i, q.1 i • v i = ∑ i, p.1 i • v i →
        ∃ (p' : stdSimplex ℝ (Fin k)) (v' : Fin k → Fin d → ℝ),
          (∀ i, v' i ∈ S) ∧ ∑ i, p'.1 i • v' i = ∑ i, p.1 i • v i := by
      intro q j hqj hsum_eq
      refine ⟨⟨fun i => q.1 (j.succAbove i), ⟨fun i => q.2.1 _, ?_⟩⟩,
        fun i => v (j.succAbove i), fun i => hv _, ?_⟩
      · have h := Fin.sum_univ_succAbove q.1 j
        rw [hqj, zero_add] at h
        rw [← h, q.2.2]
      · have h := Fin.sum_univ_succAbove (fun i => q.1 i • v i) j
        rw [hqj, zero_smul, zero_add] at h
        rw [← h, hsum_eq]
    by_cases hzero : ∃ j : Fin (k + 1), p.1 j = 0
    · obtain ⟨j, hj⟩ := hzero
      exact hdel p j hj rfl
    · push_neg at hzero
      have hp_pos : ∀ i : Fin (k + 1), 0 < p.1 i :=
        fun i => lt_of_le_of_ne (p.2.1 i) (Ne.symm (hzero i))
      -- Linear map L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ has nontrivial kernel since k + 1 > d + 1
      let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ :=
        { toFun := fun c => (∑ i, c i • v i, ∑ i, c i)
          map_add' := fun c₁ c₂ => by
            ext <;> simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by
            ext <;> simp [smul_smul, Finset.smul_sum, Finset.mul_sum] }
      have hfin_lt : Module.finrank ℝ ((Fin d → ℝ) × ℝ) < Module.finrank ℝ (Fin (k + 1) → ℝ) := by
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self, Module.finrank_fin_fun]
        omega
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        omega
      obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      rw [LinearMap.mem_ker] at hc_ker
      have hc_v : ∑ i, c i • v i = 0 := congrArg Prod.fst hc_ker
      have hc_s : ∑ i, c i = 0 := congrArg Prod.snd hc_ker
      -- Some c i > 0 (since c ≠ 0 and ∑ c i = 0)
      have hex_pos : ∃ i : Fin (k + 1), 0 < c i := by
        by_contra hno
        push_neg at hno
        have hall0 : ∀ i : Fin (k + 1), c i = 0 := fun i => by
          have hle := hno i
          by_contra hne
          have hlt : c i < 0 := lt_of_le_of_ne hle hne
          have hsum_neg : ∑ j : Fin (k + 1), c j < 0 := by
            have := Finset.sum_lt_sum (fun j _ => hno j) ⟨i, Finset.mem_univ i, hlt⟩
            simpa using this
          linarith
        exact hc_ne (funext hall0)
      let P : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => 0 < c i)
      have hP : P.Nonempty := let ⟨i, hi⟩ := hex_pos; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨j, hjP, hjmin⟩ := Finset.exists_min_image P (fun i => p.1 i / c i) hP
      have hcj : 0 < c j := (Finset.mem_filter.mp hjP).2
      let alpha : ℝ := p.1 j / c j
      have halpha_pos : 0 < alpha := div_pos (hp_pos j) hcj
      let q : stdSimplex ℝ (Fin (k + 1)) :=
        ⟨fun i => p.1 i - alpha * c i,
         ⟨fun i => by
            by_cases hci : 0 < c i
            · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
              have hle : alpha ≤ p.1 i / c i := hjmin i hiP
              have hmul : alpha * c i ≤ p.1 i := (le_div_iff₀ hci).mp hle
              linarith
            · push_neg at hci
              have hmul : alpha * c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos halpha_pos.le hci
              linarith [p.2.1 i],
          by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc_s, mul_zero, sub_zero]
            exact p.2.2⟩⟩
      have hqj : q.1 j = 0 := by
        dsimp [q, alpha]; rw [div_mul_cancel₀ _ hcj.ne', sub_self]
      have hq_sum : ∑ i, q.1 i • v i = ∑ i, p.1 i • v i := by
        simp only [q, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hc_v,
          smul_zero, sub_zero]
      exact hdel q j hqj hq_sum

lemma caratheodory_fin (d : ℕ) (S : Set (Fin d → ℝ)) {y : Fin d → ℝ}
    (hy : y ∈ convexHull ℝ S) :
    ∃ (p : stdSimplex ℝ (Fin (d + 1))) (v : Fin (d + 1) → Fin d → ℝ),
      (∀ i, v i ∈ S) ∧ y = ∑ i, p.1 i • v i := by
  -- Step 1: Every point in convexHull ℝ S is a finite convex combination of some size n ≥ 1
  let Comb : Set (Fin d → ℝ) :=
    {z | ∃ (n : ℕ) (p : stdSimplex ℝ (Fin n)) (v : Fin n → Fin d → ℝ),
      (∀ i, v i ∈ S) ∧ z = ∑ i, p.1 i • v i}
  have hS_sub : S ⊆ Comb := by
    intro s hs
    refine ⟨1, ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩⟩, fun _ => s, fun _ => hs, by simp⟩
  have hComb_conv : Convex ℝ Comb := by
    rintro z₁ ⟨n₁, p₁, v₁, hv₁, rfl⟩ z₂ ⟨n₂, p₂, v₂, hv₂, rfl⟩ a b ha hb hab
    let p : stdSimplex ℝ (Fin (n₁ + n₂)) :=
      ⟨Fin.addCases (fun i => a * p₁.1 i) (fun j => b * p₂.1 j),
       ⟨fun i => by
          refine Fin.addCases ?_ ?_ i
          · intro j; simpa only [Fin.addCases_left] using mul_nonneg ha (p₁.2.1 j)
          · intro j; simpa only [Fin.addCases_right] using mul_nonneg hb (p₂.2.1 j),
        by
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, p₁.2.2, p₂.2.2,
            mul_one, hab]⟩⟩
    let v : Fin (n₁ + n₂) → Fin d → ℝ := Fin.addCases v₁ v₂
    refine ⟨n₁ + n₂, p, v, fun i => by
      refine Fin.addCases ?_ ?_ i
      · intro j; simpa only [v, Fin.addCases_left] using hv₁ j
      · intro j; simpa only [v, Fin.addCases_right] using hv₂ j, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [p, v, Fin.addCases_left, Fin.addCases_right, mul_smul, ← Finset.smul_sum]
  obtain ⟨n, p, v, hv, hy_eq⟩ := (convexHull_min hS_sub hComb_conv) hy
  -- Step 2: Reduce n to ≤ d + 1 by induction on n
  have hred : ∀ m : ℕ, ∀ (q : stdSimplex ℝ (Fin m)) (w : Fin m → Fin d → ℝ),
      (∀ i, w i ∈ S) →
      ∃ (n' : ℕ) (hn' : n' ≤ d + 1) (q' : stdSimplex ℝ (Fin n')) (w' : Fin n' → Fin d → ℝ),
        (∀ i, w' i ∈ S) ∧ ∑ i, q'.1 i • w' i = ∑ i, q.1 i • w i := by
    intro m
    induction m with
    | zero =>
      intro q _ _
      have := q.2.2; simp at this
    | succ m ih =>
      intro q w hw
      by_cases hle : m + 1 ≤ d + 1
      · exact ⟨m + 1, hle, q, w, hw, rfl⟩
      · obtain ⟨q1, w1, hw1, heq1⟩ := caratheodory_reduce_step d S (m + 1) (by omega) q w hw
        simp only [Nat.succ_sub_one] at q1 w1 hw1 heq1
        obtain ⟨n', hn', q', w', hw', heq'⟩ := ih q1 w1 hw1
        exact ⟨n', hn', q', w', hw', heq'.trans heq1⟩
  obtain ⟨n', hn', q', w', hw', heq'⟩ := hred n p v hv
  -- n' ≥ 1 because stdSimplex ℝ (Fin 0) is empty
  have hn'_pos : 0 < n' := by
    by_contra h0
    have hn0 : n' = 0 := by omega
    subst hn0; have := q'.2.2; simp at this
  -- Pad from n' ≤ d + 1 to d + 1 with zeros
  let v_pad : Fin (d + 1) → Fin d → ℝ :=
    fun i => if h : i.1 < n' then w' ⟨i.1, h⟩ else w' ⟨0, hn'_pos⟩
  refine ⟨⟨fun i => if h : i.1 < n' then q'.1 ⟨i.1, h⟩ else 0,
    ⟨fun i => by dsimp only; split_ifs with h; exact q'.2.1 _; exact le_rfl, ?_⟩⟩,
    v_pad, fun i => by dsimp [v_pad]; split_ifs <;> exact hw' _, ?_⟩
  · have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.1 < n'),
        (if h : i.1 < n' then q'.1 ⟨i.1, h⟩ else 0) = ∑ j : Fin n', q'.1 j := by
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hn'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (d + 1) => i.1 < n'),
      hbij, q'.2.2]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => ¬ i.1 < n'),
        (if h : i.1 < n' then q'.1 ⟨i.1, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [h0, add_zero]
  · rw [hy_eq, ← heq']
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.1 < n'),
        (if h : i.1 < n' then q'.1 ⟨i.1, h⟩ else 0) • v_pad i = ∑ j : Fin n', q'.1 j • w' j := by
      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hn'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have h := (Finset.mem_filter.mp hi).2
          simp [v_pad, h])
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (d + 1) => i.1 < n'),
      hbij]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => ¬ i.1 < n'),
        (if h : i.1 < n' then q'.1 ⟨i.1, h⟩ else 0) • v_pad i = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [h0, add_zero]

-- Compactness helper: injective continuous map on a compact space reflects sequential convergence
lemma tendsto_of_compact_inj_tendsto {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K) {g : X → Y}
    (hg : ContinuousOn g K) (hinj : Set.InjOn g K)
    {x : ℕ → X} {a : X} (hx : ∀ n, x n ∈ K) (ha : a ∈ K)
    (htend : Filter.Tendsto (fun n => g (x n)) Filter.atTop (nhds (g a))) :
    Filter.Tendsto x Filter.atTop (nhds a) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push_neg at hnot
  obtain ⟨U, hU_nhds, hnot_ev⟩ := hnot
  have hfreq : ∃ᶠ n in Filter.atTop, x n ∉ U := Filter.not_eventually.mp hnot_ev
  rw [Filter.frequently_atTop] at hfreq
  have hex : ∀ k : ℕ, ∃ n ≥ k, x n ∉ U := hfreq
  -- Build a strictly increasing subsequence staying outside U
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev => (hex (prev + 1)).choose)
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ (fun k => ?_)
    have hge : φ k + 1 ≤ (hex (φ k + 1)).choose := (hex (φ k + 1)).choose_spec.1
    change φ k < (hex (φ k + 1)).choose
    omega
  have hφ_notU : ∀ k, x (φ k) ∉ U := by
    intro k
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ k => exact (hex (φ k + 1)).choose_spec.2
  -- Extract convergent subsequence in compact K
  obtain ⟨b, hbK, ψ, hψ_strict, hψ_tend⟩ := hK.tendsto_subseq (fun k => hx (φ k))
  have hgb_tend : Filter.Tendsto (fun k => g (x (φ (ψ k)))) Filter.atTop (nhds (g b)) :=
    (hg b hbK).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_tend
        (Filter.Eventually.of_forall (fun k => hx (φ (ψ k)))))
  have hga_tend : Filter.Tendsto (fun k => g (x (φ (ψ k)))) Filter.atTop (nhds (g a)) :=
    htend.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop)
  have hgb_eq : g b = g a := tendsto_nhds_unique hgb_tend hga_tend
  have hba : b = a := hinj hbK ha hgb_eq
  rw [hba] at hψ_tend
  have hev := hψ_tend.eventually hU_nhds
  obtain ⟨k, hk⟩ := hev.exists
  exact hφ_notU (ψ k) hk

-- Helper: continuous surjection from compact space onto Hausdorff space makes composition continuous
lemma continuousOn_of_compact_surj {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [CompactSpace A] [T2Space B]
    {S : Set B} {ψ : A → B} {ι : B → C}
    (hψ_cont : Continuous ψ) (hψ_img : Set.range ψ = S)
    (hcomp : Continuous (ι ∘ ψ)) :
    ContinuousOn ι S := by
  rw [continuousOn_iff_continuous_restrict]
  rw [continuous_iff_isClosed]
  intro F hF
  have hpre_closed : IsClosed ((ι ∘ ψ) ⁻¹' F) := hF.preimage hcomp
  have hpre_comp : IsCompact ((ι ∘ ψ) ⁻¹' F) := hpre_closed.isCompact
  have himg_comp : IsCompact (ψ '' ((ι ∘ ψ) ⁻¹' F)) := hpre_comp.image hψ_cont
  have himg_closed : IsClosed (ψ '' ((ι ∘ ψ) ⁻¹' F)) := himg_comp.isClosed
  have heq : (S.restrict ι) ⁻¹' F = ((↑) : S → B) ⁻¹' (ψ '' ((ι ∘ ψ) ⁻¹' F)) := by
    ext ⟨b, hb⟩
    simp only [Set.mem_preimage, Set.restrict_apply, Set.mem_image, Function.comp_apply]
    constructor
    · intro hιb
      rw [← hψ_img] at hb
      obtain ⟨a, rfl⟩ := hb
      exact ⟨a, hιb, rfl⟩
    · rintro ⟨a, hιa, rfl⟩
      exact hιa
  rw [heq]
  exact himg_closed.preimage continuous_subtype_val

-- Part 4: Theorem 2 (Complete Characterization of FinParam / Bounded-Support Weakly Continuous Maps)

-- Core representation structure (Theorem 2(C))
def HasExpPolyRep {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∃ (d : ℕ) (_ : d ≤ m) (f : ℝ → Fin d → ℝ)
    (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (ι : (Fin d → ℝ) → (Fin m → ℝ)),
    let W : Submodule ℝ (ℝ → ℝ) :=
      Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))
    LinearIndependent ℝ (Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)) ∧
    (∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p) ∧
    ((0, 0) ∈ pairs) ∧
    (∑ p ∈ pairs.filter (fun p => p.2 = 0), mult p +
      2 * ∑ p ∈ pairs.filter (fun p => 0 < p.2), mult p = d + 1) ∧
    W = ExpPolySubspace pairs mult ∧
    Set.InjOn ι (convexHull ℝ (Set.range f)) ∧
    (∀ K : Set ℝ, IsCompact K → ContinuousOn ι (convexHull ℝ (f '' K))) ∧
    (∀ ν : ProbLaw, U ν = ι (fun j => expect (fun x => f x j) ν))

-- Helper: matrix exponential recursion (4.2) from an exponential-polynomial basis (1, f_1, ..., f_d)
lemma expPoly_matrix_recursion {d : ℕ} (f : ℝ → Fin d → ℝ)
    (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (hli : LinearIndependent ℝ (Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)))
    (hvalid : ∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p) (h00 : (0, 0) ∈ pairs)
    (hW_eq : Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j))) =
      ExpPolySubspace pairs mult) :
    ∃! M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      (∀ j : Fin (d + 1), M 0 j = 0) ∧
      (∀ r x : ℝ,
        (matExp (r • M)).mulVec (Fin.cons 1 (f x)) = Fin.cons 1 (f (x + r))) := by
  let W : Submodule ℝ (ℝ → ℝ) :=
    Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))
  let gFun : Fin (d + 1) → (ℝ → ℝ) := Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)
  have hrange : Set.range gFun =
      Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)) := by
    ext h; simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ ?_ i
      · exact Or.inl rfl
      · intro j; exact Or.inr ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  have hg_mem : ∀ i : Fin (d + 1), gFun i ∈ W := fun i =>
    Submodule.subset_span (hrange ▸ Set.mem_range_self i)
  let bW : Module.Basis (Fin (d + 1)) ℝ W :=
    Module.Basis.mk
      (v := fun i => ⟨gFun i, hg_mem i⟩)
      (by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro c hc
        apply hli c
        have h1 : (∑ i : Fin (d + 1), c i • (⟨gFun i, hg_mem i⟩ : W)).1 = 0 := by rw [hc]; rfl
        simpa [Submodule.coe_sum] using h1)
      (by
        rw [top_le_iff, eq_top_iff]
        rintro ⟨h, hh⟩ _
        have hh' : h ∈ Submodule.span ℝ (Set.range gFun) := by rwa [hrange]
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hh'
        obtain ⟨c, rfl⟩ := hh'
        have heq : (⟨c.sum (fun i a => a • gFun i), hh⟩ : W) =
            ∑ i : Fin (d + 1), c i • (⟨gFun i, hg_mem i⟩ : W) := by
          apply Subtype.ext
          change c.sum (fun i a => a • gFun i) = (∑ i : Fin (d + 1), c i • (⟨gFun i, hg_mem i⟩ : W)).1
          rw [Finsupp.sum_fintype c (fun i a => a • gFun i) (fun _ => zero_smul _ _)]
          simp
        rw [heq]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))
  haveI : Module.Finite ℝ W := Module.Finite.of_basis bW
  have hdim : Module.finrank ℝ W = d + 1 := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  obtain ⟨_, hcont_EP, htrans_EP, _⟩ := expPolySubspace_converse pairs mult hvalid h00
  have hW_mem : ∀ g, g ∈ W ↔ g ∈ ExpPolySubspace pairs mult := fun g => by
    dsimp only [W]; rw [hW_eq]
  have hcont : ∀ g ∈ W, Continuous g := fun g hg => hcont_EP g ((hW_mem g).mp hg)
  have htrans : ∀ r : ℝ, ∀ g ∈ W, (fun x => g (x + r)) ∈ W :=
    fun r g hg => (hW_mem _).mpr (htrans_EP r g ((hW_mem g).mp hg))
  obtain ⟨D, _, _, hD_deriv, _, _⟩ := lemma4_3_part1_smooth_exp W hdim hcont htrans
  -- Define M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ by M i j = (bW.repr (D (bW i))) j
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j => bW.repr (D (bW i)) j
  -- Define G(r) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ by G(r) i j = bW.repr (T_r (bW i)) j
  let Tr (r : ℝ) (w : W) : W := ⟨fun x => w.1 (x + r), htrans r w.1 w.2⟩
  let G (r : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j => bW.repr (Tr r (bW i)) j
  -- Note: (bW i).1 x = gFun i x = (Fin.cons 1 (f x)) i!
  have hbW_val : ∀ i x, (bW i).1 x = (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f x)) i := by
    intro i x
    simp only [bW, Module.Basis.mk_apply]
    refine Fin.cases ?_ ?_ i <;> simp [gFun]
  have hG_mulVec : ∀ r x, (G r).mulVec (Fin.cons 1 (f x)) = Fin.cons 1 (f (x + r)) := by
    intro r x
    ext i
    simp only [Matrix.mulVec, dotProduct, G]
    have hsum := bW.sum_repr (Tr r (bW i))
    have hval : (∑ j : Fin (d + 1), bW.repr (Tr r (bW i)) j • bW j).1 x = (Tr r (bW i)).1 x :=
      congrFun (congrArg Subtype.val hsum) x
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    have h1 : ∑ j : Fin (d + 1), bW.repr (Tr r (bW i)) j * (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f x)) j =
        ∑ j : Fin (d + 1), bW.repr (Tr r (bW i)) j * (bW j).1 x :=
      Finset.sum_congr rfl (fun j _ => by rw [hbW_val])
    rw [h1, hval]
    exact hbW_val i (x + r)
  have hM_mulVec : ∀ x i, HasDerivAt (fun t => (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f t)) i)
      ((M.mulVec (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f x))) i) x := by
    intro x i
    have hsum := bW.sum_repr (D (bW i))
    have hval : (∑ j : Fin (d + 1), bW.repr (D (bW i)) j • bW j).1 x = (D (bW i)).1 x :=
      congrFun (congrArg Subtype.val hsum) x
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    have hEq : (M.mulVec (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f x))) i = (D (bW i)).1 x := by
      simp only [Matrix.mulVec, dotProduct, M]
      rw [← hval]
      exact Finset.sum_congr rfl (fun j _ => by rw [hbW_val])
    rw [hEq]
    have hfun : (fun t => (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f t)) i) = (bW i).1 :=
      funext (fun t => (hbW_val i t).symm)
    rw [hfun]
    exact hD_deriv (bW i) x
  -- Row 0 of M is zero because bW 0 = const 1 has derivative 0
  have hM0 : ∀ j : Fin (d + 1), M 0 j = 0 := by
    have hD0 : D (bW 0) = 0 := by
      apply Subtype.ext; funext x
      have h1 := hD_deriv (bW 0) x
      have hconst : (bW 0).1 = fun _ => (1 : ℝ) := funext (fun t => hbW_val 0 t)
      rw [hconst] at h1
      exact h1.unique (hasDerivAt_const x (1 : ℝ))
    intro j
    simp [M, hD0]
  -- G 0 = 1
  have hG0 : G 0 = 1 := by
    ext i j
    have hTr0 : Tr 0 (bW i) = bW i := Subtype.ext (by funext x; simp [Tr])
    simp only [G, hTr0, bW.repr_self, Finsupp.single_apply, Matrix.one_apply]
  -- Pick evaluation points x_0, ..., x_d such that X_{j,k} = (Fin.cons 1 (f (x_k))) j is invertible
  obtain ⟨pts, hpts_inj⟩ := exists_eval_points_injective (d + 1) W hdim
  let X : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun j k => (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k))) j
  have hX_inj : Function.Injective X.transpose.mulVec := by
    intro v₁ v₂ hv
    have hv0 : X.transpose.mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    let w : W := ∑ j : Fin (d + 1), (v₁ j - v₂ j) • bW j
    have hw0 : ∀ k : Fin (d + 1), w.1 (pts k) = 0 := by
      intro k
      have hk := congrFun hv0 k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, Pi.sub_apply, Pi.zero_apply] at hk
      dsimp [w]
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      simpa [hbW_val, mul_comm] using hk
    have hw_eq0 : w = 0 := hpts_inj w hw0
    have hlin := bW.linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    have h0 := hlin (fun j => v₁ j - v₂ j) hw_eq0
    funext j; linarith [h0 j]
  have hX_unit : IsUnit X.det := by
    have hlin_inj : Function.Injective (Matrix.toLin' X.transpose) := hX_inj
    have hsurj : Function.Surjective (Matrix.toLin' X.transpose) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hlin_inj
    have hbi : Function.Bijective (Matrix.toLin' X.transpose) := ⟨hlin_inj, hsurj⟩
    let eqv := LinearEquiv.ofBijective (Matrix.toLin' X.transpose) hbi
    let Y := LinearMap.toMatrix' eqv.symm.toLinearMap
    have hXY : X.transpose * Y = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      ext v; simp [Y, eqv]
    have hdet : X.transpose.det * Y.det = 1 := by rw [← Matrix.det_mul, hXY, Matrix.det_one]
    rw [Matrix.det_transpose] at hdet
    exact isUnit_of_mul_eq_one _ _ hdet
  have hX_inv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hX_unit
  -- G(r) * X = Y(r) where Y(r) i k = (Fin.cons 1 (f (pts k + r))) i
  have hGX : ∀ r i k, (G r * X) i k = (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k + r))) i := by
    intro r i k
    have h := congrFun (hG_mulVec r (pts k)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, X] using h
  -- Differentiate G(r) = (G(r) * X) * X⁻¹
  have hGd : ∀ r i j, HasDerivAt (fun t => G t i j) ((M * G r) i j) r := by
    intro r i j
    have hGe : ∀ t, G t i j = ∑ k : Fin (d + 1), (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k + t))) i * X⁻¹ k j := by
      intro t
      have h1 : G t = (G t * X) * X⁻¹ := by rw [Matrix.mul_assoc, hX_inv, Matrix.mul_one]
      conv_lhs => rw [h1]
      simp only [Matrix.mul_apply, hGX]
    have hfun : (fun t => G t i j) = fun t => ∑ k : Fin (d + 1), (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k + t))) i * X⁻¹ k j :=
      funext hGe
    rw [hfun]
    have hsum_d : HasDerivAt
        (fun t => ∑ k : Fin (d + 1), (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k + t))) i * X⁻¹ k j)
        (∑ k : Fin (d + 1), (M.mulVec (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k + r)))) i * X⁻¹ k j) r := by
      refine HasDerivAt.fun_sum (fun k _ => ?_)
      have h1 : HasDerivAt (fun t => (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k + t))) i)
          ((M.mulVec (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k + r)))) i) r := by
        have hcomp := (hM_mulVec (pts k + r) i).comp r ((hasDerivAt_id r).const_add (pts k))
        simpa [Function.comp_def] using hcomp
      exact h1.mul_const (X⁻¹ k j)
    convert hsum_d using 1
    have hMG : M * G r = (M * (G r * X)) * X⁻¹ := by
      rw [← Matrix.mul_assoc M (G r) X, Matrix.mul_assoc (M * G r) X X⁻¹, hX_inv, Matrix.mul_one]
    conv_lhs => rw [hMG]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hGX r x k]
  have hG_exp : ∀ r, G r = matExp (r • M) := eq_matExp_of_hasDerivAt G M hG0 hGd
  refine ⟨M, ⟨hM0, fun r x => by rw [← hG_exp r]; exact hG_mulVec r x⟩, ?_⟩
  -- Uniqueness of M
  intro M' ⟨_, hM'_eq⟩
  have hG'_eq : ∀ r, matExp (r • M') = G r := by
    intro r
    have hmul : matExp (r • M') * X = G r * X := by
      ext i k
      have h1 : (matExp (r • M') * X) i k = (Fin.cons (α := fun _ => ℝ) (1 : ℝ) (f (pts k + r))) i := by
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, X] using congrFun (hM'_eq r (pts k)) i
      rw [h1, hGX]
    calc matExp (r • M') = (matExp (r • M') * X) * X⁻¹ := by rw [Matrix.mul_assoc, hX_inv, Matrix.mul_one]
      _ = (G r * X) * X⁻¹ := by rw [hmul]
      _ = G r := by rw [Matrix.mul_assoc, hX_inv, Matrix.mul_one]
  -- Differentiate matExp (r • M') = G r at r = 0
  ext i j
  have h1 : HasDerivAt (fun t => G t i j) (M i j) 0 := by
    simpa [hG0, Matrix.mul_one] using hGd 0 i j
  have h2 : HasDerivAt (fun t => matExp (t • M') i j) (M' i j) (0 : ℝ) := by
    have hclm := hasDerivAt_exp_smul_const (matToCLM M') (0 : ℝ)
    let projIJ : ((Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (Fin (d + 1) → ℝ) (Pi.single j 1))
    have hproj := projIJ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hclm
    have hfun : (projIJ ∘ fun t : ℝ => NormedSpace.exp ℝ (t • matToCLM M')) =
        fun t => matExp (t • M') i j := by
      funext t
      simp only [Function.comp_apply, ← matToCLM_smul, ← matToCLM_matExp]
      simp [projIJ, matToCLM, Matrix.mulVec_single]
    rw [hfun] at hproj
    convert hproj using 1
    simp [projIJ, matToCLM, Matrix.mulVec_single, Matrix.col_apply]
  have hfun_eq : (fun t => matExp (t • M') i j) = fun t => G t i j :=
    funext (fun t => congrFun (congrFun (hG'_eq t) i) j)
  rw [hfun_eq] at h2
  exact h2.unique h1

-- Converse: (C) implies (B) and BellmanClosed
lemma theorem2_C_implies_B {m : ℕ} {U : ProbLaw → Fin m → ℝ} (hC : HasExpPolyRep U) :
    BellmanClosed U ∧ BoundedSuppWeakContinuous U := by
  obtain ⟨d, _, f, pairs, mult, ι, hli, hvalid, h00, _, hW_eq, hι_inj, hι_cont, hU_eq⟩ := hC
  obtain ⟨M, ⟨hM0, hM_eq⟩, _⟩ := expPoly_matrix_recursion f pairs mult hli hvalid h00 hW_eq
  let q : ProbLaw → (Fin d → ℝ) := fun ν j => expect (fun x => f x j) ν
  have hq_mem : ∀ ν : ProbLaw, q ν ∈ convexHull ℝ (Set.range f) := by
    intro ν
    have heq : q ν = ∑ x ∈ supp ν, ν.1 x • f x := by
      ext j
      simp only [q, expect, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, supp]
    rw [heq]
    exact (convex_convexHull ℝ (Set.range f)).sum_mem
      (fun x _ => ν.nonneg x) ν.sum_eq (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)
  -- Translation formula for q: q (shift r ν) depends only on q ν and r
  have hq_shift : ∀ r : ℝ, ∀ ν : ProbLaw,
      Fin.cons 1 (q (shift r ν)) = (matExp (r • M)).mulVec (Fin.cons 1 (q ν)) := by
    intro r ν
    ext i
    refine Fin.cases ?_ ?_ i
    · have hrow := matExp_smul_row0_zero M hM0 r
      simp only [Fin.cons_zero, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_succ]
      simp [hrow]
    · intro j
      simp only [Fin.cons_succ, q, expect_shift]
      have hfx : ∀ x, f (x + r) j = ((matExp (r • M)).mulVec (Fin.cons 1 (f x))) j.succ :=
        fun x => (congrFun (hM_eq r x) j.succ).symm
      simp only [hfx, Matrix.mulVec, dotProduct, expect, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Fin.cases ?_ ?_ k
      · simp only [Fin.cons_zero, mul_one, ← Finset.sum_mul]
        have hsum := ν.sum_eq; rw [Finsupp.sum] at hsum; rw [hsum, one_mul]
      · intro l
        simp only [Fin.cons_succ]
        have h1 : ∑ x ∈ ν.1.support, ν.1 x * (matExp (r • M) j.succ l.succ * f x l) =
            matExp (r • M) j.succ l.succ * ∑ x ∈ ν.1.support, ν.1 x * f x l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
        exact h1
  -- (1) BellmanClosed U via TransInvConvexCongr
  have hBell : BellmanClosed U := by
    rw [bellmanClosed_iff_transInv_convexCongr]
    constructor
    · intro ν μ r hEq
      have hq_eq : q ν = q μ := hι_inj (hq_mem ν) (hq_mem μ) (by rwa [← hU_eq ν, ← hU_eq μ])
      have hqs : q (shift r ν) = q (shift r μ) := by
        ext j
        have h1 := congrFun (hq_shift r ν) j.succ
        have h2 := congrFun (hq_shift r μ) j.succ
        simp only [Fin.cons_succ, hq_eq] at h1 h2
        rw [h1, h2]
      rw [hU_eq, hU_eq]; change ι (q (shift r ν)) = ι (q (shift r μ)); rw [hqs]
    · intro ν μ ζ t ht0 ht1 hEq
      have hq_eq : q ν = q μ := hι_inj (hq_mem ν) (hq_mem μ) (by rwa [← hU_eq ν, ← hU_eq μ])
      have hqm : q (mix2 t ht0.le ht1.le ν ζ) = q (mix2 t ht0.le ht1.le μ ζ) := by
        ext j
        simp only [q, expect_mix2]
        have hj := congrFun hq_eq j; dsimp [q] at hj; rw [hj]
      rw [hU_eq, hU_eq]; change ι (q (mix2 t ht0.le ht1.le ν ζ)) = ι (q (mix2 t ht0.le ht1.le μ ζ)); rw [hqm]
  -- (2) BoundedSuppWeakContinuous U
  have hBSWC : BoundedSuppWeakContinuous U := by
    intro νs ν ⟨R, hR⟩ hconv
    -- Ensure R ≥ 0
    let R' := max R 0
    have hR'0 : 0 ≤ R' := le_max_right R 0
    have hR'n : ∀ n x, x ∈ supp (νs n) → |x| ≤ R' :=
      fun n x hx => le_trans (hR n x hx) (le_max_left R 0)
    -- Step 2a: supp ν ⊆ [-R', R']
    have hR'ν : ∀ x ∈ supp ν, |x| ≤ R' := by
      intro x hx
      by_contra hgt
      push_neg at hgt
      let δ := (|x| - R') / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let φ := tentFun x δ hδ
      have hφ_n : ∀ n, expect φ (νs n) = 0 := by
        intro n
        unfold expect; rw [Finsupp.sum]
        refine Finset.sum_eq_zero (fun y hy => ?_)
        have hyR : |y| ≤ R' := hR'n n y hy
        have hdist : δ ≤ |y - x| := by
          have := abs_sub_abs_le_abs_sub x y
          rw [abs_sub_comm] at this
          dsimp [δ]; linarith
        rw [tentFun_eq_zero_of_ge x δ hδ hdist, mul_zero]
      have hφ_ν : 0 < expect φ ν := by
        unfold expect; rw [Finsupp.sum]
        have hle : ν.1 x * φ x ≤ ∑ y ∈ ν.1.support, ν.1 y * φ y :=
          Finset.single_le_sum (fun y _ => mul_nonneg (ν.nonneg y) (tentFun_nonneg x δ hδ y)) hx
        have hpos : 0 < ν.1 x * φ x := by
          rw [tentFun_self x δ hδ, mul_one]; exact (mem_supp_iff ν x).mp hx
        linarith
      have ht := hconv φ
      simp only [hφ_n] at ht
      have h0 : expect φ ν = 0 := tendsto_nhds_unique ht tendsto_const_nhds
      linarith
    -- Step 2b: Clamp f to [-R', R'] to obtain bounded continuous test functions
    obtain ⟨_, hcont_EP, _, _⟩ := expPolySubspace_converse pairs mult hvalid h00
    have hf_cont : ∀ j : Fin d, Continuous (fun x => f x j) := fun j =>
      hcont_EP _ (hW_eq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
    let clamp : ℝ → ℝ := fun x => max (-R') (min R' x)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x, clamp x ∈ Set.Icc (-R') R' := fun x =>
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hclamp_eq : ∀ x, |x| ≤ R' → clamp x = x := by
      intro x hx
      rw [abs_le] at hx
      dsimp [clamp]
      rw [min_eq_right hx.2, max_eq_right hx.1]
    -- Each clamped coordinate is in BoundedContinuousFunction ℝ ℝ
    have hq_tend : Filter.Tendsto (fun n => q (νs n)) Filter.atTop (nhds (q ν)) := by
      rw [tendsto_pi_nhds]
      intro j
      have hK_comp : IsCompact (Set.Icc (-R') R') := isCompact_Icc
      have hImg_comp : IsCompact ((fun x => f x j) '' Set.Icc (-R') R') :=
        hK_comp.image (hf_cont j)
      obtain ⟨C, hC⟩ := hImg_comp.isBounded.subset_closedBall (0 : ℝ)
      let φj : BoundedContinuousFunction ℝ ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun x => f (clamp x) j, (hf_cont j).comp hclamp_cont⟩
          (2 * max C 0)
          (fun x y => by
            have hx : dist (f (clamp x) j) 0 ≤ max C 0 :=
              le_trans (Metric.mem_closedBall.mp (hC ⟨clamp x, hclamp_mem x, rfl⟩)) (le_max_left _ _)
            have hy : dist (f (clamp y) j) 0 ≤ max C 0 :=
              le_trans (Metric.mem_closedBall.mp (hC ⟨clamp y, hclamp_mem y, rfl⟩)) (le_max_left _ _)
            calc dist (f (clamp x) j) (f (clamp y) j)
                ≤ dist (f (clamp x) j) 0 + dist 0 (f (clamp y) j) := dist_triangle _ _ _
              _ = dist (f (clamp x) j) 0 + dist (f (clamp y) j) 0 := by rw [dist_comm 0]
              _ ≤ max C 0 + max C 0 := add_le_add hx hy
              _ = 2 * max C 0 := by ring)
      have heq_n : ∀ n, q (νs n) j = expect φj (νs n) := by
        intro n; unfold q expect; rw [Finsupp.sum, Finsupp.sum]
        exact Finset.sum_congr rfl (fun y hy => by
          dsimp [φj]; rw [hclamp_eq y (hR'n n y hy)])
      have heq_ν : q ν j = expect φj ν := by
        unfold q expect; rw [Finsupp.sum, Finsupp.sum]
        exact Finset.sum_congr rfl (fun y hy => by
          dsimp [φj]; rw [hclamp_eq y (hR'ν y hy)])
      simp only [heq_n, heq_ν]
      exact hconv φj
    -- Step 2c: q (νs n), q ν ∈ convexHull ℝ (f '' [-R', R']), apply hι_cont
    have hmem_K : ∀ μ : ProbLaw, (∀ x ∈ supp μ, |x| ≤ R') →
        q μ ∈ convexHull ℝ (f '' Set.Icc (-R') R') := by
      intro μ hμR
      have heq : q μ = ∑ x ∈ supp μ, μ.1 x • f x := by
        ext j; simp [q, expect, Finsupp.sum, supp]
      rw [heq]
      exact (convex_convexHull ℝ _).sum_mem (fun x _ => μ.nonneg x) μ.sum_eq
        (fun x hx => subset_convexHull ℝ _ ⟨x, abs_le.mp (hμR x hx), rfl⟩)
    have hcont_K := hι_cont (Set.Icc (-R') R') isCompact_Icc
    have htend_U : Filter.Tendsto (fun n => ι (q (νs n))) Filter.atTop (nhds (ι (q ν))) :=
      (hcont_K (q ν) (hmem_K ν hR'ν)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
          (Filter.Eventually.of_forall (fun n => hmem_K (νs n) (hR'n n))))
    simpa [hU_eq] using htend_U
  exact ⟨hBell, hBSWC⟩

-- Standalone Step 4 helper for Theorem 2: continuity of f : ℝ → Fin d → ℝ from standard simplex
private lemma theorem2_step4_f_cont {m d : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hF : FinParamContinuous U)
    (q : ProbLaw → (Fin d → ℝ)) (f : ℝ → (Fin d → ℝ)) (ι : (Fin d → ℝ) → (Fin m → ℝ))
    (hq_expect : ∀ ν : ProbLaw, q ν = fun j => expect (fun x => f x j) ν)
    (hq_mix : ∀ (p : Fin (d + 1) → ℝ) (hp : p ∈ stdSimplex ℝ (Fin (d + 1))) (νs : Fin (d + 1) → ProbLaw),
      q (mix p hp (fun _ => 0) νs) = ∑ j : Fin (d + 1), p j • q (νs j))
    (hU_eq : ∀ ν : ProbLaw, U ν = ι (q ν))
    (hι_inj : Set.InjOn ι (Set.range q))
    (νs : Fin (d + 1) → ProbLaw)
    (hq_νs0 : q (νs 0) = 0)
    (hq_νss : ∀ i : Fin d, q (νs i.succ) = Pi.single (M := fun _ => ℝ) i (1 : ℝ)) :
    Continuous f := by
  by_cases hd0 : d = 0
  · subst hd0
    exact continuous_pi (fun i => Fin.elim0 i)
  · let K₀ : Set (Fin d → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1}
    let α : stdSimplex ℝ (Fin (d + 1)) → (Fin d → ℝ) := fun t i => t.1 i.succ
    have hα_cont : Continuous α :=
      continuous_pi (fun i => (continuous_apply i.succ).comp continuous_subtype_val)
    have hα_range : Set.range α = K₀ := by
      ext v; constructor
      · rintro ⟨t, rfl⟩
        refine ⟨fun i => t.2.1 i.succ, ?_⟩
        have hs := t.2.2; rw [Fin.sum_univ_succ] at hs; linarith [t.2.1 0]
      · rintro ⟨hv0, hvs⟩
        refine ⟨⟨Fin.cons (1 - ∑ i, v i) v,
          ⟨fun j => Fin.cases (by simp only [Fin.cons_zero]; linarith) hv0 j,
           by rw [Fin.sum_univ_succ]; simp⟩⟩, by funext i; simp [α]⟩
    have hK₀_comp : IsCompact K₀ := by
      rw [← hα_range]
      haveI : CompactSpace (stdSimplex ℝ (Fin (d + 1))) :=
        isCompact_iff_compactSpace.mp (isCompact_stdSimplex (Fin (d + 1)))
      exact isCompact_range hα_cont
    have hq_α : ∀ t : stdSimplex ℝ (Fin (d + 1)), q (mix t.1 t.2 (fun _ => 0) νs) = α t := by
      intro t; ext i
      rw [hq_mix, Fin.sum_univ_succ, hq_νs0, smul_zero, zero_add]
      simp only [hq_νss, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, α]
    have hK₀_sub : K₀ ⊆ Set.range q := by
      rw [← hα_range]
      rintro _ ⟨t, rfl⟩
      exact ⟨mix t.1 t.2 (fun _ => 0) νs, hq_α t⟩
    have hι_K₀_cont : ContinuousOn ι K₀ := by
      haveI : CompactSpace (stdSimplex ℝ (Fin (d + 1))) :=
        isCompact_iff_compactSpace.mp (isCompact_stdSimplex (Fin (d + 1)))
      refine continuousOn_of_compact_surj hα_cont hα_range ?_
      have hcomp : ι ∘ α = fun t : stdSimplex ℝ (Fin (d + 1)) => U (mix t.1 t.2 (fun _ => 0) νs) := by
        funext t; rw [Function.comp_apply, hU_eq, hq_α]
      rw [hcomp]
      exact continuous_mix_of_finParamContinuous hF νs
    have hι_K₀_inj : Set.InjOn ι K₀ := hι_inj.mono hK₀_sub
    let w_bar : Fin (d + 1) → ℝ := fun _ => 1 / ((d : ℝ) + 1)
    have hw_bar : w_bar ∈ stdSimplex ℝ (Fin (d + 1)) :=
      ⟨fun _ => by dsimp [w_bar]; positivity, by
        simp only [w_bar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp⟩
    let ν_bar : ProbLaw := mix w_bar hw_bar (fun _ => 0) νs
    let c : Fin d → ℝ := fun _ => 1 / ((d : ℝ) + 1)
    have hq_bar : q ν_bar = c := hq_α ⟨w_bar, hw_bar⟩
    let ρ : ℝ := 1 / (2 * ((d : ℝ) + 1) ^ 2)
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hball_sub : ∀ v : Fin d → ℝ, ‖v - c‖ ≤ ρ → v ∈ K₀ := by
      intro v hv
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hρ_le : ρ ≤ 1 / (2 * ((d : ℝ) + 1)) := by
        dsimp [ρ]
        rw [one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
      have hcoord : ∀ i : Fin d, |v i - c i| ≤ ρ := fun i => by
        have := norm_le_pi_norm (v - c) i
        simpa [Real.norm_eq_abs] using le_trans this hv
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := (abs_le.mp (hcoord i)).1
        dsimp [c] at h1
        have h2 : 1 / (2 * ((d : ℝ) + 1)) = (1 / ((d : ℝ) + 1)) / 2 := by field_simp
        have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
        linarith
      · calc ∑ i : Fin d, v i
            ≤ ∑ _i : Fin d, (1 / ((d : ℝ) + 1) + ρ) :=
              Finset.sum_le_sum (fun i _ => by linarith [(abs_le.mp (hcoord i)).2])
          _ = (d : ℝ) * (1 / ((d : ℝ) + 1)) + (d : ℝ) * ρ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
          _ ≤ (d : ℝ) / ((d : ℝ) + 1) + ((d : ℝ) + 1) * ρ := by
              have hle : (d : ℝ) * ρ ≤ ((d : ℝ) + 1) * ρ := by nlinarith
              linarith [mul_one_div (d : ℝ) ((d : ℝ) + 1)]
          _ = (d : ℝ) / ((d : ℝ) + 1) + 1 / (2 * ((d : ℝ) + 1)) := by
              dsimp [ρ]; field_simp
          _ ≤ 1 := by
              rw [← sub_nonneg]
              have hident : 1 - ((d : ℝ) / ((d : ℝ) + 1) + 1 / (2 * ((d : ℝ) + 1))) =
                  1 / (2 * ((d : ℝ) + 1)) := by field_simp; ring
              rw [hident]; positivity
    have hc_mem : c ∈ K₀ := hball_sub c (by simp [hρ_pos.le])
    rw [continuous_iff_seqContinuous]
    intro xn x₀ hx_tend
    have hmix_cont := continuous_mix2_dirac_of_finParamContinuous hF ν_bar
    have hq_mix2 : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ),
        q (mix2 t ht0 ht1 ν_bar (dirac x)) = c + t • (f x - c) := by
      intro t ht0 ht1 x
      ext i
      rw [hq_expect]
      dsimp only
      rw [expect_mix2, expect_dirac]
      have hc_i : expect (fun y => f y i) ν_bar = c i := by
        have := congrFun hq_bar i; rwa [hq_expect] at this
      rw [hc_i]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hbdd : ∃ M : ℝ, 0 < M ∧ ∀ n, ‖f (xn n) - c‖ ≤ M := by
      by_contra hunb
      push_neg at hunb
      have hex_sub : ∀ k : ℕ, ∃ n ≥ k, max ρ ((k : ℝ) + 1) < ‖f (xn n) - c‖ := by
        intro k
        let B : ℝ := max (max ρ ((k : ℝ) + 1))
          ((Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (fun j => ‖f (xn j) - c‖))
        have hB_pos : 0 < B := lt_of_lt_of_le (lt_of_lt_of_le hρ_pos (le_max_left _ _)) (le_max_left _ _)
        obtain ⟨n, hn⟩ := hunb B hB_pos
        refine ⟨n, ?_, lt_of_le_of_lt (le_max_left _ _) hn⟩
        by_contra hlt
        push_neg at hlt
        have hle1 : ‖f (xn n) - c‖ ≤
            (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (fun j => ‖f (xn j) - c‖) :=
          Finset.le_sup' (f := fun j => ‖f (xn j) - c‖) (Finset.mem_range.mpr (by omega))
        have hle2 : (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (fun j => ‖f (xn j) - c‖) ≤ B :=
          le_max_right _ _
        linarith
      let φ : ℕ → ℕ := fun k => (hex_sub k).choose
      have hφ_ge : ∀ k, k ≤ φ k := fun k => (hex_sub k).choose_spec.1
      have hφ_big : ∀ k : ℕ, max ρ ((k : ℝ) + 1) < ‖f (xn (φ k)) - c‖ :=
        fun k => (hex_sub k).choose_spec.2
      have hφ_tend : Filter.Tendsto φ Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono hφ_ge Filter.tendsto_id
      let t_k : ℕ → Set.Icc (0 : ℝ) 1 := fun k =>
        ⟨ρ / ‖f (xn (φ k)) - c‖,
         div_nonneg hρ_pos.le (norm_nonneg _),
         (div_le_one (lt_of_lt_of_le hρ_pos (le_trans (le_max_left _ _) (hφ_big k).le))).mpr
           (le_trans (le_max_left _ _) (hφ_big k).le)⟩
      have htk_tend : Filter.Tendsto t_k Filter.atTop (nhds ⟨0, le_rfl, zero_le_one⟩) := by
        rw [tendsto_subtype_rng]
        refine squeeze_zero (fun k => (t_k k).2.1) (fun k => ?_)
          (by simpa using (tendsto_const_nhds (x := ρ)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hbig : (k : ℝ) + 1 < ‖f (xn (φ k)) - c‖ :=
          lt_of_le_of_lt (le_max_right _ _) (hφ_big k)
        calc ρ / ‖f (xn (φ k)) - c‖
            ≤ ρ / ((k : ℝ) + 1) := div_le_div_of_nonneg_left hρ_pos.le hk1 hbig.le
          _ = ρ * ((k : ℝ) + 1)⁻¹ := by ring
      let wk : ℕ → (Fin d → ℝ) := fun k => c + (t_k k).1 • (f (xn (φ k)) - c)
      have hwk_norm : ∀ k, ‖wk k - c‖ = ρ := by
        intro k
        have hpos : 0 < ‖f (xn (φ k)) - c‖ :=
          lt_of_lt_of_le hρ_pos (le_trans (le_max_left _ _) (hφ_big k).le)
        simp only [wk, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (t_k k).2.1]
        dsimp [t_k]
        exact div_mul_cancel₀ ρ hpos.ne'
      have hwk_mem : ∀ k, wk k ∈ K₀ := fun k => hball_sub (wk k) (hwk_norm k).le
      have hι_wk_tend : Filter.Tendsto (fun k => ι (wk k)) Filter.atTop (nhds (ι c)) := by
        have hpair : Filter.Tendsto (fun k => (t_k k, xn (φ k))) Filter.atTop
            (nhds (⟨0, le_rfl, zero_le_one⟩, x₀)) :=
          htk_tend.prodMk_nhds (hx_tend.comp hφ_tend)
        have ht := (hmix_cont.tendsto _).comp hpair
        have hlim : U (mix2 0 le_rfl zero_le_one ν_bar (dirac x₀)) = ι c := by
          rw [mix2_zero, hU_eq, hq_bar]
        rw [hlim] at ht
        have heq : (fun k => ι (wk k)) =
            fun k => U (mix2 (t_k k).1 (t_k k).2.1 (t_k k).2.2 ν_bar (dirac (xn (φ k)))) := by
          funext k; rw [hU_eq, hq_mix2]
        rwa [heq]
      have hwk_tend : Filter.Tendsto wk Filter.atTop (nhds c) :=
        tendsto_of_compact_inj_tendsto hK₀_comp hι_K₀_cont hι_K₀_inj hwk_mem hc_mem hι_wk_tend
      have hnorm0 : Filter.Tendsto (fun k => ‖wk k - c‖) Filter.atTop (nhds 0) := by
        simpa using (hwk_tend.sub (tendsto_const_nhds (x := c))).norm
      simp only [hwk_norm] at hnorm0
      have hρ0 : ρ = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm0
      linarith
    obtain ⟨M, hM_pos, hM_le⟩ := hbdd
    let M' := max M ‖f x₀ - c‖
    have hM'_pos : 0 < M' := lt_of_lt_of_le hM_pos (le_max_left _ _)
    let lam : ℝ := min (1 / 2) (ρ / (2 * M'))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hρ_pos (by linarith))
    have hlam_le1 : lam ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let wn : ℕ → (Fin d → ℝ) := fun n => c + lam • (f (xn n) - c)
    let w₀ : Fin d → ℝ := c + lam • (f x₀ - c)
    have hwn_mem : ∀ n, wn n ∈ K₀ := by
      intro n; refine hball_sub (wn n) ?_
      simp only [wn, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      calc lam * ‖f (xn n) - c‖
          ≤ (ρ / (2 * M')) * M' :=
            mul_le_mul (min_le_right _ _) (le_trans (hM_le n) (le_max_left _ _))
              (norm_nonneg _) (div_nonneg hρ_pos.le (by linarith))
        _ = ρ / 2 := by field_simp
        _ ≤ ρ := by linarith
    have hw₀_mem : w₀ ∈ K₀ := by
      refine hball_sub w₀ ?_
      simp only [w₀, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      calc lam * ‖f x₀ - c‖
          ≤ (ρ / (2 * M')) * M' :=
            mul_le_mul (min_le_right _ _) (le_max_right _ _)
              (norm_nonneg _) (div_nonneg hρ_pos.le (by linarith))
        _ = ρ / 2 := by field_simp
        _ ≤ ρ := by linarith
    have hι_wn_tend : Filter.Tendsto (fun n => ι (wn n)) Filter.atTop (nhds (ι w₀)) := by
      let lamIcc : Set.Icc (0 : ℝ) 1 := ⟨lam, hlam_pos.le, hlam_le1⟩
      have hpair : Filter.Tendsto (fun n => (lamIcc, xn n)) Filter.atTop (nhds (lamIcc, x₀)) :=
        (tendsto_const_nhds (x := lamIcc)).prodMk_nhds hx_tend
      have ht := (hmix_cont.tendsto _).comp hpair
      have heq_n : (fun n => ι (wn n)) =
          fun n => U (mix2 lam hlam_pos.le hlam_le1 ν_bar (dirac (xn n))) := by
        funext n; rw [hU_eq, hq_mix2]
      have heq_0 : ι w₀ = U (mix2 lam hlam_pos.le hlam_le1 ν_bar (dirac x₀)) := by
        rw [hU_eq, hq_mix2]
      rw [heq_n, heq_0]; exact ht
    have hwn_tend : Filter.Tendsto wn Filter.atTop (nhds w₀) :=
      tendsto_of_compact_inj_tendsto hK₀_comp hι_K₀_cont hι_K₀_inj hwn_mem hw₀_mem hι_wn_tend
    have hscaled : Filter.Tendsto (fun n => c + lam⁻¹ • (wn n - c)) Filter.atTop
        (nhds (c + lam⁻¹ • (w₀ - c))) :=
      tendsto_const_nhds.add ((hwn_tend.sub (tendsto_const_nhds (x := c))).const_smul lam⁻¹)
    have hsimp_n : ∀ n, c + lam⁻¹ • (wn n - c) = f (xn n) := by
      intro n; simp [wn, smul_smul, inv_mul_cancel₀ hlam_pos.ne']
    have hsimp_0 : c + lam⁻¹ • (w₀ - c) = f x₀ := by
      simp [w₀, smul_smul, inv_mul_cancel₀ hlam_pos.ne']
    simpa [hsimp_n, hsimp_0] using hscaled

-- Step 2 factored out polymorphically over V₀ (Borsuk-Ulam bound d ≤ m + basis of V₀)
private lemma theorem2_step2_fin_basis {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    {V₀ : Type} [AddCommGroup V₀] [Module ℝ V₀]
    (hF : FinParamContinuous U)
    (q₀ : ProbLaw → V₀)
    (hq₀_zero : q₀ (dirac 0) = 0)
    (hq₀_iff : ∀ ν μ : ProbLaw, U ν = U μ ↔ q₀ ν = q₀ μ)
    (hq₀_mix : ∀ {k : ℕ} (p : Fin k → ℝ) (hp : p ∈ stdSimplex ℝ (Fin k)) (νs : Fin k → ProbLaw),
      q₀ (mix p hp (fun _ => 0) νs) = ∑ i : Fin k, p i • q₀ (νs i))
    (hq₀_span : Submodule.span ℝ (Set.range q₀) = ⊤) :
    ∃ (d : ℕ) (_ : d ≤ m) (bV : Module.Basis (Fin d) ℝ V₀) (νs : Fin (d + 1) → ProbLaw),
      q₀ (νs 0) = 0 ∧ ∀ i : Fin d, q₀ (νs i.succ) = bV i := by
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent ℝ (Set.range q₀)
  rw [hq₀_span] at hspan_s
  have hno_emb : IsEmpty (Fin (m + 1) ↪ s) := by
    refine ⟨fun emb => ?_⟩
    have hex_ν : ∀ i : Fin (m + 1), ∃ ν : ProbLaw, q₀ ν = (emb i).1 :=
      fun i => hs_sub (emb i).2
    let νs : Fin (m + 2) → ProbLaw :=
      Fin.cons (dirac 0) (fun i => (hex_ν i).choose)
    let F : (Fin (m + 2) → ℝ) → (Fin m → ℝ) := fun t =>
      if h : t ∈ stdSimplex ℝ (Fin (m + 2)) then U (mix t h (fun _ => 0) νs) else 0
    have hF_cont : ContinuousOn F (stdSimplex ℝ (Fin (m + 2))) := by
      rw [continuousOn_iff_continuous_restrict]
      have heq : (stdSimplex ℝ (Fin (m + 2))).restrict F =
          fun t : stdSimplex ℝ (Fin (m + 2)) => U (mix t.1 t.2 (fun _ => 0) νs) := by
        funext t; simp [F, t.2]
      rw [heq]
      exact continuous_mix_of_finParamContinuous hF νs
    have hF_inj : Set.InjOn F (stdSimplex ℝ (Fin (m + 2))) := by
      intro t₁ ht₁ t₂ ht₂ hEq
      simp only [F, dif_pos ht₁, dif_pos ht₂] at hEq
      rw [hq₀_iff, hq₀_mix, hq₀_mix] at hEq
      have hdiff : ∑ i : Fin (m + 1), (t₁ i.succ - t₂ i.succ) • (emb i).1 = 0 := by
        have h1 : ∑ j : Fin (m + 2), t₁ j • q₀ (νs j) = ∑ i : Fin (m + 1), t₁ i.succ • (emb i).1 := by
          rw [Fin.sum_univ_succ]; simp only [νs, Fin.cons_zero, hq₀_zero, smul_zero, zero_add,
            Fin.cons_succ]
          exact Finset.sum_congr rfl (fun i _ => by rw [(hex_ν i).choose_spec])
        have h2 : ∑ j : Fin (m + 2), t₂ j • q₀ (νs j) = ∑ i : Fin (m + 1), t₂ i.succ • (emb i).1 := by
          rw [Fin.sum_univ_succ]; simp only [νs, Fin.cons_zero, hq₀_zero, smul_zero, zero_add,
            Fin.cons_succ]
          exact Finset.sum_congr rfl (fun i _ => by rw [(hex_ν i).choose_spec])
        rw [h1, h2] at hEq
        simp only [sub_smul, Finset.sum_sub_distrib, hEq, sub_self]
      have hli_emb : LinearIndependent ℝ (fun i : Fin (m + 1) => (emb i).1) :=
        hli_s.comp emb emb.injective
      rw [Fintype.linearIndependent_iff] at hli_emb
      have hsucc : ∀ i : Fin (m + 1), t₁ i.succ = t₂ i.succ :=
        fun i => sub_eq_zero.mp (hli_emb _ hdiff i)
      have h0 : t₁ 0 = t₂ 0 := by
        have s1 := ht₁.2; have s2 := ht₂.2
        rw [Fin.sum_univ_succ] at s1 s2
        have hsum_eq : ∑ i : Fin (m + 1), t₁ i.succ = ∑ i : Fin (m + 1), t₂ i.succ :=
          Finset.sum_congr rfl (fun i _ => hsucc i)
        linarith
      funext j
      exact Fin.cases h0 hsucc j
    exact no_continuous_inj_simplex m F hF_cont hF_inj
  have hs_fin : s.Finite := by
    by_contra hinf
    haveI : Infinite s := Set.infinite_coe_iff.mpr hinf
    exact hno_emb.false ((⟨Fin.val, Fin.val_injective⟩ : Fin (m + 1) ↪ ℕ).trans (Infinite.natEmbedding s))
  let sFin : Finset V₀ := hs_fin.toFinset
  let eqvS : Fin sFin.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe sFin)).symm.trans
    ⟨fun x : sFin => ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩,
     fun x : s => ⟨x.1, hs_fin.mem_toFinset.mpr x.2⟩,
     fun _ => rfl, fun _ => rfl⟩
  have hd_le : sFin.card ≤ m := by
    by_contra hgt
    push_neg at hgt
    let emb : Fin (m + 1) ↪ s :=
      ⟨fun i => eqvS ⟨i.1, lt_of_lt_of_le i.2 hgt⟩,
       fun a b h => Fin.ext (by have := eqvS.injective h; simpa using congrArg Fin.val this)⟩
    exact hno_emb.false emb
  let bV : Module.Basis (Fin sFin.card) ℝ V₀ := Module.Basis.mk
    (v := fun i => (eqvS i).1)
    (hli_s.comp eqvS eqvS.injective)
    (by
      have hrg : Set.range (fun i => (eqvS i).1) = s := by
        ext v; constructor
        · rintro ⟨i, rfl⟩; exact (eqvS i).2
        · intro hv; exact ⟨eqvS.symm ⟨v, hv⟩, by simp⟩
      rw [hrg]; exact hspan_s.ge)
  have hex_ν : ∀ i : Fin sFin.card, ∃ ν : ProbLaw, q₀ ν = (eqvS i).1 :=
    fun i => hs_sub (eqvS i).2
  let νs : Fin (sFin.card + 1) → ProbLaw := Fin.cons (dirac 0) (fun i => (hex_ν i).choose)
  refine ⟨sFin.card, hd_le, bV, νs, ?_, ?_⟩
  · dsimp only [νs]; rw [Fin.cons_zero, hq₀_zero]
  · intro i
    dsimp only [νs]
    rw [Fin.cons_succ, (hex_ν i).choose_spec, Module.Basis.mk_apply]

-- Steps 1-3 factored out so local definitions stay opaque during Steps 4-5
private lemma theorem2_steps123_coord {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hB : BellmanClosed U) (hF : FinParamContinuous U) :
    ∃ (d : ℕ) (_ : d ≤ m) (q : ProbLaw → Fin d → ℝ) (f : ℝ → Fin d → ℝ)
      (ι : (Fin d → ℝ) → Fin m → ℝ) (νs : Fin (d + 1) → ProbLaw),
      (∀ ν, q ν = fun j => expect (fun x => f x j) ν) ∧
      (∀ {k : ℕ} (p : Fin k → ℝ) (hp : p ∈ stdSimplex ℝ (Fin k)) (μs : Fin k → ProbLaw),
        q (mix p hp (fun _ => 0) μs) = ∑ i : Fin k, p i • q (μs i)) ∧
      Set.range q = convexHull ℝ (Set.range f) ∧
      (∀ ν, U ν = ι (q ν)) ∧
      Set.InjOn ι (convexHull ℝ (Set.range f)) ∧
      LinearIndependent ℝ (Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)) ∧
      (∀ r : ℝ,
        ∀ g ∈ Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j))),
        (fun x => g (x + r)) ∈ Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))) ∧
      q (νs 0) = 0 ∧
      (∀ i : Fin d, q (νs i.succ) = Pi.single (M := fun _ => ℝ) i (1 : ℝ)) := by
  have hU : TransInvConvexCongr U := (bellmanClosed_iff_transInv_convexCongr U).mp hB
  have hM : MixtureContinuous U := mixtureContinuous_of_finParamContinuous hF
  obtain ⟨_, hI_ker, hI_shift, hI_iff⟩ := mixtureContinuous_implies_cancellative U hB hM
  let I : Submodule ℝ SignedMeas :=
    Submodule.span ℝ {v : SignedMeas | ∃ ν μ : ProbLaw, U ν = U μ ∧ v = ν.1 - μ.1}
  -- Quotient vector space V₀ := ker(auḡ : SignedMeas ⧸ I → ℝ)
  let augBar : (SignedMeas ⧸ I) →ₗ[ℝ] ℝ := I.liftQ aug hI_ker
  let V₀ : Submodule ℝ (SignedMeas ⧸ I) := LinearMap.ker augBar
  let q₀ : ProbLaw → V₀ := fun ν =>
    ⟨Submodule.Quotient.mk (ν.1 - (dirac 0).1), by
      simp [V₀, augBar, map_sub, ν.aug_eq, (dirac 0).aug_eq]⟩
  have hq₀_zero : q₀ (dirac 0) = 0 := by
    apply Subtype.ext; simp [q₀]
  have hq₀_iff : ∀ ν μ : ProbLaw, U ν = U μ ↔ q₀ ν = q₀ μ := by
    intro ν μ
    rw [hI_iff ν μ]
    constructor
    · intro h
      apply Subtype.ext
      change Submodule.Quotient.mk (ν.1 - (dirac 0).1) = Submodule.Quotient.mk (μ.1 - (dirac 0).1)
      rw [Submodule.Quotient.eq]
      have : (ν.1 - (dirac 0).1) - (μ.1 - (dirac 0).1) = ν.1 - μ.1 := by abel
      rwa [this]
    · intro h
      have h1 : Submodule.Quotient.mk (p := I) (ν.1 - (dirac 0).1) =
          Submodule.Quotient.mk (p := I) (μ.1 - (dirac 0).1) := congrArg Subtype.val h
      rw [Submodule.Quotient.eq] at h1
      have : (ν.1 - (dirac 0).1) - (μ.1 - (dirac 0).1) = ν.1 - μ.1 := by abel
      rwa [this] at h1
  have hq₀_mix : ∀ {k : ℕ} (p : Fin k → ℝ) (hp : p ∈ stdSimplex ℝ (Fin k)) (νs : Fin k → ProbLaw),
      q₀ (mix p hp (fun _ => 0) νs) = ∑ i : Fin k, p i • q₀ (νs i) := by
    intro k p hp νs
    apply Subtype.ext
    have hcoe : ∀ s : Finset (Fin k),
        (∑ i ∈ s, p i • q₀ (νs i)).1 =
        Submodule.Quotient.mk (p := I) (∑ i ∈ s, p i • ((νs i).1 - (dirac 0).1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Submodule.coe_smul,
          ih, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
    rw [hcoe]
    change Submodule.Quotient.mk (p := I) ((mix p hp (fun _ => 0) νs).1 - (dirac 0).1) = _
    congr 1
    simp only [mix, shift_zero, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp.2, one_smul]
  have hq₀_span : Submodule.span ℝ (Set.range q₀) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ _
    obtain ⟨μ, rfl⟩ := Submodule.Quotient.mk_surjective I v
    have haug0 : aug μ = 0 := by simpa [V₀, augBar] using hv
    have hμ_eq : μ = ∑ x ∈ μ.support, μ x • ((dirac x).1 - (dirac 0).1) := by
      rw [Finset.sum_congr rfl (fun x _ => smul_sub (μ x) (dirac x).1 (dirac 0).1),
        Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hsum0 : ∑ x ∈ μ.support, μ x = 0 := by
        change μ.sum (fun _ p => p) = 0; rw [← aug_apply, haug0]
      rw [hsum0, zero_smul, sub_zero]
      ext y
      simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, dirac_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hy : y ∈ μ.support
      · rw [Finset.sum_eq_single y (fun b _ hne => by simp [hne]) (fun h => absurd hy h)]; simp
      · have hy0 : μ y = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hy
        rw [hy0]; symm
        exact Finset.sum_eq_zero (fun b hb => if_neg (fun h => hy (by rw [← h]; exact hb)))
    have hveq : (⟨Submodule.Quotient.mk μ, hv⟩ : V₀) =
        ∑ x ∈ μ.support, μ x • q₀ (dirac x) := by
      apply Subtype.ext
      have hcoe : ∀ s : Finset ℝ,
          (∑ x ∈ s, μ x • q₀ (dirac x)).1 =
          Submodule.Quotient.mk (p := I) (∑ x ∈ s, μ x • ((dirac x).1 - (dirac 0).1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Submodule.coe_smul,
            ih, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
      rw [hcoe, ← hμ_eq]
    rw [hveq]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨dirac x, rfl⟩))
  -- Step 2: Apply polymorphic theorem2_step2_fin_basis (Borsuk-Ulam bound d ≤ m + basis bV + νs)
  obtain ⟨d, hd_le, bV, νs, hνs0, hνs_succ⟩ :=
    theorem2_step2_fin_basis hF q₀ hq₀_zero hq₀_iff hq₀_mix hq₀_span
  let e : V₀ ≃ₗ[ℝ] (Fin d → ℝ) := bV.equivFun
  let q : ProbLaw → (Fin d → ℝ) := fun ν => e (q₀ ν)
  let f : ℝ → (Fin d → ℝ) := fun x => q (dirac x)
  have hf0 : f 0 = 0 := by simp [f, q, hq₀_zero]
  have hq_expect : ∀ ν : ProbLaw, q ν = fun j => expect (fun x => f x j) ν := by
    intro ν
    have hν_eq : ν.1 - (dirac 0).1 = ∑ x ∈ supp ν, ν.1 x • ((dirac x).1 - (dirac 0).1) := by
      have hνsum : ∑ x ∈ supp ν, ν.1 x = 1 := ν.sum_eq
      rw [Finset.sum_congr rfl (fun x _ => smul_sub (ν.1 x) (dirac x).1 (dirac 0).1),
        Finset.sum_sub_distrib, ← Finset.sum_smul, hνsum, one_smul]
      congr 1; ext y
      simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, dirac_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hy : y ∈ supp ν
      · rw [Finset.sum_eq_single y (fun b _ hne => by simp [hne]) (fun h => absurd hy h)]; simp
      · have hy0 : ν.1 y = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hy; exact hy
        rw [hy0]; symm
        exact Finset.sum_eq_zero (fun b hb => if_neg (fun h => hy (by rw [← h]; exact hb)))
    have hq₀_eq : q₀ ν = ∑ x ∈ supp ν, ν.1 x • q₀ (dirac x) := by
      apply Subtype.ext
      have hcoe : ∀ t : Finset ℝ,
          (∑ x ∈ t, ν.1 x • q₀ (dirac x)).1 =
          Submodule.Quotient.mk (p := I) (∑ x ∈ t, ν.1 x • ((dirac x).1 - (dirac 0).1)) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Submodule.coe_smul,
            ih, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
      rw [hcoe, ← hν_eq]
    ext j
    have heq := congrFun (congrArg e hq₀_eq) j
    simpa [q, f, expect, Finsupp.sum, supp, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using heq
  have hQ_eq : Set.range q = convexHull ℝ (Set.range f) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨ν, rfl⟩
      have heq : q ν = ∑ x ∈ supp ν, ν.1 x • f x := by
        ext j; rw [hq_expect]; simp [expect, Finsupp.sum, supp]
      rw [heq]
      exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
        (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)
    · refine convexHull_min (fun _ ⟨x, hx⟩ => ⟨dirac x, by rw [← hx]⟩) ?_
      rintro _ ⟨ν, rfl⟩ _ ⟨μ, rfl⟩ a b ha hb hab
      have ha1 : a ≤ 1 := by linarith
      refine ⟨mix2 b hb (by linarith) ν μ, ?_⟩
      ext j
      rw [hq_expect, hq_expect, hq_expect]
      dsimp only
      rw [expect_mix2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : 1 - b = a := by linarith
      rw [this]
  -- Define ι : (Fin d → ℝ) → (Fin m → ℝ)
  let ι : (Fin d → ℝ) → (Fin m → ℝ) := fun y =>
    if h : y ∈ Set.range q then U h.choose else 0
  have hU_eq : ∀ ν : ProbLaw, U ν = ι (q ν) := by
    intro ν
    have hmem : q ν ∈ Set.range q := ⟨ν, rfl⟩
    simp only [ι, dif_pos hmem]
    have heq : q hmem.choose = q ν := hmem.choose_spec
    have hq0 : q₀ hmem.choose = q₀ ν := e.injective heq
    exact ((hq₀_iff _ _).mpr hq0).symm
  have hι_inj : Set.InjOn ι (convexHull ℝ (Set.range f)) := by
    rw [← hQ_eq]
    rintro _ ⟨ν, rfl⟩ _ ⟨μ, rfl⟩ hEq
    rw [← hU_eq ν, ← hU_eq μ] at hEq
    exact congrArg e ((hq₀_iff ν μ).mp hEq)
  -- Linear independence of (1, f_1, ..., f_d)
  have hli_f : LinearIndependent ℝ (Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c 0 = 0 := by
      have h0 := congrFun hc 0
      rw [Fin.sum_univ_succ] at h0
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ,
        smul_eq_mul, mul_one, hf0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
      exact h0
    have hrest : ∀ j : Fin d, c j.succ = 0 := by
      have hlin0 : ∀ v : V₀, ∑ j : Fin d, c j.succ * e v j = 0 := by
        let φ : V₀ →ₗ[ℝ] ℝ :=
          { toFun := fun v => ∑ j : Fin d, c j.succ * e v j
            map_add' := fun u v => by simp [map_add, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r v => by
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by ring) }
        have hker : Submodule.span ℝ (Set.range q₀) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]
          rintro _ ⟨ν, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
          have heq : ∀ j : Fin d, e (q₀ ν) j = expect (fun x => f x j) ν :=
            fun j => congrFun (hq_expect ν) j
          simp only [heq, expect, Finsupp.sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero (fun x _ => ?_)
          have hx := congrFun hc x
          rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hx
          simp only [Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul, Pi.zero_apply] at hx
          have h1 : ∑ j : Fin d, c j.succ * (ν.1 x * f x j) = ν.1 x * ∑ j : Fin d, c j.succ * f x j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
          rw [h1, hx, mul_zero]
        rw [hq₀_span] at hker
        intro v; exact hker trivial
      intro j
      have hj := hlin0 (bV j)
      have hej : ∀ k : Fin d, e (bV j) k = if j = k then 1 else 0 := by
        intro k
        simp [e, bV.equivFun_self]
      simp only [hej, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
      exact hj
    intro i; exact Fin.cases hc0 hrest i
  -- Translation invariance of W
  let W : Submodule ℝ (ℝ → ℝ) :=
    Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))
  have hW_trans : ∀ r : ℝ, ∀ g ∈ W, (fun x => g (x + r)) ∈ W := by
    intro r
    -- Induced linear map Tr_V : V₀ →ₗ[ℝ] V₀ from shiftLin r
    have hshift_ker : ∀ μ : SignedMeas, μ ∈ I → shiftLin r μ ∈ I := hI_shift r
    let shiftQ : (SignedMeas ⧸ I) →ₗ[ℝ] (SignedMeas ⧸ I) :=
      Submodule.mapQ I I (shiftLin r) (fun x hx => hshift_ker x hx)
    have hshiftQ_V0 : ∀ v : V₀, shiftQ v.1 ∈ V₀ := by
      rintro ⟨v, hv⟩
      obtain ⟨μ, rfl⟩ := Submodule.Quotient.mk_surjective I v
      simp only [V₀, LinearMap.mem_ker, augBar, shiftQ, Submodule.mapQ_apply, Submodule.liftQ_apply,
        aug_shiftLin] at hv ⊢
      exact hv
    let TrV : V₀ →ₗ[ℝ] V₀ :=
      { toFun := fun v => ⟨shiftQ v.1, hshiftQ_V0 v⟩
        map_add' := fun u v => Subtype.ext (map_add shiftQ u.1 v.1)
        map_smul' := fun a v => Subtype.ext (map_smul shiftQ a v.1) }
    let A_r : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := e.toLinearMap.comp (TrV.comp e.symm.toLinearMap)
    have hf_shift : ∀ x : ℝ, f (x + r) = A_r (f x) + f r := by
      intro x
      have htr : TrV (q₀ (dirac x)) = q₀ (dirac (x + r)) - q₀ (dirac r) := by
        apply Subtype.ext
        change Submodule.Quotient.mk (shiftLin r ((dirac x).1 - (dirac 0).1)) =
          Submodule.Quotient.mk ((dirac (x + r)).1 - (dirac 0).1) -
          Submodule.Quotient.mk ((dirac r).1 - (dirac 0).1)
        rw [← Submodule.Quotient.mk_sub, map_sub]
        have hs1 : shiftLin r (dirac x).1 = (dirac (x + r)).1 :=
          congrArg Subtype.val (shift_dirac r x)
        have hs2 : shiftLin r (dirac 0).1 = (dirac r).1 := by
          simpa using congrArg Subtype.val (shift_dirac r 0)
        rw [hs1, hs2]
        congr 1; abel
      have h1 : A_r (f x) = e (TrV (q₀ (dirac x))) := by simp [A_r, f, q]
      rw [h1, htr, map_sub]
      simp [f, q]
    let S_t : Submodule ℝ (ℝ → ℝ) :=
      { carrier := {g | (fun x => g (x + r)) ∈ W}
        add_mem' := fun h1 h2 => Submodule.add_mem W h1 h2
        zero_mem' := Submodule.zero_mem W
        smul_mem' := fun a _ h => Submodule.smul_mem W a h }
    have hle : W ≤ S_t := by
      rw [Submodule.span_le]
      rintro g (rfl | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have hdecomp : (fun x => f (x + r) j) =
            (f r j) • (fun _ : ℝ => (1 : ℝ)) +
            ∑ k : Fin d, (A_r (Pi.single k 1) j) • (fun x => f x k) := by
          funext x
          rw [hf_shift x]
          have hfx_exp : f x = ∑ k : Fin d, f x k • Pi.single (M := fun _ => ℝ) k (1 : ℝ) := by
            ext l; simp [Finset.sum_apply, Pi.single_apply]
          have hAr : A_r (f x) j = ∑ k : Fin d, f x k * A_r (Pi.single (M := fun _ => ℝ) k (1 : ℝ)) j := by
            conv_lhs => rw [hfx_exp]
            simp [map_sum, map_smul, Finset.sum_apply]
          simp only [Pi.add_apply, hAr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one]
          rw [add_comm]; congr 1
          exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
        change (fun x => f (x + r) j) ∈ W
        rw [hdecomp]
        exact Submodule.add_mem W
          (Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.sum_mem W (fun k _ => Submodule.smul_mem W _
            (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩))))
    exact fun g hg => hle hg
  have hq_νs0 : q (νs 0) = 0 := by
    dsimp only [q]
    rw [hνs0, map_zero]
  have hq_νss : ∀ i : Fin d, q (νs i.succ) = Pi.single (M := fun _ => ℝ) i (1 : ℝ) := by
    intro i
    dsimp only [q]
    rw [hνs_succ i]
    ext k
    simp [e, bV.equivFun_self, Pi.single_apply, eq_comm]
  have hq_mix : ∀ {k : ℕ} (p : Fin k → ℝ) (hp : p ∈ stdSimplex ℝ (Fin k)) (μs : Fin k → ProbLaw),
      q (mix p hp (fun _ => 0) μs) = ∑ i : Fin k, p i • q (μs i) := by
    intro k p hp μs
    dsimp only [q]
    rw [hq₀_mix p hp μs, map_sum]
    exact Finset.sum_congr rfl (fun j _ => map_smul e (p j) (q₀ (μs j)))
  exact ⟨d, hd_le, q, f, ι, νs, hq_expect, hq_mix, hQ_eq, hU_eq, hι_inj, hli_f, hW_trans,
    hq_νs0, hq_νss⟩

-- Forward direction: (A) implies (C)
lemma theorem2_A_implies_C {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hB : BellmanClosed U) (hF : FinParamContinuous U) :
    HasExpPolyRep U := by
  obtain ⟨d, hd_le, q, f, ι, νs, hq_expect, hq_mix, hQ_eq, hU_eq, hι_inj, hli_f, hW_trans,
    hq_νs0, hq_νss⟩ := theorem2_steps123_coord hB hF
  let W : Submodule ℝ (ℝ → ℝ) :=
    Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))
  -- Step 4: Continuity of f : ℝ → Fin d → ℝ (via standalone theorem2_step4_f_cont)
  have hf_cont : Continuous f :=
    theorem2_step4_f_cont hF q f ι hq_expect hq_mix hU_eq
      (fun a ha b hb h => hι_inj (hQ_eq ▸ ha) (hQ_eq ▸ hb) h) νs hq_νs0 hq_νss
  -- Step 5: Apply Lemma 4.3 to W and prove continuity of ι on convexHull (f '' K) via Caratheodory
  let gFun : Fin (d + 1) → (ℝ → ℝ) := Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)
  have hrange_g : Set.range gFun =
      Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)) := by
    ext h; simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (rfl | ⟨j, rfl⟩); exact ⟨0, rfl⟩; exact ⟨j.succ, rfl⟩
  let bW : Module.Basis (Fin (d + 1)) ℝ W :=
    Module.Basis.mk
      (v := fun i => ⟨gFun i, Submodule.subset_span (hrange_g ▸ Set.mem_range_self i)⟩)
      (by
        rw [Fintype.linearIndependent_iff] at hli_f ⊢
        intro c hc
        apply hli_f c
        have h1 : (∑ i : Fin (d + 1), c i • (⟨gFun i, Submodule.subset_span (hrange_g ▸ Set.mem_range_self i)⟩ : W)).1 = 0 := by
          rw [hc]; rfl
        simpa [Submodule.coe_sum] using h1)
      (by
        rw [top_le_iff, eq_top_iff]
        rintro ⟨h, hh⟩ _
        have hh' : h ∈ Submodule.span ℝ (Set.range gFun) := by rwa [hrange_g]
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hh'
        obtain ⟨c, rfl⟩ := hh'
        have heq : (⟨c.sum (fun i a => a • gFun i), hh⟩ : W) =
            ∑ i : Fin (d + 1), c i • (⟨gFun i, Submodule.subset_span (hrange_g ▸ Set.mem_range_self i)⟩ : W) := by
          apply Subtype.ext
          change c.sum (fun i a => a • gFun i) =
            (∑ i : Fin (d + 1), c i • (⟨gFun i, Submodule.subset_span (hrange_g ▸ Set.mem_range_self i)⟩ : W)).1
          rw [Finsupp.sum_fintype c (fun i a => a • gFun i) (fun _ => zero_smul _ _)]
          simp
        rw [heq]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))
  haveI : Module.Finite ℝ W := Module.Finite.of_basis bW
  have hW_dim : Module.finrank ℝ W = d + 1 := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hW_cont : ∀ g ∈ W, Continuous g := by
    let Sc : Submodule ℝ (ℝ → ℝ) :=
      { carrier := {g | Continuous g}
        add_mem' := fun h1 h2 => h1.add h2
        zero_mem' := continuous_const
        smul_mem' := fun _ _ h => continuous_const.mul h }
    have hle : W ≤ Sc := by
      rw [Submodule.span_le]
      rintro g (rfl | ⟨j, rfl⟩)
      · exact continuous_const
      · exact (continuous_apply j).comp hf_cont
    exact fun g hg => hle hg
  have hW_one : (fun _ : ℝ => (1 : ℝ)) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨_, pairs, mult, hvalid, h00, hdim_eq, hW_eq⟩ :=
    lemma4_3_classification W hW_dim hW_cont hW_one hW_trans
  -- Continuity of ι on convexHull ℝ (f '' K) for every compact K
  have hι_K_cont : ∀ K : Set ℝ, IsCompact K → ContinuousOn ι (convexHull ℝ (f '' K)) := by
    intro K hK
    haveI : CompactSpace (stdSimplex ℝ (Fin (d + 1))) :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex (Fin (d + 1)))
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ψ : stdSimplex ℝ (Fin (d + 1)) × (Fin (d + 1) → K) → (Fin d → ℝ) :=
      fun px => ∑ i : Fin (d + 1), px.1.1 i • f (px.2 i).1
    have hψ_cont : Continuous ψ :=
      continuous_finset_sum Finset.univ (fun i _ =>
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
          (hf_cont.comp (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))
    have hψ_range : Set.range ψ = convexHull ℝ (f '' K) := by
      ext y; constructor
      · rintro ⟨⟨p, x⟩, rfl⟩
        exact (convex_convexHull ℝ _).sum_mem (fun i _ => p.2.1 i) p.2.2
          (fun i _ => subset_convexHull ℝ _ ⟨(x i).1, (x i).2, rfl⟩)
      · intro hy
        obtain ⟨p, v, hv, rfl⟩ := caratheodory_fin d (f '' K) hy
        let x : Fin (d + 1) → K := fun i => ⟨(hv i).choose, (hv i).choose_spec.1⟩
        refine ⟨⟨p, x⟩, ?_⟩
        dsimp [ψ]
        exact Finset.sum_congr rfl (fun i _ => by rw [(hv i).choose_spec.2])
    have hcomp_cont : Continuous (ι ∘ ψ) := by
      let emb : stdSimplex ℝ (Fin (d + 1)) × (Fin (d + 1) → K) →
          stdSimplex ℝ (Fin (d + 1)) × (Fin (d + 1) → ℝ) :=
        fun px => (px.1, fun i => (px.2 i).1)
      have hemb_cont : Continuous emb :=
        continuous_fst.prodMk (continuous_pi (fun i =>
          continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))
      have heq : ι ∘ ψ = (fun px => U (piParam (d + 1) px)) ∘ emb := by
        funext px
        simp only [Function.comp_apply, hU_eq]
        congr 1; ext j
        rw [hq_expect]
        dsimp only
        rw [expect_piParam]
        simp [ψ, emb, Finset.sum_apply]
      rw [heq]
      exact (hF (d + 1)).comp hemb_cont
    exact continuousOn_of_compact_surj hψ_cont hψ_range hcomp_cont
  exact ⟨d, hd_le, f, pairs, mult, ι, hli_f, hvalid, h00, hdim_eq, hW_eq, hι_inj, hι_K_cont,
    fun ν => by rw [hU_eq, hq_expect]⟩

-- Theorem 2: Complete Equivalence (A) ↔ (B) ↔ (C) + Exact Matrix Exponential Recursion (4.2)
theorem theorem2_continuous_characterization {m : ℕ} (U : ProbLaw → Fin m → ℝ) :
    ((BellmanClosed U ∧ FinParamContinuous U) ↔ (BellmanClosed U ∧ BoundedSuppWeakContinuous U)) ∧
    ((BellmanClosed U ∧ FinParamContinuous U) ↔ HasExpPolyRep U) := by
  have h1 : (BellmanClosed U ∧ FinParamContinuous U) → HasExpPolyRep U :=
    fun ⟨hB, hF⟩ => theorem2_A_implies_C hB hF
  have h2 : HasExpPolyRep U → (BellmanClosed U ∧ BoundedSuppWeakContinuous U) :=
    theorem2_C_implies_B
  have h3 : (BellmanClosed U ∧ BoundedSuppWeakContinuous U) → (BellmanClosed U ∧ FinParamContinuous U) :=
    fun ⟨hB, hBSWC⟩ => ⟨hB, finParamContinuous_of_boundedSuppWeakContinuous hBSWC⟩
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, ⟨h1, fun h => h3 (h2 h)⟩⟩

-- Part 5: Growth Characterization of Exponential-Polynomial Subspaces (for Theorems 3A & 3B)

-- Helper: sequence x_n with cos(ω x_n) = 1, α x_n = |α| * n * step, |x_n| = n * step (step > 0)
private lemma cos_one_seq (α ω : ℝ) (hω0 : 0 ≤ ω) (n : ℕ) :
    let step : ℝ := if ω = 0 then 1 else 2 * Real.pi / ω
    let x : ℝ := (if 0 ≤ α then (n : ℝ) else -(n : ℝ)) * step
    0 < step ∧ Real.cos (ω * x) = 1 ∧ α * x = |α| * ((n : ℝ) * step) ∧ |x| = (n : ℝ) * step := by
  intro step x
  have hstep : 0 < step := by
    dsimp [step]; split_ifs with hω
    · positivity
    · exact div_pos (by positivity) (lt_of_le_of_ne hω0 (Ne.symm hω))
  have hcos : Real.cos (ω * x) = 1 := by
    by_cases hω : ω = 0
    · simp [hω]
    · have hmul : ω * step = 2 * Real.pi := by
        dsimp [step]; rw [if_neg hω]; field_simp [hω]
      by_cases hα : 0 ≤ α
      · have harg : ω * x = (n : ℝ) * (2 * Real.pi) := by
          dsimp [x]; rw [if_pos hα]; linear_combination (n : ℝ) * hmul
        rw [harg]; simpa [mul_comm] using Real.cos_nat_mul_two_pi n
      · have harg : ω * x = -((n : ℝ) * (2 * Real.pi)) := by
          dsimp [x]; rw [if_neg hα]; linear_combination -(n : ℝ) * hmul
        rw [harg, Real.cos_neg]; simpa [mul_comm] using Real.cos_nat_mul_two_pi n
  have hαx : α * x = |α| * ((n : ℝ) * step) := by
    dsimp [x]; split_ifs with hα
    · rw [abs_of_nonneg hα]
    · rw [abs_of_neg (lt_of_not_ge hα)]; ring
  have habs : |x| = (n : ℝ) * step := by
    dsimp [x]; split_ifs with hα
    · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hstep.le)]
    · rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hstep.le)]
  exact ⟨hstep, hcos, hαx, habs⟩

-- Boundedness forces pure trigonometric polynomials (α = 0, mult = 1)
lemma expPoly_bounded_forces (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (hvalid : ∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p)
    (hbdd : ∀ g ∈ ExpPolySubspace pairs mult, ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C) :
    ∀ p ∈ pairs, p.1 = 0 ∧ mult p = 1 := by
  intro ⟨α, ω⟩ hp
  obtain ⟨hω0, hm1⟩ := hvalid (α, ω) hp
  dsimp only at hω0
  have hmem_cos : ∀ ℓ < mult (α, ω), realBlockCos α ω ℓ ∈ ExpPolySubspace pairs mult := by
    intro ℓ hℓ
    rcases eq_or_lt_of_le hω0 with h0 | hpos
    · rw [← h0]; exact Submodule.subset_span (Or.inl ⟨(α, ω), hp, h0.symm, ℓ, hℓ, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨(α, ω), hp, hpos, ℓ, hℓ, Or.inl rfl⟩)
  have hα0 : α = 0 := by
    by_contra hne
    have hα_pos : 0 < |α| := abs_pos.mpr hne
    obtain ⟨C, hC⟩ := hbdd (realBlockCos α ω 0) (hmem_cos 0 hm1)
    let step : ℝ := if ω = 0 then 1 else 2 * Real.pi / ω
    have hstep : 0 < step := (cos_one_seq α ω hω0 0).1
    obtain ⟨n, hn⟩ := exists_nat_gt ((max C 0) / (|α| * step))
    obtain ⟨_, hcos, hαx, _⟩ := cos_one_seq α ω hω0 n
    let x : ℝ := (if 0 ≤ α then (n : ℝ) else -(n : ℝ)) * step
    have hval : realBlockCos α ω 0 x = Real.exp (|α| * ((n : ℝ) * step)) := by
      dsimp only [realBlockCos, x, step]
      rw [pow_zero, one_mul, hcos, mul_one, hαx]
    have hge : 1 + |α| * ((n : ℝ) * step) ≤ Real.exp (|α| * ((n : ℝ) * step)) := by
      linarith [Real.add_one_le_exp (|α| * ((n : ℝ) * step))]
    have hbig : max C 0 < |α| * ((n : ℝ) * step) := by
      have := (div_lt_iff₀ (mul_pos hα_pos hstep)).mp hn
      linarith
    have hleC := hC x
    rw [hval, abs_of_pos (Real.exp_pos _)] at hleC
    linarith [le_max_left C 0]
  have hm_eq : mult (α, ω) = 1 := by
    by_contra hne
    have hm2 : 1 < mult (α, ω) := by omega
    obtain ⟨C, hC⟩ := hbdd (realBlockCos α ω 1) (hmem_cos 1 hm2)
    let step : ℝ := if ω = 0 then 1 else 2 * Real.pi / ω
    have hstep : 0 < step := (cos_one_seq α ω hω0 0).1
    obtain ⟨n, hn⟩ := exists_nat_gt ((max C 0) / step)
    obtain ⟨_, hcos, _, habs⟩ := cos_one_seq α ω hω0 n
    let x : ℝ := (if 0 ≤ α then (n : ℝ) else -(n : ℝ)) * step
    have hval : |realBlockCos α ω 1 x| = (n : ℝ) * step := by
      dsimp only [realBlockCos, x, step]
      rw [pow_one, hcos, mul_one, abs_mul, habs, hα0, zero_mul, Real.exp_zero, abs_one, mul_one]
    have hbig : max C 0 < (n : ℝ) * step := (div_lt_iff₀ hstep).mp hn
    have hleC := hC x
    rw [hval] at hleC
    linarith [le_max_left C 0]
  exact ⟨hα0, hm_eq⟩

-- Polynomial growth O(1 + |x|^p) (p ≥ 1) forces α = 0 and mult ≤ ⌊p⌋ + 1
lemma expPoly_polyGrowth_forces {p : ℝ} (hp1 : 1 ≤ p)
    (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (hvalid : ∀ q ∈ pairs, 0 ≤ q.2 ∧ 1 ≤ mult q)
    (hgrow : ∀ g ∈ ExpPolySubspace pairs mult, ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C * (1 + |x| ^ p)) :
    ∀ q ∈ pairs, q.1 = 0 ∧ mult q ≤ Nat.floor p + 1 := by
  intro ⟨α, ω⟩ hq
  obtain ⟨hω0, hm1⟩ := hvalid (α, ω) hq
  dsimp only at hω0
  have hmem_cos : ∀ ℓ < mult (α, ω), realBlockCos α ω ℓ ∈ ExpPolySubspace pairs mult := by
    intro ℓ hℓ
    rcases eq_or_lt_of_le hω0 with h0 | hpos
    · rw [← h0]; exact Submodule.subset_span (Or.inl ⟨(α, ω), hq, h0.symm, ℓ, hℓ, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨(α, ω), hq, hpos, ℓ, hℓ, Or.inl rfl⟩)
  let N : ℕ := Nat.floor p + 1
  have hp_lt_N : p < (N : ℝ) := by exact_mod_cast Nat.lt_floor_add_one p
  have hp0 : 0 ≤ p := by linarith
  have hα0 : α = 0 := by
    by_contra hne
    have hα_pos : 0 < |α| := abs_pos.mpr hne
    obtain ⟨C, hC⟩ := hgrow (realBlockCos α ω 0) (hmem_cos 0 hm1)
    let C' := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right C 1)
    let step : ℝ := if ω = 0 then 1 else 2 * Real.pi / ω
    have hstep : 0 < step := (cos_one_seq α ω hω0 0).1
    let K : ℕ := N + 1
    let M0 : ℝ := max (1 / step) ((2 * C' * (Nat.factorial K : ℝ)) / (|α| ^ K * step))
    obtain ⟨n, hn⟩ := exists_nat_gt M0
    obtain ⟨_, hcos, hαx, habs⟩ := cos_one_seq α ω hω0 n
    let x : ℝ := (if 0 ≤ α then (n : ℝ) else -(n : ℝ)) * step
    let t : ℝ := (n : ℝ) * step
    have ht_ge1 : 1 ≤ t := by
      have h1 : 1 / step < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      exact ((div_lt_iff₀ hstep).mp h1).le
    have htp_le : 1 + t ^ p ≤ 2 * t ^ N := by
      have ht_pow : t ^ p ≤ t ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_ge1 hp_lt_N.le
      have h1_le : (1 : ℝ) ≤ t ^ N := one_le_pow₀ ht_ge1
      rw [Real.rpow_natCast] at ht_pow
      linarith
    have hexp_ge : (|α| * t) ^ K / (Nat.factorial K : ℝ) ≤ Real.exp (|α| * t) :=
      Real.pow_div_factorial_le_exp (|α| * t) (mul_nonneg hα_pos.le (by linarith)) K
    have hval : |realBlockCos α ω 0 x| = Real.exp (|α| * t) := by
      dsimp only [realBlockCos, x, t, step]
      rw [pow_zero, one_mul, hcos, mul_one, hαx, abs_of_pos (Real.exp_pos _)]
    have hle := hC x
    rw [hval, habs] at hle
    have hle2 : Real.exp (|α| * t) ≤ 2 * C' * t ^ N := by
      have hc1 : C * (1 + t ^ p) ≤ C' * (1 + t ^ p) :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      have hc2 : C' * (1 + t ^ p) ≤ C' * (2 * t ^ N) :=
        mul_le_mul_of_nonneg_left htp_le hC'_pos.le
      linarith
    have hbig : 2 * C' < |α| ^ K * t / (Nat.factorial K : ℝ) := by
      have h2 : (2 * C' * (Nat.factorial K : ℝ)) / (|α| ^ K * step) < (n : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hn
      have hden : 0 < |α| ^ K * step := mul_pos (pow_pos hα_pos K) hstep
      have h3 := (div_lt_iff₀ hden).mp h2
      have hfac : (0 : ℝ) < (Nat.factorial K : ℝ) := by positivity
      rw [lt_div_iff₀ hfac]
      have h4 : |α| ^ K * t = (n : ℝ) * (|α| ^ K * step) := by dsimp [t]; ring
      linarith
    have hpow_ge : (|α| * t) ^ K / (Nat.factorial K : ℝ) =
        (|α| ^ K * t / (Nat.factorial K : ℝ)) * t ^ N := by
      dsimp [K]; rw [mul_pow, pow_succ]; ring
    have htN_pos : 0 < t ^ N := pow_pos (by linarith) N
    have hstrict : 2 * C' * t ^ N < (|α| * t) ^ K / (Nat.factorial K : ℝ) := by
      rw [hpow_ge]
      exact mul_lt_mul_of_pos_right hbig htN_pos
    linarith
  have hm_le : mult (α, ω) ≤ N := by
    by_contra hgt
    push_neg at hgt
    obtain ⟨C, hC⟩ := hgrow (realBlockCos α ω N) (hmem_cos N hgt)
    let C' := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right C 1)
    let step : ℝ := if ω = 0 then 1 else 2 * Real.pi / ω
    have hstep : 0 < step := (cos_one_seq α ω hω0 0).1
    have hdiff_pos : 0 < (N : ℝ) - p := sub_pos.mpr hp_lt_N
    let B_t : ℝ := max 1 ((2 * C' + 1) ^ (1 / ((N : ℝ) - p)))
    obtain ⟨n, hn⟩ := exists_nat_gt (B_t / step)
    obtain ⟨_, hcos, _, habs⟩ := cos_one_seq α ω hω0 n
    let x : ℝ := (if 0 ≤ α then (n : ℝ) else -(n : ℝ)) * step
    let t : ℝ := (n : ℝ) * step
    have ht_gt : B_t < t := (div_lt_iff₀ hstep).mp hn
    have ht_ge1 : 1 ≤ t := le_trans (le_max_left _ _) ht_gt.le
    have ht_pos : 0 < t := by linarith
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    have hval : |realBlockCos α ω N x| = t ^ N := by
      dsimp only [realBlockCos, x, t, step]
      rw [hcos, mul_one, abs_mul, abs_pow, habs, hα0, zero_mul, Real.exp_zero, abs_one, mul_one]
    have hle := hC x
    rw [hval, habs] at hle
    have hle2 : t ^ N ≤ 2 * C' * t ^ p := by
      have h1tp : 1 ≤ t ^ p := Real.one_le_rpow ht_ge1 hp0
      have hc1 : C * (1 + t ^ p) ≤ C' * (1 + t ^ p) :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      have hc2 : C' * (1 + t ^ p) ≤ C' * (2 * t ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) hC'_pos.le
      linarith
    have hbig : 2 * C' < t ^ ((N : ℝ) - p) := by
      have h1 : (2 * C' + 1) ^ (1 / ((N : ℝ) - p)) ≤ t := le_trans (le_max_right _ _) ht_gt.le
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hdiff_pos.le
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hdiff_pos.ne', Real.rpow_one] at h2
      linarith
    have hmul : 2 * C' * t ^ p < t ^ ((N : ℝ) - p) * t ^ p :=
      mul_lt_mul_of_pos_right hbig htp_pos
    have hrpow : t ^ ((N : ℝ) - p) * t ^ p = t ^ N := by
      rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_natCast]
    rw [hrpow] at hmul
    linarith
  exact ⟨hα0, hm_le⟩

-- Converse growth bound: α = 0 and mult ≤ ⌊p⌋ + 1 implies |g(x)| ≤ C (1 + |x|^p) for all g ∈ W
lemma expPoly_polyGrowth_of_cond {p : ℝ} (hp0 : 0 ≤ p)
    (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (hcond : ∀ q ∈ pairs, q.1 = 0 ∧ mult q ≤ Nat.floor p + 1) :
    ∀ g ∈ ExpPolySubspace pairs mult, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C * (1 + |x| ^ p) := by
  let S_g : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {g | ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C * (1 + |x| ^ p)}
      add_mem' := by
        rintro g₁ g₂ ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩
        refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x => ?_⟩
        calc |g₁ x + g₂ x| ≤ |g₁ x| + |g₂ x| := abs_add_le _ _
          _ ≤ C₁ * (1 + |x| ^ p) + C₂ * (1 + |x| ^ p) := add_le_add (h1 x) (h2 x)
          _ = (C₁ + C₂) * (1 + |x| ^ p) := by ring
      zero_mem' := ⟨0, le_rfl, fun x => by simp⟩
      smul_mem' := by
        rintro a g ⟨C, hC, hg⟩
        refine ⟨|a| * C, mul_nonneg (abs_nonneg a) hC, fun x => ?_⟩
        calc |a * g x| = |a| * |g x| := abs_mul a (g x)
          _ ≤ |a| * (C * (1 + |x| ^ p)) := mul_le_mul_of_nonneg_left (hg x) (abs_nonneg a)
          _ = |a| * C * (1 + |x| ^ p) := by ring }
  have hpow_le : ∀ (ℓ : ℕ) (hℓ : (ℓ : ℝ) ≤ p) (x : ℝ), |x| ^ ℓ ≤ 1 + |x| ^ p := by
    intro ℓ hℓ x
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ ℓ ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h2 : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
      linarith
    · push_neg at hx
      have h1 : |x| ^ (ℓ : ℝ) ≤ |x| ^ p := Real.rpow_le_rpow_of_exponent_le hx.le hℓ
      rw [Real.rpow_natCast] at h1
      linarith
  have hle : ExpPolySubspace pairs mult ≤ S_g := by
    rw [ExpPolySubspace, Submodule.span_le]
    rintro g (⟨⟨α, ω⟩, hq, _, ℓ, hℓ, rfl⟩ | ⟨⟨α, ω⟩, hq, _, ℓ, hℓ, rfl | rfl⟩)
    · obtain ⟨hα0, hm⟩ := hcond (α, ω) hq
      dsimp only at hα0
      have hℓp : (ℓ : ℝ) ≤ p :=
        le_trans (by exact_mod_cast (by omega : ℓ ≤ Nat.floor p)) (Nat.floor_le hp0)
      refine ⟨1, zero_le_one, fun x => ?_⟩
      simp only [realBlockCos, hα0, zero_mul, Real.exp_zero, mul_one, Real.cos_zero, abs_pow, one_mul]
      exact hpow_le ℓ hℓp x
    · obtain ⟨hα0, hm⟩ := hcond (α, ω) hq
      dsimp only at hα0
      have hℓp : (ℓ : ℝ) ≤ p :=
        le_trans (by exact_mod_cast (by omega : ℓ ≤ Nat.floor p)) (Nat.floor_le hp0)
      refine ⟨1, zero_le_one, fun x => ?_⟩
      simp only [realBlockCos, hα0, zero_mul, Real.exp_zero, mul_one, one_mul, abs_mul, abs_pow]
      calc |x| ^ ℓ * |Real.cos (ω * x)| ≤ |x| ^ ℓ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg (abs_nonneg x) ℓ)
        _ = |x| ^ ℓ := mul_one _
        _ ≤ 1 + |x| ^ p := hpow_le ℓ hℓp x
    · obtain ⟨hα0, hm⟩ := hcond (α, ω) hq
      dsimp only at hα0
      have hℓp : (ℓ : ℝ) ≤ p :=
        le_trans (by exact_mod_cast (by omega : ℓ ≤ Nat.floor p)) (Nat.floor_le hp0)
      refine ⟨1, zero_le_one, fun x => ?_⟩
      simp only [realBlockSin, hα0, zero_mul, Real.exp_zero, mul_one, one_mul, abs_mul, abs_pow]
      calc |x| ^ ℓ * |Real.sin (ω * x)| ≤ |x| ^ ℓ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg (abs_nonneg x) ℓ)
        _ = |x| ^ ℓ := mul_one _
        _ ≤ 1 + |x| ^ p := hpow_le ℓ hℓp x
  exact fun g hg => hle hg

-- Helper: simplex ball inside Q = convexHull (Set.range f) for any HasExpPolyRep with d ≥ 1
private lemma exists_interior_ball_in_convexHull {d : ℕ} (hd : 1 ≤ d) (f : ℝ → Fin d → ℝ)
    (hli : LinearIndependent ℝ (Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j))) :
    ∃ (_ : Fin (d + 1) → ProbLaw) (ν_bar : ProbLaw) (c : Fin d → ℝ) (ρ : ℝ) (K₀ : Set (Fin d → ℝ)),
      0 < ρ ∧
      IsCompact K₀ ∧
      K₀ ⊆ convexHull ℝ (Set.range f) ∧
      (∀ ν, (fun j => expect (fun x => f x j) ν) ∈ convexHull ℝ (Set.range f)) ∧
      (fun j => expect (fun x => f x j) ν_bar) = c ∧
      (∀ v : Fin d → ℝ, ‖v - c‖ ≤ ρ → v ∈ K₀) ∧
      (∃ R : ℝ, ∀ v ∈ K₀, v ∈ convexHull ℝ (f '' Set.Icc (-R) R)) := by
  let q : ProbLaw → (Fin d → ℝ) := fun ν j => expect (fun x => f x j) ν
  have hq_mem : ∀ ν : ProbLaw, q ν ∈ convexHull ℝ (Set.range f) := by
    intro ν
    have heq : q ν = ∑ x ∈ supp ν, ν.1 x • f x := by
      ext j; simp [q, expect, Finsupp.sum, supp]
    rw [heq]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
      (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)
  -- The vectors f x - f 0 span all of Fin d → ℝ!
  have hspan : Submodule.span ℝ (Set.range (fun x : ℝ => f x - f 0)) = ⊤ := by
    by_contra hne
    have hex : ∃ v : Fin d → ℝ, v ∉ Submodule.span ℝ (Set.range (fun x : ℝ => f x - f 0)) := by
      by_contra hall; push_neg at hall; apply hne; rw [eq_top_iff]; intro v _; exact hall v
    obtain ⟨v₀, hv₀⟩ := hex
    obtain ⟨ψ, hψ_span, hψ_ne⟩ := exists_linearMap_vanishing_on_ne_zero _ hv₀
    let c_vec : Fin d → ℝ := fun j => ψ (Pi.single (M := fun _ => ℝ) j (1 : ℝ))
    have hc_ne : ∃ j, c_vec j ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hψ_ne
      have hv_exp : v₀ = ∑ j : Fin d, v₀ j • Pi.single (M := fun _ => ℝ) j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_exp, map_sum]
      exact Finset.sum_eq_zero (fun j _ => by
        rw [map_smul]; change v₀ j • c_vec j = 0; rw [hall j, smul_zero])
    have hψ_eval : ∀ w : Fin d → ℝ, ψ w = ∑ j : Fin d, w j * c_vec j := by
      intro w
      conv_lhs => rw [show w = ∑ j : Fin d, w j • Pi.single (M := fun _ => ℝ) j (1 : ℝ) by ext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, c_vec]
    let coef : Fin (d + 1) → ℝ := Fin.cons (-ψ (f 0)) c_vec
    have hzero : ∑ i : Fin (d + 1), coef i •
        Fin.cons (α := fun _ => ℝ → ℝ) (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j) i = 0 := by
      funext x
      rw [Fin.sum_univ_succ]
      simp only [coef, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, mul_one, Pi.zero_apply]
      have hsub := hψ_span (f x - f 0) (Submodule.subset_span ⟨x, rfl⟩)
      rw [map_sub, sub_eq_zero] at hsub
      have hev := hψ_eval (f x)
      rw [hsub] at hev
      have hcomm : ∑ j : Fin d, c_vec j * f x j = ∑ j : Fin d, f x j * c_vec j :=
        Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      linarith
    rw [Fintype.linearIndependent_iff] at hli
    have hc0 := hli coef hzero
    obtain ⟨j, hj⟩ := hc_ne
    exact hj (by simpa [coef] using hc0 j.succ)
  -- Pick a Fin d basis of (Fin d → ℝ) consisting of vectors f (x_i) - f 0!
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range (fun x : ℝ => f x - f 0))
  rw [hspan] at hs_span
  have hs_fin : s.Finite := by
    by_contra hinf
    haveI : Infinite s := Set.infinite_coe_iff.mpr hinf
    let emb : Fin (d + 1) ↪ s := (⟨Fin.val, Fin.val_injective⟩ : Fin (d + 1) ↪ ℕ).trans (Infinite.natEmbedding s)
    have hli_d1 := hs_li.comp emb emb.injective
    have hle := LinearIndependent.fintype_card_le_finrank hli_d1
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
    omega
  let sFin := hs_fin.toFinset
  have hcard : sFin.card = d := by
    let eqv : Fin sFin.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe sFin)).symm.trans
      ⟨fun x : sFin => ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩,
       fun x : s => ⟨x.1, hs_fin.mem_toFinset.mpr x.2⟩, fun _ => rfl, fun _ => rfl⟩
    let b := Module.Basis.mk (v := fun i => (eqv i).1) (hs_li.comp eqv eqv.injective) (by
      have hrg : Set.range (fun i => (eqv i).1) = s := by
        ext v; constructor
        · rintro ⟨i, rfl⟩; exact (eqv i).2
        · intro hv; exact ⟨eqv.symm ⟨v, hv⟩, by simp⟩
      rw [hrg]; exact hs_span.ge)
    have hfr := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_fin] at hfr
    exact hfr.symm
  let eqvS : Fin d ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm.trans
    ⟨fun x : sFin => ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩,
     fun x : s => ⟨x.1, hs_fin.mem_toFinset.mpr x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    Module.Basis.mk (v := fun i => (eqvS i).1) (hs_li.comp eqvS eqvS.injective) (by
      have hrg : Set.range (fun i => (eqvS i).1) = s := by
        ext v; constructor
        · rintro ⟨i, rfl⟩; exact (eqvS i).2
        · intro hv; exact ⟨eqvS.symm ⟨v, hv⟩, by simp⟩
      rw [hrg]; exact hs_span.ge)
  let xs : Fin d → ℝ := fun i => (hs_sub (eqvS i).2).choose
  have hxs : ∀ i : Fin d, f (xs i) - f 0 = b i := by
    intro i; rw [Module.Basis.mk_apply]; exact (hs_sub (eqvS i).2).choose_spec
  let pts : Fin (d + 1) → ℝ := Fin.cons 0 xs
  let νs : Fin (d + 1) → ProbLaw := fun j => dirac (pts j)
  let w_bar : Fin (d + 1) → ℝ := fun _ => 1 / ((d : ℝ) + 1)
  have hw_bar : w_bar ∈ stdSimplex ℝ (Fin (d + 1)) :=
    ⟨fun _ => by dsimp [w_bar]; positivity, by
      simp only [w_bar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp⟩
  let ν_bar : ProbLaw := mix w_bar hw_bar (fun _ => 0) νs
  let c : Fin d → ℝ := q ν_bar
  let R : ℝ := (Finset.univ.sup' (Finset.univ_nonempty) (fun j : Fin (d + 1) => |pts j|)) + 1
  let K₀ : Set (Fin d → ℝ) := convexHull ℝ (Set.range (fun j : Fin (d + 1) => f (pts j)))
  -- K₀ is the continuous image of stdSimplex ℝ (Fin (d + 1)), hence compact!
  let α : stdSimplex ℝ (Fin (d + 1)) → (Fin d → ℝ) := fun t => ∑ j : Fin (d + 1), t.1 j • f (pts j)
  have hα_cont : Continuous α :=
    continuous_finset_sum Finset.univ (fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const)
  have hα_range : Set.range α = K₀ := by
    ext v; constructor
    · rintro ⟨t, rfl⟩
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => t.2.1 j) t.2.2 (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
    · intro hv
      let Img := Set.range α
      have hImg_sub : Set.range (fun j : Fin (d + 1) => f (pts j)) ⊆ Img := by
        rintro _ ⟨j, rfl⟩
        refine ⟨⟨Pi.single (M := fun _ => ℝ) j (1 : ℝ),
          ⟨fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩⟩, ?_⟩
        simp [α]
      have hImg_conv : Convex ℝ Img := by
        rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ r₁ r₂ hr₁ hr₂ hr12
        refine ⟨⟨fun j => r₁ * t₁.1 j + r₂ * t₂.1 j,
          ⟨fun j => add_nonneg (mul_nonneg hr₁ (t₁.2.1 j)) (mul_nonneg hr₂ (t₂.2.1 j)),
           by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, t₁.2.2, t₂.2.2]; linarith⟩⟩, ?_⟩
        simp only [α, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      exact (convexHull_min hImg_sub hImg_conv) hv
  have hK₀_comp : IsCompact K₀ := by
    rw [← hα_range]
    haveI : CompactSpace (stdSimplex ℝ (Fin (d + 1))) :=
      isCompact_iff_compactSpace.mp (isCompact_stdSimplex (Fin (d + 1)))
    exact isCompact_range hα_cont
  -- Continuity of b.equivFun gives ρ > 0 such that ‖v - c‖ ≤ ρ → v ∈ K₀!
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  have hc_coord : ∀ i : Fin d, L (c - f 0) i = 1 / ((d : ℝ) + 1) := by
    have hc_eq : c = ∑ j : Fin (d + 1), w_bar j • f (pts j) := by
      ext k; simp only [c, q, ν_bar, expect_mix, add_zero, νs, expect_dirac, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    have hdiff : c - f 0 = ∑ i : Fin d, (1 / ((d : ℝ) + 1)) • b i := by
      rw [hc_eq, Fin.sum_univ_succ]
      have hsum1 : w_bar 0 + ∑ i : Fin d, w_bar i.succ = 1 := by
        rw [← Fin.sum_univ_succ]; exact hw_bar.2
      have hsub : w_bar 0 • f (pts 0) + (∑ i : Fin d, w_bar i.succ • f (pts i.succ)) - f 0 =
          ∑ i : Fin d, w_bar i.succ • (f (xs i) - f 0) := by
        have h0 : pts 0 = 0 := rfl
        have hs : ∀ i : Fin d, pts i.succ = xs i := fun _ => rfl
        simp only [h0, hs, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        ext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : w_bar 0 * f 0 k - f 0 k = -(∑ i : Fin d, w_bar i.succ) * f 0 k := by
          calc w_bar 0 * f 0 k - f 0 k = (w_bar 0 - 1) * f 0 k := by ring
            _ = -(∑ i : Fin d, w_bar i.succ) * f 0 k := by
                have h2 : w_bar 0 - 1 = -(∑ i : Fin d, w_bar i.succ) := by linarith
                rw [h2]
        linarith
      rw [hsub]
      exact Finset.sum_congr rfl (fun i _ => by rw [hxs i])
    intro i
    have hL : L (c - f 0) = b.equivFun (c - f 0) := rfl
    rw [hL, hdiff, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b.equivFun_self,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let ρ : ℝ := 1 / (2 * ((d : ℝ) + 1) ^ 2 * (‖L‖ + 1))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hball : ∀ v : Fin d → ℝ, ‖v - c‖ ≤ ρ → v ∈ K₀ := by
    intro v hv
    let u : Fin d → ℝ := L (v - f 0)
    have hu_diff : ‖u - L (c - f 0)‖ ≤ 1 / (2 * ((d : ℝ) + 1) ^ 2) := by
      have heq : u - L (c - f 0) = L (v - c) := by
        dsimp [u]; rw [← map_sub]; congr 1; abel
      rw [heq]
      calc ‖L (v - c)‖ ≤ ‖L‖ * ‖v - c‖ := L.le_opNorm (v - c)
        _ ≤ (‖L‖ + 1) * ρ := by
            have h1 : ‖L‖ * ‖v - c‖ ≤ (‖L‖ + 1) * ‖v - c‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            exact le_trans h1 (mul_le_mul_of_nonneg_left hv (by positivity))
        _ = 1 / (2 * ((d : ℝ) + 1) ^ 2) := by dsimp [ρ]; field_simp
    have hu_nonneg : ∀ i : Fin d, 0 ≤ u i := by
      intro i
      have hi : |u i - 1 / ((d : ℝ) + 1)| ≤ 1 / (2 * ((d : ℝ) + 1) ^ 2) := by
        rw [← hc_coord i]
        simpa [Real.norm_eq_abs] using le_trans (norm_le_pi_norm (u - L (c - f 0)) i) hu_diff
      have h1 : 1 / (2 * ((d : ℝ) + 1) ^ 2) ≤ 1 / (2 * ((d : ℝ) + 1)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        nlinarith
      have h2 : 1 / (2 * ((d : ℝ) + 1)) = (1 / ((d : ℝ) + 1)) / 2 := by field_simp
      have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
      linarith [(abs_le.mp hi).1]
    have hu_sum_le : ∑ i : Fin d, u i ≤ 1 := by
      calc ∑ i : Fin d, u i
          ≤ ∑ _i : Fin d, (1 / ((d : ℝ) + 1) + 1 / (2 * ((d : ℝ) + 1) ^ 2)) :=
            Finset.sum_le_sum (fun i _ => by
              have hi : |u i - 1 / ((d : ℝ) + 1)| ≤ 1 / (2 * ((d : ℝ) + 1) ^ 2) := by
                rw [← hc_coord i]
                simpa [Real.norm_eq_abs] using le_trans (norm_le_pi_norm (u - L (c - f 0)) i) hu_diff
              linarith [(abs_le.mp hi).2])
        _ = (d : ℝ) / ((d : ℝ) + 1) + (d : ℝ) / (2 * ((d : ℝ) + 1) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (d : ℝ) / ((d : ℝ) + 1) + ((d : ℝ) + 1) / (2 * ((d : ℝ) + 1) ^ 2) := by
            have : (d : ℝ) / (2 * ((d : ℝ) + 1) ^ 2) ≤ ((d : ℝ) + 1) / (2 * ((d : ℝ) + 1) ^ 2) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            linarith
        _ ≤ 1 := by
            rw [← sub_nonneg]
            have hident : 1 - ((d : ℝ) / ((d : ℝ) + 1) + ((d : ℝ) + 1) / (2 * ((d : ℝ) + 1) ^ 2)) =
                1 / (2 * ((d : ℝ) + 1)) := by field_simp; ring
            rw [hident]; positivity
    rw [← hα_range]
    refine ⟨⟨Fin.cons (1 - ∑ i : Fin d, u i) u,
      ⟨fun j => Fin.cases (by simp only [Fin.cons_zero]; linarith) hu_nonneg j, by rw [Fin.sum_univ_succ]; simp⟩⟩, ?_⟩
    dsimp [α]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hv_decomp : v - f 0 = ∑ i : Fin d, u i • b i := by
      have h1 := (b.sum_repr (v - f 0)).symm
      exact h1
    have hsum_b : ∑ i : Fin d, u i • f (pts i.succ) = (v - f 0) + (∑ i : Fin d, u i) • f 0 := by
      rw [hv_decomp, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : pts i.succ = xs i := rfl
      rw [hi, ← hxs i, ← smul_add, sub_add_cancel]
    have h0 : pts 0 = 0 := rfl
    rw [h0, hsum_b, sub_smul, one_smul]
    abel
  have hK₀_sub : K₀ ⊆ convexHull ℝ (Set.range f) :=
    convexHull_mono (by rintro _ ⟨j, rfl⟩; exact ⟨pts j, rfl⟩)
  have hK₀_Icc : ∀ v ∈ K₀, v ∈ convexHull ℝ (f '' Set.Icc (-R) R) := by
    intro v hv
    refine convexHull_mono ?_ hv
    rintro _ ⟨j, rfl⟩
    refine ⟨pts j, abs_le.mp ?_, rfl⟩
    have hle : |pts j| ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (d + 1) => |pts k|) :=
      Finset.le_sup' (f := fun k : Fin (d + 1) => |pts k|) (Finset.mem_univ j)
    linarith
  exact ⟨νs, ν_bar, c, ρ, K₀, hρ_pos, hK₀_comp, hK₀_sub, hq_mem, rfl, hball, ⟨R, hK₀_Icc⟩⟩

-- ============================================================================
-- Section 5A: Theorem 3A (Weakly Continuous Bellman-Closed Maps) & Corollary 3A.1
-- ============================================================================

def HasPureTrigWeakRep {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∃ (d r : ℕ) (hd_even : d = 2 * r) (hd : d ≤ m) (f : ℝ → Fin d → ℝ)
    (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (ι : (Fin d → ℝ) → (Fin m → ℝ)),
    let W : Submodule ℝ (ℝ → ℝ) :=
      Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))
    let Q := convexHull ℝ (Set.range f)
    let qQ : ProbLaw → Q := fun ν =>
      ⟨fun j => expect (fun x => f x j) ν, by
        have heq : (fun j => expect (fun x => f x j) ν) = ∑ x ∈ supp ν, ν.1 x • f x := by
          ext j; simp [expect, Finsupp.sum, supp]
        rw [heq]
        exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
          (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)⟩
    LinearIndependent ℝ (Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)) ∧
    (∀ p ∈ pairs, 0 ≤ p.2 ∧ p.1 = 0 ∧ mult p = 1) ∧
    ((0, 0) ∈ pairs) ∧
    ((pairs.filter (fun p => 0 < p.2)).card = r) ∧
    W = ExpPolySubspace pairs mult ∧
    Set.InjOn ι Q ∧
    (@Continuous Q (Fin m → ℝ) (TopologicalSpace.coinduced qQ weakTopology) inferInstance
      (fun y : Q => ι y.1)) ∧
    (∀ ν : ProbLaw, U ν = ι (fun j => expect (fun x => f x j) ν))

theorem theorem3A_weakly_continuous {m : ℕ} (U : ProbLaw → Fin m → ℝ) :
    (BellmanClosed U ∧ WeakContinuous U) ↔ HasPureTrigWeakRep U := by
  constructor
  · rintro ⟨hB, hW⟩
    have hBSWC : BoundedSuppWeakContinuous U := boundedSuppWeakContinuous_of_weakContinuous hW
    have hC : HasExpPolyRep U :=
      (theorem2_continuous_characterization U).2.mp ((theorem2_continuous_characterization U).1.mpr ⟨hB, hBSWC⟩)
    obtain ⟨d, hd, f, pairs, mult, ι, hli, hvalid, h00, hdim_eq, hW_eq, hι_inj, hι_K_cont, hU_eq⟩ := hC
    let W : Submodule ℝ (ℝ → ℝ) :=
      Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))
    -- Claim: f is bounded on ℝ!
    have hf_bdd : ∃ B : ℝ, ∀ x : ℝ, ‖f x‖ ≤ B := by
      by_cases hd0 : d = 0
      · subst hd0; exact ⟨0, fun x => by simp [Pi.norm_def]⟩
      · obtain ⟨_, ν_bar, c, ρ, K₀, hρ_pos, hK₀_comp, hK₀_sub, _, hq_bar, hball, ⟨R, hK₀_Icc⟩⟩ :=
          exists_interior_ball_in_convexHull (by omega) f hli
        have hι_K₀_cont : ContinuousOn ι K₀ :=
          (hι_K_cont (Set.Icc (-R) R) isCompact_Icc).mono hK₀_Icc
        have hι_K₀_inj : Set.InjOn ι K₀ := hι_inj.mono hK₀_sub
        by_contra hunb
        push_neg at hunb
        have hex : ∀ k : ℕ, ∃ x : ℝ, max ρ ((k : ℝ) + 1) < ‖f x - c‖ := by
          intro k
          obtain ⟨x, hx⟩ := hunb (max ρ ((k : ℝ) + 1) + ‖c‖)
          refine ⟨x, ?_⟩
          have := norm_sub_norm_le (f x) c
          linarith
        let xk : ℕ → ℝ := fun k => (hex k).choose
        have hxk_big : ∀ k : ℕ, max ρ ((k : ℝ) + 1) < ‖f (xk k) - c‖ := fun k => (hex k).choose_spec
        let tk : ℕ → ℝ := fun k => ρ / ‖f (xk k) - c‖
        have htk0 : ∀ k, 0 ≤ tk k := fun k => div_nonneg hρ_pos.le (norm_nonneg _)
        have htk1 : ∀ k, tk k ≤ 1 := fun k =>
          (div_le_one (lt_of_lt_of_le hρ_pos (le_trans (le_max_left _ _) (hxk_big k).le))).mpr
            (le_trans (le_max_left _ _) (hxk_big k).le)
        have htk_tend : Filter.Tendsto tk Filter.atTop (nhds 0) := by
          refine squeeze_zero htk0 (fun k => ?_)
            (by simpa using (tendsto_const_nhds (x := ρ)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hbig : (k : ℝ) + 1 < ‖f (xk k) - c‖ := lt_of_le_of_lt (le_max_right _ _) (hxk_big k)
          calc ρ / ‖f (xk k) - c‖ ≤ ρ / ((k : ℝ) + 1) := div_le_div_of_nonneg_left hρ_pos.le hk1 hbig.le
            _ = ρ * ((k : ℝ) + 1)⁻¹ := by ring
        let ηk : ℕ → ProbLaw := fun k => mix2 (tk k) (htk0 k) (htk1 k) ν_bar (dirac (xk k))
        -- ηk ⇒ ν_bar weakly!
        have hη_weak : Filter.Tendsto ηk Filter.atTop (@nhds ProbLaw weakTopology ν_bar) := by
          rw [tendsto_weakTopology_iff]
          intro φ
          obtain ⟨Cφ, hCφ⟩ := φ.map_bounded'
          have hbd : ∀ x, |φ x - expect φ ν_bar| ≤ max Cφ 0 := by
            intro x
            have hdiff : φ x - expect φ ν_bar = expect (fun y => φ x - φ y) ν_bar := by
              unfold expect; rw [Finsupp.sum, Finsupp.sum]
              have h1 : ∑ y ∈ ν_bar.1.support, ν_bar.1 y * (φ x - φ y) =
                  (∑ y ∈ ν_bar.1.support, ν_bar.1 y) * φ x - ∑ y ∈ ν_bar.1.support, ν_bar.1 y * φ y := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl (fun y _ => by ring)
              rw [h1]
              have hs := ν_bar.sum_eq; rw [Finsupp.sum] at hs; rw [hs, one_mul]
            rw [hdiff]; unfold expect; rw [Finsupp.sum]
            calc |∑ y ∈ ν_bar.1.support, ν_bar.1 y * (φ x - φ y)|
                ≤ ∑ y ∈ ν_bar.1.support, |ν_bar.1 y * (φ x - φ y)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ y ∈ ν_bar.1.support, ν_bar.1 y * max Cφ 0 :=
                  Finset.sum_le_sum (fun y _ => by
                    rw [abs_mul, abs_of_nonneg (ν_bar.nonneg y)]
                    exact mul_le_mul_of_nonneg_left
                      (le_trans (by simpa [Real.dist_eq] using hCφ x y) (le_max_left Cφ 0)) (ν_bar.nonneg y))
              _ = max Cφ 0 := by
                  rw [← Finset.sum_mul]; have hs := ν_bar.sum_eq; rw [Finsupp.sum] at hs; rw [hs, one_mul]
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hlim : Filter.Tendsto (fun k => tk k * (max Cφ 0 + 1)) Filter.atTop (nhds 0) := by
            simpa using htk_tend.mul tendsto_const_nhds
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
          refine ⟨N, fun k hk => ?_⟩
          have heq : expect φ (ηk k) - expect φ ν_bar = tk k * (φ (xk k) - expect φ ν_bar) := by
            dsimp [ηk]; rw [expect_mix2, expect_dirac]; ring
          rw [Real.dist_eq, heq, abs_mul, abs_of_nonneg (htk0 k)]
          have h1 := hN k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (htk0 k) (by positivity))] at h1
          have h2 : tk k * |φ (xk k) - expect φ ν_bar| ≤ tk k * (max Cφ 0 + 1) :=
            mul_le_mul_of_nonneg_left (le_trans (hbd (xk k)) (by linarith)) (htk0 k)
          linarith
        letI : TopologicalSpace ProbLaw := weakTopology
        have hU_tend : Filter.Tendsto (fun k => U (ηk k)) Filter.atTop (nhds (U ν_bar)) :=
          (hW.tendsto ν_bar).comp hη_weak
        let wk : ℕ → (Fin d → ℝ) := fun k => c + tk k • (f (xk k) - c)
        have hwk_eq : ∀ k, (fun j => expect (fun x => f x j) (ηk k)) = wk k := by
          intro k; ext j
          dsimp [ηk, wk]; rw [expect_mix2, expect_dirac]
          have hc_j := congrFun hq_bar j; rw [hc_j]; ring
        have hwk_norm : ∀ k, ‖wk k - c‖ = ρ := by
          intro k
          have hpos : 0 < ‖f (xk k) - c‖ :=
            lt_of_lt_of_le hρ_pos (le_trans (le_max_left _ _) (hxk_big k).le)
          simp only [wk, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (htk0 k)]
          dsimp [tk]; exact div_mul_cancel₀ ρ hpos.ne'
        have hwk_mem : ∀ k, wk k ∈ K₀ := fun k => hball (wk k) (hwk_norm k).le
        have hc_mem : c ∈ K₀ := hball c (by simp [hρ_pos.le])
        have hι_tend : Filter.Tendsto (fun k => ι (wk k)) Filter.atTop (nhds (ι c)) := by
          simpa [hU_eq, hwk_eq, hq_bar] using hU_tend
        have hwk_tend := tendsto_of_compact_inj_tendsto hK₀_comp hι_K₀_cont hι_K₀_inj hwk_mem hc_mem hι_tend
        have hnorm0 : Filter.Tendsto (fun k => ‖wk k - c‖) Filter.atTop (nhds 0) := by
          simpa using (hwk_tend.sub (tendsto_const_nhds (x := c))).norm
        simp only [hwk_norm] at hnorm0
        have hρ0 : ρ = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm0
        linarith
    -- Every g ∈ W = ExpPolySubspace pairs mult is bounded!
    have hW_bdd : ∀ g ∈ ExpPolySubspace pairs mult, ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C := by
      rw [← hW_eq]
      let Sb : Submodule ℝ (ℝ → ℝ) :=
        { carrier := {g | ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C}
          add_mem' := by
            rintro g₁ g₂ ⟨C₁, h1⟩ ⟨C₂, h2⟩
            exact ⟨C₁ + C₂, fun x => le_trans (abs_add_le _ _) (add_le_add (h1 x) (h2 x))⟩
          zero_mem' := ⟨0, fun _ => by simp⟩
          smul_mem' := by
            rintro a g ⟨C, h⟩
            exact ⟨|a| * C, fun x => by rw [Pi.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg a)⟩ }
      have hle : W ≤ Sb := by
        rw [Submodule.span_le]
        rintro g (rfl | ⟨j, rfl⟩)
        · exact ⟨1, fun _ => by simp⟩
        · obtain ⟨B, hB⟩ := hf_bdd
          exact ⟨B, fun x => le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f x) j) (hB x)⟩
      exact fun g hg => hle hg
    have hpure := expPoly_bounded_forces pairs mult hvalid hW_bdd
    let r := (pairs.filter (fun p => 0 < p.2)).card
    -- Compute d = 2 * r from hdim_eq!
    have hfilt0 : pairs.filter (fun p => p.2 = 0) = {(0, 0)} := by
      ext ⟨α, ω⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hω⟩
        exact ⟨(hpure (α, ω) hp).1, hω⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨h00, rfl⟩
    have hd_even : d = 2 * r := by
      have hs0 : ∑ p ∈ pairs.filter (fun p => p.2 = 0), mult p = 1 := by
        rw [hfilt0, Finset.sum_singleton]; exact (hpure (0, 0) h00).2
      have hsp : ∑ p ∈ pairs.filter (fun p => 0 < p.2), mult p = r := by
        have h1 : ∀ p ∈ pairs.filter (fun p => 0 < p.2), mult p = 1 :=
          fun p hp => (hpure p (Finset.mem_filter.mp hp).1).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hs0, hsp] at hdim_eq
      omega
    -- Quotient continuity of ι
    let Q := convexHull ℝ (Set.range f)
    let qQ : ProbLaw → Q := fun ν =>
      ⟨fun j => expect (fun x => f x j) ν, by
        have heq : (fun j => expect (fun x => f x j) ν) = ∑ x ∈ supp ν, ν.1 x • f x := by
          ext j; simp [expect, Finsupp.sum, supp]
        rw [heq]
        exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
          (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)⟩
    have hι_quot : @Continuous Q (Fin m → ℝ) (TopologicalSpace.coinduced qQ weakTopology) inferInstance
        (fun y : Q => ι y.1) := by
      letI : TopologicalSpace ProbLaw := weakTopology
      letI : TopologicalSpace Q := TopologicalSpace.coinduced qQ weakTopology
      rw [continuous_coinduced_dom]
      have heq : (fun y : Q => ι y.1) ∘ qQ = U := funext (fun ν => (hU_eq ν).symm)
      rw [heq]; exact hW
    exact ⟨d, r, hd_even, hd, f, pairs, mult, ι, hli,
      fun p hp => ⟨(hvalid p hp).1, (hpure p hp).1, (hpure p hp).2⟩, h00, rfl, hW_eq, hι_inj,
      hι_quot, hU_eq⟩
  · -- Converse (⇐)
    rintro ⟨d, r, _, hd, f, pairs, mult, ι, hli, hvalid_p, h00, _, hW_eq, hι_inj, hι_quot, hU_eq⟩
    let Q := convexHull ℝ (Set.range f)
    let qQ : ProbLaw → Q := fun ν =>
      ⟨fun j => expect (fun x => f x j) ν, by
        have heq : (fun j => expect (fun x => f x j) ν) = ∑ x ∈ supp ν, ν.1 x • f x := by
          ext j; simp [expect, Finsupp.sum, supp]
        rw [heq]
        exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
          (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)⟩
    -- Weak continuity of U = (ι ∘ Subtype.val) ∘ qQ directly from coinduced topology!
    have hW_U : WeakContinuous U := by
      letI : TopologicalSpace ProbLaw := weakTopology
      letI : TopologicalSpace Q := TopologicalSpace.coinduced qQ weakTopology
      have hcomp : Continuous ((fun y : Q => ι y.1) ∘ qQ) := continuous_coinduced_dom.mp hι_quot
      have heq : (fun y : Q => ι y.1) ∘ qQ = U := funext (fun ν => (hU_eq ν).symm)
      rwa [heq] at hcomp
    -- BellmanClosed from matrix exponential recursion!
    have hvalid : ∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p :=
      fun p hp => ⟨(hvalid_p p hp).1, by rw [(hvalid_p p hp).2.2]⟩
    obtain ⟨M, ⟨hM0, hM_eq⟩, _⟩ := expPoly_matrix_recursion f pairs mult hli hvalid h00 hW_eq
    let q : ProbLaw → (Fin d → ℝ) := fun ν j => expect (fun x => f x j) ν
    have hq_mem : ∀ ν : ProbLaw, q ν ∈ Q := fun ν => (qQ ν).2
    have hq_shift : ∀ (s : ℝ) (ν : ProbLaw),
        Fin.cons 1 (q (shift s ν)) = (matExp (s • M)).mulVec (Fin.cons 1 (q ν)) := by
      intro s ν; ext i
      refine Fin.cases ?_ ?_ i
      · have hrow := matExp_smul_row0_zero M hM0 s
        simp only [Fin.cons_zero, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_succ]; simp [hrow]
      · intro j
        simp only [Fin.cons_succ, q, expect_shift]
        have hfx : ∀ x, f (x + s) j = ((matExp (s • M)).mulVec (Fin.cons 1 (f x))) j.succ :=
          fun x => (congrFun (hM_eq s x) j.succ).symm
        simp only [hfx, Matrix.mulVec, dotProduct, expect, Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        refine Fin.cases ?_ ?_ k
        · simp only [Fin.cons_zero, mul_one, ← Finset.sum_mul]
          have hs := ν.sum_eq; rw [Finsupp.sum] at hs; rw [hs, one_mul]
        · intro l
          simp only [Fin.cons_succ]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    have hBell : BellmanClosed U := by
      rw [bellmanClosed_iff_transInv_convexCongr]
      constructor
      · intro ν μ s hEq
        have hq_eq : q ν = q μ := hι_inj (hq_mem ν) (hq_mem μ) (by rwa [← hU_eq ν, ← hU_eq μ])
        have hqs : q (shift s ν) = q (shift s μ) := by
          ext j
          have h1 := congrFun (hq_shift s ν) j.succ
          have h2 := congrFun (hq_shift s μ) j.succ
          simp only [Fin.cons_succ, hq_eq] at h1 h2; rw [h1, h2]
        rw [hU_eq, hU_eq]; change ι (q (shift s ν)) = ι (q (shift s μ)); rw [hqs]
      · intro ν μ ζ t ht0 ht1 hEq
        have hq_eq : q ν = q μ := hι_inj (hq_mem ν) (hq_mem μ) (by rwa [← hU_eq ν, ← hU_eq μ])
        have hqm : q (mix2 t ht0.le ht1.le ν ζ) = q (mix2 t ht0.le ht1.le μ ζ) := by
          ext j; simp only [q, expect_mix2]
          have hj := congrFun hq_eq j; dsimp [q] at hj; rw [hj]
        rw [hU_eq, hU_eq]; change ι (q (mix2 t ht0.le ht1.le ν ζ)) = ι (q (mix2 t ht0.le ht1.le μ ζ)); rw [hqm]
    exact ⟨hBell, hW_U⟩

-- Corollary 3A.1: Scalar Rigidity under Weak Continuity (m = 1 implies U is constant!)
theorem corollary3A_1_scalar_weak (U : ProbLaw → Fin 1 → ℝ) :
    (BellmanClosed U ∧ WeakContinuous U) ↔ ∃ c : Fin 1 → ℝ, ∀ ν : ProbLaw, U ν = c := by
  constructor
  · intro h
    obtain ⟨d, r, hd_even, hd_le, f, _, _, ι, _, _, _, _, _, _, _, hU_eq⟩ :=
      (theorem3A_weakly_continuous U).mp h
    have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨ι (fun i => Fin.elim0 i), fun ν => ?_⟩
    rw [hU_eq ν]
    congr 1; funext i; exact Fin.elim0 i
  · rintro ⟨c, hc⟩
    have hU : U = fun _ => c := funext hc
    rw [hU]
    constructor
    · rw [bellmanClosed_iff_transInv_convexCongr]
      exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    · letI : TopologicalSpace ProbLaw := weakTopology
      exact continuous_const

-- ============================================================================
-- Section 5B: Wasserstein-p Distance, Theorem 3B, and Corollary 3B.1 (1 ≤ p < ∞)
-- ============================================================================

-- Finitely supported couplings of ν and μ
def Coupling (ν μ : ProbLaw) : Type :=
  {γ : (ℝ × ℝ) →₀ ℝ // (∀ xy, 0 ≤ γ xy) ∧
    Finsupp.mapDomain Prod.fst γ = ν.1 ∧ Finsupp.mapDomain Prod.snd γ = μ.1}

def prodCoupling (ν μ : ProbLaw) : Coupling ν μ :=
  ⟨∑ x ∈ supp ν, ∑ y ∈ supp μ, Finsupp.single (x, y) (ν.1 x * μ.1 y),
   ⟨fun xy => by
      simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
      exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => by
        split_ifs
        · exact mul_nonneg (ν.nonneg x) (μ.nonneg y)
        · exact le_rfl)),
    by
      rw [Finsupp.mapDomain_finset_sum]
      have h1 : ∑ x ∈ supp ν, Finsupp.mapDomain Prod.fst
          (∑ y ∈ supp μ, Finsupp.single (x, y) (ν.1 x * μ.1 y)) =
          ∑ x ∈ supp ν, Finsupp.single x (ν.1 x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finsupp.mapDomain_finset_sum]
        simp only [Finsupp.mapDomain_single]
        rw [← Finsupp.single_finset_sum, ← Finset.mul_sum]
        have hs : ∑ y ∈ supp μ, μ.1 y = 1 := μ.sum_eq
        rw [hs, mul_one]
      rw [h1]
      ext z
      simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
      by_cases hz : z ∈ supp ν
      · rw [Finset.sum_eq_single z (fun b _ hne => if_neg hne) (fun h => absurd hz h), if_pos rfl]
      · have hz0 : ν.1 z = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hz; exact hz
        rw [hz0]; exact Finset.sum_eq_zero (fun b hb => if_neg (fun h => hz (by rw [← h]; exact hb)))
    ,
    by
      simp only [Finsupp.mapDomain_finset_sum, Finsupp.mapDomain_single]
      rw [Finset.sum_comm]
      have h1 : ∑ y ∈ supp μ, ∑ x ∈ supp ν, Finsupp.single y (ν.1 x * μ.1 y) =
          ∑ y ∈ supp μ, Finsupp.single y (μ.1 y) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← Finsupp.single_finset_sum, ← Finset.sum_mul]
        have hs : ∑ x ∈ supp ν, ν.1 x = 1 := ν.sum_eq
        rw [hs, one_mul]
      rw [h1]
      ext z
      simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
      by_cases hz : z ∈ supp μ
      · rw [Finset.sum_eq_single z (fun b _ hne => if_neg hne) (fun h => absurd hz h), if_pos rfl]
      · have hz0 : μ.1 z = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hz; exact hz
        rw [hz0]; exact Finset.sum_eq_zero (fun b hb => if_neg (fun h => hz (by rw [← h]; exact hb)))⟩⟩

def diagCoupling (ν : ProbLaw) : Coupling ν ν :=
  ⟨Finsupp.mapDomain (fun x : ℝ => (x, x)) ν.1,
   ⟨fun xy => by
      by_cases h : xy.1 = xy.2
      · rcases xy with ⟨x, y⟩; dsimp at h; subst h
        have hinj : Function.Injective (fun t : ℝ => (t, t)) := fun _ _ h => (Prod.mk.inj h).1
        rw [Finsupp.mapDomain_apply hinj]; exact ν.nonneg x
      · rw [Finsupp.mapDomain_notin_range]
        rintro ⟨t, ht⟩; exact h (by have := Prod.mk.inj ht; rw [← this.1, ← this.2])
    ,
    by rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id,
    by rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_id⟩⟩

def couplingCost (p : ℝ) (γ : (ℝ × ℝ) →₀ ℝ) : ℝ :=
  (γ.sum (fun xy w => w * |xy.1 - xy.2| ^ p)) ^ (1 / p)

lemma couplingCost_nonneg (p : ℝ) (γ : (ℝ × ℝ) →₀ ℝ) (hγ : ∀ xy, 0 ≤ γ xy) :
    0 ≤ couplingCost p γ := by
  unfold couplingCost; rw [Finsupp.sum]
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun xy _ =>
    mul_nonneg (hγ xy) (Real.rpow_nonneg (abs_nonneg _) p))) (1 / p)

-- p-Wasserstein distance on ProbLaw (1 ≤ p < ∞)
def Wp (p : ℝ) (ν μ : ProbLaw) : ℝ :=
  sInf {c : ℝ | ∃ γ : Coupling ν μ, c = couplingCost p γ.1}

lemma Wp_nonneg (p : ℝ) (ν μ : ProbLaw) : 0 ≤ Wp p ν μ :=
  Real.sInf_nonneg (fun _ ⟨γ, h⟩ => h ▸ couplingCost_nonneg p γ.1 γ.2.1)

lemma Wp_le_couplingCost (p : ℝ) {ν μ : ProbLaw} (γ : Coupling ν μ) :
    Wp p ν μ ≤ couplingCost p γ.1 :=
  csInf_le ⟨0, fun _ ⟨γ', h⟩ => h ▸ couplingCost_nonneg p γ'.1 γ'.2.1⟩ ⟨γ, rfl⟩

lemma exists_coupling_lt {p : ℝ} {ν μ : ProbLaw} {r : ℝ} (hr : Wp p ν μ < r) :
    ∃ γ : Coupling ν μ, couplingCost p γ.1 < r := by
  have hne : {c : ℝ | ∃ γ : Coupling ν μ, c = couplingCost p γ.1}.Nonempty :=
    ⟨couplingCost p (prodCoupling ν μ).1, prodCoupling ν μ, rfl⟩
  obtain ⟨c, ⟨γ, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne hr
  exact ⟨γ, hc⟩

lemma Wp_self (p : ℝ) (hp : 0 < p) (ν : ProbLaw) : Wp p ν ν = 0 := by
  apply le_antisymm _ (Wp_nonneg p ν ν)
  have hcost : couplingCost p (diagCoupling ν).1 = 0 := by
    unfold couplingCost diagCoupling
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    simp only [sub_self, abs_zero, Real.zero_rpow hp.ne', mul_zero]
    have h0 : ∑ x ∈ ν.1.support, (0 : ℝ) = 0 := Finset.sum_const_zero
    rw [Finsupp.sum, h0, Real.zero_rpow (one_div_pos.mpr hp).ne']
  exact (Wp_le_couplingCost p (diagCoupling ν)).trans hcost.le

-- Wp topology on ProbLaw (exact metric topology of Wp)
def wpTopology (p : ℝ) : TopologicalSpace ProbLaw where
  IsOpen O := ∀ ν ∈ O, ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ProbLaw, Wp p μ ν < δ → μ ∈ O
  isOpen_univ := fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩
  isOpen_inter O₁ O₂ h₁ h₂ ν hν := by
    obtain ⟨δ₁, hδ₁, hO₁⟩ := h₁ ν hν.1
    obtain ⟨δ₂, hδ₂, hO₂⟩ := h₂ ν hν.2
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ =>
      ⟨hO₁ μ (lt_of_lt_of_le hμ (min_le_left _ _)), hO₂ μ (lt_of_lt_of_le hμ (min_le_right _ _))⟩⟩
  isOpen_sUnion S hS ν hν := by
    obtain ⟨O, hOS, hνO⟩ := hν
    obtain ⟨δ, hδ, hO⟩ := hS O hOS ν hνO
    exact ⟨δ, hδ, fun μ hμ => ⟨O, hOS, hO μ hμ⟩⟩

def WpContinuous (p : ℝ) {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∀ (ν : ProbLaw) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ μ : ProbLaw, Wp p μ ν < δ → dist (U μ) (U ν) < ε

lemma wpContinuous_iff_continuous_wpTopology (p : ℝ) {m : ℕ} (U : ProbLaw → Fin m → ℝ) :
    WpContinuous p U ↔ @Continuous ProbLaw (Fin m → ℝ) (wpTopology p) inferInstance U := by
  letI : TopologicalSpace ProbLaw := wpTopology p
  constructor
  · intro hU
    rw [continuous_def]
    intro V hV ν hν
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (U ν) hν
    obtain ⟨δ, hδ, hδU⟩ := hU ν ε hε
    exact ⟨δ, hδ, fun μ hμ => hball (hδU μ hμ)⟩
  · intro hcont ν ε hε
    have hopen : @IsOpen ProbLaw (wpTopology p) (U ⁻¹' Metric.ball (U ν) ε) :=
      hcont.isOpen_preimage _ Metric.isOpen_ball
    exact hopen ν (Metric.mem_ball_self hε)

-- Helper: Wp(piParam k (p_n, x_n), piParam k (p, x)) → 0 when (p_n, x_n) → (p, x)
lemma finParamContinuous_of_wpContinuous {p : ℝ} (hp1 : 1 ≤ p) {m : ℕ}
    {U : ProbLaw → Fin m → ℝ} (hWp : WpContinuous p U) :
    FinParamContinuous U := by
  have hp_pos : 0 < p := by linarith
  intro k
  rw [continuous_iff_seqContinuous]
  intro u a hua
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ := hWp (piParam k a) ε hε
  -- Show Wp p (piParam k (u n)) (piParam k a) < δ for large n
  have hp_tend : Filter.Tendsto (fun n => (u n).1.1) Filter.atTop (nhds a.1.1) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hua
  have hx_tend : Filter.Tendsto (fun n => (u n).2) Filter.atTop (nhds a.2) :=
    continuous_snd.continuousAt.tendsto.comp hua
  have hnorm_tend : Filter.Tendsto (fun n => ‖(u n).2‖) Filter.atTop (nhds ‖a.2‖) :=
    continuous_norm.continuousAt.tendsto.comp hx_tend
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hnorm_tend) 1 one_pos
  let R : ℝ := ‖a.2‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  -- Bound Wp^p via explicit optimal-diagonal + residual-product coupling!
  have hcost_tend : Filter.Tendsto
      (fun n => (∑ i : Fin k, |(u n).2 i - a.2 i| ^ p) +
        (2 * R) ^ p * (∑ i : Fin k, |(u n).1.1 i - a.1.1 i|))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n => ∑ i : Fin k, |(u n).2 i - a.2 i| ^ p) Filter.atTop (nhds 0) := by
      have hz : (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) := by simp
      rw [hz]
      refine tendsto_finset_sum Finset.univ (fun i _ => ?_)
      have hi : Filter.Tendsto (fun n => |(u n).2 i - a.2 i|) Filter.atTop (nhds 0) := by
        simpa using (((continuous_apply i).continuousAt.tendsto.comp hx_tend).sub
          (tendsto_const_nhds (x := a.2 i))).abs
      have hr : Filter.Tendsto (fun t : ℝ => t ^ p) (nhds 0) (nhds ((0 : ℝ) ^ p)) :=
        (Real.continuous_rpow_const hp_pos.le).tendsto 0
      rw [Real.zero_rpow hp_pos.ne'] at hr
      exact hr.comp hi
    have h2 : Filter.Tendsto (fun n => ∑ i : Fin k, |(u n).1.1 i - a.1.1 i|) Filter.atTop (nhds 0) := by
      have hz : (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) := by simp
      rw [hz]
      refine tendsto_finset_sum Finset.univ (fun i _ => ?_)
      simpa using (((continuous_apply i).continuousAt.tendsto.comp hp_tend).sub
        (tendsto_const_nhds (x := a.1.1 i))).abs
    simpa using h1.add (tendsto_const_nhds.mul h2)
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hcost_tend) (δ ^ p) (Real.rpow_pos_of_pos hδ p)
  refine ⟨max N0 N1, fun n hn => ?_⟩
  apply hδU
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_max_right _ _) hn
  -- Construct explicit coupling γ of piParam k (u n) and piParam k a
  let pn := (u n).1.1
  let pa := a.1.1
  let xn := (u n).2
  let xa := a.2
  let mn : Fin k → ℝ := fun i => min (pn i) (pa i)
  let an : Fin k → ℝ := fun i => pn i - mn i
  let bn : Fin k → ℝ := fun i => pa i - mn i
  have hmn0 : ∀ i, 0 ≤ mn i := fun i => le_min ((u n).1.2.1 i) (a.1.2.1 i)
  have han0 : ∀ i, 0 ≤ an i := fun i => sub_nonneg.mpr (min_le_left _ _)
  have hbn0 : ∀ i, 0 ≤ bn i := fun i => sub_nonneg.mpr (min_le_right _ _)
  let S : ℝ := ∑ i : Fin k, an i
  have hSb : ∑ i : Fin k, bn i = S := by
    dsimp [S, an, bn]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, (u n).1.2.2, a.1.2.2]
  have hS_le : S ≤ ∑ i : Fin k, |pn i - pa i| := by
    dsimp [S, an, mn]
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h : pn i ≤ pa i
    · rw [min_eq_left h, sub_self]; exact abs_nonneg _
    · push_neg at h; rw [min_eq_right h.le, abs_of_pos (sub_pos.mpr h)]
  have hxn_le : ∀ i, |xn i| ≤ R := fun i => by
    have h1 := hN0 n hn0
    rw [Real.dist_eq] at h1
    have h2 : ‖xn‖ ≤ R := by dsimp [R, xn]; linarith [(abs_lt.mp h1).2]
    exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm xn i) h2
  have hxa_le : ∀ i, |xa i| ≤ R := fun i =>
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm xa i) (by dsimp [R, xa]; linarith)
  have hpi_rep : ∀ (px : stdSimplex ℝ (Fin k) × (Fin k → ℝ)),
      (piParam k px).1 = ∑ i : Fin k, Finsupp.single (px.2 i) (px.1.1 i) := by
    intro px
    ext y
    simp only [piParam, mix, shift_zero, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, dirac_apply, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  let γ_raw : (ℝ × ℝ) →₀ ℝ :=
    (∑ i : Fin k, Finsupp.single (xn i, xa i) (mn i)) +
    (if S = 0 then 0 else ∑ i : Fin k, ∑ j : Fin k, Finsupp.single (xn i, xa j) (an i * bn j / S))
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun i _ => han0 i)
  have hγ_nonneg : ∀ xy, 0 ≤ γ_raw xy := by
    intro xy
    dsimp [γ_raw]
    refine add_nonneg ?_ ?_
    · rw [Finsupp.finset_sum_apply]
      exact Finset.sum_nonneg (fun i _ => by rw [Finsupp.single_apply]; split_ifs; exact hmn0 i; exact le_rfl)
    · split_ifs with hS0
      · simp
      · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
        simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
        exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by
          split_ifs
          · exact div_nonneg (mul_nonneg (han0 i) (hbn0 j)) hSpos.le
          · exact le_rfl))
  have hγ_fst : Finsupp.mapDomain Prod.fst γ_raw = (piParam k (u n)).1 := by
    rw [hpi_rep (u n)]
    dsimp [γ_raw]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_finset_sum]
    simp only [Finsupp.mapDomain_single]
    split_ifs with hS0
    · rw [Finsupp.mapDomain_zero, add_zero]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have han_i : an i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => han0 j)).mp hS0 i (Finset.mem_univ i)
      have heq : mn i = pn i := by dsimp [an] at han_i; linarith
      rw [heq]
    · rw [Finsupp.mapDomain_finset_sum]
      have h2 : ∑ i : Fin k, Finsupp.mapDomain Prod.fst
          (∑ j : Fin k, Finsupp.single (xn i, xa j) (an i * bn j / S)) =
          ∑ i : Fin k, Finsupp.single (xn i) (an i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finsupp.mapDomain_finset_sum]
        simp only [Finsupp.mapDomain_single, ← Finsupp.single_finset_sum]
        congr 1
        simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hSb]
        rw [mul_inv_cancel₀ hS0, mul_one]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finsupp.single_add]; congr 1; dsimp [an]; ring
  have hγ_snd : Finsupp.mapDomain Prod.snd γ_raw = (piParam k a).1 := by
    rw [hpi_rep a]
    dsimp [γ_raw]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_finset_sum]
    simp only [Finsupp.mapDomain_single]
    split_ifs with hS0
    · rw [Finsupp.mapDomain_zero, add_zero]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hSb0 : ∑ j : Fin k, bn j = 0 := hSb.trans hS0
      have hbn_i : bn i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hbn0 j)).mp hSb0 i (Finset.mem_univ i)
      have heq : mn i = pa i := by dsimp [bn] at hbn_i; linarith
      rw [heq]
    · simp only [Finsupp.mapDomain_finset_sum, Finsupp.mapDomain_single]
      have h2 : ∑ i : Fin k, ∑ j : Fin k, Finsupp.single (xa j) (an i * bn j / S) =
          ∑ j : Fin k, Finsupp.single (xa j) (bn j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← Finsupp.single_finset_sum]
        congr 1
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        change S * bn j * S⁻¹ = bn j
        field_simp [hS0]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finsupp.single_add]; congr 1; dsimp [bn]; ring
  let γ : Coupling (piParam k (u n)) (piParam k a) := ⟨γ_raw, hγ_nonneg, hγ_fst, hγ_snd⟩
  have hsum_cost : γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) ≤
      (∑ i : Fin k, |xn i - xa i| ^ p) + (2 * R) ^ p * (∑ i : Fin k, |pn i - pa i|) := by
    have hadd : ∀ (g₁ g₂ : (ℝ × ℝ) →₀ ℝ),
        (g₁ + g₂).sum (fun xy w => w * |xy.1 - xy.2| ^ p) =
        g₁.sum (fun xy w => w * |xy.1 - xy.2| ^ p) + g₂.sum (fun xy w => w * |xy.1 - xy.2| ^ p) :=
      fun g₁ g₂ => Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    have hfin_sum : ∀ {ι : Type} (t : Finset ι) (F : ι → (ℝ × ℝ) →₀ ℝ),
        (∑ i ∈ t, F i).sum (fun xy w => w * |xy.1 - xy.2| ^ p) =
        ∑ i ∈ t, (F i).sum (fun xy w => w * |xy.1 - xy.2| ^ p) := by
      intro ι t F
      induction t using Finset.induction_on with
      | empty => simp
      | insert b t hb ih => rw [Finset.sum_insert hb, hadd, Finset.sum_insert hb, ih]
    dsimp [γ, γ_raw]
    rw [hadd]
    have hpart1 : (∑ i : Fin k, Finsupp.single (xn i, xa i) (mn i)).sum (fun xy w => w * |xy.1 - xy.2| ^ p) ≤
        ∑ i : Fin k, |xn i - xa i| ^ p := by
      rw [hfin_sum Finset.univ (fun i => Finsupp.single (xn i, xa i) (mn i))]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Finsupp.sum_single_index (zero_mul _)]
      have hmn1 : mn i ≤ 1 := by
        have hp_le1 : pn i ≤ 1 := by
          calc pn i ≤ ∑ j : Fin k, pn j := Finset.single_le_sum (fun j _ => (u n).1.2.1 j) (Finset.mem_univ i)
            _ = 1 := (u n).1.2.2
        exact le_trans (min_le_left _ _) hp_le1
      calc mn i * |xn i - xa i| ^ p ≤ 1 * |xn i - xa i| ^ p :=
            mul_le_mul_of_nonneg_right hmn1 (Real.rpow_nonneg (abs_nonneg _) p)
        _ = |xn i - xa i| ^ p := one_mul _
    have hpart2 : (if S = 0 then (0 : (ℝ × ℝ) →₀ ℝ) else
        ∑ i : Fin k, ∑ j : Fin k, Finsupp.single (xn i, xa j) (an i * bn j / S)).sum
        (fun xy w => w * |xy.1 - xy.2| ^ p) ≤ (2 * R) ^ p * ∑ i : Fin k, |pn i - pa i| := by
      split_ifs with hS0
      · simp; positivity
      · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
        rw [hfin_sum Finset.univ]
        calc ∑ i : Fin k, (∑ j : Fin k, Finsupp.single (xn i, xa j) (an i * bn j / S)).sum
              (fun xy w => w * |xy.1 - xy.2| ^ p)
            = ∑ i : Fin k, ∑ j : Fin k, (an i * bn j / S) * |xn i - xa j| ^ p := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [hfin_sum Finset.univ]
              exact Finset.sum_congr rfl (fun j _ => Finsupp.sum_single_index (zero_mul _))
          _ ≤ ∑ i : Fin k, ∑ j : Fin k, (an i * bn j / S) * (2 * R) ^ p := by
              refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (han0 i) (hbn0 j)) hSpos.le)
              refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le
              have := abs_sub (xn i) (xa j)
              linarith [hxn_le i, hxa_le j]
          _ = (2 * R) ^ p * S := by
              have h1 : ∀ i : Fin k, ∑ j : Fin k, (an i * bn j / S) * (2 * R) ^ p =
                  (2 * R) ^ p * an i := by
                intro i
                simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hSb]
                field_simp [hS0]
              simp only [h1, ← Finset.mul_sum]; rfl
          _ ≤ (2 * R) ^ p * ∑ i : Fin k, |pn i - pa i| :=
              mul_le_mul_of_nonneg_left hS_le (Real.rpow_nonneg (by positivity) p)
    linarith
  have hlt_dp : γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) < δ ^ p := by
    have h1 := hN1 n hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      exact add_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) p))
        (mul_nonneg (Real.rpow_nonneg (by positivity) p) (Finset.sum_nonneg (fun i _ => abs_nonneg _))))] at h1
    exact lt_of_le_of_lt hsum_cost h1
  have hcost_lt : couplingCost p γ.1 < δ := by
    unfold couplingCost
    have hnn : 0 ≤ γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) := by
      rw [Finsupp.sum]; exact Finset.sum_nonneg (fun xy _ => mul_nonneg (γ.2.1 xy) (Real.rpow_nonneg (abs_nonneg _) p))
    calc (γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p)) ^ (1 / p)
        < (δ ^ p) ^ (1 / p) := Real.rpow_lt_rpow hnn hlt_dp (one_div_pos.mpr hp_pos)
      _ = δ := by rw [← Real.rpow_mul hδ.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  exact lt_of_le_of_lt (Wp_le_couplingCost p γ) hcost_lt

-- Helper: Wp(mix2 t ν_bar (dirac x), ν_bar)^p ≤ t * 2^p * (|x|^p + expect (|y|^p) ν_bar)
lemma wp_mix2_dirac_le {p : ℝ} (hp1 : 1 ≤ p) (ν : ProbLaw) (x : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Wp p (mix2 t ht0 ht1 ν (dirac x)) ν ≤
      (t * (2 : ℝ) ^ p * (|x| ^ p + expect (fun y => |y| ^ p) ν)) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  let γ_raw : (ℝ × ℝ) →₀ ℝ := (1 - t) • (diagCoupling ν).1 + t • (prodCoupling (dirac x) ν).1
  have hγ_nonneg : ∀ xy, 0 ≤ γ_raw xy := fun xy => by
    dsimp [γ_raw]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ((diagCoupling ν).2.1 xy))
      (mul_nonneg ht0 ((prodCoupling (dirac x) ν).2.1 xy))
  have hγ_fst : Finsupp.mapDomain Prod.fst γ_raw = (mix2 t ht0 ht1 ν (dirac x)).1 := by
    dsimp [γ_raw]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
      (diagCoupling ν).2.2.1, (prodCoupling (dirac x) ν).2.2.1]
    rfl
  have hγ_snd : Finsupp.mapDomain Prod.snd γ_raw = ν.1 := by
    dsimp [γ_raw]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
      (diagCoupling ν).2.2.2, (prodCoupling (dirac x) ν).2.2.2, ← add_smul]
    simp
  let γ : Coupling (mix2 t ht0 ht1 ν (dirac x)) ν := ⟨γ_raw, hγ_nonneg, hγ_fst, hγ_snd⟩
  have hdiag0 : (diagCoupling ν).1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) = 0 := by
    unfold diagCoupling
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    simp only [sub_self, abs_zero, Real.zero_rpow hp_pos.ne', mul_zero, Finsupp.sum]
    exact Finset.sum_const_zero
  have hprod_sum : (prodCoupling (dirac x) ν).1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) =
      expect (fun y => |x - y| ^ p) ν := by
    have hadd : ∀ (g₁ g₂ : (ℝ × ℝ) →₀ ℝ),
        (g₁ + g₂).sum (fun xy w => w * |xy.1 - xy.2| ^ p) =
        g₁.sum (fun xy w => w * |xy.1 - xy.2| ^ p) + g₂.sum (fun xy w => w * |xy.1 - xy.2| ^ p) :=
      fun g₁ g₂ => Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    have hfin_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → (ℝ × ℝ) →₀ ℝ),
        (∑ i ∈ s, F i).sum (fun xy w => w * |xy.1 - xy.2| ^ p) =
        ∑ i ∈ s, (F i).sum (fun xy w => w * |xy.1 - xy.2| ^ p) := by
      intro ι s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih => rw [Finset.sum_insert hb, hadd, Finset.sum_insert hb, ih]
    dsimp [prodCoupling]
    rw [supp_dirac, Finset.sum_singleton, hfin_sum (supp ν)]
    unfold expect; rw [Finsupp.sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finsupp.sum_single_index (zero_mul _), dirac_apply, if_pos rfl, one_mul]
  have hsum_le : γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) ≤
      t * (2 : ℝ) ^ p * (|x| ^ p + expect (fun y => |y| ^ p) ν) := by
    dsimp [γ, γ_raw]
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum_smul_index' (fun _ => zero_mul _)]
    have hpull : ∀ (c : ℝ) (g : (ℝ × ℝ) →₀ ℝ),
        g.sum (fun xy w => (c * w) * |xy.1 - xy.2| ^ p) = c * g.sum (fun xy w => w * |xy.1 - xy.2| ^ p) := by
      intro c g; rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun xy _ => by ring)
    simp only [smul_eq_mul, hpull, hdiag0, mul_zero, zero_add, hprod_sum]
    have hxy_le : expect (fun y => |x - y| ^ p) ν ≤ (2 : ℝ) ^ p * (|x| ^ p + expect (fun y => |y| ^ p) ν) := by
      unfold expect; rw [Finsupp.sum, Finsupp.sum]
      have h1 : (2 : ℝ) ^ p * (|x| ^ p + ∑ y ∈ ν.1.support, ν.1 y * |y| ^ p) =
          ∑ y ∈ ν.1.support, ν.1 y * ((2 : ℝ) ^ p * (|x| ^ p + |y| ^ p)) := by
        have hs := ν.sum_eq; rw [Finsupp.sum] at hs
        calc (2 : ℝ) ^ p * (|x| ^ p + ∑ y ∈ ν.1.support, ν.1 y * |y| ^ p)
            = (2 : ℝ) ^ p * ((∑ y ∈ ν.1.support, ν.1 y) * |x| ^ p + ∑ y ∈ ν.1.support, ν.1 y * |y| ^ p) := by
              rw [hs, one_mul]
          _ = ∑ y ∈ ν.1.support, ν.1 y * ((2 : ℝ) ^ p * (|x| ^ p + |y| ^ p)) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun y _ => by ring)
      rw [h1]
      refine Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg y))
      have hmax : |x - y| ≤ 2 * max |x| |y| := by
        have := abs_sub x y
        linarith [le_max_left |x| |y|, le_max_right |x| |y|]
      calc |x - y| ^ p ≤ (2 * max |x| |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) hmax hp_pos.le
        _ = (2 : ℝ) ^ p * (max |x| |y|) ^ p := Real.mul_rpow (by norm_num) (le_trans (abs_nonneg x) (le_max_left _ _))
        _ ≤ (2 : ℝ) ^ p * (|x| ^ p + |y| ^ p) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) p)
            rcases le_total |x| |y| with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg x) p]
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg y) p]
    calc t * expect (fun y => |x - y| ^ p) ν
        ≤ t * ((2 : ℝ) ^ p * (|x| ^ p + expect (fun y => |y| ^ p) ν)) :=
          mul_le_mul_of_nonneg_left hxy_le ht0
      _ = t * (2 : ℝ) ^ p * (|x| ^ p + expect (fun y => |y| ^ p) ν) := by ring
  refine le_trans (Wp_le_couplingCost p γ) ?_
  unfold couplingCost
  have hnn : 0 ≤ γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) := by
    rw [Finsupp.sum]; exact Finset.sum_nonneg (fun xy _ => mul_nonneg (γ.2.1 xy) (Real.rpow_nonneg (abs_nonneg _) p))
  exact Real.rpow_le_rpow hnn hsum_le (one_div_pos.mpr hp_pos).le

-- Converse continuity: if g is continuous and |g(x)| ≤ C (1 + |x|^p), then ν ↦ expect g ν is Wp-continuous
lemma expect_wpContinuous_of_polyGrowth {p : ℝ} (hp1 : 1 ≤ p) {g : ℝ → ℝ}
    (hg_cont : Continuous g) {C : ℝ} (hC0 : 0 ≤ C) (hg_grow : ∀ x : ℝ, |g x| ≤ C * (1 + |x| ^ p)) :
    @Continuous ProbLaw ℝ (wpTopology p) inferInstance (fun ν => expect g ν) := by
  have hp_pos : 0 < p := by linarith
  letI : TopologicalSpace ProbLaw := wpTopology p
  rw [continuous_def]
  intro V hV ν hν
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (expect g ν) hν
  let R₀ : ℝ := (supp ν).sup' (supp_nonempty ν) (fun y => |y|)
  have hR₀0 : 0 ≤ R₀ := le_trans (abs_nonneg _) (Finset.le_sup' (f := fun y => |y|) (supp_nonempty ν).choose_spec)
  let R : ℝ := R₀ + 1
  have huc : UniformContinuousOn g (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (ε / 2) (by linarith)
  let δ_u : ℝ := min δ₀ 1
  have hδu_pos : 0 < δ_u := lt_min hδ₀_pos one_pos
  have hδu_le1 : δ_u ≤ 1 := min_le_right _ _
  -- Constant C' for |x - y| ≥ δ_u and |y| ≤ R₀:
  -- |g(x) - g(y)| ≤ C * (2 + |x|^p + R₀^p) ≤ C' * |x - y|^p
  let K_scale : ℝ := 1 + R₀ / δ_u
  have hKs_pos : 0 < K_scale := by dsimp [K_scale]; positivity
  let C' : ℝ := C * (2 / (δ_u ^ p) + K_scale ^ p + R₀ ^ p / (δ_u ^ p)) + 1
  have hC'_pos : 0 < C' := by dsimp [C']; positivity
  let δ : ℝ := (ε / (2 * C')) ^ (1 / p)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith)) (1 / p)
  refine ⟨δ, hδ_pos, fun μ hμ => hball ?_⟩
  obtain ⟨γ, hγ_lt⟩ := exists_coupling_lt hμ
  have hcost_p : γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) < ε / (2 * C') := by
    unfold couplingCost at hγ_lt
    have hnonneg : 0 ≤ γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) := by
      rw [Finsupp.sum]
      exact Finset.sum_nonneg (fun xy _ => mul_nonneg (γ.2.1 xy) (Real.rpow_nonneg (abs_nonneg _) p))
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hnonneg (1 / p)) hγ_lt hp_pos
    rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    dsimp [δ] at h1
    rw [← Real.rpow_mul (div_pos hε (by linarith)).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    exact h1
  -- Compute expect g μ - expect g ν via coupling γ
  have hexp_μ : expect g μ = γ.1.sum (fun xy w => w * g xy.1) := by
    conv_lhs => rw [expect, ← γ.2.2.1]
    exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  have hexp_ν : expect g ν = γ.1.sum (fun xy w => w * g xy.2) := by
    conv_lhs => rw [expect, ← γ.2.2.2]
    exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  have hmass : γ.1.sum (fun _ w => w) = 1 := by
    have h1 := expect_const 1 μ
    conv_lhs at h1 => rw [expect, ← γ.2.2.1]
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)] at h1
    simpa using h1
  -- For every xy ∈ γ.1.support, |xy.2| ≤ R₀
  have hy_le : ∀ xy ∈ γ.1.support, |xy.2| ≤ R₀ := by
    intro xy hxy
    have hpos : 0 < γ.1 xy := lt_of_le_of_ne (γ.2.1 xy) (Ne.symm (Finsupp.mem_support_iff.mp hxy))
    have hν_pos : 0 < ν.1 xy.2 := by
      rw [← γ.2.2.2, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      have h1 : (Finsupp.single xy.2 (γ.1 xy)) xy.2 ≤
          ∑ ab ∈ γ.1.support, (Finsupp.single ab.2 (γ.1 ab)) xy.2 :=
        Finset.single_le_sum (f := fun ab => (Finsupp.single ab.2 (γ.1 ab)) xy.2)
          (fun ab _ => by dsimp only; rw [Finsupp.single_apply]; split_ifs; exact γ.2.1 ab; exact le_rfl) hxy
      rw [Finsupp.single_eq_same] at h1
      exact lt_of_lt_of_le hpos h1
    exact Finset.le_sup' (f := fun y => |y|) ((mem_supp_iff ν xy.2).mpr hν_pos)
  have hdiff_le : |expect g μ - expect g ν| ≤
      ε / 2 + C' * γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) := by
    rw [hexp_μ, hexp_ν, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    have hrew : ∑ xy ∈ γ.1.support, (γ.1 xy * g xy.1 - γ.1 xy * g xy.2) =
        ∑ xy ∈ γ.1.support, γ.1 xy * (g xy.1 - g xy.2) :=
      Finset.sum_congr rfl (fun xy _ => by ring)
    rw [hrew]
    calc |∑ xy ∈ γ.1.support, γ.1 xy * (g xy.1 - g xy.2)|
        ≤ ∑ xy ∈ γ.1.support, |γ.1 xy * (g xy.1 - g xy.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ xy ∈ γ.1.support, γ.1 xy * (ε / 2 + C' * |xy.1 - xy.2| ^ p) := by
          refine Finset.sum_le_sum (fun xy hxy => ?_)
          rw [abs_mul, abs_of_nonneg (γ.2.1 xy)]
          refine mul_le_mul_of_nonneg_left ?_ (γ.2.1 xy)
          have hyR₀ : |xy.2| ≤ R₀ := hy_le xy hxy
          by_cases hclose : |xy.1 - xy.2| < δ_u
          · have hxR : |xy.1| ≤ R := by
              have := abs_sub_abs_le_abs_sub xy.1 xy.2
              dsimp [R]; linarith
            have hyR : |xy.2| ≤ R := by dsimp [R]; linarith
            have hlt := hδ₀ xy.1 (abs_le.mp hxR) xy.2 (abs_le.mp hyR)
              (by rw [Real.dist_eq]; exact lt_of_lt_of_le hclose (min_le_left _ _))
            rw [Real.dist_eq] at hlt
            have : 0 ≤ C' * |xy.1 - xy.2| ^ p := mul_nonneg hC'_pos.le (Real.rpow_nonneg (abs_nonneg _) p)
            linarith
          · push_neg at hclose
            have hδp_pos : 0 < δ_u ^ p := Real.rpow_pos_of_pos hδu_pos p
            have hpow_ge : δ_u ^ p ≤ |xy.1 - xy.2| ^ p :=
              Real.rpow_le_rpow hδu_pos.le hclose hp_pos.le
            have hx_le : |xy.1| ≤ K_scale * |xy.1 - xy.2| := by
              have h1 : |xy.1| ≤ |xy.1 - xy.2| + |xy.2| := by
                have := abs_sub_abs_le_abs_sub xy.1 xy.2; linarith
              have h2 : R₀ ≤ (R₀ / δ_u) * |xy.1 - xy.2| := by
                have h3 := mul_le_mul_of_nonneg_left hclose (div_nonneg hR₀0 hδu_pos.le)
                rwa [div_mul_cancel₀ R₀ hδu_pos.ne'] at h3
              dsimp [K_scale]; linarith
            have hxp : |xy.1| ^ p ≤ K_scale ^ p * |xy.1 - xy.2| ^ p := by
              rw [← Real.mul_rpow hKs_pos.le (abs_nonneg _)]
              exact Real.rpow_le_rpow (abs_nonneg _) hx_le hp_pos.le
            have h1_le : 1 ≤ (1 / δ_u ^ p) * |xy.1 - xy.2| ^ p := by
              rw [one_div_mul_eq_div, one_le_div hδp_pos]; exact hpow_ge
            have hR₀p : |xy.2| ^ p ≤ (R₀ ^ p / δ_u ^ p) * |xy.1 - xy.2| ^ p := by
              calc |xy.2| ^ p ≤ R₀ ^ p := Real.rpow_le_rpow (abs_nonneg _) hyR₀ hp_pos.le
                _ = R₀ ^ p * 1 := (mul_one _).symm
                _ ≤ R₀ ^ p * ((1 / δ_u ^ p) * |xy.1 - xy.2| ^ p) :=
                    mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg hR₀0 p)
                _ = (R₀ ^ p / δ_u ^ p) * |xy.1 - xy.2| ^ p := by ring
            have hgx := hg_grow xy.1
            have hgy := hg_grow xy.2
            have hbd : |g xy.1 - g xy.2| ≤ C * (2 + |xy.1| ^ p + |xy.2| ^ p) := by
              calc |g xy.1 - g xy.2| ≤ |g xy.1| + |g xy.2| := abs_sub _ _
                _ ≤ C * (1 + |xy.1| ^ p) + C * (1 + |xy.2| ^ p) := add_le_add hgx hgy
                _ = C * (2 + |xy.1| ^ p + |xy.2| ^ p) := by ring
            have h2_le : 2 + |xy.1| ^ p + |xy.2| ^ p ≤
                (2 / δ_u ^ p + K_scale ^ p + R₀ ^ p / δ_u ^ p) * |xy.1 - xy.2| ^ p := by
              have h2a : (2 : ℝ) ≤ (2 / δ_u ^ p) * |xy.1 - xy.2| ^ p := by
                have := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 2)
                have heq : 2 * (1 / δ_u ^ p * |xy.1 - xy.2| ^ p) = 2 / δ_u ^ p * |xy.1 - xy.2| ^ p := by ring
                linarith
              linarith
            have hC_le : C * (2 + |xy.1| ^ p + |xy.2| ^ p) ≤ C' * |xy.1 - xy.2| ^ p := by
              have h1 := mul_le_mul_of_nonneg_left h2_le hC0
              dsimp [C']
              nlinarith [Real.rpow_nonneg (abs_nonneg (xy.1 - xy.2)) p]
            linarith
      _ = ε / 2 + C' * γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) := by
          rw [Finsupp.sum]
          have h1 : ∑ xy ∈ γ.1.support, γ.1 xy * (ε / 2 + C' * |xy.1 - xy.2| ^ p) =
              (∑ xy ∈ γ.1.support, γ.1 xy) * (ε / 2) +
              C' * ∑ xy ∈ γ.1.support, γ.1 xy * |xy.1 - xy.2| ^ p := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun xy _ => by ring)
          have hm : ∑ xy ∈ γ.1.support, γ.1 xy = 1 := hmass
          rw [h1, hm, one_mul]
  rw [Metric.mem_ball, Real.dist_eq]
  have hmul : C' * γ.1.sum (fun xy w => w * |xy.1 - xy.2| ^ p) < ε / 2 := by
    have := mul_lt_mul_of_pos_left hcost_p hC'_pos
    have heq : C' * (ε / (2 * C')) = ε / 2 := by field_simp [hC'_pos.ne']
    linarith
  linarith

-- Theorem 3B: Complete Characterization of Wp-Continuous Bellman-Closed Maps (1 ≤ p < ∞)
def HasWpRep (p : ℝ) {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∃ (d : ℕ) (hd : d ≤ m) (f : ℝ → Fin d → ℝ)
    (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (ι : (Fin d → ℝ) → (Fin m → ℝ)),
    let W : Submodule ℝ (ℝ → ℝ) :=
      Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))
    let Q := convexHull ℝ (Set.range f)
    let qQ : ProbLaw → Q := fun ν =>
      ⟨fun j => expect (fun x => f x j) ν, by
        have heq : (fun j => expect (fun x => f x j) ν) = ∑ x ∈ supp ν, ν.1 x • f x := by
          ext j; simp [expect, Finsupp.sum, supp]
        rw [heq]
        exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
          (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)⟩
    LinearIndependent ℝ (Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)) ∧
    (∀ q ∈ pairs, 0 ≤ q.2 ∧ 1 ≤ mult q ∧ q.1 = 0 ∧ mult q ≤ Nat.floor p + 1) ∧
    ((0, 0) ∈ pairs) ∧
    (∑ q ∈ pairs.filter (fun q => q.2 = 0), mult q +
      2 * ∑ q ∈ pairs.filter (fun q => 0 < q.2), mult q = d + 1) ∧
    W = ExpPolySubspace pairs mult ∧
    Set.InjOn ι Q ∧
    (@Continuous Q (Fin m → ℝ) (TopologicalSpace.coinduced qQ (wpTopology p)) inferInstance
      (fun y : Q => ι y.1)) ∧
    (∀ ν : ProbLaw, U ν = ι (fun j => expect (fun x => f x j) ν))

theorem theorem3B_Wp_continuous {p : ℝ} (hp1 : 1 ≤ p) {m : ℕ} (U : ProbLaw → Fin m → ℝ) :
    (BellmanClosed U ∧ WpContinuous p U) ↔ HasWpRep p U := by
  have hp_pos : 0 < p := by linarith
  constructor
  · rintro ⟨hB, hWp⟩
    have hF : FinParamContinuous U := finParamContinuous_of_wpContinuous hp1 hWp
    have hC : HasExpPolyRep U := (theorem2_continuous_characterization U).2.mp ⟨hB, hF⟩
    obtain ⟨d, hd, f, pairs, mult, ι, hli, hvalid, h00, hdim_eq, hW_eq, hι_inj, hι_K_cont, hU_eq⟩ := hC
    let W : Submodule ℝ (ℝ → ℝ) :=
      Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j)))
    -- Claim: ‖f x‖ = O(1 + |x|^p)!
    have hf_grow : ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x| ^ p) := by
      by_cases hd0 : d = 0
      · subst hd0; exact ⟨0, fun x => by simp [Pi.norm_def]⟩
      · obtain ⟨_, ν_bar, c, ρ, K₀, hρ_pos, hK₀_comp, hK₀_sub, _, hq_bar, hball, ⟨R, hK₀_Icc⟩⟩ :=
          exists_interior_ball_in_convexHull (by omega) f hli
        have hι_K₀_cont : ContinuousOn ι K₀ :=
          (hι_K_cont (Set.Icc (-R) R) isCompact_Icc).mono hK₀_Icc
        have hι_K₀_inj : Set.InjOn ι K₀ := hι_inj.mono hK₀_sub
        by_contra hunb
        push_neg at hunb
        have hex : ∀ k : ℕ, ∃ x : ℝ, max ρ (((k : ℝ) + 1) * (1 + |x| ^ p)) < ‖f x - c‖ := by
          intro k
          let B : ℝ := max ρ ((k : ℝ) + 1) + ‖c‖
          obtain ⟨x, hx⟩ := hunb B
          refine ⟨x, ?_⟩
          have h1 := norm_sub_norm_le (f x) c
          have h1xp : 1 ≤ 1 + |x| ^ p := by linarith [Real.rpow_nonneg (abs_nonneg x) p]
          have hge1 : ρ + ‖c‖ ≤ B * (1 + |x| ^ p) := by
            have : ρ + ‖c‖ ≤ B := by dsimp [B]; linarith [le_max_left ρ ((k : ℝ) + 1)]
            nlinarith [le_max_left ρ ((k : ℝ) + 1), norm_nonneg c]
          have hge2 : ((k : ℝ) + 1) * (1 + |x| ^ p) + ‖c‖ ≤ B * (1 + |x| ^ p) := by
            have : (k : ℝ) + 1 + ‖c‖ ≤ B := by dsimp [B]; linarith [le_max_right ρ ((k : ℝ) + 1)]
            nlinarith [norm_nonneg c]
          exact max_lt (by linarith) (by linarith)
        let xk : ℕ → ℝ := fun k => (hex k).choose
        have hxk_big : ∀ k : ℕ, max ρ (((k : ℝ) + 1) * (1 + |xk k| ^ p)) < ‖f (xk k) - c‖ :=
          fun k => (hex k).choose_spec
        let tk : ℕ → ℝ := fun k => ρ / ‖f (xk k) - c‖
        have htk0 : ∀ k, 0 ≤ tk k := fun k => div_nonneg hρ_pos.le (norm_nonneg _)
        have htk1 : ∀ k, tk k ≤ 1 := fun k =>
          (div_le_one (lt_of_lt_of_le hρ_pos (le_trans (le_max_left _ _) (hxk_big k).le))).mpr
            (le_trans (le_max_left _ _) (hxk_big k).le)
        let ηk : ℕ → ProbLaw := fun k => mix2 (tk k) (htk0 k) (htk1 k) ν_bar (dirac (xk k))
        -- Wp p (ηk k) ν_bar → 0!
        have hwp_tend : Filter.Tendsto (fun k => Wp p (ηk k) ν_bar) Filter.atTop (nhds 0) := by
          let Ebar : ℝ := expect (fun y => |y| ^ p) ν_bar
          have hEbar : 0 ≤ Ebar := by
            dsimp [Ebar]; unfold expect; rw [Finsupp.sum]
            exact Finset.sum_nonneg (fun y _ => mul_nonneg (ν_bar.nonneg y) (Real.rpow_nonneg (abs_nonneg y) p))
          let Aconst : ℝ := ρ * (2 : ℝ) ^ p * (1 + Ebar)
          have hinner_le : ∀ k, tk k * (2 : ℝ) ^ p * (|xk k| ^ p + Ebar) ≤ Aconst / ((k : ℝ) + 1) := by
            intro k
            have h1 : |xk k| ^ p + Ebar ≤ (1 + Ebar) * (1 + |xk k| ^ p) := by
              nlinarith [Real.rpow_nonneg (abs_nonneg (xk k)) p]
            have hbig : ((k : ℝ) + 1) * (1 + |xk k| ^ p) < ‖f (xk k) - c‖ :=
              lt_of_le_of_lt (le_max_right _ _) (hxk_big k)
            have hpos1 : 0 < ((k : ℝ) + 1) * (1 + |xk k| ^ p) := by
              have : 0 < 1 + |xk k| ^ p := by linarith [Real.rpow_nonneg (abs_nonneg (xk k)) p]
              positivity
            have htk_le : tk k ≤ ρ / (((k : ℝ) + 1) * (1 + |xk k| ^ p)) :=
              div_le_div_of_nonneg_left hρ_pos.le hpos1 hbig.le
            have hpos2 : 0 < 1 + |xk k| ^ p := by linarith [Real.rpow_nonneg (abs_nonneg (xk k)) p]
            calc tk k * (2 : ℝ) ^ p * (|xk k| ^ p + Ebar)
                ≤ (ρ / (((k : ℝ) + 1) * (1 + |xk k| ^ p))) * (2 : ℝ) ^ p *
                  ((1 + Ebar) * (1 + |xk k| ^ p)) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_right htk_le (Real.rpow_nonneg (by norm_num) p))
                    h1 (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hEbar) (by positivity)
              _ = Aconst / ((k : ℝ) + 1) := by dsimp [Aconst]; field_simp [hpos2.ne']
          have hup_tend : Filter.Tendsto (fun k : ℕ => (Aconst / ((k : ℝ) + 1)) ^ (1 / p))
              Filter.atTop (nhds 0) := by
            have h0 : Filter.Tendsto (fun k : ℕ => Aconst / ((k : ℝ) + 1)) Filter.atTop (nhds 0) := by
              simpa [div_eq_mul_inv] using
                (tendsto_const_nhds (x := Aconst)).mul tendsto_one_div_add_atTop_nhds_zero_nat
            have hr := (Real.continuous_rpow_const (one_div_pos.mpr hp_pos).le).tendsto 0
            rw [Real.zero_rpow (one_div_pos.mpr hp_pos).ne'] at hr
            exact hr.comp h0
          refine squeeze_zero (fun k => Wp_nonneg p (ηk k) ν_bar) (fun k => ?_) hup_tend
          refine le_trans (wp_mix2_dirac_le hp1 ν_bar (xk k) (htk0 k) (htk1 k)) ?_
          exact Real.rpow_le_rpow (by positivity) (hinner_le k) (one_div_pos.mpr hp_pos).le
        -- Hence U (ηk k) → U ν_bar!
        have hU_tend : Filter.Tendsto (fun k => U (ηk k)) Filter.atTop (nhds (U ν_bar)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨δ, hδ, hδU⟩ := hWp ν_bar ε hε
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hwp_tend) δ hδ
          refine ⟨N, fun k hk => hδU (ηk k) ?_⟩
          have h1 := hN k hk
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Wp_nonneg p (ηk k) ν_bar)] at h1
        let wk : ℕ → (Fin d → ℝ) := fun k => c + tk k • (f (xk k) - c)
        have hwk_eq : ∀ k, (fun j => expect (fun x => f x j) (ηk k)) = wk k := by
          intro k; ext j
          dsimp [ηk, wk]; rw [expect_mix2, expect_dirac]
          have hc_j := congrFun hq_bar j; rw [hc_j]; ring
        have hwk_norm : ∀ k, ‖wk k - c‖ = ρ := by
          intro k
          have hpos : 0 < ‖f (xk k) - c‖ :=
            lt_of_lt_of_le hρ_pos (le_trans (le_max_left _ _) (hxk_big k).le)
          simp only [wk, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (htk0 k)]
          dsimp [tk]; exact div_mul_cancel₀ ρ hpos.ne'
        have hwk_mem : ∀ k, wk k ∈ K₀ := fun k => hball (wk k) (hwk_norm k).le
        have hc_mem : c ∈ K₀ := hball c (by simp [hρ_pos.le])
        have hι_tend : Filter.Tendsto (fun k => ι (wk k)) Filter.atTop (nhds (ι c)) := by
          simpa [hU_eq, hwk_eq, hq_bar] using hU_tend
        have hwk_tend := tendsto_of_compact_inj_tendsto hK₀_comp hι_K₀_cont hι_K₀_inj hwk_mem hc_mem hι_tend
        have hnorm0 : Filter.Tendsto (fun k => ‖wk k - c‖) Filter.atTop (nhds 0) := by
          simpa using (hwk_tend.sub (tendsto_const_nhds (x := c))).norm
        simp only [hwk_norm] at hnorm0
        have hρ0 : ρ = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm0
        linarith
    -- Every g ∈ W = ExpPolySubspace pairs mult has O(1 + |x|^p) growth!
    have hW_grow : ∀ g ∈ ExpPolySubspace pairs mult, ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C * (1 + |x| ^ p) := by
      rw [← hW_eq]
      let Sg : Submodule ℝ (ℝ → ℝ) :=
        { carrier := {g | ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C * (1 + |x| ^ p)}
          add_mem' := by
            rintro g₁ g₂ ⟨C₁, h1⟩ ⟨C₂, h2⟩
            exact ⟨C₁ + C₂, fun x => by
              calc |g₁ x + g₂ x| ≤ |g₁ x| + |g₂ x| := abs_add_le _ _
                _ ≤ C₁ * (1 + |x| ^ p) + C₂ * (1 + |x| ^ p) := add_le_add (h1 x) (h2 x)
                _ = (C₁ + C₂) * (1 + |x| ^ p) := by ring⟩
          zero_mem' := ⟨0, fun _ => by simp⟩
          smul_mem' := by
            rintro a g ⟨C, h⟩
            exact ⟨|a| * C, fun x => by
              rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg a)⟩ }
      have hle : W ≤ Sg := by
        rw [Submodule.span_le]
        rintro g (rfl | ⟨j, rfl⟩)
        · exact ⟨1, fun x => by simp; exact Real.rpow_nonneg (abs_nonneg x) p⟩
        · obtain ⟨C, hC⟩ := hf_grow
          exact ⟨C, fun x => le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (f x) j) (hC x)⟩
      exact fun g hg => hle hg
    have hcond := expPoly_polyGrowth_forces hp1 pairs mult hvalid hW_grow
    let Q := convexHull ℝ (Set.range f)
    let qQ : ProbLaw → Q := fun ν =>
      ⟨fun j => expect (fun x => f x j) ν, by
        have heq : (fun j => expect (fun x => f x j) ν) = ∑ x ∈ supp ν, ν.1 x • f x := by
          ext j; simp [expect, Finsupp.sum, supp]
        rw [heq]
        exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
          (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)⟩
    have hι_quot : @Continuous Q (Fin m → ℝ) (TopologicalSpace.coinduced qQ (wpTopology p)) inferInstance
        (fun y : Q => ι y.1) := by
      letI : TopologicalSpace ProbLaw := wpTopology p
      letI : TopologicalSpace Q := TopologicalSpace.coinduced qQ (wpTopology p)
      rw [continuous_coinduced_dom]
      have heq : (fun y : Q => ι y.1) ∘ qQ = U := funext (fun ν => (hU_eq ν).symm)
      rw [heq]
      exact (wpContinuous_iff_continuous_wpTopology p U).mp hWp
    exact ⟨d, hd, f, pairs, mult, ι, hli,
      fun q hq => ⟨(hvalid q hq).1, (hvalid q hq).2, (hcond q hq).1, (hcond q hq).2⟩,
      h00, hdim_eq, hW_eq, hι_inj, hι_quot, hU_eq⟩
  · -- Converse (⇐)
    rintro ⟨d, hd, f, pairs, mult, ι, hli, hvalid_p, h00, _, hW_eq, hι_inj, hι_quot, hU_eq⟩
    let Q := convexHull ℝ (Set.range f)
    let qQ : ProbLaw → Q := fun ν =>
      ⟨fun j => expect (fun x => f x j) ν, by
        have heq : (fun j => expect (fun x => f x j) ν) = ∑ x ∈ supp ν, ν.1 x • f x := by
          ext j; simp [expect, Finsupp.sum, supp]
        rw [heq]
        exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
          (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)⟩
    have hWp_U : WpContinuous p U := by
      rw [wpContinuous_iff_continuous_wpTopology]
      letI : TopologicalSpace ProbLaw := wpTopology p
      letI : TopologicalSpace Q := TopologicalSpace.coinduced qQ (wpTopology p)
      have hcomp := continuous_coinduced_dom.mp hι_quot
      have heq : (fun y : Q => ι y.1) ∘ qQ = U := funext (fun ν => (hU_eq ν).symm)
      rwa [heq] at hcomp
    have hvalid : ∀ q ∈ pairs, 0 ≤ q.2 ∧ 1 ≤ mult q :=
      fun q hq => ⟨(hvalid_p q hq).1, (hvalid_p q hq).2.1⟩
    obtain ⟨M, ⟨hM0, hM_eq⟩, _⟩ := expPoly_matrix_recursion f pairs mult hli hvalid h00 hW_eq
    let q : ProbLaw → (Fin d → ℝ) := fun ν j => expect (fun x => f x j) ν
    have hq_mem : ∀ ν : ProbLaw, q ν ∈ Q := fun ν => (qQ ν).2
    have hq_shift : ∀ (s : ℝ) (ν : ProbLaw),
        Fin.cons 1 (q (shift s ν)) = (matExp (s • M)).mulVec (Fin.cons 1 (q ν)) := by
      intro s ν; ext i
      refine Fin.cases ?_ ?_ i
      · have hrow := matExp_smul_row0_zero M hM0 s
        simp only [Fin.cons_zero, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_succ]; simp [hrow]
      · intro j
        simp only [Fin.cons_succ, q, expect_shift]
        have hfx : ∀ x, f (x + s) j = ((matExp (s • M)).mulVec (Fin.cons 1 (f x))) j.succ :=
          fun x => (congrFun (hM_eq s x) j.succ).symm
        simp only [hfx, Matrix.mulVec, dotProduct, expect, Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        refine Fin.cases ?_ ?_ k
        · simp only [Fin.cons_zero, mul_one, ← Finset.sum_mul]
          have hs := ν.sum_eq; rw [Finsupp.sum] at hs; rw [hs, one_mul]
        · intro l
          simp only [Fin.cons_succ]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    have hBell : BellmanClosed U := by
      rw [bellmanClosed_iff_transInv_convexCongr]
      constructor
      · intro ν μ s hEq
        have hq_eq : q ν = q μ := hι_inj (hq_mem ν) (hq_mem μ) (by rwa [← hU_eq ν, ← hU_eq μ])
        have hqs : q (shift s ν) = q (shift s μ) := by
          ext j
          have h1 := congrFun (hq_shift s ν) j.succ
          have h2 := congrFun (hq_shift s μ) j.succ
          simp only [Fin.cons_succ, hq_eq] at h1 h2; rw [h1, h2]
        rw [hU_eq, hU_eq]; change ι (q (shift s ν)) = ι (q (shift s μ)); rw [hqs]
      · intro ν μ ζ t ht0 ht1 hEq
        have hq_eq : q ν = q μ := hι_inj (hq_mem ν) (hq_mem μ) (by rwa [← hU_eq ν, ← hU_eq μ])
        have hqm : q (mix2 t ht0.le ht1.le ν ζ) = q (mix2 t ht0.le ht1.le μ ζ) := by
          ext j; simp only [q, expect_mix2]
          have hj := congrFun hq_eq j; dsimp [q] at hj; rw [hj]
        rw [hU_eq, hU_eq]; change ι (q (mix2 t ht0.le ht1.le ν ζ)) = ι (q (mix2 t ht0.le ht1.le μ ζ)); rw [hqm]
    exact ⟨hBell, hWp_U⟩

-- Sufficiency of Euclidean continuity in Theorem 3B: if pairs satisfy the Wp growth condition
-- and ι is Euclidean-continuous on Q, then U = ι ∘ q is Wp-continuous!
lemma wpContinuous_of_euclidean_continuous {p : ℝ} (hp1 : 1 ≤ p) {m d : ℕ}
    (f : ℝ → Fin d → ℝ) (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ)
    (ι : (Fin d → ℝ) → (Fin m → ℝ))
    (hvalid : ∀ q ∈ pairs, 0 ≤ q.2 ∧ 1 ≤ mult q ∧ q.1 = 0 ∧ mult q ≤ Nat.floor p + 1)
    (h00 : (0, 0) ∈ pairs)
    (hW_eq : Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j))) =
      ExpPolySubspace pairs mult)
    (hι_cont : ContinuousOn ι (convexHull ℝ (Set.range f))) :
    WpContinuous p (fun ν => ι (fun j => expect (fun x => f x j) ν)) := by
  rw [wpContinuous_iff_continuous_wpTopology]
  letI : TopologicalSpace ProbLaw := wpTopology p
  obtain ⟨_, hcont_EP, _, _⟩ := expPolySubspace_converse pairs mult
    (fun q hq => ⟨(hvalid q hq).1, (hvalid q hq).2.1⟩) h00
  have hgrow := expPoly_polyGrowth_of_cond (by linarith) pairs mult
    (fun q hq => ⟨(hvalid q hq).2.2.1, (hvalid q hq).2.2.2⟩)
  let q : ProbLaw → (Fin d → ℝ) := fun ν j => expect (fun x => f x j) ν
  have hq_cont : @Continuous ProbLaw (Fin d → ℝ) (wpTopology p) inferInstance q := by
    refine continuous_pi (fun j => ?_)
    have hmem : (fun x => f x j) ∈ ExpPolySubspace pairs mult :=
      hW_eq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    obtain ⟨C, hC0, hCg⟩ := hgrow _ hmem
    exact expect_wpContinuous_of_polyGrowth hp1 (hcont_EP _ hmem) hC0 hCg
  have hq_mem : ∀ ν : ProbLaw, q ν ∈ convexHull ℝ (Set.range f) := by
    intro ν
    have heq : q ν = ∑ x ∈ supp ν, ν.1 x • f x := by ext j; simp [q, expect, Finsupp.sum, supp]
    rw [heq]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ => ν.nonneg x) ν.sum_eq
      (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)
  exact hι_cont.comp_continuous hq_cont hq_mem

-- Elementary IVT lemma: every continuous injective function ℝ → ℝ is strictly monotone
lemma continuous_strictMono_or_strictAnti_of_injective {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_inj : Function.Injective g) :
    StrictMono g ∨ StrictAnti g := by
  have htriple : ∀ a b c : ℝ, a < b → b < c →
      (g a < g b → g b < g c) ∧ (g b < g a → g c < g b) := by
    intro a b c hab hbc
    constructor
    · intro h1
      by_contra hnot
      push_neg at hnot
      have hne : g c ≠ g b := fun h => hbc.ne' (hg_inj h)
      have hlt : g c < g b := lt_of_le_of_ne hnot hne
      let y := max (g a) (g c)
      have hy_lt : y < g b := max_lt h1 hlt
      rcases le_total (g a) (g c) with hac | hca
      · have hmem : g c ∈ Set.Icc (g a) (g b) := ⟨hac, hlt.le⟩
        obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hab.le hg_cont.continuousOn hmem
        have : t = c := hg_inj hgt
        linarith [ht.2]
      · have hmem : g a ∈ Set.Icc (g c) (g b) := ⟨hca, h1.le⟩
        obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hbc.le hg_cont.continuousOn hmem
        have : t = a := hg_inj hgt
        linarith [ht.1]
    · intro h1
      by_contra hnot
      push_neg at hnot
      have hne : g c ≠ g b := fun h => hbc.ne' (hg_inj h)
      have hgt : g b < g c := lt_of_le_of_ne hnot hne.symm
      rcases le_total (g a) (g c) with hac | hca
      · have hmem : g a ∈ Set.Icc (g b) (g c) := ⟨h1.le, hac⟩
        obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc hbc.le hg_cont.continuousOn hmem
        have : t = a := hg_inj hgt'
        linarith [ht.1]
      · have hmem : g c ∈ Set.Icc (g b) (g a) := ⟨hgt.le, hca⟩
        obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc' hab.le hg_cont.continuousOn hmem
        have : t = c := hg_inj hgt'
        linarith [ht.2]
  have h01_ne : g 0 ≠ g 1 := fun h => zero_ne_one (hg_inj h)
  rcases lt_or_gt_of_ne h01_ne with hinc | hdec
  · left
    intro x y hxy
    have hdir : ∀ u v : ℝ, u < v → g u < g v := by
      intro u v huv
      by_contra hnot
      have hvu : g v < g u := lt_of_le_of_ne (not_lt.mp hnot) (fun h => huv.ne' (hg_inj h))
      -- Compare via a common point M > max 1 v and m < min 0 u
      let M := max 1 v + 1
      have h1M : (1 : ℝ) < M := by dsimp [M]; linarith [le_max_left (1 : ℝ) v]
      have hvM : v < M := by dsimp [M]; linarith [le_max_right (1 : ℝ) v]
      have hgM_gt : g 1 < g M := (htriple 0 1 M zero_lt_one h1M).1 hinc
      have hgM_lt : g M < g v := (htriple u v M huv hvM).2 hvu
      let L := min 0 u - 1
      have hL0 : L < 0 := by dsimp [L]; linarith [min_le_left (0 : ℝ) u]
      have hLu : L < u := by dsimp [L]; linarith [min_le_right (0 : ℝ) u]
      have hLM : L < M := by linarith
      -- From L < 0 < 1: g L < g 0 < g 1 < g M; from L < u < v < M: g M < g v < g u < g L!
      have hg0_gt : g L < g 0 := by
        by_contra h
        have hlt : g 0 < g L := lt_of_le_of_ne (not_lt.mp h) (fun eq => hL0.ne' (hg_inj eq))
        have := (htriple L 0 1 hL0 zero_lt_one).2 hlt
        linarith
      have hgu_lt : g u < g L := by
        by_contra h
        have hlt : g L < g u := lt_of_le_of_ne (not_lt.mp h) (fun eq => hLu.ne (hg_inj eq))
        have := (htriple L u v hLu huv).1 hlt
        linarith
      linarith
    exact hdir x y hxy
  · right
    intro x y hxy
    have hdir : ∀ u v : ℝ, u < v → g v < g u := by
      intro u v huv
      by_contra hnot
      have huv' : g u < g v := lt_of_le_of_ne (not_lt.mp hnot) (fun h => huv.ne (hg_inj h))
      let M := max 1 v + 1
      have h1M : (1 : ℝ) < M := by dsimp [M]; linarith [le_max_left (1 : ℝ) v]
      have hvM : v < M := by dsimp [M]; linarith [le_max_right (1 : ℝ) v]
      have hgM_lt : g M < g 1 := (htriple 0 1 M zero_lt_one h1M).2 hdec
      have hgM_gt : g v < g M := (htriple u v M huv hvM).1 huv'
      let L := min 0 u - 1
      have hL0 : L < 0 := by dsimp [L]; linarith [min_le_left (0 : ℝ) u]
      have hLu : L < u := by dsimp [L]; linarith [min_le_right (0 : ℝ) u]
      have hg0_lt : g 0 < g L := by
        by_contra h
        have hlt : g L < g 0 := lt_of_le_of_ne (not_lt.mp h) (fun eq => hL0.ne (hg_inj eq))
        have := (htriple L 0 1 hL0 zero_lt_one).1 hlt
        linarith
      have hgu_gt : g L < g u := by
        by_contra h
        have hlt : g u < g L := lt_of_le_of_ne (not_lt.mp h) (fun eq => hLu.ne' (hg_inj eq))
        have := (htriple L u v hLu huv).2 hlt
        linarith
      linarith
    exact hdir x y hxy

-- Corollary 3B.1: Scalar Rigidity under Wp-Continuity (m = 1, ANY 1 ≤ p < ∞)
theorem corollary3B_1_scalar_Wp {p : ℝ} (hp1 : 1 ≤ p) (U : ProbLaw → Fin 1 → ℝ) :
    (BellmanClosed U ∧ WpContinuous p U) ↔
      (∃ c : ℝ, ∀ ν : ProbLaw, U ν 0 = c) ∨
      (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι (expect id ν)) := by
  have hp_pos : 0 < p := by linarith
  constructor
  · intro h
    obtain ⟨d, hd, f, pairs, mult, ι, hli, hvalid_p, h00, hdim_eq, hW_eq, hι_inj, _, hU_eq⟩ :=
      (theorem3B_Wp_continuous hp1 U).mp h
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with rfl | rfl
    · left
      refine ⟨ι (fun i => Fin.elim0 i) 0, fun ν => ?_⟩
      rw [hU_eq ν]; congr 2; funext i; exact Fin.elim0 i
    · right
      -- When d = 1: dim(W) = 2, α = 0, no ω > 0 block can fit (each costs 2 + 1 ≥ 3 > 2),
      -- so pairs = {(0, 0)} and mult (0, 0) = 2, hence W = span {1, x}!
      have hno_pos : pairs.filter (fun q => 0 < q.2) = ∅ := by
        by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1 : 1 ≤ mult q := (hvalid_p q (Finset.mem_filter.mp hq).1).2.1
        have h2 : 1 ≤ ∑ q' ∈ pairs.filter (fun q => 0 < q.2), mult q' :=
          le_trans h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq)
        have h3 : 1 ≤ ∑ q' ∈ pairs.filter (fun q => q.2 = 0), mult q' :=
          le_trans (hvalid_p (0, 0) h00).2.1
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨h00, rfl⟩))
        omega
      have hpairs_eq : pairs = {(0, 0)} := by
        ext ⟨α, ω⟩
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hq
          have hα := (hvalid_p (α, ω) hq).2.2.1
          have hω0 := (hvalid_p (α, ω) hq).1
          rcases eq_or_lt_of_le hω0 with h0 | hpos
          · exact ⟨hα, h0.symm⟩
          · exfalso
            have : (α, ω) ∈ pairs.filter (fun q => 0 < q.2) := Finset.mem_filter.mpr ⟨hq, hpos⟩
            rw [hno_pos] at this; exact Finset.notMem_empty _ this
        · rintro ⟨rfl, rfl⟩; exact h00
      have hmult0 : mult (0, 0) = 2 := by
        rw [hno_pos, Finset.sum_empty, mul_zero, add_zero, hpairs_eq] at hdim_eq
        simpa [Finset.filter_singleton] using hdim_eq
      -- Since f · 0 ∈ ExpPolySubspace {(0, 0)} mult, f x 0 = a * x + b with a ≠ 0!
      have hf_in : (fun x => f x 0) ∈ ExpPolySubspace pairs mult :=
        hW_eq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
      -- Every element of ExpPolySubspace {(0,0)} mult (with mult(0,0)=2) is a * x + b
      have hspan_lin : ExpPolySubspace pairs mult ≤
          Submodule.span ℝ {(fun _ : ℝ => (1 : ℝ)), (fun x : ℝ => x)} := by
        rw [ExpPolySubspace, Submodule.span_le]
        rintro g (⟨⟨α, ω⟩, hq, _, ℓ, hℓ, rfl⟩ | ⟨⟨α, ω⟩, hq, hpos, _, _, _⟩)
        · rw [hpairs_eq, Finset.mem_singleton] at hq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
          rw [hmult0] at hℓ
          have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
          rcases hℓ_cases with rfl | rfl
          · have : realBlockCos 0 0 0 = fun _ => (1 : ℝ) := by funext x; simp [realBlockCos]
            rw [this]; exact Submodule.subset_span (Set.mem_insert _ _)
          · have : realBlockCos 0 0 1 = fun x => x := by funext x; simp [realBlockCos]
            rw [this]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        · rw [hpairs_eq, Finset.mem_singleton] at hq
          have : ω = 0 := (Prod.mk.inj hq).2; linarith
      have hf_lin := hspan_lin hf_in
      rw [Submodule.mem_span_pair] at hf_lin
      obtain ⟨b, a, hab⟩ := hf_lin
      have ha_ne : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_smul, add_zero] at hab
        rw [Fintype.linearIndependent_iff] at hli
        have hzero : ∑ i : Fin 2, (![b, -1] : Fin 2 → ℝ) i •
            Fin.cons (α := fun _ => ℝ → ℝ) (fun _ : ℝ => (1 : ℝ)) (fun j : Fin 1 => fun x => f x j) i = 0 := by
          rw [Fin.sum_univ_two]; funext x
          have hx := congrFun hab x
          have h1eq : Fin.cons (α := fun _ => ℝ → ℝ) (fun _ : ℝ => (1 : ℝ)) (fun j : Fin 1 => fun x => f x j) 1 x = f x 0 := rfl
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.cons_zero, h1eq,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
          linarith
        have h1 := hli (![b, -1] : Fin 2 → ℝ) hzero 1
        norm_num at h1
      -- Define ι_rescaled (z) := ι (fun _ => a * z + b) 0
      let ι' : ℝ → ℝ := fun z => ι (fun _ => a * z + b) 0
      have hU_eq' : ∀ ν : ProbLaw, U ν 0 = ι' (expect id ν) := by
        intro ν
        rw [hU_eq ν]
        dsimp [ι']
        congr 1; funext j
        have hj : j = 0 := Subsingleton.elim j 0; subst hj
        have hfx : (fun x => f x 0) = fun x => b + a * x := by
          funext x; have hx := congrFun hab x; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx.symm
        rw [hfx]
        unfold expect; rw [Finsupp.sum, Finsupp.sum]
        have hs := ν.sum_eq; rw [Finsupp.sum] at hs
        calc ∑ x ∈ ν.1.support, ν.1 x * (b + a * x)
            = (∑ x ∈ ν.1.support, ν.1 x) * b + a * ∑ x ∈ ν.1.support, ν.1 x * x := by
              rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun x _ => by ring)
          _ = a * ∑ x ∈ ν.1.support, ν.1 x * id x + b := by rw [hs, one_mul]; simp only [id]; ring
      -- Continuity of ι' from Wp-continuity of U on Dirac measures (Wp(δ_x, δ_y) ≤ |x - y|)!
      have hι'_cont : Continuous ι' := by
        rw [Metric.continuous_iff]
        intro x ε hε
        obtain ⟨δ, hδ, hδU⟩ := h.2 (dirac x) ε hε
        refine ⟨δ, hδ, fun y hy => ?_⟩
        have hwp_le : Wp p (dirac y) (dirac x) ≤ |y - x| := by
          have hcost : couplingCost p (prodCoupling (dirac y) (dirac x)).1 = |y - x| := by
            dsimp only [couplingCost, prodCoupling]
            rw [supp_dirac, supp_dirac, Finset.sum_singleton, Finset.sum_singleton,
              dirac_apply, dirac_apply, if_pos rfl, if_pos rfl, mul_one,
              Finsupp.sum_single_index (zero_mul _), one_mul,
              ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          exact (Wp_le_couplingCost p (prodCoupling (dirac y) (dirac x))).trans hcost.le
        have hlt : Wp p (dirac y) (dirac x) < δ := lt_of_le_of_lt hwp_le (by rwa [Real.dist_eq] at hy)
        have hdist := hδU (dirac y) hlt
        have h0 : dist (U (dirac y) 0) (U (dirac x) 0) < ε :=
          lt_of_le_of_lt (dist_le_pi_dist (U (dirac y)) (U (dirac x)) 0) hdist
        simpa [hU_eq', expect_dirac] using h0
      -- Injectivity of ι' from hι_inj (since range f = univ!)
      have hι'_inj : Function.Injective ι' := by
        intro z₁ z₂ hEq
        have hmem : ∀ z : ℝ, (fun _ : Fin 1 => a * z + b) ∈ convexHull ℝ (Set.range f) := by
          intro z
          refine subset_convexHull ℝ (Set.range f) ⟨z, ?_⟩
          funext j
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          have hx := congrFun hab z
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hx
          linarith
        have hvec : ι (fun _ : Fin 1 => a * z₁ + b) = ι (fun _ : Fin 1 => a * z₂ + b) := by
          funext j
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          exact hEq
        have hv_eq := hι_inj (hmem z₁) (hmem z₂) hvec
        have h1 := congrFun hv_eq 0
        exact mul_left_cancel₀ ha_ne (add_right_cancel h1)
      exact ⟨ι', hι'_cont, continuous_strictMono_or_strictAnti_of_injective hι'_cont hι'_inj, hU_eq'⟩
  · -- Converse (⇐)
    rintro (⟨c, hc⟩ | ⟨ι, hι_cont, hι_mono, hU_eq⟩)
    · have hU : U = fun _ _ => c := by
        funext ν j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hc ν
      rw [hU]
      constructor
      · rw [bellmanClosed_iff_transInv_convexCongr]
        exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
      · intro ν ε hε; exact ⟨1, one_pos, fun _ _ => by simpa using hε⟩
    · have hι_inj : Function.Injective ι :=
        hι_mono.elim StrictMono.injective StrictAnti.injective
      have hBell : BellmanClosed U := by
        rw [bellmanClosed_iff_transInv_convexCongr]
        constructor
        · intro ν μ r hEq
          have h1 : expect id ν = expect id μ := hι_inj (by
            have := congrFun hEq 0; rwa [hU_eq ν, hU_eq μ] at this)
          funext j
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, expect_shift, expect_shift]
          have hadd : ∀ ζ : ProbLaw, expect (fun x => id (x + r)) ζ = expect id ζ + r := by
            intro ζ; unfold expect; rw [Finsupp.sum, Finsupp.sum]
            have hs := ζ.sum_eq; rw [Finsupp.sum] at hs
            calc ∑ x ∈ ζ.1.support, ζ.1 x * (x + r)
                = (∑ x ∈ ζ.1.support, ζ.1 x * x) + (∑ x ∈ ζ.1.support, ζ.1 x) * r := by
                  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl (fun x _ => by ring)
              _ = (∑ x ∈ ζ.1.support, ζ.1 x * id x) + r := by rw [hs, one_mul]; rfl
          rw [hadd ν, hadd μ, h1]
        · intro ν μ ζ t ht0 ht1 hEq
          have h1 : expect id ν = expect id μ := hι_inj (by
            have := congrFun hEq 0; rwa [hU_eq ν, hU_eq μ] at this)
          funext j
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, expect_mix2, expect_mix2, h1]
      have hWp : WpContinuous p U := by
        rw [wpContinuous_iff_continuous_wpTopology]
        letI : TopologicalSpace ProbLaw := wpTopology p
        have hid_grow : ∀ x : ℝ, |id x| ≤ 1 * (1 + |x| ^ p) := fun x => by
          simp only [id, one_mul]
          by_cases hx : |x| ≤ 1
          · linarith [Real.rpow_nonneg (abs_nonneg x) p]
          · push_neg at hx
            have : |x| ^ (1 : ℝ) ≤ |x| ^ p := Real.rpow_le_rpow_of_exponent_le hx.le hp1
            rw [Real.rpow_one] at this; linarith
        have hexp_cont : @Continuous ProbLaw ℝ (wpTopology p) inferInstance (fun ν => expect id ν) :=
          expect_wpContinuous_of_polyGrowth hp1 continuous_id zero_le_one hid_grow
        have hU_fun : U = fun ν _ => ι (expect id ν) := by
          funext ν j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hU_eq ν
        rw [hU_fun]
        exact continuous_pi (fun _ => hι_cont.comp hexp_cont)
      exact ⟨hBell, hWp⟩

-- ===== Stage3_ScalarDichotomy_Examples.lean =====

-- ============================================================================
-- Section 6: Theorem 4 (Scalar Open-Simplex-Continuous 5-Family Dichotomy)
-- ============================================================================

-- Part 1: Open-Simplex Continuity and Support Extremes

def openSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {p : Fin k → ℝ | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

lemma openSimplex_subset_stdSimplex (k : ℕ) : openSimplex k ⊆ stdSimplex ℝ (Fin k) :=
  fun _ hp => ⟨fun i => (hp.1 i).le, hp.2⟩

def piOpen (k : ℕ) (px : openSimplex k × (Fin k → ℝ)) : ProbLaw :=
  piParam k (⟨px.1.1, openSimplex_subset_stdSimplex k px.1.2⟩, px.2)

def OpenSimplexContinuous {m : ℕ} (U : ProbLaw → Fin m → ℝ) : Prop :=
  ∀ k : ℕ, Continuous (fun px : openSimplex k × (Fin k → ℝ) => U (piOpen k px))

def suppMin (ν : ProbLaw) : ℝ := (supp ν).min' (supp_nonempty ν)
def suppMax (ν : ProbLaw) : ℝ := (supp ν).max' (supp_nonempty ν)

lemma suppMin_mem (ν : ProbLaw) : suppMin ν ∈ supp ν :=
  Finset.min'_mem (supp ν) (supp_nonempty ν)

lemma suppMax_mem (ν : ProbLaw) : suppMax ν ∈ supp ν :=
  Finset.max'_mem (supp ν) (supp_nonempty ν)

lemma suppMin_le (ν : ProbLaw) {x : ℝ} (hx : x ∈ supp ν) : suppMin ν ≤ x :=
  Finset.min'_le (supp ν) x hx

lemma le_suppMax (ν : ProbLaw) {x : ℝ} (hx : x ∈ supp ν) : x ≤ suppMax ν :=
  Finset.le_max' (supp ν) x hx

lemma suppMin_le_suppMax (ν : ProbLaw) : suppMin ν ≤ suppMax ν :=
  suppMin_le ν (suppMax_mem ν)

lemma suppMin_dirac (x : ℝ) : suppMin (dirac x) = x := by
  simp [suppMin, supp_dirac]

lemma suppMax_dirac (x : ℝ) : suppMax (dirac x) = x := by
  simp [suppMax, supp_dirac]

lemma suppMin_shift (r : ℝ) (ν : ProbLaw) : suppMin (shift r ν) = suppMin ν + r := by
  apply le_antisymm
  · exact suppMin_le (shift r ν) (by rw [supp_shift]; exact Finset.mem_image_of_mem _ (suppMin_mem ν))
  · have hmem := suppMin_mem (shift r ν)
    rw [supp_shift] at hmem
    obtain ⟨y, hy, hyr⟩ := Finset.mem_image.mp hmem
    linarith [suppMin_le ν hy]

lemma suppMax_shift (r : ℝ) (ν : ProbLaw) : suppMax (shift r ν) = suppMax ν + r := by
  apply le_antisymm
  · have hmem := suppMax_mem (shift r ν)
    rw [supp_shift] at hmem
    obtain ⟨y, hy, hyr⟩ := Finset.mem_image.mp hmem
    linarith [le_suppMax ν hy]
  · exact le_suppMax (shift r ν) (by rw [supp_shift]; exact Finset.mem_image_of_mem _ (suppMax_mem ν))

lemma suppMin_mix2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ν μ : ProbLaw) :
    suppMin (mix2 t ht0.le ht1.le ν μ) = min (suppMin ν) (suppMin μ) := by
  apply le_antisymm
  · exact le_min
      (suppMin_le _ (by rw [supp_mix2 ht0 ht1]; exact Finset.mem_union_left _ (suppMin_mem ν)))
      (suppMin_le _ (by rw [supp_mix2 ht0 ht1]; exact Finset.mem_union_right _ (suppMin_mem μ)))
  · have hmem := suppMin_mem (mix2 t ht0.le ht1.le ν μ)
    rw [supp_mix2 ht0 ht1, Finset.mem_union] at hmem
    rcases hmem with h | h
    · exact le_trans (min_le_left _ _) (suppMin_le ν h)
    · exact le_trans (min_le_right _ _) (suppMin_le μ h)

lemma suppMax_mix2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ν μ : ProbLaw) :
    suppMax (mix2 t ht0.le ht1.le ν μ) = max (suppMax ν) (suppMax μ) := by
  apply le_antisymm
  · have hmem := suppMax_mem (mix2 t ht0.le ht1.le ν μ)
    rw [supp_mix2 ht0 ht1, Finset.mem_union] at hmem
    rcases hmem with h | h
    · exact le_trans (le_suppMax ν h) (le_max_left _ _)
    · exact le_trans (le_suppMax μ h) (le_max_right _ _)
  · exact max_le
      (le_suppMax _ (by rw [supp_mix2 ht0 ht1]; exact Finset.mem_union_left _ (suppMax_mem ν)))
      (le_suppMax _ (by rw [supp_mix2 ht0 ht1]; exact Finset.mem_union_right _ (suppMax_mem μ)))

lemma supp_piOpen {k : ℕ} (px : openSimplex k × (Fin k → ℝ)) :
    supp (piOpen k px) = Finset.univ.image px.2 := by
  ext y
  rw [piOpen, piParam, supp_mix]
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, supp_dirac,
    Finset.image_singleton, add_zero, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, px.1.2.1 i, rfl⟩

lemma expect_piOpen {k : ℕ} (f : ℝ → ℝ) (px : openSimplex k × (Fin k → ℝ)) :
    expect f (piOpen k px) = ∑ i : Fin k, px.1.1 i * f (px.2 i) :=
  expect_piParam f _

lemma suppMin_piOpen {k : ℕ} (hk : 0 < k) (px : openSimplex k × (Fin k → ℝ)) :
    suppMin (piOpen k px) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) px.2 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply le_antisymm
  · refine Finset.le_inf' _ _ (fun i _ => ?_)
    exact suppMin_le _ (by rw [supp_piOpen]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · have hmem := suppMin_mem (piOpen k px)
    rw [supp_piOpen, Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact Finset.inf'_le px.2 (Finset.mem_univ i)

lemma suppMax_piOpen {k : ℕ} (hk : 0 < k) (px : openSimplex k × (Fin k → ℝ)) :
    suppMax (piOpen k px) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) px.2 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  apply le_antisymm
  · have hmem := suppMax_mem (piOpen k px)
    rw [supp_piOpen, Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]
    exact Finset.le_sup' px.2 (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    exact le_suppMax _ (by rw [supp_piOpen]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))

-- Open-simplex continuity helpers: finite convex mixes, mix2 with dirac, shifts, uniform laws
lemma continuous_openMix_of_openSimplexContinuous {m k : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hO : OpenSimplexContinuous U) (νs : Fin k → ProbLaw) :
    Continuous (fun t : openSimplex k =>
      U (mix t.1 (openSimplex_subset_stdSimplex k t.2) (fun _ => 0) νs)) := by
  let idx := (i : Fin k) × {x : ℝ // x ∈ supp (νs i)}
  let N := Fintype.card idx
  let e : Fin N ≃ idx := (Fintype.equivFin idx).symm
  let xs : Fin N → ℝ := fun j => (e j).2.1
  let ps : openSimplex k → openSimplex N := fun t =>
    ⟨fun j => t.1 (e j).1 * (νs (e j).1).1 (e j).2.1,
     ⟨fun j => mul_pos (t.2.1 (e j).1) ((mem_supp_iff (νs (e j).1) (e j).2.1).mp (e j).2.2), by
      have h1 : ∑ j : Fin N, t.1 (e j).1 * (νs (e j).1).1 (e j).2.1 =
          ∑ p : idx, t.1 p.1 * (νs p.1).1 p.2.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h1, Fintype.sum_sigma]
      have h2 : ∀ i : Fin k, ∑ x : {x : ℝ // x ∈ supp (νs i)}, t.1 i * (νs i).1 x.1 = t.1 i := by
        intro i
        rw [← Finset.mul_sum]
        have hsum : ∑ x : {x : ℝ // x ∈ supp (νs i)}, (νs i).1 x.1 = 1 := by
          rw [Finset.univ_eq_attach, Finset.sum_attach (supp (νs i)) (fun x => (νs i).1 x)]
          exact (νs i).sum_eq
        rw [hsum, mul_one]
      simp only [h2]
      exact t.2.2⟩⟩
  have hpi_eq : ∀ t : openSimplex k,
      mix t.1 (openSimplex_subset_stdSimplex k t.2) (fun _ => 0) νs = piOpen N (ps t, xs) := by
    intro t
    apply ProbLaw.ext; ext y
    simp only [mix, piOpen, piParam, shift_zero, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, dirac_apply, mul_ite, mul_one, mul_zero]
    have hsum_eq : ∑ j : Fin N, (if xs j = y then (ps t).1 j else 0) =
        ∑ p : idx, (if p.2.1 = y then t.1 p.1 * (νs p.1).1 p.2.1 else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_eq, Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hy : y ∈ supp (νs i)
    · rw [Finset.sum_eq_single (⟨y, hy⟩ : {x : ℝ // x ∈ supp (νs i)})]
      · simp
      · intro b _ hne
        have : b.1 ≠ y := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hy0 : (νs i).1 y = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hy; exact hy
      rw [hy0, mul_zero]; symm
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hne : b.1 ≠ y := fun h => hy (by rw [← h]; exact b.2)
      simp [hne]
  have heq : (fun t : openSimplex k =>
        U (mix t.1 (openSimplex_subset_stdSimplex k t.2) (fun _ => 0) νs)) =
      (fun px => U (piOpen N px)) ∘ (fun t => (ps t, xs)) := by
    funext t; simp [hpi_eq]
  rw [heq]
  refine (hO N).comp (Continuous.prodMk ?_ continuous_const)
  refine Continuous.subtype_mk (continuous_pi (fun j => ?_)) _
  exact ((continuous_apply (e j).1).comp continuous_subtype_val).mul continuous_const

lemma continuous_openMix2_dirac_of_openSimplexContinuous {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hO : OpenSimplexContinuous U) (ν : ProbLaw) :
    Continuous (fun tx : Set.Ioo (0 : ℝ) 1 × ℝ =>
      U (mix2 tx.1.1 tx.1.2.1.le tx.1.2.2.le ν (dirac tx.2))) := by
  let N := (supp ν).card
  let e : Fin N ≃ {x : ℝ // x ∈ supp ν} := (Fintype.equivFinOfCardEq (Fintype.card_coe (supp ν))).symm
  let pMap : Set.Ioo (0 : ℝ) 1 × ℝ → openSimplex (N + 1) := fun tx =>
    ⟨Fin.snoc (fun j : Fin N => (1 - tx.1.1) * ν.1 (e j).1) tx.1.1,
     ⟨fun j => by
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]; exact tx.1.2.1
        · intro i; simp only [Fin.snoc_castSucc]
          exact mul_pos (sub_pos.mpr tx.1.2.2) ((mem_supp_iff ν (e i).1).mp (e i).2),
      by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum]
        have hsum : ∑ i : Fin N, ν.1 (e i).1 = 1 := by
          have h1 : ∑ i : Fin N, ν.1 (e i).1 = ∑ x : {x : ℝ // x ∈ supp ν}, ν.1 x.1 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
          rw [h1, Finset.univ_eq_attach, Finset.sum_attach (supp ν) (fun x => ν.1 x)]
          exact ν.sum_eq
        rw [hsum]; ring⟩⟩
  let xMap : Set.Ioo (0 : ℝ) 1 × ℝ → (Fin (N + 1) → ℝ) := fun tx =>
    Fin.snoc (fun j : Fin N => (e j).1) tx.2
  have hpi_eq : ∀ tx : Set.Ioo (0 : ℝ) 1 × ℝ,
      mix2 tx.1.1 tx.1.2.1.le tx.1.2.2.le ν (dirac tx.2) = piOpen (N + 1) (pMap tx, xMap tx) := by
    intro tx
    apply ProbLaw.ext; ext y
    simp only [mix2, piOpen, piParam, mix, shift_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.finset_sum_apply, smul_eq_mul, dirac_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [pMap, xMap, Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    have hsum_eq : ∑ i : Fin N, (1 - tx.1.1) * ν.1 (e i).1 * (if (e i).1 = y then 1 else 0) =
        ∑ x : {x : ℝ // x ∈ supp ν}, (1 - tx.1.1) * ν.1 x.1 * (if x.1 = y then 1 else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_eq]
    by_cases hy : y ∈ supp ν
    · rw [Finset.sum_eq_single (⟨y, hy⟩ : {x : ℝ // x ∈ supp ν})]
      · simp
      · intro b _ hne; have : b.1 ≠ y := fun h => hne (Subtype.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hy0 : ν.1 y = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hy; exact hy
      rw [hy0, mul_zero]; symm
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hne : b.1 ≠ y := fun h => hy (by rw [← h]; exact b.2)
      simp [hne]
  have heq : (fun tx : Set.Ioo (0 : ℝ) 1 × ℝ =>
        U (mix2 tx.1.1 tx.1.2.1.le tx.1.2.2.le ν (dirac tx.2))) =
      (fun px => U (piOpen (N + 1) px)) ∘ (fun tx => (pMap tx, xMap tx)) := by
    funext tx; simp [hpi_eq]
  rw [heq]
  refine (hO (N + 1)).comp (Continuous.prodMk ?_ ?_)
  · refine Continuous.subtype_mk (continuous_pi (fun j => ?_)) _
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last]; exact continuous_subtype_val.comp continuous_fst
    · intro i; simp only [Fin.snoc_castSucc]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const
  · refine continuous_pi (fun j => ?_)
    refine Fin.lastCases ?_ ?_ j
    · simp only [xMap, Fin.snoc_last]; exact continuous_snd
    · intro i; simp only [xMap, Fin.snoc_castSucc]; exact continuous_const

lemma continuous_shift_of_openSimplexContinuous {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hO : OpenSimplexContinuous U) (ν : ProbLaw) :
    Continuous (fun r : ℝ => U (shift r ν)) := by
  let N := (supp ν).card
  let e : Fin N ≃ {x : ℝ // x ∈ supp ν} := (Fintype.equivFinOfCardEq (Fintype.card_coe (supp ν))).symm
  let p0 : openSimplex N :=
    ⟨fun j => ν.1 (e j).1,
     ⟨fun j => (mem_supp_iff ν (e j).1).mp (e j).2, by
      have h1 : ∑ j : Fin N, ν.1 (e j).1 = ∑ x : {x : ℝ // x ∈ supp ν}, ν.1 x.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h1, Finset.univ_eq_attach, Finset.sum_attach (supp ν) (fun x => ν.1 x)]
      exact ν.sum_eq⟩⟩
  let xMap : ℝ → (Fin N → ℝ) := fun r j => (e j).1 + r
  have hpi_eq : ∀ r : ℝ, shift r ν = piOpen N (p0, xMap r) := by
    intro r
    apply ProbLaw.ext; ext y
    simp only [shift, shiftLin_eval, piOpen, piParam, mix, Finsupp.finset_sum_apply,
      Finsupp.smul_apply, smul_eq_mul, dirac_apply, mul_ite, mul_one, mul_zero, p0, xMap, sub_zero]
    have hsum_eq : ∑ j : Fin N, (if (e j).1 + r = y then ν.1 (e j).1 else 0) =
        ∑ x : {x : ℝ // x ∈ supp ν}, (if x.1 + r = y then ν.1 x.1 else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_eq]
    by_cases hy : y - r ∈ supp ν
    · rw [Finset.sum_eq_single (⟨y - r, hy⟩ : {x : ℝ // x ∈ supp ν})]
      · simp
      · intro b _ hne
        have : b.1 + r ≠ y := fun h => hne (Subtype.ext (by linarith))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hy0 : ν.1 (y - r) = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hy; exact hy
      rw [hy0]; symm
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hne : b.1 + r ≠ y := fun h => by
        have hb : b.1 = y - r := by linarith
        exact hy (hb ▸ b.2)
      simp [hne]
  have heq : (fun r : ℝ => U (shift r ν)) = (fun px => U (piOpen N px)) ∘ (fun r => (p0, xMap r)) := by
    funext r; simp [hpi_eq]
  rw [heq]
  exact (hO N).comp (continuous_const.prodMk (continuous_pi (fun j => continuous_const.add continuous_id)))

def unifLaw {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) : ProbLaw :=
  piOpen k
    (⟨fun _ => 1 / (k : ℝ),
      ⟨fun _ => by positivity, by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hk' : (k : ℝ) ≠ 0 := by positivity
        field_simp [hk']⟩⟩,
     x)

lemma supp_unifLaw {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) :
    supp (unifLaw hk x) = Finset.univ.image x :=
  supp_piOpen _

lemma suppMin_unifLaw {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) :
    suppMin (unifLaw hk x) = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) x :=
  suppMin_piOpen hk _

lemma suppMax_unifLaw {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) :
    suppMax (unifLaw hk x) = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) x :=
  suppMax_piOpen hk _

lemma continuous_unifLaw_of_openSimplexContinuous {m k : ℕ} (hk : 0 < k)
    {U : ProbLaw → Fin m → ℝ} (hO : OpenSimplexContinuous U) :
    Continuous (fun x : Fin k → ℝ => U (unifLaw hk x)) :=
  (hO k).comp (continuous_const.prodMk continuous_id)

lemma connectedSpace_openSimplex {k : ℕ} (hk : 0 < k) : ConnectedSpace (openSimplex k) := by
  have hconv : Convex ℝ (openSimplex k) := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [zero_mul, zero_add, hb1, one_mul]; exact hq.1 i
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hp.1 i)) (mul_nonneg hb (hq.1 i).le)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp.2, hq.2, mul_one, hab]
  have hne : (openSimplex k).Nonempty :=
    ⟨fun _ => 1 / (k : ℝ), fun _ => by positivity, by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk' : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk']⟩
  exact isConnected_iff_connectedSpace.mp (hconv.isConnected hne)

-- Part 2: Lemma 6.1 (Dense Positive Combinations of Incommensurable Reals)

theorem dense_pos_comb_incommensurable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hirr : ∀ q : ℚ, a / b ≠ q) :
    Dense {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m : ℝ) * a - (n : ℝ) * b} := by
  let S : Set ℝ := {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m : ℝ) * a - (n : ℝ) * b}
  have hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
    rintro _ ⟨m₁, n₁, hm₁, hn₁, rfl⟩ _ ⟨m₂, n₂, hm₂, hn₂, rfl⟩
    refine ⟨m₁ + m₂, n₁ + n₂, by omega, by omega, ?_⟩
    push_cast; ring
  have hS_nsmul : ∀ (q : ℕ), 1 ≤ q → ∀ x ∈ S, (q : ℝ) * x ∈ S := by
    rintro q hq _ ⟨m, n, hm, hn, rfl⟩
    refine ⟨q * m, q * n, by nlinarith, by nlinarith, ?_⟩
    push_cast; ring
  have h_not_zero : ∀ (m n : ℕ), 1 ≤ m → (m : ℝ) * a - (n : ℝ) * b ≠ 0 := by
    intro m n hm h0
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdiv : a / b = ((n : ℚ) / (m : ℚ) : ℚ) := by
      push_cast
      rw [div_eq_div_iff hb.ne' hm_pos.ne']
      linarith
    exact hirr ((n : ℚ) / (m : ℚ)) hdiv
  rw [Metric.dense_iff]
  intro z ε hε
  let eps : ℝ := min (ε / 2) (min a b / 2)
  have heps_pos : 0 < eps := lt_min (by linarith) (by positivity)
  have heps_a : eps < a := lt_of_le_of_lt (min_le_right _ _) (by linarith [min_le_left a b])
  have heps_b : eps < b := lt_of_le_of_lt (min_le_right _ _) (by linarith [min_le_right a b])
  have heps_ε : eps < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let N : ℕ := Nat.ceil (b / eps)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos hb heps_pos)
  have hN_ge : b / eps ≤ (N : ℝ) := Nat.le_ceil (b / eps)
  have hbN_le : b / (N : ℝ) ≤ eps := by
    have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    rw [div_le_iff₀ hN_r]
    have := (div_le_iff₀ heps_pos).mp hN_ge
    linarith
  -- N + 1 remainders t_k ∈ [0, b)
  let qInt : Fin (N + 1) → ℤ := fun k => Int.floor (((k.1 + 1 : ℕ) : ℝ) * a / b)
  let tRem : Fin (N + 1) → ℝ := fun k => ((k.1 + 1 : ℕ) : ℝ) * a - (qInt k : ℝ) * b
  have ht_nonneg : ∀ k : Fin (N + 1), 0 ≤ tRem k := by
    intro k
    have h1 : (qInt k : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * a / b := Int.floor_le _
    have h2 := (le_div_iff₀ hb).mp h1
    dsimp [tRem]; linarith
  have ht_lt : ∀ k : Fin (N + 1), tRem k < b := by
    intro k
    have h1 : ((k.1 + 1 : ℕ) : ℝ) * a / b < (qInt k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := (div_lt_iff₀ hb).mp h1
    dsimp [tRem]; linarith
  -- Pigeonhole into N buckets of width b / N ≤ eps
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨Nat.floor (tRem k * (N : ℝ) / b), by
      have hlt : tRem k * (N : ℝ) / b < (N : ℝ) := by
        rw [div_lt_iff₀ hb, mul_comm (N : ℝ) b]
        exact mul_lt_mul_of_pos_right (ht_lt k) hN_r
      exact (Nat.floor_lt (div_nonneg (mul_nonneg (ht_nonneg k) hN_r.le) hb.le)).mpr hlt⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  -- Order j < k
  have hex_pair : ∃ j k : Fin (N + 1), j.1 < k.1 ∧ bucket j = bucket k := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁, k₂, hlt, hbuck⟩
    · exact ⟨k₂, k₁, hgt, hbuck.symm⟩
  obtain ⟨j, k, hjk, hbj⟩ := hex_pair
  have hdiff_abs : |tRem k - tRem j| < eps := by
    have hb_eq : Nat.floor (tRem j * (N : ℝ) / b) = Nat.floor (tRem k * (N : ℝ) / b) :=
      congrArg Fin.val hbj
    let B : ℕ := Nat.floor (tRem j * (N : ℝ) / b)
    have hj1 : (B : ℝ) ≤ tRem j * (N : ℝ) / b :=
      Nat.floor_le (div_nonneg (mul_nonneg (ht_nonneg j) hN_r.le) hb.le)
    have hj2 : tRem j * (N : ℝ) / b < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk1 : (B : ℝ) ≤ tRem k * (N : ℝ) / b := by
      dsimp [B]; rw [hb_eq]; exact Nat.floor_le (div_nonneg (mul_nonneg (ht_nonneg k) hN_r.le) hb.le)
    have hk2 : tRem k * (N : ℝ) / b < (B : ℝ) + 1 := by
      dsimp [B]; rw [hb_eq]; exact Nat.lt_floor_add_one _
    have h1 : |tRem k * (N : ℝ) / b - tRem j * (N : ℝ) / b| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have h2 : tRem k * (N : ℝ) / b - tRem j * (N : ℝ) / b = (tRem k - tRem j) * ((N : ℝ) / b) := by ring
    rw [h2, abs_mul, abs_of_pos (div_pos hN_r hb)] at h1
    have h3 : |tRem k - tRem j| < b / (N : ℝ) := by
      have hpos : (0 : ℝ) < (N : ℝ) / b := div_pos hN_r hb
      have h4 := (lt_div_iff₀ hpos).mpr h1
      have h5 : 1 / ((N : ℝ) / b) = b / (N : ℝ) := by field_simp
      linarith
    exact lt_of_lt_of_le h3 hbN_le
  -- δ := tRem k - tRem j ∈ S with 0 < |δ| < eps
  let m₀ : ℕ := k.1 - j.1
  have hm₀_pos : 1 ≤ m₀ := by omega
  let δ : ℝ := tRem k - tRem j
  have hq_ge : qInt j ≤ qInt k := by
    refine Int.floor_mono ?_
    refine div_le_div_of_nonneg_right ?_ hb.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j.1 + 1 ≤ k.1 + 1)) ha.le
  have hδ_int : δ = (m₀ : ℝ) * a - ((qInt k - qInt j : ℤ) : ℝ) * b := by
    dsimp [δ, tRem, m₀]
    have hcast : ((k.1 - j.1 : ℕ) : ℝ) = ((k.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ) := by
      have hk : k.1 - j.1 + (j.1 + 1) = k.1 + 1 := by omega
      have hkr : ((k.1 - j.1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ) = ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      linarith
    rw [hcast]
    push_cast
    ring
  have hq_lt : qInt j < qInt k := by
    by_contra hle
    have heq : qInt k = qInt j := le_antisymm (not_lt.mp hle) hq_ge
    have hδ_a : δ = (m₀ : ℝ) * a := by rw [hδ_int, heq, sub_self, Int.cast_zero, zero_mul, sub_zero]
    have hma_ge : a ≤ (m₀ : ℝ) * a := by
      have : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_pos
      nlinarith
    have hδ_lt : δ < eps := (abs_lt.mp hdiff_abs).2
    linarith
  let n₀ : ℕ := (qInt k - qInt j).toNat
  have hn₀_pos : 1 ≤ n₀ := by omega
  have hn₀_cast : (n₀ : ℝ) = ((qInt k - qInt j : ℤ) : ℝ) := by
    have : (n₀ : ℤ) = qInt k - qInt j := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hδ_eq : δ = (m₀ : ℝ) * a - (n₀ : ℝ) * b := by rw [hδ_int, hn₀_cast]
  have hδ_mem : δ ∈ S := ⟨m₀, n₀, hm₀_pos, hn₀_pos, hδ_eq⟩
  have hδ_ne : δ ≠ 0 := by rw [hδ_eq]; exact h_not_zero m₀ n₀ hm₀_pos
  -- Build BOTH δ₊ ∈ S ∩ (0, eps) and δ₋ ∈ S ∩ (-eps, 0)!
  have hex_both : ∃ δp δm : ℝ, δp ∈ S ∧ δm ∈ S ∧ 0 < δp ∧ δp < eps ∧ -eps < δm ∧ δm < 0 := by
    rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
    · -- δ < 0: set δm = δ, δp = a + M * δ where M = ⌊a / (-δ)⌋ ≥ 1
      let M : ℕ := Nat.floor (a / (-δ))
      have hneg_pos : 0 < -δ := by linarith
      have hM_ge1 : 1 ≤ M := Nat.le_floor (by
        have h1 : (1 : ℝ) ≤ a / (-δ) := (one_le_div hneg_pos).mpr (by
          have := (abs_lt.mp hdiff_abs).1; linarith)
        simpa using h1)
      let δp : ℝ := a + (M : ℝ) * δ
      have hδp_mem : δp ∈ S := by
        refine ⟨M * m₀ + 1, M * n₀, by omega, by nlinarith, ?_⟩
        dsimp [δp]; rw [hδ_eq]; push_cast; ring
      have hδp_nonneg : 0 ≤ δp := by
        have h1 : (M : ℝ) ≤ a / (-δ) := Nat.floor_le (div_nonneg ha.le hneg_pos.le)
        have h2 := (le_div_iff₀ hneg_pos).mp h1
        dsimp [δp]; linarith
      have hδp_ne : δp ≠ 0 := by
        obtain ⟨m, n, hm, _, heq⟩ := hδp_mem
        rw [heq]; exact h_not_zero m n hm
      have hδp_pos : 0 < δp := lt_of_le_of_ne hδp_nonneg (Ne.symm hδp_ne)
      have hδp_lt : δp < eps := by
        have h1 : a / (-δ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hneg_pos).mp h1
        have h3 : -δ < eps := by linarith [(abs_lt.mp hdiff_abs).1]
        dsimp [δp]; linarith
      exact ⟨δp, δ, hδp_mem, hδ_mem, hδp_pos, hδp_lt, (abs_lt.mp hdiff_abs).1, hneg⟩
    · -- δ > 0: set δp = δ, δm = M * δ - b where M = ⌊b / δ⌋ ≥ 1
      let M : ℕ := Nat.floor (b / δ)
      have hM_ge1 : 1 ≤ M := Nat.le_floor (by
        have h1 : (1 : ℝ) ≤ b / δ := (one_le_div hpos).mpr (by
          have := (abs_lt.mp hdiff_abs).2; linarith)
        simpa using h1)
      let δm : ℝ := (M : ℝ) * δ - b
      have hδm_mem : δm ∈ S := by
        refine ⟨M * m₀, M * n₀ + 1, by nlinarith, by omega, ?_⟩
        dsimp [δm]; rw [hδ_eq]; push_cast; ring
      have hδm_nonpos : δm ≤ 0 := by
        have h1 : (M : ℝ) ≤ b / δ := Nat.floor_le (div_nonneg hb.le hpos.le)
        have h2 := (le_div_iff₀ hpos).mp h1
        dsimp [δm]; linarith
      have hδm_ne : δm ≠ 0 := by
        obtain ⟨m, n, hm, _, heq⟩ := hδm_mem
        rw [heq]; exact h_not_zero m n hm
      have hδm_neg : δm < 0 := lt_of_le_of_ne hδm_nonpos hδm_ne
      have hδm_gt : -eps < δm := by
        have h1 : b / δ < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := (div_lt_iff₀ hpos).mp h1
        have h3 : δ < eps := (abs_lt.mp hdiff_abs).2
        dsimp [δm]; linarith
      exact ⟨δ, δm, hδ_mem, hδm_mem, hpos, (abs_lt.mp hdiff_abs).2, hδm_gt, hδm_neg⟩
  obtain ⟨δp, δm, hδp_mem, hδm_mem, hδp_pos, hδp_lt, hδm_gt, hδm_neg⟩ := hex_both
  by_cases hz : 0 ≤ z
  · let q : ℕ := Nat.floor (z / δp) + 1
    refine ⟨(q : ℝ) * δp, ?_, hS_nsmul q (by omega) δp hδp_mem⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : (Nat.floor (z / δp) : ℝ) ≤ z / δp := Nat.floor_le (div_nonneg hz hδp_pos.le)
    have h2 : z / δp < (Nat.floor (z / δp) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1' := (le_div_iff₀ hδp_pos).mp h1
    have h2' := (div_lt_iff₀ hδp_pos).mp h2
    have hq_cast : (q : ℝ) = (Nat.floor (z / δp) : ℝ) + 1 := by dsimp [q]; push_cast; rfl
    rw [hq_cast]; constructor <;> linarith
  · push_neg at hz
    have hneg_pos : 0 < -δm := by linarith
    let q : ℕ := Nat.floor ((-z) / (-δm)) + 1
    refine ⟨(q : ℝ) * δm, ?_, hS_nsmul q (by omega) δm hδm_mem⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : (Nat.floor ((-z) / (-δm)) : ℝ) ≤ (-z) / (-δm) :=
      Nat.floor_le (div_nonneg (by linarith) hneg_pos.le)
    have h2 : (-z) / (-δm) < (Nat.floor ((-z) / (-δm)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1' := (le_div_iff₀ hneg_pos).mp h1
    have h2' := (div_lt_iff₀ hneg_pos).mp h2
    have hq_cast : (q : ℝ) = (Nat.floor ((-z) / (-δm)) : ℝ) + 1 := by dsimp [q]; push_cast; rfl
    rw [hq_cast]; constructor <;> linarith

-- Part 3: 1D Topology Helpers (Circle IVT, Open 2-Simplex, Closed Subgroups of ℝ, Open Interval Homeo)

-- No continuous P-periodic map ℝ → ℝ is injective mod P (8-line IVT proof!)
lemma no_continuous_inj_circle {P : ℝ} (hP : 0 < P) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hper : ∀ x : ℝ, f (x + P) = f x)
    (hinj : ∀ x y : ℝ, f x = f y → ∃ k : ℤ, x - y = (k : ℝ) * P) : False := by
  have hne : f 0 ≠ f (P / 2) := by
    intro hEq
    obtain ⟨k, hk⟩ := hinj 0 (P / 2) hEq
    have hk_eq : (k : ℝ) = -(1 / 2 : ℝ) := by
      have : (k : ℝ) * P = -(1 / 2 : ℝ) * P := by linarith
      exact mul_right_cancel₀ hP.ne' this
    have hlt1 : (-1 : ℤ) < k := by
      have : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hlt2 : k < (0 : ℤ) := by
      have : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  let y := (f 0 + f (P / 2)) / 2
  have h0P : f P = f 0 := by simpa using hper 0
  have hmid : ∃ t₁ ∈ Set.Icc (0 : ℝ) (P / 2), f t₁ = y := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact intermediate_value_Icc (by linarith) hf_cont.continuousOn ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    · exact intermediate_value_Icc' (by linarith) hf_cont.continuousOn ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hmid2 : ∃ t₂ ∈ Set.Icc (P / 2) P, f t₂ = y := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact intermediate_value_Icc' (by linarith) hf_cont.continuousOn
        ⟨by rw [h0P]; dsimp [y]; linarith, by dsimp [y]; linarith⟩
    · exact intermediate_value_Icc (by linarith) hf_cont.continuousOn
        ⟨by dsimp [y]; linarith, by rw [h0P]; dsimp [y]; linarith⟩
  obtain ⟨t₁, ht₁, hft₁⟩ := hmid
  obtain ⟨t₂, ht₂, hft₂⟩ := hmid2
  have ht₁_ne0 : t₁ ≠ 0 := fun h => by subst h; dsimp [y] at hft₁; exact hne (by linarith)
  have ht₁_neM : t₁ ≠ P / 2 := fun h => by subst h; dsimp [y] at hft₁; exact hne (by linarith)
  have ht₂_neM : t₂ ≠ P / 2 := fun h => by subst h; dsimp [y] at hft₂; exact hne (by linarith)
  have ht₂_neP : t₂ ≠ P := fun h => by subst h; rw [h0P] at hft₂; dsimp [y] at hft₂; exact hne (by linarith)
  have h0lt : 0 < t₂ - t₁ := by
    have a : t₁ < P / 2 := lt_of_le_of_ne ht₁.2 ht₁_neM
    have b : P / 2 < t₂ := lt_of_le_of_ne ht₂.1 ht₂_neM.symm
    linarith
  have hltP : t₂ - t₁ < P := by
    have a : 0 < t₁ := lt_of_le_of_ne ht₁.1 ht₁_ne0.symm
    have b : t₂ < P := lt_of_le_of_ne ht₂.2 ht₂_neP
    linarith
  obtain ⟨k, hk⟩ := hinj t₂ t₁ (hft₂.trans hft₁.symm)
  have hk_gt0 : (0 : ℤ) < k := by
    have : ((0 : ℤ) : ℝ) < (k : ℝ) := by
      push_cast
      have : 0 < (k : ℝ) * P := by linarith
      exact pos_of_mul_pos_left this hP.le
    exact_mod_cast this
  have hk_lt1 : k < (1 : ℤ) := by
    have : (k : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      have : (k : ℝ) * P < 1 * P := by linarith
      exact lt_of_mul_lt_mul_right this hP.le
    exact_mod_cast this
  omega

private lemma cos_eq_one_exists_int {x : ℝ} (h : Real.cos x = 1) :
    ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  have h0 : Real.cos x = Real.cos 0 := by simpa using h
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h0
  · exact ⟨-k, by push_cast; linarith⟩
  · exact ⟨k, by linarith⟩

-- No continuous injection from openSimplex 3 into ℝ!
lemma no_continuous_inj_openSimplex3 (F : openSimplex 3 → ℝ)
    (hF_cont : Continuous F) (hF_inj : Function.Injective F) : False := by
  let γ : ℝ → openSimplex 3 := fun θ =>
    ⟨![1 / 3 + (1 / 10) * Real.cos θ, 1 / 3 + (1 / 10) * Real.sin θ,
       1 / 3 - (1 / 10) * Real.cos θ - (1 / 10) * Real.sin θ],
     ⟨fun i => by
        have hc := abs_le.mp (Real.abs_cos_le_one θ)
        have hs := abs_le.mp (Real.abs_sin_le_one θ)
        fin_cases i <;> simp <;> linarith,
      by simp [Fin.sum_univ_three]; ring⟩⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
    fin_cases i
    · simpa [γ] using continuous_const.add (continuous_const.mul Real.continuous_cos)
    · simpa [γ] using continuous_const.add (continuous_const.mul Real.continuous_sin)
    · simpa [γ] using (continuous_const.sub (continuous_const.mul Real.continuous_cos)).sub
        (continuous_const.mul Real.continuous_sin)
  refine no_continuous_inj_circle (P := 2 * Real.pi) (by positivity) (hF_cont.comp hγ_cont) ?_ ?_
  · intro x
    simp only [Function.comp_apply]
    congr 1; apply Subtype.ext; funext i
    fin_cases i <;> simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro x y hEq
    have hγeq := hF_inj hEq
    have h0 := congrFun (congrArg Subtype.val hγeq) 0
    have h1 := congrFun (congrArg Subtype.val hγeq) 1
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hcos : Real.cos x = Real.cos y := by linarith
    have hsin : Real.sin x = Real.sin y := by linarith
    have hcos_sub : Real.cos (x - y) = 1 := by
      rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨k, hk⟩ := cos_eq_one_exists_int hcos_sub
    exact ⟨k, by linarith⟩

-- Classification of closed additive subgroups of ℝ
lemma closed_additive_subgroup_real (G : Set ℝ)
    (h0 : (0 : ℝ) ∈ G) (hadd : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G) (hneg : ∀ x ∈ G, -x ∈ G)
    (hclosed : IsClosed G) :
    G = Set.univ ∨ G = {0} ∨ ∃ c : ℝ, 0 < c ∧ G = {x : ℝ | ∃ k : ℤ, x = (k : ℝ) * c} := by
  have hzmul : ∀ (k : ℤ) (g : ℝ), g ∈ G → (k : ℝ) * g ∈ G := by
    intro k g hg
    have hnat : ∀ n : ℕ, (n : ℝ) * g ∈ G := by
      intro n; induction n with
      | zero => simpa using h0
      | succ n ih => push_cast; rw [add_mul, one_mul]; exact hadd _ ih _ hg
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      have : (Int.negSucc n : ℝ) * g = -(((n + 1 : ℕ) : ℝ) * g) := by push_cast; ring
      rw [this]; exact hneg _ (hnat (n + 1))
  by_cases htriv : G = {0}
  · exact Or.inr (Or.inl htriv)
  · have hpos_ne : (G ∩ Set.Ioi (0 : ℝ)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply htriv
      ext x; constructor
      · intro hx
        simp only [Set.mem_singleton_iff]
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · exfalso
          have hmem : -x ∈ G ∩ Set.Ioi 0 := ⟨hneg x hx, neg_pos.mpr hlt⟩
          rw [hempty] at hmem; exact hmem
        · rfl
        · exfalso
          have hmem : x ∈ G ∩ Set.Ioi 0 := ⟨hx, hgt⟩
          rw [hempty] at hmem; exact hmem
      · intro hx; rw [Set.mem_singleton_iff] at hx; rwa [hx]
    let c : ℝ := sInf (G ∩ Set.Ioi (0 : ℝ))
    have hc_nonneg : 0 ≤ c := Real.sInf_nonneg (fun _ hx => hx.2.le)
    rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
    · -- c = 0: G is dense and closed, hence Set.univ
      left
      rw [Set.eq_univ_iff_forall]
      intro x
      rw [← hclosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hlt : c < ε := by linarith
      obtain ⟨g, ⟨hgG, hgpos⟩, hglt⟩ := exists_lt_of_csInf_lt hpos_ne hlt
      let k : ℤ := Int.floor (x / g)
      refine ⟨(k : ℝ) * g, hzmul k g hgG, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 := (le_div_iff₀ hgpos).mp (Int.floor_le (x / g))
      have h2 := (div_lt_iff₀ hgpos).mp (Int.lt_floor_add_one (x / g))
      constructor <;> linarith
    · -- c > 0: G = c ℤ
      right; right
      have hc_mem : c ∈ G := by
        rw [← hclosed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨g, ⟨hgG, hgpos⟩, hglt⟩ := exists_lt_of_csInf_lt hpos_ne (by linarith : c < c + ε)
        have hge : c ≤ g := csInf_le ⟨0, fun _ hx => hx.2.le⟩ ⟨hgG, hgpos⟩
        exact ⟨g, hgG, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
      refine ⟨c, hc_pos, ?_⟩
      ext x; constructor
      · intro hx
        let k : ℤ := Int.floor (x / c)
        let rem : ℝ := x - (k : ℝ) * c
        have hrem_mem : rem ∈ G := hadd x hx _ (hneg _ (hzmul k c hc_mem))
        have hrem0 : 0 ≤ rem := by
          have := (le_div_iff₀ hc_pos).mp (Int.floor_le (x / c))
          dsimp [rem]; linarith
        have hrem_lt : rem < c := by
          have := (div_lt_iff₀ hc_pos).mp (Int.lt_floor_add_one (x / c))
          dsimp [rem]; linarith
        have hrem_eq0 : rem = 0 := by
          by_contra hne
          have hpos : 0 < rem := lt_of_le_of_ne hrem0 (Ne.symm hne)
          have hle : c ≤ rem := csInf_le ⟨0, fun _ h => h.2.le⟩ ⟨hrem_mem, hpos⟩
          linarith
        exact ⟨k, by dsimp [rem] at hrem_eq0; linarith⟩
      · rintro ⟨k, rfl⟩; exact hzmul k c hc_mem

-- Open-convex 1D continuous injection: strictly monotone, open image, sequential reflection!
lemma open_convex_continuousOn_injOn_props {Q : Set ℝ}
    (hQ_open : IsOpen Q) (hQ_conv : Convex ℝ Q)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g Q) (hg_inj : Set.InjOn g Q) :
    (StrictMonoOn g Q ∨ StrictAntiOn g Q) ∧
    IsOpen (g '' Q) ∧
    (∀ (yn : ℕ → ℝ) (y : ℝ), (∀ n, yn n ∈ Q) → y ∈ Q →
      Filter.Tendsto (fun n => g (yn n)) Filter.atTop (nhds (g y)) →
      Filter.Tendsto yn Filter.atTop (nhds y)) := by
  have hIcc_sub : ∀ {a b : ℝ}, a ∈ Q → b ∈ Q → Set.Icc a b ⊆ Q := by
    intro a b ha hb x hx
    exact hQ_conv.ordConnected.out ha hb hx
  have htriple : ∀ a b c : ℝ, a ∈ Q → b ∈ Q → c ∈ Q → a < b → b < c →
      (g a < g b → g b < g c) ∧ (g b < g a → g c < g b) := by
    intro a b c ha hb hc hab hbc
    have hcont_ab : ContinuousOn g (Set.Icc a b) := hg_cont.mono (hIcc_sub ha hb)
    have hcont_bc : ContinuousOn g (Set.Icc b c) := hg_cont.mono (hIcc_sub hb hc)
    constructor
    · intro h1
      by_contra hnot; push_neg at hnot
      have hlt : g c < g b := lt_of_le_of_ne hnot (fun h => hbc.ne' (hg_inj hc hb h))
      rcases le_total (g a) (g c) with hac | hca
      · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hab.le hcont_ab ⟨hac, hlt.le⟩
        have : t = c := hg_inj (hIcc_sub ha hb ht) hc hgt
        linarith [ht.2]
      · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hbc.le hcont_bc ⟨hca, h1.le⟩
        have : t = a := hg_inj (hIcc_sub hb hc ht) ha hgt
        linarith [ht.1]
    · intro h1
      by_contra hnot; push_neg at hnot
      have hgt : g b < g c := lt_of_le_of_ne hnot (fun h => hbc.ne (hg_inj hb hc h))
      rcases le_total (g a) (g c) with hac | hca
      · obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc hbc.le hcont_bc ⟨h1.le, hac⟩
        have : t = a := hg_inj (hIcc_sub hb hc ht) ha hgt'
        linarith [ht.1]
      · obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc' hab.le hcont_ab ⟨hgt.le, hca⟩
        have : t = c := hg_inj (hIcc_sub ha hb ht) hc hgt'
        linarith [ht.2]
  -- Monotonicity on Q
  have hmono : StrictMonoOn g Q ∨ StrictAntiOn g Q := by
    by_cases hex : ∃ a ∈ Q, ∃ b ∈ Q, a < b
    · obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hex
      have hne0 : g a₀ ≠ g b₀ := fun h => hab₀.ne (hg_inj ha₀ hb₀ h)
      -- Helper: for any 4 points p < q < r < s in Q, monotonicity direction propagates along chains
      have hcomp4 : ∀ u v : ℝ, u ∈ Q → v ∈ Q → u < v →
          (g a₀ < g b₀ → g u < g v) ∧ (g b₀ < g a₀ → g v < g u) := by
        intro u v hu hv huv
        -- Put a₀, b₀, u, v inside a common bounded interval [L, M] ⊆ Q!
        -- Wait: min a₀ u ∈ Q and max b₀ v ∈ Q!
        -- Actually check ALL relative positions using a common lower bound L = min a₀ u ∈ Q and upper bound M = max b₀ v ∈ Q!
        have hstep_r : ∀ x y z : ℝ, x ∈ Q → y ∈ Q → z ∈ Q → x < y → y < z →
            ((g x < g y ↔ g y < g z) ∧ (g x < g y ↔ g x < g z)) := by
          intro x y z hx hy hz hxy hyz
          have h1 := htriple x y z hx hy hz hxy hyz
          have hne_xy : g x ≠ g y := fun h => hxy.ne (hg_inj hx hy h)
          have hne_yz : g y ≠ g z := fun h => hyz.ne (hg_inj hy hz h)
          refine ⟨⟨h1.1, fun hyz' => ?_⟩, ⟨fun h => lt_trans h (h1.1 h), fun hxz' => ?_⟩⟩
          · by_contra h; have h2 := h1.2 (lt_of_le_of_ne (not_lt.mp h) hne_xy.symm); linarith
          · by_contra h; have h2 := h1.2 (lt_of_le_of_ne (not_lt.mp h) hne_xy.symm); linarith
        have hsame_dir : ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ ∈ Q → y₁ ∈ Q → x₂ ∈ Q → y₂ ∈ Q →
            x₁ < y₁ → x₂ < y₂ → (g x₁ < g y₁ ↔ g x₂ < g y₂) := by
          intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ h1 h2
          -- Compare via midpoint-free endpoint case split on x₁ vs x₂ and y₁ vs y₂!
          have hle_left : ∀ p q r : ℝ, p ∈ Q → q ∈ Q → r ∈ Q → p < q → q ≤ r →
              (g p < g q ↔ g p < g r) := by
            intro p q r hp hq hr hpq hqr
            rcases eq_or_lt_of_le hqr with rfl | hlt
            · rfl
            · exact (hstep_r p q r hp hq hr hpq hlt).2
          have hle_right : ∀ p q r : ℝ, p ∈ Q → q ∈ Q → r ∈ Q → p ≤ q → q < r →
              (g p < g r ↔ g q < g r) := by
            intro p q r hp hq hr hpq hqr
            rcases eq_or_lt_of_le hpq with rfl | hlt
            · rfl
            · exact (hstep_r p q r hp hq hr hlt hqr).2.symm.trans (hstep_r p q r hp hq hr hlt hqr).1
          let M := max y₁ y₂
          have hM : M ∈ Q := by dsimp [M]; rcases le_total y₁ y₂ with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> assumption
          have h1M : g x₁ < g y₁ ↔ g x₁ < g M := hle_left x₁ y₁ M hx₁ hy₁ hM h1 (le_max_left _ _)
          have h2M : g x₂ < g y₂ ↔ g x₂ < g M := hle_left x₂ y₂ M hx₂ hy₂ hM h2 (le_max_right _ _)
          rw [h1M, h2M]
          rcases le_total x₁ x₂ with h12 | h21
          · exact hle_right x₁ x₂ M hx₁ hx₂ hM h12 (lt_of_lt_of_le h2 (le_max_right _ _))
          · exact (hle_right x₂ x₁ M hx₂ hx₁ hM h21 (lt_of_lt_of_le h1 (le_max_left _ _))).symm
        have hiff := hsame_dir a₀ b₀ u v ha₀ hb₀ hu hv hab₀ huv
        refine ⟨hiff.mp, fun hdec => ?_⟩
        have hne_uv : g u ≠ g v := fun h => huv.ne (hg_inj hu hv h)
        by_contra hnot
        have hlt := lt_of_le_of_ne (not_lt.mp hnot) hne_uv
        have := hiff.mpr hlt
        linarith
      rcases lt_or_gt_of_ne hne0 with hinc | hdec
      · exact Or.inl (fun u hu v hv huv => (hcomp4 u v hu hv huv).1 hinc)
      · exact Or.inr (fun u hu v hv huv => (hcomp4 u v hu hv huv).2 hdec)
    · -- Q has ≤ 1 point: vacuously StrictMonoOn
      left
      intro a ha b hb hab
      exact absurd ⟨a, ha, b, hb, hab⟩ hex
  -- Openness of g '' Q
  have hopen : IsOpen (g '' Q) := by
    rw [Metric.isOpen_iff]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hQ_open x hx
    let a := x - δ / 2
    let b := x + δ / 2
    have ha : a ∈ Q := hball (by rw [Metric.mem_ball, Real.dist_eq]; dsimp [a]; rw [abs_of_neg (by linarith)]; linarith)
    have hb : b ∈ Q := hball (by rw [Metric.mem_ball, Real.dist_eq]; dsimp [b]; rw [abs_of_pos (by linarith)]; linarith)
    have hab : a < b := by dsimp [a, b]; linarith
    have hax : a < x := by dsimp [a]; linarith
    have hxb : x < b := by dsimp [b]; linarith
    have hcont_ab : ContinuousOn g (Set.Icc a b) := hg_cont.mono (hIcc_sub ha hb)
    rcases hmono with hinc | hdec
    · have h1 : g a < g x := hinc ha hx hax
      have h2 : g x < g b := hinc hx hb hxb
      let r := min (g x - g a) (g b - g x)
      refine ⟨r, lt_min (by linarith) (by linarith), fun y hy => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hy_mem : y ∈ Set.Icc (g a) (g b) := ⟨by linarith [min_le_left (g x - g a) (g b - g x)],
        by linarith [min_le_right (g x - g a) (g b - g x)]⟩
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hab.le hcont_ab hy_mem
      exact ⟨t, hIcc_sub ha hb ht, hgt⟩
    · have h1 : g x < g a := hdec ha hx hax
      have h2 : g b < g x := hdec hx hb hxb
      let r := min (g a - g x) (g x - g b)
      refine ⟨r, lt_min (by linarith) (by linarith), fun y hy => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hy_mem : y ∈ Set.Icc (g b) (g a) := ⟨by linarith [min_le_right (g a - g x) (g x - g b)],
        by linarith [min_le_left (g a - g x) (g x - g b)]⟩
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hab.le hcont_ab hy_mem
      exact ⟨t, hIcc_sub ha hb ht, hgt⟩
  -- Sequential convergence reflection on Q
  have hrefl : ∀ (yn : ℕ → ℝ) (y : ℝ), (∀ n, yn n ∈ Q) → y ∈ Q →
      Filter.Tendsto (fun n => g (yn n)) Filter.atTop (nhds (g y)) →
      Filter.Tendsto yn Filter.atTop (nhds y) := by
    intro yn y hyn hy htend
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hQ_open y hy
    let δ := min (ε / 2) (δ₀ / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    let a := y - δ
    let b := y + δ
    have ha : a ∈ Q := hball (by rw [Metric.mem_ball, Real.dist_eq]; dsimp [a]; rw [abs_of_neg (by linarith)]; linarith [min_le_right (ε / 2) (δ₀ / 2)])
    have hb : b ∈ Q := hball (by rw [Metric.mem_ball, Real.dist_eq]; dsimp [b]; rw [abs_of_pos (by linarith)]; linarith [min_le_right (ε / 2) (δ₀ / 2)])
    rcases hmono with hinc | hdec
    · have h1 : g a < g y := hinc ha hy (by dsimp [a]; linarith)
      have h2 : g y < g b := hinc hy hb (by dsimp [b]; linarith)
      let r := min (g y - g a) (g b - g y)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) r (lt_min (by linarith) (by linarith))
      refine ⟨N, fun n hn => ?_⟩
      have hd := hN n hn
      rw [Real.dist_eq, abs_lt] at hd
      have hga : g a < g (yn n) := by linarith [min_le_left (g y - g a) (g b - g y)]
      have hgb : g (yn n) < g b := by linarith [min_le_right (g y - g a) (g b - g y)]
      have ha_lt : a < yn n := by
        by_contra h; push_neg at h
        rcases eq_or_lt_of_le h with heq | hlt
        · rw [heq] at hga; exact lt_irrefl _ hga
        · exact absurd (hinc (hyn n) ha hlt) (not_lt.mpr hga.le)
      have hb_lt : yn n < b := by
        by_contra h; push_neg at h
        rcases eq_or_lt_of_le h with heq | hlt
        · rw [heq] at hgb; exact lt_irrefl _ hgb
        · exact absurd (hinc hb (hyn n) hlt) (not_lt.mpr hgb.le)
      rw [Real.dist_eq, abs_lt]; dsimp [a, b] at ha_lt hb_lt
      constructor <;> linarith [min_le_left (ε / 2) (δ₀ / 2)]
    · have h1 : g y < g a := hdec ha hy (by dsimp [a]; linarith)
      have h2 : g b < g y := hdec hy hb (by dsimp [b]; linarith)
      let r := min (g a - g y) (g y - g b)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) r (lt_min (by linarith) (by linarith))
      refine ⟨N, fun n hn => ?_⟩
      have hd := hN n hn
      rw [Real.dist_eq, abs_lt] at hd
      have hga : g (yn n) < g a := by linarith [min_le_left (g a - g y) (g y - g b)]
      have hgb : g b < g (yn n) := by linarith [min_le_right (g a - g y) (g y - g b)]
      have ha_lt : a < yn n := by
        by_contra h; push_neg at h
        rcases eq_or_lt_of_le h with heq | hlt
        · rw [heq] at hga; exact lt_irrefl _ hga
        · exact absurd (hdec (hyn n) ha hlt) (not_lt.mpr hga.le)
      have hb_lt : yn n < b := by
        by_contra h; push_neg at h
        rcases eq_or_lt_of_le h with heq | hlt
        · rw [heq] at hgb; exact lt_irrefl _ hgb
        · exact absurd (hdec hb (hyn n) hlt) (not_lt.mpr hgb.le)
      rw [Real.dist_eq, abs_lt]; dsimp [a, b] at ha_lt hb_lt
      constructor <;> linarith [min_le_left (ε / 2) (δ₀ / 2)]
  exact ⟨hmono, hopen, hrefl⟩

-- Part 4: Theorem 4 (Scalar Open-Simplex-Continuous 5-Family Dichotomy)

-- Step 1: Every fiber has dimension ≤ 1 (no 3 affinely independent laws in the same stratum!)
private lemma theorem4_fiber_dim_le_one {U : ProbLaw → Fin 1 → ℝ}
    (hU : TransInvConvexCongr U) (hO : OpenSimplexContinuous U)
    (s : CanonS hU) (ν₀ ν₁ ν₂ : ProbLaw)
    (h0 : canonProj hU ν₀ = s) (h1 : canonProj hU ν₁ = s) (h2 : canonProj hU ν₂ = s) :
    ¬ LinearIndependent ℝ
      (![Submodule.Quotient.mk (p := canonI hU s) (ν₁.1 - ν₀.1),
         Submodule.Quotient.mk (p := canonI hU s) (ν₂.1 - ν₀.1)] : Fin 2 → SignedMeas ⧸ canonI hU s) := by
  letI : SemilatticeSup (CanonS hU) := canonSL hU
  intro hli
  let νs : Fin 3 → ProbLaw := ![ν₀, ν₁, ν₂]
  let F : openSimplex 3 → ℝ :=
    fun t => U (mix t.1 (openSimplex_subset_stdSimplex 3 t.2) (fun _ => 0) νs) 0
  have hF_cont : Continuous F :=
    (continuous_apply 0).comp (continuous_openMix_of_openSimplexContinuous hO νs)
  have hF_inj : Function.Injective F := by
    intro t₁ t₂ hEq
    have hU_eq : U (mix t₁.1 (openSimplex_subset_stdSimplex 3 t₁.2) (fun _ => 0) νs) =
        U (mix t₂.1 (openSimplex_subset_stdSimplex 3 t₂.2) (fun _ => 0) νs) := by
      funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq
    -- Both mixtures lie in stratum s!
    have hproj : ∀ t : openSimplex 3,
        canonProj hU (mix t.1 (openSimplex_subset_stdSimplex 3 t.2) (fun _ => 0) νs) = s := by
      intro t
      have ht0 : 0 < t.1 0 := t.2.1 0
      have ht1 : 0 < t.1 1 := t.2.1 1
      have ht2 : 0 < t.1 2 := t.2.1 2
      have hsum : t.1 0 + t.1 1 + t.1 2 = 1 := by
        have := t.2.2; rw [Fin.sum_univ_three] at this; linarith
      have h12 : 0 < t.1 1 + t.1 2 := by linarith
      have h12_lt : t.1 1 + t.1 2 < 1 := by linarith
      let α : ℝ := t.1 2 / (t.1 1 + t.1 2)
      have hα0 : 0 < α := div_pos ht2 h12
      have hα1 : α < 1 := (div_lt_one h12).mpr (by linarith)
      have hmix_eq : mix t.1 (openSimplex_subset_stdSimplex 3 t.2) (fun _ => 0) νs =
          mix2 (t.1 1 + t.1 2) h12.le h12_lt.le ν₀ (mix2 α hα0.le hα1.le ν₁ ν₂) := by
        apply ProbLaw.ext; ext x
        simp only [mix, mix2, Fin.sum_univ_three, νs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, shift_zero, α]
        have h3 : 1 - (t.1 1 + t.1 2) = t.1 0 := by linarith
        rw [h3]; field_simp [h12.ne']; ring
      rw [hmix_eq, canonProj_mix2 hU _ _ h12 h12_lt, canonProj_mix2 hU _ _ hα0 hα1, h0, h1, h2]
      simp
    have hmem : (mix t₁.1 (openSimplex_subset_stdSimplex 3 t₁.2) (fun _ => 0) νs).1 -
        (mix t₂.1 (openSimplex_subset_stdSimplex 3 t₂.2) (fun _ => 0) νs).1 ∈ canonI hU s :=
      (canon_eq_iff_sub_mem_I hU (hproj t₁) (hproj t₂)).mp hU_eq
    have hdiff : (mix t₁.1 (openSimplex_subset_stdSimplex 3 t₁.2) (fun _ => 0) νs).1 -
        (mix t₂.1 (openSimplex_subset_stdSimplex 3 t₂.2) (fun _ => 0) νs).1 =
        (t₁.1 1 - t₂.1 1) • (ν₁.1 - ν₀.1) + (t₁.1 2 - t₂.1 2) • (ν₂.1 - ν₀.1) := by
      have hs1 : t₁.1 0 + t₁.1 1 + t₁.1 2 = 1 := by have := t₁.2.2; rw [Fin.sum_univ_three] at this; linarith
      have hs2 : t₂.1 0 + t₂.1 1 + t₂.1 2 = 1 := by have := t₂.2.2; rw [Fin.sum_univ_three] at this; linarith
      ext x
      simp only [mix, Finsupp.sub_apply, Fin.sum_univ_three, νs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, shift_zero]
      linear_combination (hs1 - hs2) * ν₀.1 x
    rw [hdiff] at hmem
    have hq0 : ∑ i : Fin 2, (![t₁.1 1 - t₂.1 1, t₁.1 2 - t₂.1 2] : Fin 2 → ℝ) i •
        (![Submodule.Quotient.mk (p := canonI hU s) (ν₁.1 - ν₀.1),
           Submodule.Quotient.mk (p := canonI hU s) (ν₂.1 - ν₀.1)] : Fin 2 → SignedMeas ⧸ canonI hU s) i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      exact (Submodule.Quotient.mk_eq_zero (canonI hU s)).mpr hmem
    rw [Fintype.linearIndependent_iff] at hli
    have hc := hli _ hq0
    have heq1 : t₁.1 1 = t₂.1 1 := sub_eq_zero.mp (hc 0)
    have heq2 : t₁.1 2 = t₂.1 2 := sub_eq_zero.mp (hc 1)
    have heq0 : t₁.1 0 = t₂.1 0 := by
      have s1 := t₁.2.2; have s2 := t₂.2.2
      rw [Fin.sum_univ_three] at s1 s2; linarith
    apply Subtype.ext; funext i; fin_cases i <;> assumption
  exact no_continuous_inj_openSimplex3 F hF_cont hF_inj

-- Step A1 helper: on any nontrivial stratum s', the value image J_{s'} = {U ν 0 | canonProj ν = s'} is OPEN!
private lemma theorem4_fiber_open_homeo {U : ProbLaw → Fin 1 → ℝ}
    (hU : TransInvConvexCongr U) (hO : OpenSimplexContinuous U)
    (s : CanonS hU) (ν₀ ν₁ : ProbLaw)
    (h0 : canonProj hU ν₀ = s) (h1 : canonProj hU ν₁ = s) (hne : U ν₀ ≠ U ν₁) :
    ∃ (q_s : ProbLaw → ℝ) (Q_s : Set ℝ) (ι_s : ℝ → ℝ),
      IsOpen Q_s ∧ Convex ℝ Q_s ∧
      q_s ν₀ = 0 ∧ q_s ν₁ = 1 ∧
      (∀ ν, canonProj hU ν = s →
        Submodule.Quotient.mk (p := canonI hU s) (ν.1 - ν₀.1) =
          q_s ν • Submodule.Quotient.mk (p := canonI hU s) (ν₁.1 - ν₀.1)) ∧
      (∀ ν, canonProj hU ν = s → q_s ν ∈ Q_s) ∧
      (∀ x ∈ Q_s, ∃ ν, canonProj hU ν = s ∧ q_s ν = x) ∧
      (∀ ν μ, canonProj hU ν = s → canonProj hU μ = s →
        ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
          q_s (mix2 t ht0 ht1 ν μ) = (1 - t) * q_s ν + t * q_s μ) ∧
      (∀ ν, canonProj hU ν = s → U ν 0 = ι_s (q_s ν)) ∧
      ContinuousOn ι_s Q_s ∧ Set.InjOn ι_s Q_s ∧
      IsOpen (ι_s '' Q_s) ∧
      (ι_s '' Q_s = {y : ℝ | ∃ ν : ProbLaw, canonProj hU ν = s ∧ U ν 0 = y}) ∧
      (∀ (yn : ℕ → ℝ) (y : ℝ), (∀ n, yn n ∈ Q_s) → y ∈ Q_s →
        Filter.Tendsto (fun n => ι_s (yn n)) Filter.atTop (nhds (ι_s y)) →
        Filter.Tendsto yn Filter.atTop (nhds y)) := by
  letI : SemilatticeSup (CanonS hU) := canonSL hU
  let v₁ : SignedMeas ⧸ canonI hU s := Submodule.Quotient.mk (ν₁.1 - ν₀.1)
  have hv₁_ne : v₁ ≠ 0 := by
    intro hzero
    have hmem : ν₁.1 - ν₀.1 ∈ canonI hU s := (Submodule.Quotient.mk_eq_zero _).mp hzero
    exact hne ((canon_eq_iff_sub_mem_I hU h1 h0).mpr hmem).symm
  -- Every ν ∈ F_s has a UNIQUE scalar coordinate t such that mk(ν - ν₀) = t • v₁!
  have hex_coord : ∀ ν : ProbLaw, canonProj hU ν = s →
      ∃! t : ℝ, Submodule.Quotient.mk (p := canonI hU s) (ν.1 - ν₀.1) = t • v₁ := by
    intro ν hν
    have hdep := theorem4_fiber_dim_le_one hU hO s ν₀ ν₁ ν h0 h1 hν
    rw [Fintype.linearIndependent_iff] at hdep
    push_neg at hdep
    obtain ⟨c, hcsum, hcne⟩ := hdep
    rw [Fin.sum_univ_two] at hcsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcsum
    have hc1_ne : c 1 ≠ 0 := by
      intro hc1
      rw [hc1, zero_smul, add_zero] at hcsum
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hcsum).resolve_right hv₁_ne
      obtain ⟨i, hi⟩ := hcne
      fin_cases i <;> exact hi (by assumption)
    refine ⟨-(c 0) / c 1, ?_, ?_⟩
    · have hcomb : Submodule.Quotient.mk (p := canonI hU s) (ν.1 - ν₀.1) = (-(c 0) / c 1) • v₁ := by
        have h1' : c 1 • Submodule.Quotient.mk (p := canonI hU s) (ν.1 - ν₀.1) = -(c 0) • v₁ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hcsum
        have h2' := congrArg (fun u => (c 1)⁻¹ • u) h1'
        simp only [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul] at h2'
        rw [h2', div_eq_inv_mul]
      exact hcomb
    · intro t ht
      have hsub : (t - -(c 0) / c 1) • v₁ = 0 := by
        rw [sub_smul, ← ht]
        have h1' : c 1 • Submodule.Quotient.mk (p := canonI hU s) (ν.1 - ν₀.1) = -(c 0) • v₁ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hcsum
        have h2' := congrArg (fun u => (c 1)⁻¹ • u) h1'
        simp only [smul_smul, inv_mul_cancel₀ hc1_ne, one_smul] at h2'
        rw [h2', div_eq_inv_mul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₁_ne)
  let q_s : ProbLaw → ℝ := fun ν =>
    if h : canonProj hU ν = s then (hex_coord ν h).choose else 0
  have hq_spec : ∀ ν (hν : canonProj hU ν = s),
      Submodule.Quotient.mk (p := canonI hU s) (ν.1 - ν₀.1) = q_s ν • v₁ := by
    intro ν hν; simp only [q_s, dif_pos hν]; exact (hex_coord ν hν).choose_spec.1
  have hq_uniq : ∀ ν (hν : canonProj hU ν = s) (t : ℝ),
      Submodule.Quotient.mk (p := canonI hU s) (ν.1 - ν₀.1) = t • v₁ → q_s ν = t := by
    intro ν hν t ht; simp only [q_s, dif_pos hν]; exact ((hex_coord ν hν).choose_spec.2 t ht).symm
  have hq_eq_iff : ∀ ν μ, canonProj hU ν = s → canonProj hU μ = s → (U ν = U μ ↔ q_s ν = q_s μ) := by
    intro ν μ hν hμ
    rw [canon_eq_iff_sub_mem_I hU hν hμ, ← Submodule.Quotient.mk_eq_zero (canonI hU s)]
    have hdiff : Submodule.Quotient.mk (p := canonI hU s) (ν.1 - μ.1) = (q_s ν - q_s μ) • v₁ := by
      have : ν.1 - μ.1 = (ν.1 - ν₀.1) - (μ.1 - ν₀.1) := by abel
      rw [this, Submodule.Quotient.mk_sub, hq_spec ν hν, hq_spec μ hμ, sub_smul]
    rw [hdiff, smul_eq_zero, or_iff_left hv₁_ne, sub_eq_zero]
  have hq_mix : ∀ ν μ, canonProj hU ν = s → canonProj hU μ = s →
      ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        q_s (mix2 t ht0 ht1 ν μ) = (1 - t) * q_s ν + t * q_s μ := by
    intro ν μ hν hμ t ht0 ht1
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp [mix2_zero]
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simp [mix2_one]
    have hm : canonProj hU (mix2 t ht0 ht1 ν μ) = s := by
      rw [canonProj_mix2 hU ν μ ht0' ht1', hν, hμ, sup_idem]
    refine hq_uniq _ hm _ ?_
    have heq : (mix2 t ht0 ht1 ν μ).1 - ν₀.1 = (1 - t) • (ν.1 - ν₀.1) + t • (μ.1 - ν₀.1) := by
      ext x; simp only [mix2, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [heq, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
      hq_spec ν hν, hq_spec μ hμ, smul_smul, smul_smul, ← add_smul]
  have hq0 : q_s ν₀ = 0 := hq_uniq ν₀ h0 0 (by simp)
  have hq1 : q_s ν₁ = 1 := hq_uniq ν₁ h1 1 (by simp [v₁])
  let Q_s : Set ℝ := {x : ℝ | ∃ ν : ProbLaw, canonProj hU ν = s ∧ q_s ν = x}
  have hQ_conv : Convex ℝ Q_s := by
    rintro _ ⟨ν, hν, rfl⟩ _ ⟨μ, hμ, rfl⟩ a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    have ha_eq : 1 - b = a := by linarith
    rcases eq_or_lt_of_le hb with rfl | hb'
    · exact ⟨ν, hν, by simp only [smul_eq_mul]; rw [← ha_eq]; ring⟩
    rcases eq_or_lt_of_le hb1 with rfl | hb1'
    · exact ⟨μ, hμ, by simp only [smul_eq_mul]; rw [← ha_eq]; ring⟩
    refine ⟨mix2 b hb hb1 ν μ, by rw [canonProj_mix2 hU ν μ hb' hb1', hν, hμ, sup_idem], ?_⟩
    rw [hq_mix ν μ hν hμ b hb hb1, ha_eq]; rfl
  -- Radial openness of stratumCongr hU s implies Q_s is OPEN in ℝ!
  have hQ_open : IsOpen Q_s := by
    rw [Metric.isOpen_iff]
    rintro x ⟨ν, hν, rfl⟩
    -- Pick μ ∈ F_s with q_s μ ≠ q_s ν (either ν₀ or ν₁)
    have hex_ne : ∃ μ : ProbLaw, canonProj hU μ = s ∧ q_s μ ≠ q_s ν := by
      by_cases h : q_s ν = 0
      · exact ⟨ν₁, h1, by rw [h, hq1]; exact one_ne_zero⟩
      · exact ⟨ν₀, h0, by rw [hq0]; exact Ne.symm h⟩
    obtain ⟨μ, hμ, hμ_ne⟩ := hex_ne
    -- Apply stratumCongr_isOpen hU s to get ζ ∈ F_s on the OPPOSITE side of ν from μ!
    have hopenS := stratumCongr_isOpen hU s
    let a_pt : stratumSet hU s := ⟨ν.1, ν, hν, rfl⟩
    let b_pt : stratumSet hU s := ⟨μ.1, μ, hμ, rfl⟩
    obtain ⟨qz, t, ht0, ht1, hrel⟩ := hopenS (Quotient.mk _ b_pt) (Quotient.mk _ a_pt)
    obtain ⟨c_pt, rfl⟩ := Quotient.exists_rep qz
    obtain ⟨ζ, hζ, hζ_eq⟩ := c_pt.2
    have hrel' : U ν = U (mix2 (1 - t) (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le) μ ζ) := by
      have h1' := Quotient.exact hrel
      exact h1' ν (mix2 (1 - t) (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le) μ ζ) rfl
        (by simp [mix2, b_pt, hζ_eq])
    have hmix_s : canonProj hU (mix2 (1 - t) (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le) μ ζ) = s := by
      rw [canonProj_mix2 hU μ ζ (sub_pos.mpr ht1) (by linarith), hμ, hζ, sup_idem]
    have hq_rel := (hq_eq_iff _ _ hν hmix_s).mp hrel'
    rw [hq_mix μ ζ hμ hζ (1 - t) (sub_nonneg.mpr ht1.le) (sub_le_self 1 ht0.le)] at hq_rel
    -- q_s ν = t * q_s μ + (1 - t) * q_s ζ with t ∈ (0, 1) and q_s μ ≠ q_s ν!
    -- Hence q_s ν lies strictly between q_s μ and q_s ζ!
    have hμ_mem : q_s μ ∈ Q_s := ⟨μ, hμ, rfl⟩
    have hζ_mem : q_s ζ ∈ Q_s := ⟨ζ, hζ, rfl⟩
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    rcases lt_or_gt_of_ne hμ_ne with hlt | hgt
    · have hlt2 : q_s ν < q_s ζ := by nlinarith
      let r := min (q_s ν - q_s μ) (q_s ζ - q_s ν)
      refine ⟨r, lt_min (by linarith) (by linarith), fun y hy => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      exact hQ_conv.ordConnected.out hμ_mem hζ_mem
        ⟨by linarith [min_le_left (q_s ν - q_s μ) (q_s ζ - q_s ν)],
         by linarith [min_le_right (q_s ν - q_s μ) (q_s ζ - q_s ν)]⟩
    · have hgt2 : q_s ζ < q_s ν := by nlinarith
      let r := min (q_s μ - q_s ν) (q_s ν - q_s ζ)
      refine ⟨r, lt_min (by linarith) (by linarith), fun y hy => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      exact hQ_conv.ordConnected.out hζ_mem hμ_mem
        ⟨by linarith [min_le_right (q_s μ - q_s ν) (q_s ν - q_s ζ)],
         by linarith [min_le_left (q_s μ - q_s ν) (q_s ν - q_s ζ)]⟩
  let ι_s : ℝ → ℝ := fun x => if h : x ∈ Q_s then U h.choose 0 else 0
  have hU_ι : ∀ ν, canonProj hU ν = s → U ν 0 = ι_s (q_s ν) := by
    intro ν hν
    have hmem : q_s ν ∈ Q_s := ⟨ν, hν, rfl⟩
    simp only [ι_s, dif_pos hmem]
    have hspec := hmem.choose_spec
    exact congrFun ((hq_eq_iff ν hmem.choose hν hspec.1).mpr hspec.2.symm) 0
  have hι_inj : Set.InjOn ι_s Q_s := by
    rintro x₁ ⟨ν₁', hν₁', rfl⟩ x₂ ⟨ν₂', hν₂', rfl⟩ hEq
    rw [← hU_ι ν₁' hν₁', ← hU_ι ν₂' hν₂'] at hEq
    have hvec : U ν₁' = U ν₂' := by funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq
    exact (hq_eq_iff ν₁' ν₂' hν₁' hν₂').mp hvec
  -- Continuity of ι_s on Q_s via open-simplex continuity on open subintervals (a, b) ⊆ Q_s!
  have hι_cont : ContinuousOn ι_s Q_s := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hQ_open x hx
    let a := x - δ / 2
    let b := x + δ / 2
    have ha : a ∈ Q_s := hball (by rw [Metric.mem_ball, Real.dist_eq]; dsimp [a]; rw [abs_of_neg (by linarith)]; linarith)
    have hb : b ∈ Q_s := hball (by rw [Metric.mem_ball, Real.dist_eq]; dsimp [b]; rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨ν_a, hν_a, hqa⟩ := ha
    obtain ⟨ν_b, hν_b, hqb⟩ := hb
    have hab : 0 < b - a := by dsimp [a, b]; linarith
    let mixMap : Set.Ioo a b → openSimplex 2 := fun y =>
      ⟨![(b - y.1) / (b - a), (y.1 - a) / (b - a)],
       ⟨fun i => by
          fin_cases i
          · exact div_pos (sub_pos.mpr y.2.2) hab
          · exact div_pos (sub_pos.mpr y.2.1) hab,
        by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hab.ne']; ring⟩⟩
    have hmixMap_cont : Continuous mixMap := by
      refine Continuous.subtype_mk (continuous_pi (fun i => ?_)) _
      fin_cases i
      · simpa [mixMap] using (continuous_const.sub continuous_subtype_val).div_const (b - a)
      · simpa [mixMap] using (continuous_subtype_val.sub continuous_const).div_const (b - a)
    have hcont_Ioo : Continuous (fun y : Set.Ioo a b => ι_s y.1) := by
      have heq : (fun y : Set.Ioo a b => ι_s y.1) =
          (fun t : openSimplex 2 => U (mix t.1 (openSimplex_subset_stdSimplex 2 t.2) (fun _ => 0) ![ν_a, ν_b]) 0) ∘ mixMap := by
        funext y
        simp only [Function.comp_apply]
        let t : ℝ := (y.1 - a) / (b - a)
        have ht0 : 0 < t := div_pos (sub_pos.mpr y.2.1) hab
        have ht1 : t < 1 := (div_lt_one hab).mpr (by linarith [y.2.2])
        have hmix_eq : mix (mixMap y).1 (openSimplex_subset_stdSimplex 2 (mixMap y).2) (fun _ => 0) ![ν_a, ν_b] =
            mix2 t ht0.le ht1.le ν_a ν_b := by
          apply ProbLaw.ext; ext z
          simp only [mix, mix2, shift_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mixMap, t]
          have : 1 - (y.1 - a) / (b - a) = (b - y.1) / (b - a) := by field_simp [hab.ne']; ring
          rw [this]
        rw [hmix_eq]
        have hs_mix : canonProj hU (mix2 t ht0.le ht1.le ν_a ν_b) = s := by
          rw [canonProj_mix2 hU ν_a ν_b ht0 ht1, hν_a, hν_b, sup_idem]
        rw [hU_ι _ hs_mix, hq_mix ν_a ν_b hν_a hν_b t ht0.le ht1.le, hqa, hqb]
        congr 1; dsimp [t]; field_simp [hab.ne']; ring
      rw [heq]
      exact ((continuous_apply 0).comp (continuous_openMix_of_openSimplexContinuous hO ![ν_a, ν_b])).comp hmixMap_cont
    have hx_Ioo : x ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hcontAt : ContinuousAt ι_s x :=
      ((continuousOn_iff_continuous_restrict.mpr hcont_Ioo).continuousAt (isOpen_Ioo.mem_nhds hx_Ioo))
    exact hcontAt.continuousWithinAt
  obtain ⟨_, hJ_open, hrefl⟩ := open_convex_continuousOn_injOn_props hQ_open hQ_conv hι_cont hι_inj
  have hJ_eq : ι_s '' Q_s = {y : ℝ | ∃ ν : ProbLaw, canonProj hU ν = s ∧ U ν 0 = y} := by
    ext y; constructor
    · rintro ⟨_, ⟨ν, hν, rfl⟩, rfl⟩; exact ⟨ν, hν, hU_ι ν hν⟩
    · rintro ⟨ν, hν, rfl⟩; exact ⟨q_s ν, ⟨ν, hν, rfl⟩, (hU_ι ν hν).symm⟩
  exact ⟨q_s, Q_s, ι_s, hQ_open, hQ_conv, hq0, hq1, hq_spec, fun ν hν => ⟨ν, hν, rfl⟩,
    fun _ hx => hx, hq_mix, hU_ι, hι_cont, hι_inj, hJ_open, hJ_eq, hrefl⟩

-- Case A of Theorem 4: a nontrivial fiber forces mean (Family 2) or entropic risk (Family 3)!
private lemma theorem4_caseA {U : ProbLaw → Fin 1 → ℝ}
    (hU : TransInvConvexCongr U) (hO : OpenSimplexContinuous U)
    (s : CanonS hU) (ν₀ ν₁ : ProbLaw)
    (h0 : canonProj hU ν₀ = s) (h1 : canonProj hU ν₁ = s) (hne : U ν₀ ≠ U ν₁) :
    (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
      ∀ ν : ProbLaw, U ν 0 = ι (expect id ν)) ∨
    (∃ (α : ℝ) (_ : α ≠ 0) (ι : ℝ → ℝ), Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
      ∀ ν : ProbLaw, U ν 0 = ι ((1 / α) * Real.log (expect (fun x => Real.exp (α * x)) ν))) := by
  letI : SemilatticeSup (CanonS hU) := canonSL hU
  -- Step A2: Prove canonT hU r s = s for all r ∈ ℝ, hence s is the maximum ⊤ of CanonS hU!
  have hJ_open_orb : ∀ r : ℝ, IsOpen {y : ℝ | ∃ ν : ProbLaw, canonProj hU ν = canonT hU r s ∧ U ν 0 = y} := by
    intro r
    have h0r : canonProj hU (shift r ν₀) = canonT hU r s := by rw [← h0]; rfl
    have h1r : canonProj hU (shift r ν₁) = canonT hU r s := by rw [← h1]; rfl
    have hner : U (shift r ν₀) ≠ U (shift r ν₁) := by
      intro hEq
      have hback := hU.1 (shift r ν₀) (shift r ν₁) (-r) hEq
      rw [← shift_add, ← shift_add, neg_add_cancel, shift_zero, shift_zero] at hback
      exact hne hback
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hJ_open, hJ_eq, _⟩ :=
      theorem4_fiber_open_homeo hU hO (canonT hU r s) (shift r ν₀) (shift r ν₁) h0r h1r hner
    rwa [← hJ_eq]
  have hT_fix : ∀ r : ℝ, canonT hU r s = s := by
    let φ : ℝ → ℝ := fun r => U (shift r ν₀) 0
    have hφ_cont : Continuous φ := (continuous_apply 0).comp (continuous_shift_of_openSimplexContinuous hO ν₀)
    let E : Set ℝ := {r : ℝ | canonT hU r s = s}
    have hE_open : IsOpen E := by
      have heq : E = φ ⁻¹' {y : ℝ | ∃ ν : ProbLaw, canonProj hU ν = s ∧ U ν 0 = y} := by
        ext r; simp only [E, Set.mem_setOf_eq, Set.mem_preimage, φ]
        constructor
        · intro hr; exact ⟨shift r ν₀, by change canonT hU r (canonProj hU ν₀) = s; rwa [h0], rfl⟩
        · rintro ⟨ν, hν, hEq⟩
          have hvec : U (shift r ν₀) = U ν := by funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq.symm
          have hp : canonProj hU (shift r ν₀) = canonProj hU ν :=
            (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hvec rfl (relLe_refl _),
              relLe_congr hU hvec.symm rfl (relLe_refl _)⟩
          calc canonT hU r s = canonT hU r (canonProj hU ν₀) := by rw [h0]
            _ = canonProj hU (shift r ν₀) := rfl
            _ = canonProj hU ν := hp
            _ = s := hν
      rw [heq]
      have h0s : canonT hU 0 s = s := by rw [← h0]; change canonProj hU (shift 0 ν₀) = canonProj hU ν₀; rw [shift_zero]
      have hopen := hJ_open_orb 0
      rw [h0s] at hopen
      exact hopen.preimage hφ_cont
    have hE_closed : IsClosed E := by
      rw [← isOpen_compl_iff]
      have heq : Eᶜ = ⋃ (r : ℝ) (_ : canonT hU r s ≠ s),
          φ ⁻¹' {y : ℝ | ∃ ν : ProbLaw, canonProj hU ν = canonT hU r s ∧ U ν 0 = y} := by
        ext t; simp only [Set.mem_compl_iff, E, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, φ]
        constructor
        · intro ht
          exact ⟨t, ht, shift t ν₀, by change canonT hU t (canonProj hU ν₀) = canonT hU t s; rw [h0], rfl⟩
        · rintro ⟨r, hne_r, ν, hν, hEq⟩
          have hvec : U (shift t ν₀) = U ν := by funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq.symm
          have hp : canonProj hU (shift t ν₀) = canonProj hU ν :=
            (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hvec rfl (relLe_refl _),
              relLe_congr hU hvec.symm rfl (relLe_refl _)⟩
          have hts : canonT hU t s = canonT hU r s := by
            calc canonT hU t s = canonT hU t (canonProj hU ν₀) := by rw [h0]
              _ = canonProj hU (shift t ν₀) := rfl
              _ = canonProj hU ν := hp
              _ = canonT hU r s := hν
          rwa [hts]
      rw [heq]
      exact isOpen_iUnion (fun r => isOpen_iUnion (fun _ => (hJ_open_orb r).preimage hφ_cont))
    have h0E : (0 : ℝ) ∈ E := by
      change canonT hU 0 s = s; rw [← h0]; change canonProj hU (shift 0 ν₀) = canonProj hU ν₀; rw [shift_zero]
    have hclopen : IsClopen E := ⟨hE_closed, hE_open⟩
    have hE_univ : E = Set.univ := hclopen.eq_univ ⟨0, h0E⟩
    intro r; exact Set.eq_univ_iff_forall.mp hE_univ r
  -- Hence s = ⊤: every ν has canonProj hU ν ≤ s!
  have hs_top : ∀ ν : ProbLaw, canonProj hU ν ≤ s := by
    obtain ⟨x₀, hx₀⟩ := supp_nonempty ν₀
    have hx₀_le : canonProj hU (dirac x₀) ≤ s := by
      rw [← h0, canonProj_eq_sup_supp hU ν₀]
      exact Finset.le_sup' (f := fun x => canonProj hU (dirac x)) hx₀
    have hall_dirac : ∀ x : ℝ, canonProj hU (dirac x) ≤ s := by
      intro x
      have h1 : canonProj hU (dirac x) = canonT hU (x - x₀) (canonProj hU (dirac x₀)) := by
        change canonProj hU (dirac x) = canonProj hU (shift (x - x₀) (dirac x₀))
        rw [shift_dirac]; congr 2; ring
      rw [h1, ← hT_fix (x - x₀)]
      exact (canonBase hU).T_mono (x - x₀) hx₀_le
    intro ν
    rw [canonProj_eq_sup_supp hU ν]
    exact Finset.sup'_le _ _ (fun x _ => hall_dirac x)
  -- Step A3: Coordinate q_s, continuous integrand g_top, and Lemma 4.3 (d = 1)!
  obtain ⟨q_s, Q_s, ι_s, hQ_open, hQ_conv, hq0, hq1, hq_spec, hq_mem, hQ_ex, hq_mix, hU_ι,
    hι_cont, hι_inj, hJ_open, hJ_eq, hrefl⟩ := theorem4_fiber_open_homeo hU hO s ν₀ ν₁ h0 h1 hne
  let half : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let h_x : ℝ → ℝ := fun x => q_s (mix2 (1 / 2) (by norm_num) (by norm_num) ν₀ (dirac x))
  let g_top : ℝ → ℝ := fun x => 2 * h_x x - q_s ν₀
  have hmix_half_s : ∀ x : ℝ, canonProj hU (mix2 (1 / 2) (by norm_num) (by norm_num) ν₀ (dirac x)) = s := by
    intro x
    rw [canonProj_mix2 hU ν₀ (dirac x) (by norm_num) (by norm_num), h0]
    exact sup_of_le_left (hs_top (dirac x))
  -- Continuity of g_top via h_x and sequential reflection hrefl!
  have hg_cont : Continuous g_top := by
    have hh_cont : Continuous h_x := by
      rw [continuous_iff_seqContinuous]
      intro xn x₀ hxtend
      have hm_cont := (continuous_apply 0).comp (continuous_openMix2_dirac_of_openSimplexContinuous hO ν₀)
      have hpair : Filter.Tendsto (fun n => (half, xn n)) Filter.atTop (nhds (half, x₀)) :=
        (tendsto_const_nhds (x := half)).prodMk_nhds hxtend
      have ht := (hm_cont.tendsto (half, x₀)).comp hpair
      have ht' : Filter.Tendsto (fun n => ι_s (h_x (xn n))) Filter.atTop (nhds (ι_s (h_x x₀))) := by
        have hfn : (fun n => ι_s (h_x (xn n))) =
            (((fun p : Fin 1 → ℝ => p 0) ∘ fun tx : Set.Ioo (0 : ℝ) 1 × ℝ =>
              U (mix2 tx.1.1 tx.1.2.1.le tx.1.2.2.le ν₀ (dirac tx.2))) ∘ fun n => (half, xn n)) := by
          funext n; simp only [Function.comp_apply, half]; exact (hU_ι _ (hmix_half_s (xn n))).symm
        have h0' : ι_s (h_x x₀) =
            ((fun p : Fin 1 → ℝ => p 0) ∘ fun tx : Set.Ioo (0 : ℝ) 1 × ℝ =>
              U (mix2 tx.1.1 tx.1.2.1.le tx.1.2.2.le ν₀ (dirac tx.2))) (half, x₀) := by
          simp only [Function.comp_apply, half]; exact (hU_ι _ (hmix_half_s x₀)).symm
        rw [hfn, h0']; exact ht
      exact hrefl (fun n => h_x (xn n)) (h_x x₀) (fun n => hq_mem _ (hmix_half_s (xn n)))
        (hq_mem _ (hmix_half_s x₀)) ht'
    exact (continuous_const.mul hh_cont).sub continuous_const
  -- Key identity: for EVERY ν ∈ F_s, q_s ν = expect g_top ν!
  have hq_eq_expect : ∀ ν : ProbLaw, canonProj hU ν = s → q_s ν = expect g_top ν := by
    intro ν hν
    -- Induct on convex combinations in F_s!
    have hq_fin : ∀ (t : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ x ∈ t, 0 ≤ w x) (hsum : ∑ x ∈ t, w x = 1)
        (μs : ℝ → ProbLaw) (hμs : ∀ x ∈ t, canonProj hU (μs x) = s),
        let μ : ProbLaw := ⟨∑ x ∈ t, w x • (μs x).1,
          ⟨fun y => by rw [Finsupp.finset_sum_apply]; exact Finset.sum_nonneg (fun x hx => by
              rw [Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg (hw x hx) ((μs x).nonneg y)),
           by
             rw [map_sum]
             have haug_sum : ∑ x ∈ t, aug (w x • (μs x).1) = ∑ x ∈ t, w x :=
               Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul, (μs x).aug_eq, mul_one])
             rw [haug_sum, hsum]⟩⟩
        canonProj hU μ = s ∧ q_s μ = ∑ x ∈ t, w x * q_s (μs x) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro w _ hsum _ _; simp at hsum
      | @insert a t ha ih =>
        intro w hw hsum μs hμs
        let μ : ProbLaw := ⟨∑ x ∈ insert a t, w x • (μs x).1,
          ⟨fun y => by rw [Finsupp.finset_sum_apply]; exact Finset.sum_nonneg (fun x hx => by
              rw [Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg (hw x hx) ((μs x).nonneg y)),
           by
             rw [map_sum]
             have haug_sum : ∑ x ∈ insert a t, aug (w x • (μs x).1) = ∑ x ∈ insert a t, w x :=
               Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul, (μs x).aug_eq, mul_one])
             rw [haug_sum, hsum]⟩⟩
        change canonProj hU μ = s ∧ q_s μ = ∑ x ∈ insert a t, w x * q_s (μs x)
        rw [Finset.sum_insert ha] at hsum
        have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a t)
        have hrem_nn : 0 ≤ ∑ x ∈ t, w x := Finset.sum_nonneg (fun x hx => hw x (Finset.mem_insert_of_mem hx))
        have hwa_le : w a ≤ 1 := by linarith
        rcases eq_or_lt_of_le hwa_le with hwa1 | hwa_lt
        · have ht0 : ∑ x ∈ t, w x = 0 := by linarith
          have hw0 : ∀ x ∈ t, w x = 0 := fun x hx =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hw y (Finset.mem_insert_of_mem hy))).mp ht0 x hx
          have hμ_eq : μ = μs a := by
            apply ProbLaw.ext; dsimp only [μ]; rw [Finset.sum_insert ha, hwa1, one_smul]
            have : ∑ x ∈ t, w x • (μs x).1 = 0 := Finset.sum_eq_zero (fun x hx => by rw [hw0 x hx, zero_smul])
            rw [this, add_zero]
          refine ⟨by rw [hμ_eq]; exact hμs a (Finset.mem_insert_self a t), ?_⟩
          rw [hμ_eq, Finset.sum_insert ha, hwa1, one_mul]
          have : ∑ x ∈ t, w x * q_s (μs x) = 0 := Finset.sum_eq_zero (fun x hx => by rw [hw0 x hx, zero_mul])
          rw [this, add_zero]
        · let rem := 1 - w a
          have hrem_pos : 0 < rem := sub_pos.mpr hwa_lt
          have hrem_eq : ∑ x ∈ t, w x = rem := by linarith
          let w' : ℝ → ℝ := fun x => w x / rem
          have hw' : ∀ x ∈ t, 0 ≤ w' x := fun x hx => div_nonneg (hw x (Finset.mem_insert_of_mem hx)) hrem_pos.le
          have hsum' : ∑ x ∈ t, w' x = 1 := by
            simp only [w', div_eq_mul_inv, ← Finset.sum_mul, hrem_eq]; exact mul_inv_cancel₀ hrem_pos.ne'
          obtain ⟨hs_sub, hq_sub⟩ := ih w' hw' hsum' μs (fun x hx => hμs x (Finset.mem_insert_of_mem hx))
          let μ_sub : ProbLaw := ⟨∑ x ∈ t, w' x • (μs x).1,
            ⟨fun y => by rw [Finsupp.finset_sum_apply]; exact Finset.sum_nonneg (fun x hx => by
                rw [Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg (hw' x hx) ((μs x).nonneg y)),
             by
               rw [map_sum]
               have haug_sum : ∑ x ∈ t, aug (w' x • (μs x).1) = ∑ x ∈ t, w' x :=
                 Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul, (μs x).aug_eq, mul_one])
               rw [haug_sum, hsum']⟩⟩
          have hmix_eq : μ = mix2 rem hrem_pos.le (by dsimp [rem]; linarith) (μs a) μ_sub := by
            apply ProbLaw.ext; dsimp only [μ, mix2, μ_sub]
            rw [Finset.sum_insert ha, Finset.smul_sum]
            have h1 : 1 - rem = w a := by dsimp [rem]; ring
            rw [h1]; congr 1
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [smul_smul]; dsimp [w']; rw [mul_div_cancel₀ _ hrem_pos.ne']
          have hproj : canonProj hU (mix2 rem hrem_pos.le (by dsimp [rem]; linarith) (μs a) μ_sub) = s := by
            rcases eq_or_lt_of_le hwa with hwa0 | hwa_pos
            · have hrem1 : rem = 1 := by dsimp [rem]; linarith
              have : mix2 rem hrem_pos.le (by dsimp [rem]; linarith) (μs a) μ_sub = μ_sub := by
                apply ProbLaw.ext; simp [mix2, hrem1]
              rw [this]; exact hs_sub
            · rw [canonProj_mix2 hU _ _ hrem_pos (by dsimp [rem]; linarith),
                hμs a (Finset.mem_insert_self a t), hs_sub, sup_idem]
          refine ⟨by rw [hmix_eq]; exact hproj, ?_⟩
          rw [hmix_eq, hq_mix (μs a) μ_sub (hμs a (Finset.mem_insert_self a t)) hs_sub rem hrem_pos.le (by dsimp [rem]; linarith),
            hq_sub, Finset.sum_insert ha, Finset.mul_sum]
          have h1 : 1 - rem = w a := by dsimp [rem]; ring
          rw [h1]; congr 1
          refine Finset.sum_congr rfl (fun x _ => ?_)
          dsimp [w']; field_simp [hrem_pos.ne']
    -- Apply hq_fin to μs x = mix2 (1/2) ν₀ (dirac x) with weights ν.1 x!
    let μs : ℝ → ProbLaw := fun x => mix2 (1 / 2) (by norm_num) (by norm_num) ν₀ (dirac x)
    obtain ⟨_, hq_sum⟩ := hq_fin (supp ν) (fun x => ν.1 x) (fun x _ => ν.nonneg x) ν.sum_eq μs
      (fun x _ => hmix_half_s x)
    let μ_comb : ProbLaw := ⟨∑ x ∈ supp ν, ν.1 x • (μs x).1,
      ⟨fun y => by rw [Finsupp.finset_sum_apply]; exact Finset.sum_nonneg (fun x _ => by
          rw [Finsupp.smul_apply, smul_eq_mul]; exact mul_nonneg (ν.nonneg x) ((μs x).nonneg y)),
       by
         rw [map_sum]
         have haug_sum : ∑ x ∈ supp ν, aug (ν.1 x • (μs x).1) = ∑ x ∈ supp ν, ν.1 x :=
           Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul, (μs x).aug_eq, mul_one])
         rw [haug_sum]; exact ν.sum_eq⟩⟩
    have hcomb_eq : μ_comb = mix2 (1 / 2) (by norm_num) (by norm_num) ν₀ ν := by
      apply ProbLaw.ext; ext y
      simp only [μ_comb, mix2, μs, Finsupp.finset_sum_apply, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, dirac_apply]
      have h1 : ∑ x ∈ supp ν, ν.1 x * ((1 - 1 / 2) * ν₀.1 y + 1 / 2 * (if x = y then 1 else 0)) =
          (∑ x ∈ supp ν, ν.1 x) * ((1 - 1 / 2) * ν₀.1 y) +
          1 / 2 * ∑ x ∈ supp ν, (if x = y then ν.1 x else 0) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
      rw [h1]
      have hs : ∑ x ∈ supp ν, ν.1 x = 1 := ν.sum_eq
      rw [hs, one_mul]; congr 1; congr 1
      by_cases hy : y ∈ supp ν
      · rw [Finset.sum_eq_single y (fun b _ hne => if_neg hne) (fun h => absurd hy h), if_pos rfl]
      · have hy0 : ν.1 y = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hy; exact hy
        rw [hy0]; exact Finset.sum_eq_zero (fun b hb => if_neg (fun h => hy (by rw [← h]; exact hb)))
    change q_s μ_comb = ∑ x ∈ supp ν, ν.1 x * q_s (μs x) at hq_sum
    rw [hcomb_eq, hq_mix ν₀ ν h0 hν (1 / 2) (by norm_num) (by norm_num)] at hq_sum
    have hexp_eq : expect g_top ν = 2 * (∑ x ∈ supp ν, ν.1 x * h_x x) - q_s ν₀ := by
      unfold expect; rw [Finsupp.sum]
      have hs : ∑ x ∈ supp ν, ν.1 x = 1 := ν.sum_eq
      calc ∑ x ∈ supp ν, ν.1 x * (2 * h_x x - q_s ν₀)
          = 2 * (∑ x ∈ supp ν, ν.1 x * h_x x) - (∑ x ∈ supp ν, ν.1 x) * q_s ν₀ := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun x _ => by ring)
        _ = 2 * (∑ x ∈ supp ν, ν.1 x * h_x x) - q_s ν₀ := by rw [hs, one_mul]
    rw [hexp_eq]; change (1 - 1 / 2) * q_s ν₀ + 1 / 2 * q_s ν = ∑ x ∈ supp ν, ν.1 x * h_x x at hq_sum
    linarith
  -- Translation equivariance of g_top: g_top (x + r) = a(r) * g_top x + b(r)!
  have hv₁_ne : Submodule.Quotient.mk (p := canonI hU s) (ν₁.1 - ν₀.1) ≠ 0 := by
    intro hzero
    exact hne ((canon_eq_iff_sub_mem_I hU h1 h0).mpr ((Submodule.Quotient.mk_eq_zero _).mp hzero)).symm
  have hq_shift_aff : ∀ r : ℝ, ∀ ν : ProbLaw, canonProj hU ν = s →
      q_s (shift r ν) = (q_s (shift r ν₁) - q_s (shift r ν₀)) * q_s ν + q_s (shift r ν₀) := by
    intro r ν hν
    have h0r : canonProj hU (shift r ν₀) = s := by change canonT hU r (canonProj hU ν₀) = s; rw [h0, hT_fix r]
    have h1r : canonProj hU (shift r ν₁) = s := by change canonT hU r (canonProj hU ν₁) = s; rw [h1, hT_fix r]
    have hνr : canonProj hU (shift r ν) = s := by change canonT hU r (canonProj hU ν) = s; rw [hν, hT_fix r]
    have hI_shift : canonI hU s ≤ (canonI hU s).comap (shiftLin r) := by
      rw [← Submodule.map_le_iff_le_comap, shiftLin_canonI hU r s, hT_fix r]
    let shiftQ := Submodule.mapQ (canonI hU s) (canonI hU s) (shiftLin r) hI_shift
    have h1' := congrArg shiftQ (hq_spec ν hν)
    rw [map_smul] at h1'
    have hL : shiftQ (Submodule.Quotient.mk (p := canonI hU s) (ν.1 - ν₀.1)) =
        (q_s (shift r ν) - q_s (shift r ν₀)) • Submodule.Quotient.mk (p := canonI hU s) (ν₁.1 - ν₀.1) := by
      change Submodule.Quotient.mk (shiftLin r (ν.1 - ν₀.1)) = _
      rw [map_sub]
      have : shiftLin r ν.1 - shiftLin r ν₀.1 = ((shift r ν).1 - ν₀.1) - ((shift r ν₀).1 - ν₀.1) := by
        change (shift r ν).1 - (shift r ν₀).1 = _; abel
      rw [this, Submodule.Quotient.mk_sub, hq_spec _ hνr, hq_spec _ h0r, sub_smul]
    have hR : shiftQ (Submodule.Quotient.mk (p := canonI hU s) (ν₁.1 - ν₀.1)) =
        (q_s (shift r ν₁) - q_s (shift r ν₀)) • Submodule.Quotient.mk (p := canonI hU s) (ν₁.1 - ν₀.1) := by
      change Submodule.Quotient.mk (shiftLin r (ν₁.1 - ν₀.1)) = _
      rw [map_sub]
      have : shiftLin r ν₁.1 - shiftLin r ν₀.1 = ((shift r ν₁).1 - ν₀.1) - ((shift r ν₀).1 - ν₀.1) := by
        change (shift r ν₁).1 - (shift r ν₀).1 = _; abel
      rw [this, Submodule.Quotient.mk_sub, hq_spec _ h1r, hq_spec _ h0r, sub_smul]
    rw [hL, hR, smul_smul] at h1'
    have hsub : ((q_s (shift r ν) - q_s (shift r ν₀)) - q_s ν * (q_s (shift r ν₁) - q_s (shift r ν₀))) •
        Submodule.Quotient.mk (p := canonI hU s) (ν₁.1 - ν₀.1) = 0 := by
      rw [sub_smul, h1', sub_self]
    have hzero := (smul_eq_zero.mp hsub).resolve_right hv₁_ne
    linarith
  have hg_trans : ∀ r : ℝ, ∃ a b : ℝ, ∀ x : ℝ, g_top (x + r) = a * g_top x + b := by
    intro r
    let a : ℝ := q_s (shift r ν₁) - q_s (shift r ν₀)
    let b : ℝ := q_s (shift r ν₀)
    refine ⟨a, b, fun x => ?_⟩
    have hLHS : q_s (shift r (mix2 (1 / 2) (by norm_num) (by norm_num) ν₀ (dirac x))) =
        a * h_x x + b := hq_shift_aff r _ (hmix_half_s x)
    have hsh : shift r (mix2 (1 / 2) (by norm_num) (by norm_num) ν₀ (dirac x)) =
        mix2 (1 / 2) (by norm_num) (by norm_num) (shift r ν₀) (dirac (x + r)) := by
      rw [shift_mix2, shift_dirac]
    have hsh_s : canonProj hU (shift r (mix2 (1 / 2) (by norm_num) (by norm_num) ν₀ (dirac x))) = s := by
      change canonT hU r (canonProj hU _) = s; rw [hmix_half_s x, hT_fix r]
    have h0r : canonProj hU (shift r ν₀) = s := by change canonT hU r (canonProj hU ν₀) = s; rw [h0, hT_fix r]
    have hRHS : q_s (shift r (mix2 (1 / 2) (by norm_num) (by norm_num) ν₀ (dirac x))) =
        (1 / 2) * b + (1 / 2) * g_top (x + r) := by
      rw [hq_eq_expect _ hsh_s, hsh, expect_mix2, expect_dirac, ← hq_eq_expect _ h0r]
      dsimp [b]; ring
    have h_hx : g_top x = 2 * h_x x := by dsimp [g_top]; rw [hq0]; ring
    have hmul : 2 * (a * h_x x) = a * g_top x := by rw [h_hx]; ring
    linarith
  -- Apply Lemma 4.3 (d = 1) to W = span {1, g_top}!
  have hg_nonconst : ¬ (∃ c : ℝ, ∀ x, g_top x = c) := by
    rintro ⟨c, hc⟩
    have hg_c : g_top = fun _ => c := funext hc
    have h1' : q_s ν₀ = c := by rw [hq_eq_expect ν₀ h0, hg_c]; exact expect_const c ν₀
    have h2' : q_s ν₁ = c := by rw [hq_eq_expect ν₁ h1, hg_c]; exact expect_const c ν₁
    linarith
  let W : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {(fun _ : ℝ => (1 : ℝ)), g_top}
  have hliW : LinearIndependent ℝ (![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra hne1
      apply hg_nonconst
      refine ⟨-(c 0) / c 1, fun x => ?_⟩
      have hx := congrFun hc x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at hx
      field_simp [hne1]; linarith
    have hc0 : c 0 = 0 := by
      have hx := congrFun hc 0
      simp only [hc1, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at hx
      exact hx
    intro i; fin_cases i <;> assumption
  have hrangeW : Set.range (![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ)) =
      {(fun _ : ℝ => (1 : ℝ)), g_top} := by
    ext f; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  let bW : Module.Basis (Fin 2) ℝ W :=
    Module.Basis.mk
      (v := fun i => ⟨(![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ)) i,
        Submodule.subset_span (hrangeW ▸ Set.mem_range_self i)⟩)
      (by
        rw [Fintype.linearIndependent_iff] at hliW ⊢
        intro c hc; apply hliW c
        have h1' : (∑ i : Fin 2, c i • (⟨(![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ)) i,
            Submodule.subset_span (hrangeW ▸ Set.mem_range_self i)⟩ : W)).1 = 0 := by rw [hc]; rfl
        simpa using h1')
      (by
        rw [top_le_iff, eq_top_iff]
        rintro ⟨f, hf⟩ _
        have hf' : f ∈ Submodule.span ℝ (Set.range (![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ))) := by
          rwa [hrangeW]
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf'
        obtain ⟨c, rfl⟩ := hf'
        have heq : (⟨c.sum (fun i a => a • (![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ)) i), hf⟩ : W) =
            ∑ i : Fin 2, c i • (⟨(![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ)) i,
              Submodule.subset_span (hrangeW ▸ Set.mem_range_self i)⟩ : W) := by
          apply Subtype.ext
          change c.sum (fun i a => a • (![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ)) i) = _
          rw [Finsupp.sum_fintype c (fun i a => a • (![(fun _ : ℝ => (1 : ℝ)), g_top] : Fin 2 → (ℝ → ℝ)) i)
            (fun _ => zero_smul _ _)]
          simp
        rw [heq]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))))
  haveI : Module.Finite ℝ W := Module.Finite.of_basis bW
  have hW_dim : Module.finrank ℝ W = 1 + 1 := by rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hW_cont : ∀ f ∈ W, Continuous f := by
    let Sc : Submodule ℝ (ℝ → ℝ) :=
      { carrier := {f | Continuous f}
        add_mem' := fun h1 h2 => h1.add h2
        zero_mem' := continuous_const
        smul_mem' := fun _ _ h => continuous_const.mul h }
    have hle : W ≤ Sc := by
      rw [Submodule.span_le]; rintro f (rfl | rfl)
      · exact continuous_const
      · exact hg_cont
    exact fun f hf => hle hf
  have hW_one : (fun _ : ℝ => (1 : ℝ)) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hW_trans : ∀ r : ℝ, ∀ f ∈ W, (fun x => f (x + r)) ∈ W := by
    intro r
    let St : Submodule ℝ (ℝ → ℝ) :=
      { carrier := {f | (fun x => f (x + r)) ∈ W}
        add_mem' := fun h1 h2 => Submodule.add_mem W h1 h2
        zero_mem' := Submodule.zero_mem W
        smul_mem' := fun a _ h => Submodule.smul_mem W a h }
    have hle : W ≤ St := by
      rw [Submodule.span_le]; rintro f (rfl | rfl)
      · exact hW_one
      · obtain ⟨a, b, hab⟩ := hg_trans r
        change (fun x => g_top (x + r)) ∈ W
        have heq : (fun x => g_top (x + r)) = a • g_top + b • (fun _ : ℝ => (1 : ℝ)) := by
          funext x; simp [hab x]
        rw [heq]
        exact Submodule.add_mem W (Submodule.smul_mem W a (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
          (Submodule.smul_mem W b hW_one)
    exact fun f hf => hle hf
  obtain ⟨_, pairs, mult, hvalid, h00, hdim_eq, hW_eq⟩ :=
    lemma4_3_classification W hW_dim hW_cont hW_one hW_trans
  -- Since dim W = 2, no ω > 0 block can exist! Either pairs = {(0,0)} with mult(0,0) = 2 (mean),
  -- or pairs = {(0,0), (α,0)} with α ≠ 0 and both mult = 1 (entropic risk)!
  have hno_pos : pairs.filter (fun p => 0 < p.2) = ∅ := by
    by_contra hne_p
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne_p
    have h1' : 1 ≤ mult p := (hvalid p (Finset.mem_filter.mp hp).1).2
    have h2' : 1 ≤ ∑ q ∈ pairs.filter (fun q => 0 < q.2), mult q :=
      le_trans h1' (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
    have h3' : 1 ≤ ∑ q ∈ pairs.filter (fun q => q.2 = 0), mult q :=
      le_trans (hvalid (0, 0) h00).2
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨h00, rfl⟩))
    omega
  have hall_w0 : ∀ p ∈ pairs, p.2 = 0 := by
    intro p hp
    rcases eq_or_lt_of_le (hvalid p hp).1 with h0' | hpos
    · exact h0'.symm
    · exfalso
      have : p ∈ pairs.filter (fun q => 0 < q.2) := Finset.mem_filter.mpr ⟨hp, hpos⟩
      rw [hno_pos] at this; exact Finset.notMem_empty _ this
  have hsum_mult : ∑ p ∈ pairs, mult p = 2 := by
    rw [hno_pos, Finset.sum_empty, mul_zero, add_zero] at hdim_eq
    have hfilt : pairs.filter (fun p => p.2 = 0) = pairs :=
      Finset.filter_true_of_mem (fun p hp => hall_w0 p hp)
    rwa [hfilt] at hdim_eq
  -- Step A4 helper: once Q_s = convexHull (range g_top), clopen connectedness collapses S = {s}!
  have hcollapse : convexHull ℝ (Set.range g_top) ⊆ Q_s → ∀ ν : ProbLaw, canonProj hU ν = s := by
    intro hconv_sub
    let N := (supp ν₀).card
    have hN_pos : 0 < N := Finset.card_pos.mpr (supp_nonempty ν₀)
    haveI : ConnectedSpace (openSimplex N) := connectedSpace_openSimplex hN_pos
    let O_N : Set (openSimplex N × (Fin N → ℝ)) :=
      {px | canonProj hU (piOpen N px) = s}
    have hO_ne : O_N.Nonempty := by
      let e : Fin N ≃ {x : ℝ // x ∈ supp ν₀} := (Fintype.equivFinOfCardEq (Fintype.card_coe (supp ν₀))).symm
      let p0 : openSimplex N :=
        ⟨fun i => ν₀.1 (e i).1, ⟨fun i => (mem_supp_iff ν₀ (e i).1).mp (e i).2, by
          have h1' : ∑ i : Fin N, ν₀.1 (e i).1 = ∑ x : {x : ℝ // x ∈ supp ν₀}, ν₀.1 x.1 :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
          rw [h1', Finset.univ_eq_attach, Finset.sum_attach (supp ν₀) (fun x => ν₀.1 x)]; exact ν₀.sum_eq⟩⟩
      let x0 : Fin N → ℝ := fun i => (e i).1
      have heq : piOpen N (p0, x0) = ν₀ := by
        apply ProbLaw.ext; ext y
        simp only [piOpen, piParam, mix, shift_zero, Finsupp.finset_sum_apply, Finsupp.smul_apply,
          smul_eq_mul, dirac_apply, mul_ite, mul_one, mul_zero, p0, x0]
        have h1' : ∑ i : Fin N, (if (e i).1 = y then ν₀.1 (e i).1 else 0) =
            ∑ x : {x : ℝ // x ∈ supp ν₀}, (if x.1 = y then ν₀.1 x.1 else 0) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        rw [h1']
        by_cases hy : y ∈ supp ν₀
        · rw [Finset.sum_eq_single (⟨y, hy⟩ : {x : ℝ // x ∈ supp ν₀}) (fun b _ hne => if_neg (fun h => hne (Subtype.ext h)))
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        · have hy0 : ν₀.1 y = 0 := by rw [supp, Finsupp.mem_support_iff, not_not] at hy; exact hy
          rw [hy0]; exact Finset.sum_eq_zero (fun b _ => if_neg (fun h => hy (by rw [← h]; exact b.2)))
      exact ⟨(p0, x0), by dsimp [O_N]; rw [heq]; exact h0⟩
    have hO_open : IsOpen O_N := by
      have heq : O_N = (fun px : openSimplex N × (Fin N → ℝ) => U (piOpen N px) 0) ⁻¹' (ι_s '' Q_s) := by
        ext px; simp only [O_N, Set.mem_setOf_eq, Set.mem_preimage, hJ_eq]
        constructor
        · intro hp; exact ⟨piOpen N px, hp, rfl⟩
        · rintro ⟨μ, hμ, hEq⟩
          have hvec : U (piOpen N px) = U μ := by funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq.symm
          have hp := (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hvec rfl (relLe_refl _),
            relLe_congr hU hvec.symm rfl (relLe_refl _)⟩
          exact hp.trans hμ
      rw [heq]
      exact hJ_open.preimage ((continuous_apply 0).comp (hO N))
    have hO_closed : IsClosed O_N := by
      rw [← isSeqClosed_iff_isClosed]
      intro pxn px hmem htend
      have hU_tend : Filter.Tendsto (fun n => U (piOpen N (pxn n)) 0) Filter.atTop
          (nhds (U (piOpen N px) 0)) :=
        (((continuous_apply 0).comp (hO N)).tendsto px).comp htend
      let yn : ℕ → ℝ := fun n => ∑ i : Fin N, (pxn n).1.1 i * g_top ((pxn n).2 i)
      let y : ℝ := ∑ i : Fin N, px.1.1 i * g_top (px.2 i)
      have hy_mem : y ∈ Q_s := by
        refine hconv_sub ?_
        have heq : y = ∑ i : Fin N, px.1.1 i • g_top (px.2 i) := rfl
        rw [heq]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ => (px.1.2.1 i).le) px.1.2.2
          (fun i _ => subset_convexHull ℝ _ ⟨px.2 i, rfl⟩)
      have hyn_tend : Filter.Tendsto yn Filter.atTop (nhds y) := by
        refine tendsto_finset_sum Finset.univ (fun i _ => ?_)
        have hpi : Filter.Tendsto (fun n => (pxn n).1.1 i) Filter.atTop (nhds (px.1.1 i)) :=
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).continuousAt.tendsto.comp htend
        have hxi : Filter.Tendsto (fun n => (pxn n).2 i) Filter.atTop (nhds (px.2 i)) :=
          ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp htend
        exact hpi.mul (hg_cont.continuousAt.tendsto.comp hxi)
      have hι_tend : Filter.Tendsto (fun n => ι_s (yn n)) Filter.atTop (nhds (ι_s y)) :=
        (hι_cont y hy_mem).continuousAt (hQ_open.mem_nhds hy_mem) |>.tendsto.comp hyn_tend
      have hUn_eq : ∀ n, U (piOpen N (pxn n)) 0 = ι_s (yn n) := by
        intro n
        rw [hU_ι _ (hmem n), hq_eq_expect _ (hmem n), expect_piOpen]
      simp only [hUn_eq] at hU_tend
      have hU_y : U (piOpen N px) 0 = ι_s y := tendsto_nhds_unique hU_tend hι_tend
      have hJ_mem : U (piOpen N px) 0 ∈ ι_s '' Q_s := ⟨y, hy_mem, hU_y.symm⟩
      rw [hJ_eq] at hJ_mem
      obtain ⟨μ, hμ, hEq⟩ := hJ_mem
      have hvec : U (piOpen N px) = U μ := by funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq.symm
      have hp := (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hvec rfl (relLe_refl _),
        relLe_congr hU hvec.symm rfl (relLe_refl _)⟩
      exact hp.trans hμ
    have hO_cl : IsClopen O_N := ⟨hO_closed, hO_open⟩
    have hO_univ : O_N = Set.univ := hO_cl.eq_univ hO_ne
    have hall_dirac : ∀ x : ℝ, canonProj hU (dirac x) = s := by
      intro x
      let px : openSimplex N × (Fin N → ℝ) :=
        (⟨fun _ => 1 / (N : ℝ), ⟨fun _ => by positivity, by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hNr : (N : ℝ) ≠ 0 := by positivity
          field_simp [hNr]⟩⟩, fun _ => x)
      have hpi_dirac : piOpen N px = dirac x := by
        apply ProbLaw.ext; ext y
        simp only [piOpen, piParam, mix, shift_zero, Finsupp.smul_apply,
          smul_eq_mul, dirac_apply, px, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hNr : (N : ℝ) ≠ 0 := by positivity
        split_ifs <;> field_simp [hNr]
      have hmem : px ∈ O_N := by rw [hO_univ]; trivial
      dsimp [O_N] at hmem; rwa [hpi_dirac] at hmem
    intro ν
    apply le_antisymm (hs_top ν)
    rw [canonProj_eq_sup_supp hU ν]
    obtain ⟨x, hx⟩ := supp_nonempty ν
    rw [← hall_dirac x]
    exact Finset.le_sup' (f := fun y => canonProj hU (dirac y)) hx
  -- Split the two d = 1 cases from Lemma 4.3!
  by_cases hmult0 : mult (0, 0) = 2
  · -- Subcase A-1: W = span {1, x} → Family (2) (mean)!
    left
    have hpairs_eq : pairs = {(0, 0)} := by
      ext p; simp only [Finset.mem_singleton]
      constructor
      · intro hp
        by_contra hne_p
        have hsum_ge : mult (0, 0) + mult p ≤ ∑ q ∈ pairs, mult q := by
          have hsub : ({(0, 0), p} : Finset (ℝ × ℝ)) ⊆ pairs :=
            Finset.insert_subset h00 (Finset.singleton_subset_iff.mpr hp)
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := mult) hsub (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair (Ne.symm hne_p)] at hle
        have := (hvalid p hp).2; omega
      · rintro rfl; exact h00
    have hspan_lin : ExpPolySubspace pairs mult ≤ Submodule.span ℝ {(fun _ : ℝ => (1 : ℝ)), (fun x : ℝ => x)} := by
      rw [ExpPolySubspace, Submodule.span_le]
      rintro g (⟨p, hp, _, ℓ, hℓ, rfl⟩ | ⟨p, hp, hpos, _, _, _⟩)
      · rw [hpairs_eq, Finset.mem_singleton] at hp; subst hp
        rw [hmult0] at hℓ
        have : ℓ = 0 ∨ ℓ = 1 := by omega
        rcases this with rfl | rfl
        · have : realBlockCos 0 0 0 = fun _ => (1 : ℝ) := by funext x; simp [realBlockCos]
          rw [this]; exact Submodule.subset_span (Set.mem_insert _ _)
        · have : realBlockCos 0 0 1 = fun x => x := by funext x; simp [realBlockCos]
          rw [this]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      · rw [hpairs_eq, Finset.mem_singleton] at hp; rw [hp] at hpos; exact absurd hpos (lt_irrefl _)
    have hg_in : g_top ∈ Submodule.span ℝ {(fun _ : ℝ => (1 : ℝ)), (fun x : ℝ => x)} :=
      hspan_lin (hW_eq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [Submodule.mem_span_pair] at hg_in
    obtain ⟨b, a, hab⟩ := hg_in
    have hg_eq : ∀ x, g_top x = a * x + b := fun x => by
      have := congrFun hab x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at this; linarith
    have ha_ne : a ≠ 0 := fun ha0 => hg_nonconst ⟨b, fun x => by rw [hg_eq x, ha0, zero_mul, zero_add]⟩
    -- Q_s = Set.univ (since q_s (shift r ν₀) = q_s ν₀ + a * r ranges over all ℝ)!
    have hQ_univ : Q_s = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro y
      let r : ℝ := (y - q_s ν₀) / a
      have h0r : canonProj hU (shift r ν₀) = s := by change canonT hU r (canonProj hU ν₀) = s; rw [h0, hT_fix r]
      have hqr : q_s (shift r ν₀) = y := by
        rw [hq_eq_expect _ h0r, expect_shift]
        have h1' : expect (fun x => g_top (x + r)) ν₀ = expect g_top ν₀ + a * r := by
          unfold expect; rw [Finsupp.sum, Finsupp.sum]
          have hs : ∑ x ∈ ν₀.1.support, ν₀.1 x = 1 := ν₀.sum_eq
          calc ∑ x ∈ ν₀.1.support, ν₀.1 x * g_top (x + r)
              = ∑ x ∈ ν₀.1.support, ν₀.1 x * (g_top x + a * r) :=
                Finset.sum_congr rfl (fun x _ => by rw [hg_eq (x + r), hg_eq x]; ring)
            _ = (∑ x ∈ ν₀.1.support, ν₀.1 x * g_top x) + (∑ x ∈ ν₀.1.support, ν₀.1 x) * (a * r) := by
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun x _ => by ring)
            _ = (∑ x ∈ ν₀.1.support, ν₀.1 x * g_top x) + a * r := by rw [hs, one_mul]
        rw [h1', ← hq_eq_expect ν₀ h0]; dsimp [r]; field_simp [ha_ne]; ring
      exact hqr ▸ hq_mem _ h0r
    have hall_s : ∀ ν : ProbLaw, canonProj hU ν = s := hcollapse (by rw [hQ_univ]; exact Set.subset_univ _)
    let ι' : ℝ → ℝ := fun z => ι_s (a * z + b)
    have hι'_cont : Continuous ι' := by
      rw [hQ_univ, continuousOn_univ] at hι_cont
      exact hι_cont.comp ((continuous_const.mul continuous_id).add continuous_const)
    have hι'_inj : Function.Injective ι' := by
      intro z₁ z₂ hEq
      have h1' := hι_inj (by rw [hQ_univ]; trivial) (by rw [hQ_univ]; trivial) hEq
      exact mul_left_cancel₀ ha_ne (add_right_cancel h1')
    refine ⟨ι', hι'_cont, continuous_strictMono_or_strictAnti_of_injective hι'_cont hι'_inj, fun ν => ?_⟩
    rw [hU_ι ν (hall_s ν), hq_eq_expect ν (hall_s ν)]
    dsimp [ι']; congr 1
    unfold expect; rw [Finsupp.sum, Finsupp.sum]
    have hs : ∑ x ∈ ν.1.support, ν.1 x = 1 := ν.sum_eq
    calc ∑ x ∈ ν.1.support, ν.1 x * g_top x
        = ∑ x ∈ ν.1.support, ν.1 x * (a * x + b) := Finset.sum_congr rfl (fun x _ => by rw [hg_eq x])
      _ = a * (∑ x ∈ ν.1.support, ν.1 x * id x) + (∑ x ∈ ν.1.support, ν.1 x) * b := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun x _ => by simp only [id]; ring)
      _ = a * (∑ x ∈ ν.1.support, ν.1 x * id x) + b := by rw [hs, one_mul]
  · -- Subcase A-2: mult (0, 0) = 1, so pairs = {(0, 0), (α, 0)} with α ≠ 0 → Family (3) (entropic risk)!
    right
    have hm0_eq1 : mult (0, 0) = 1 := by
      have hge1 := (hvalid (0, 0) h00).2
      have hle2 : mult (0, 0) ≤ 2 := by
        rw [← hsum_mult]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h00
      omega
    have hex_other : ∃ p ∈ pairs, p ≠ (0, 0) := by
      by_contra hno
      push_neg at hno
      have hp_eq : pairs = {(0, 0)} := by
        ext p; simp only [Finset.mem_singleton]
        exact ⟨fun hp => hno p hp, fun h => h ▸ h00⟩
      rw [hp_eq, Finset.sum_singleton, hm0_eq1] at hsum_mult
      omega
    obtain ⟨⟨α, ω⟩, hα_mem, hα_ne_pair⟩ := hex_other
    have hω0 : ω = 0 := hall_w0 (α, ω) hα_mem
    subst hω0
    have hα_ne : α ≠ 0 := fun h => hα_ne_pair (Prod.ext h rfl)
    have hmα_eq1 : mult (α, 0) = 1 := by
      have hge1 := (hvalid (α, 0) hα_mem).2
      have hsub : ({(0, 0), (α, 0)} : Finset (ℝ × ℝ)) ⊆ pairs :=
        Finset.insert_subset h00 (Finset.singleton_subset_iff.mpr hα_mem)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := mult) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hα_ne_pair.symm, hm0_eq1, hsum_mult] at hle
      omega
    have hpairs_eq : pairs = {(0, 0), (α, 0)} := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        by_contra hnot; push_neg at hnot
        have hsub : ({p, (0, 0), (α, 0)} : Finset (ℝ × ℝ)) ⊆ pairs :=
          Finset.insert_subset hp (Finset.insert_subset h00 (Finset.singleton_subset_iff.mpr hα_mem))
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := mult) hsub (fun _ _ _ => Nat.zero_le _)
        have hnot_in : p ∉ ({(0, 0), (α, 0)} : Finset (ℝ × ℝ)) := by simp [hnot.1, hnot.2]
        rw [Finset.sum_insert hnot_in, Finset.sum_pair hα_ne_pair.symm, hm0_eq1, hmα_eq1, hsum_mult] at hle
        have := (hvalid p hp).2; omega
      · rintro (rfl | rfl) <;> assumption
    have hspan_exp : ExpPolySubspace pairs mult ≤
        Submodule.span ℝ {(fun _ : ℝ => (1 : ℝ)), (fun x : ℝ => Real.exp (α * x))} := by
      rw [ExpPolySubspace, Submodule.span_le]
      rintro g (⟨p, hp, _, ℓ, hℓ, rfl⟩ | ⟨p, hp, hpos, _, _, _⟩)
      · rw [hpairs_eq, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · rw [hm0_eq1] at hℓ; have : ℓ = 0 := by omega
          subst this
          have : realBlockCos 0 0 0 = fun _ => (1 : ℝ) := by funext x; simp [realBlockCos]
          rw [this]; exact Submodule.subset_span (Set.mem_insert _ _)
        · rw [hmα_eq1] at hℓ; have : ℓ = 0 := by omega
          subst this
          have : realBlockCos α 0 0 = fun x => Real.exp (α * x) := by funext x; simp [realBlockCos]
          rw [this]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      · have := hall_w0 p hp; linarith
    have hg_W : g_top ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [hW_eq] at hg_W
    have hg_in := hspan_exp hg_W
    rw [Submodule.mem_span_pair] at hg_in
    obtain ⟨b, a, hab⟩ := hg_in
    have hg_eq : ∀ x, g_top x = a * Real.exp (α * x) + b := fun x => by
      have := congrFun hab x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at this; linarith
    have ha_ne : a ≠ 0 := fun ha0 => hg_nonconst ⟨b, fun x => by rw [hg_eq x, ha0, zero_mul, zero_add]⟩
    -- Q_s ⊇ {a * t + b | 0 < t} = convexHull (range g_top)!
    have hexp_pos : 0 < expect (fun x => Real.exp (α * x)) ν₀ := by
      unfold expect; rw [Finsupp.sum]
      obtain ⟨x₀, hx₀⟩ := supp_nonempty ν₀
      have hle : ν₀.1 x₀ * Real.exp (α * x₀) ≤ ∑ x ∈ ν₀.1.support, ν₀.1 x * Real.exp (α * x) :=
        Finset.single_le_sum (fun x _ => mul_nonneg (ν₀.nonneg x) (Real.exp_pos _).le) hx₀
      exact lt_of_lt_of_le (mul_pos ((mem_supp_iff ν₀ x₀).mp hx₀) (Real.exp_pos _)) hle
    have hray_sub : {y : ℝ | ∃ t : ℝ, 0 < t ∧ y = a * t + b} ⊆ Q_s := by
      rintro y ⟨t, ht, rfl⟩
      let r : ℝ := (1 / α) * Real.log (t / expect (fun x => Real.exp (α * x)) ν₀)
      have h0r : canonProj hU (shift r ν₀) = s := by change canonT hU r (canonProj hU ν₀) = s; rw [h0, hT_fix r]
      have hqr : q_s (shift r ν₀) = a * t + b := by
        rw [hq_eq_expect _ h0r, expect_shift]
        unfold expect; rw [Finsupp.sum]
        have hs : ∑ x ∈ ν₀.1.support, ν₀.1 x = 1 := ν₀.sum_eq
        have hexp_r : Real.exp (α * r) = t / expect (fun x => Real.exp (α * x)) ν₀ := by
          have h1' : α * r = Real.log (t / expect (fun x => Real.exp (α * x)) ν₀) := by
            dsimp [r]; field_simp [hα_ne]
          rw [h1', Real.exp_log (div_pos ht hexp_pos)]
        calc ∑ x ∈ ν₀.1.support, ν₀.1 x * g_top (x + r)
            = a * Real.exp (α * r) * (∑ x ∈ ν₀.1.support, ν₀.1 x * Real.exp (α * x)) +
              (∑ x ∈ ν₀.1.support, ν₀.1 x) * b := by
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [hg_eq (x + r), mul_add α x r, Real.exp_add]; ring
          _ = a * (t / expect (fun x => Real.exp (α * x)) ν₀) * expect (fun x => Real.exp (α * x)) ν₀ + b := by
              rw [hexp_r, hs, one_mul]; rfl
          _ = a * t + b := by field_simp [hexp_pos.ne']
      exact hqr ▸ hq_mem _ h0r
    have hconv_sub : convexHull ℝ (Set.range g_top) ⊆ Q_s := by
      refine convexHull_min ?_ hQ_conv
      rintro _ ⟨x, rfl⟩
      exact hray_sub ⟨Real.exp (α * x), Real.exp_pos _, hg_eq x⟩
    have hall_s : ∀ ν : ProbLaw, canonProj hU ν = s := hcollapse hconv_sub
    let ι' : ℝ → ℝ := fun z => ι_s (a * Real.exp (α * z) + b)
    have hι'_cont : Continuous ι' := by
      refine hι_cont.comp_continuous ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add continuous_const) ?_
      intro z; exact hray_sub ⟨Real.exp (α * z), Real.exp_pos _, rfl⟩
    have hι'_inj : Function.Injective ι' := by
      intro z₁ z₂ hEq
      have h1' := hι_inj (hray_sub ⟨Real.exp (α * z₁), Real.exp_pos _, rfl⟩)
        (hray_sub ⟨Real.exp (α * z₂), Real.exp_pos _, rfl⟩) hEq
      have h2' : Real.exp (α * z₁) = Real.exp (α * z₂) := mul_left_cancel₀ ha_ne (add_right_cancel h1')
      exact mul_left_cancel₀ hα_ne (Real.exp_injective h2')
    refine ⟨α, hα_ne, ι', hι'_cont, continuous_strictMono_or_strictAnti_of_injective hι'_cont hι'_inj, fun ν => ?_⟩
    rw [hU_ι ν (hall_s ν), hq_eq_expect ν (hall_s ν)]
    have hpos_ν : 0 < expect (fun x => Real.exp (α * x)) ν := by
      unfold expect; rw [Finsupp.sum]
      obtain ⟨x₀, hx₀⟩ := supp_nonempty ν
      have hle : ν.1 x₀ * Real.exp (α * x₀) ≤ ∑ x ∈ ν.1.support, ν.1 x * Real.exp (α * x) :=
        Finset.single_le_sum (fun x _ => mul_nonneg (ν.nonneg x) (Real.exp_pos _).le) hx₀
      exact lt_of_lt_of_le (mul_pos ((mem_supp_iff ν x₀).mp hx₀) (Real.exp_pos _)) hle
    dsimp [ι']; congr 1
    have hcancel : α * ((1 / α) * Real.log (expect (fun x => Real.exp (α * x)) ν)) =
        Real.log (expect (fun x => Real.exp (α * x)) ν) := by field_simp [hα_ne]
    rw [hcancel, Real.exp_log hpos_ν]
    unfold expect; rw [Finsupp.sum, Finsupp.sum]
    have hs : ∑ x ∈ ν.1.support, ν.1 x = 1 := ν.sum_eq
    calc ∑ x ∈ ν.1.support, ν.1 x * g_top x
        = a * (∑ x ∈ ν.1.support, ν.1 x * Real.exp (α * x)) + (∑ x ∈ ν.1.support, ν.1 x) * b := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun x _ => by rw [hg_eq x]; ring)
      _ = a * (∑ x ∈ ν.1.support, ν.1 x * Real.exp (α * x)) + b := by rw [hs, one_mul]

-- Case B of Theorem 4: every fiber is 0-dimensional → constant (1), min (4), or max (5)!
private lemma theorem4_caseB_pos {U : ProbLaw → Fin 1 → ℝ}
    (hU : TransInvConvexCongr U) (hO : OpenSimplexContinuous U)
    (h0dim : ∀ ν μ : ProbLaw, canonProj hU ν = canonProj hU μ → U ν = U μ)
    (hh1_mono : StrictMono (fun x : ℝ => U (dirac x) 0))
    (hP_nonneg : ∀ r : ℝ, U (unifLaw (by norm_num : 0 < 2) ![0, r]) 0 = U (dirac r) 0 → 0 ≤ r) :
    ∀ ν : ProbLaw, U ν 0 = U (dirac (suppMax ν)) 0 := by
  letI : SemilatticeSup (CanonS hU) := canonSL hU
  let h1 : ℝ → ℝ := fun x => U (dirac x) 0
  let h2 : ℝ → ℝ → ℝ := fun a b => U (unifLaw (by norm_num : 0 < 2) ![a, b]) 0
  have hh1_cont : Continuous h1 := by
    have heq : h1 = fun x => U (unifLaw (by norm_num : 0 < 1) ![x]) 0 := by
      funext x; dsimp [h1]; congr 2; apply ProbLaw.ext; ext y
      simp [unifLaw, piOpen, piParam, mix, shift_zero, dirac_apply]
    rw [heq]
    exact ((continuous_apply 0).comp (continuous_unifLaw_of_openSimplexContinuous (by norm_num : 0 < 1) hO)).comp
      (continuous_pi (fun i => by have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact continuous_id))
  have hh2_cont : Continuous (fun ab : ℝ × ℝ => h2 ab.1 ab.2) :=
    ((continuous_apply 0).comp (continuous_unifLaw_of_openSimplexContinuous (by norm_num : 0 < 2) hO)).comp
      (continuous_pi (fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
  -- Support invariance of U: supp ν = supp μ → U ν = U μ!
  have hsupp_eq : ∀ ν μ : ProbLaw, supp ν = supp μ → U ν = U μ := by
    intro ν μ hsupp
    apply h0dim ν μ
    have h1' : suppNF ν = suppNF μ := Subtype.ext hsupp
    have h2' := congrArg (canonBase hU).γ h1'
    rwa [canonBase_γ_suppNF, canonBase_γ_suppNF] at h2'
  have hh2_diag : ∀ x : ℝ, h2 x x = h1 x := fun x => by
    have hs : supp (unifLaw (by norm_num : 0 < 2) ![x, x]) = supp (dirac x) := by
      rw [supp_unifLaw, supp_dirac]; ext y; simp [Fin.exists_fin_two, eq_comm]
    exact congrFun (hsupp_eq _ _ hs) 0
  have hh2_shift : ∀ a b r : ℝ, h2 a b = h1 (a + r) → h2 0 (b - a) = h1 r := by
    intro a b r hEq
    have hvec : U (unifLaw (by norm_num : 0 < 2) ![a, b]) = U (dirac (a + r)) := by
      funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq
    have hsh := hU.1 _ _ (-a) hvec
    have hs1 : supp (shift (-a) (unifLaw (by norm_num : 0 < 2) ![a, b])) =
        supp (unifLaw (by norm_num : 0 < 2) ![0, b - a]) := by
      rw [supp_shift, supp_unifLaw, supp_unifLaw]
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ⟨_, (rfl | rfl), rfl⟩
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
      · rintro (rfl | rfl)
        · exact ⟨a, Or.inl rfl, by ring⟩
        · exact ⟨b, Or.inr rfl, by ring⟩
    have hs2 : shift (-a) (dirac (a + r)) = dirac r := by rw [shift_dirac]; congr 1; ring
    have h1' := hsupp_eq _ _ hs1
    rw [hs2] at hsh
    exact congrFun (h1'.symm.trans hsh) 0
  -- Note: U (unifLaw ![a, b]) = U (dirac z) ↔ canonProj (dirac a) ⊔ canonProj (dirac b) = canonProj (dirac z)!
  have hproj_unif2 : ∀ a b : ℝ,
      canonProj hU (unifLaw (by norm_num : 0 < 2) ![a, b]) =
      canonProj hU (dirac a) ⊔ canonProj hU (dirac b) := by
    intro a b
    have hs : supp (unifLaw (by norm_num : 0 < 2) ![a, b]) =
        supp (mix2 (1 / 2) (by norm_num) (by norm_num) (dirac a) (dirac b)) := by
      rw [supp_unifLaw, supp_mix2 (by norm_num) (by norm_num), supp_dirac, supp_dirac]
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_union, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl) <;> simp)
    have hEq := hsupp_eq _ _ hs
    have hp := (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hEq rfl (relLe_refl _),
      relLe_congr hU hEq.symm rfl (relLe_refl _)⟩
    rw [hp, canonProj_mix2 hU (dirac a) (dirac b) (by norm_num) (by norm_num)]
  have hle_iff_P : ∀ x y : ℝ,
      (canonProj hU (dirac x) ≤ canonProj hU (dirac y)) ↔ h2 0 (y - x) = h1 (y - x) := by
    intro x y
    constructor
    · intro hle
      have hsup : canonProj hU (dirac x) ⊔ canonProj hU (dirac y) = canonProj hU (dirac y) :=
        sup_of_le_right hle
      rw [← hproj_unif2 x y] at hsup
      have hEq : h2 x y = h1 y := congrFun (h0dim _ _ hsup) 0
      exact hh2_shift x y (y - x) (by simpa [add_sub_cancel] using hEq)
    · intro hP
      have hvec : U (unifLaw (by norm_num : 0 < 2) ![0, y - x]) = U (dirac (y - x)) := by
        funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hP
      have hsh := hU.1 _ _ x hvec
      have hs1 : supp (shift x (unifLaw (by norm_num : 0 < 2) ![0, y - x])) =
          supp (unifLaw (by norm_num : 0 < 2) ![x, y]) := by
        rw [supp_shift, supp_unifLaw, supp_unifLaw]
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · rintro ⟨_, (rfl | rfl), rfl⟩ <;> [exact Or.inl (by ring); exact Or.inr (by ring)]
        · rintro (rfl | rfl) <;> [exact ⟨0, Or.inl rfl, by ring⟩; exact ⟨y - x, Or.inr rfl, by ring⟩]
      have hs2 : shift x (dirac (y - x)) = dirac y := by rw [shift_dirac]; congr 1; ring
      have hEq := (hsupp_eq _ _ hs1).symm.trans (hs2 ▸ hsh)
      have hp := (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hEq rfl (relLe_refl _),
        relLe_congr hU hEq.symm rfl (relLe_refl _)⟩
      rw [hproj_unif2] at hp
      exact le_sup_left.trans hp.le
  -- Step B3(1): If a < b and h2 a b = h1 z, then z ≥ b, so h2 a b ≥ h1 b!
  have hstep1 : ∀ a b z : ℝ, a < b → h2 a b = h1 z → h1 b ≤ h2 a b := by
    intro a b z hab hEq
    have hvec : U (unifLaw (by norm_num : 0 < 2) ![a, b]) = U (dirac z) := by
      funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq
    have hp := (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hvec rfl (relLe_refl _),
      relLe_congr hU hvec.symm rfl (relLe_refl _)⟩
    rw [hproj_unif2] at hp
    have hb_le : canonProj hU (dirac b) ≤ canonProj hU (dirac z) := le_sup_right.trans hp.le
    have hzb : 0 ≤ z - b := hP_nonneg (z - b) ((hle_iff_P b z).mp hb_le)
    rw [hEq]; exact hh1_mono.monotone (by linarith)
  -- Step B3(2): h1 b ≤ h2 a b for ALL a < b!
  have hstep2 : ∀ a b : ℝ, a < b → h1 b ≤ h2 a b := by
    intro a b hab
    by_contra hlt
    push_neg at hlt
    -- First show h2 a b ∉ Set.range h1
    have hnot_range : ∀ z : ℝ, h2 a b ≠ h1 z := fun z hz => by linarith [hstep1 a b z hab hz]
    -- Since h1 is continuous and strictly increasing, h2 a b < h1 x for ALL x ∈ ℝ!
    have hlt_all : ∀ x : ℝ, h2 a b < h1 x := by
      intro x
      by_contra hge; push_neg at hge
      rcases le_total x b with hxb | hbx
      · obtain ⟨z, _, hz⟩ := intermediate_value_Icc hxb hh1_cont.continuousOn ⟨hge, hlt.le⟩
        exact hnot_range z hz.symm
      · linarith [hh1_mono.monotone hbx]
    -- Now apply IVT to t ↦ h2 a t on [a, b]: h2 a a = h1 a > h1 (a - 1) > h2 a b!
    have hmid_val : h1 (a - 1) ∈ Set.Icc (h2 a b) (h2 a a) := by
      rw [hh2_diag a]
      exact ⟨(hlt_all (a - 1)).le, (hh1_mono (by linarith : a - 1 < a)).le⟩
    have hcont_t : ContinuousOn (fun t => h2 a t) (Set.Icc a b) :=
      (hh2_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨t, ht, h2t⟩ := intermediate_value_Icc' hab.le hcont_t hmid_val
    have hat : a < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · dsimp only at h2t; rw [hh2_diag] at h2t; exact absurd (hh1_mono.injective h2t) (by linarith)
      · exact hpos
    have hge := hstep1 a t (a - 1) hat h2t
    have hlt' : h1 (a - 1) < h1 t := hh1_mono (by linarith)
    linarith
  -- Step B3(3): h2 a b = h1 b for ALL a < b!
  have hstep3 : ∀ a b : ℝ, a < b → h2 a b = h1 b := by
    intro a b hab
    apply le_antisymm _ (hstep2 a b hab)
    by_contra hgt
    push_neg at hgt
    -- Choose δ > 0 so h1 (b + δ) < h2 a b
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hh1_cont b (h2 a b - h1 b) (by linarith)
    -- For every c ∈ (b, b + δ), h1 b < h1 c < h2 a b, so IVT on t ↦ h2 t b over [a, b] hits h1 c!
    have hIoo_P : ∀ r : ℝ, 0 < r → r < δ → h2 0 r = h1 r := by
      intro r hr0 hrδ
      let c := b + r
      have hc_gt : h1 b < h1 c := hh1_mono (by dsimp [c]; linarith)
      have hc_lt : h1 c < h2 a b := by
        have hd := hball c (by rw [Real.dist_eq]; dsimp [c]; rw [add_sub_cancel_left, abs_of_pos hr0]; exact hrδ)
        rw [Real.dist_eq, abs_lt] at hd; linarith
      have hcont_t : ContinuousOn (fun t => h2 t b) (Set.Icc a b) :=
        (hh2_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
      have hmem : h1 c ∈ Set.Icc (h2 b b) (h2 a b) := by rw [hh2_diag]; exact ⟨hc_gt.le, hc_lt.le⟩
      obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' hab.le hcont_t hmem
      have hvec : U (unifLaw (by norm_num : 0 < 2) ![t₀, b]) = U (dirac c) := by
        funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact ht₀
      have hp := (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hvec rfl (relLe_refl _),
        relLe_congr hU hvec.symm rfl (relLe_refl _)⟩
      rw [hproj_unif2] at hp
      have hbc : canonProj hU (dirac b) ≤ canonProj hU (dirac c) := le_sup_right.trans hp.le
      have hP := (hle_iff_P b c).mp hbc
      simpa [c] using hP
    -- P is closed under addition, so (0, δ) ⊆ P implies [0, ∞) ⊆ P!
    have hP_add : ∀ r₁ r₂ : ℝ, h2 0 r₁ = h1 r₁ → h2 0 r₂ = h1 r₂ → h2 0 (r₁ + r₂) = h1 (r₁ + r₂) := by
      intro r₁ r₂ h1' h2'
      have hle1 : canonProj hU (dirac 0) ≤ canonProj hU (dirac r₁) := (hle_iff_P 0 r₁).mpr (by simpa using h1')
      have hle2 : canonProj hU (dirac r₁) ≤ canonProj hU (dirac (r₁ + r₂)) :=
        (hle_iff_P r₁ (r₁ + r₂)).mpr (by simpa using h2')
      simpa using (hle_iff_P 0 (r₁ + r₂)).mp (hle1.trans hle2)
    have hP_all : ∀ r : ℝ, 0 < r → h2 0 r = h1 r := by
      intro r hr
      let n : ℕ := Nat.floor (r / (δ / 2)) + 1
      have hn_pos : 0 < n := by omega
      have hstep_pos : 0 < r / (n : ℝ) := div_pos hr (by exact_mod_cast hn_pos)
      have hstep_lt : r / (n : ℝ) < δ := by
        have h1' : r / (δ / 2) < (n : ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
        have h2' := (div_lt_iff₀ (by linarith : 0 < δ / 2)).mp h1'
        rw [div_lt_iff₀ (by exact_mod_cast hn_pos : (0 : ℝ) < (n : ℝ))]
        linarith
      have hbase := hIoo_P (r / (n : ℝ)) hstep_pos hstep_lt
      have hmul : ∀ k : ℕ, 1 ≤ k → h2 0 ((k : ℝ) * (r / (n : ℝ))) = h1 ((k : ℝ) * (r / (n : ℝ))) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simpa using hbase
          | succ k' =>
            have hadd_eq : (((k' + 1 + 1 : ℕ) : ℝ) * (r / (n : ℝ))) =
                ((k' + 1 : ℕ) : ℝ) * (r / (n : ℝ)) + r / (n : ℝ) := by push_cast; ring
            rw [hadd_eq]
            exact hP_add _ _ (ih (by omega)) hbase
      have hn_r : ((n : ℝ) * (r / (n : ℝ))) = r := mul_div_cancel₀ r (by exact_mod_cast hn_pos.ne')
      simpa [hn_r] using hmul n hn_pos
    -- Apply hP_all to b - a > 0!
    have hba := hP_all (b - a) (sub_pos.mpr hab)
    have hle := (hle_iff_P a b).mpr hba
    have hsup : canonProj hU (dirac a) ⊔ canonProj hU (dirac b) = canonProj hU (dirac b) := sup_of_le_right hle
    rw [← hproj_unif2 a b] at hsup
    have heq : h2 a b = h1 b := congrFun (h0dim _ _ hsup) 0
    linarith
  -- Conclude: canonProj hU (dirac x) ≤ canonProj hU (dirac y) for ALL x ≤ y, hence canonProj hU ν = canonProj hU (dirac (suppMax ν))!
  have hdirac_mono : ∀ x y : ℝ, x ≤ y → canonProj hU (dirac x) ≤ canonProj hU (dirac y) := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hEq : h2 x y = h1 y := hstep3 x y hlt
      have hvec : U (unifLaw (by norm_num : 0 < 2) ![x, y]) = U (dirac y) := by
        funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq
      have hp := (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hvec rfl (relLe_refl _),
        relLe_congr hU hvec.symm rfl (relLe_refl _)⟩
      rw [hproj_unif2] at hp
      exact le_sup_left.trans hp.le
  intro ν
  have hproj_max : canonProj hU ν = canonProj hU (dirac (suppMax ν)) := by
    rw [canonProj_eq_sup_supp hU ν]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun x hx => hdirac_mono x (suppMax ν) (le_suppMax ν hx))
    · exact Finset.le_sup' (f := fun x => canonProj hU (dirac x)) (suppMax_mem ν)
  exact congrFun (h0dim ν (dirac (suppMax ν)) hproj_max) 0

-- Full Case B of Theorem 4 (handles constant, min, max, and sign flips!)
private lemma theorem4_caseB {U : ProbLaw → Fin 1 → ℝ}
    (hU : TransInvConvexCongr U) (hO : OpenSimplexContinuous U)
    (h0dim : ∀ ν μ : ProbLaw, canonProj hU ν = canonProj hU μ → U ν = U μ) :
    (∃ c : ℝ, ∀ ν : ProbLaw, U ν 0 = c) ∨
    (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
      ∀ ν : ProbLaw, U ν 0 = ι (suppMin ν)) ∨
    (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
      ∀ ν : ProbLaw, U ν 0 = ι (suppMax ν)) := by
  letI : SemilatticeSup (CanonS hU) := canonSL hU
  let h1 : ℝ → ℝ := fun x => U (dirac x) 0
  have hh1_cont : Continuous h1 := by
    have heq : h1 = fun x => U (unifLaw (by norm_num : 0 < 1) ![x]) 0 := by
      funext x; dsimp [h1]; congr 2; apply ProbLaw.ext; ext y
      simp [unifLaw, piOpen, piParam, mix, shift_zero, dirac_apply]
    rw [heq]
    exact ((continuous_apply 0).comp (continuous_unifLaw_of_openSimplexContinuous (by norm_num : 0 < 1) hO)).comp
      (continuous_pi (fun i => by have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact continuous_id))
  -- Step B1: G := {r | h1 r = h1 0} is a closed additive subgroup of ℝ!
  let G : Set ℝ := {r : ℝ | h1 r = h1 0}
  have hG_iff : ∀ x y : ℝ, h1 x = h1 y ↔ x - y ∈ G := by
    intro x y
    constructor
    · intro hEq
      have hvec : U (dirac x) = U (dirac y) := by funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hEq
      have hsh := hU.1 (dirac x) (dirac y) (-y) hvec
      rw [shift_dirac, shift_dirac, add_neg_cancel, ← sub_eq_add_neg] at hsh
      exact congrFun hsh 0
    · intro hmem
      have hvec : U (dirac (x - y)) = U (dirac 0) := by funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hmem
      have hsh := hU.1 (dirac (x - y)) (dirac 0) y hvec
      rw [shift_dirac, shift_dirac, sub_add_cancel, zero_add] at hsh
      exact congrFun hsh 0
  have hG0 : (0 : ℝ) ∈ G := rfl
  have hG_add : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G := by
    intro x hx y hy
    have h1' : h1 (x + y) = h1 y := (hG_iff (x + y) y).mpr (by simpa using hx)
    exact h1'.trans hy
  have hG_neg : ∀ x ∈ G, -x ∈ G := by
    intro x hx
    have h1' : h1 0 = h1 (-x) := (hG_iff 0 (-x)).mpr (by simpa using hx)
    exact h1'.symm
  have hG_closed : IsClosed G := isClosed_eq hh1_cont continuous_const
  rcases closed_additive_subgroup_real G hG0 hG_add hG_neg hG_closed with hG_univ | hG_zero | ⟨c, hc_pos, hG_lat⟩
  · -- G = Set.univ → constant!
    left
    refine ⟨h1 0, fun ν => ?_⟩
    have hall : ∀ x : ℝ, canonProj hU (dirac x) = canonProj hU (dirac 0) := by
      intro x
      have hx : h1 x = h1 0 := Set.eq_univ_iff_forall.mp hG_univ x
      have hvec : U (dirac x) = U (dirac 0) := by funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hx
      exact (canonProj_eq_iff hU _ _).mpr ⟨relLe_congr hU hvec rfl (relLe_refl _),
        relLe_congr hU hvec.symm rfl (relLe_refl _)⟩
    have hp : canonProj hU ν = canonProj hU (dirac 0) := by
      rw [canonProj_eq_sup_supp hU ν]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun x _ => (hall x).le)
      · obtain ⟨x, hx⟩ := supp_nonempty ν
        rw [← hall x]; exact Finset.le_sup' (f := fun y => canonProj hU (dirac y)) hx
    exact congrFun (h0dim ν (dirac 0) hp) 0
  · -- G = {0} → h1 is injective, hence StrictMono or StrictAnti!
    have hh1_inj : Function.Injective h1 := by
      intro x y hEq
      have hmem := (hG_iff x y).mp hEq
      rw [hG_zero, Set.mem_singleton_iff] at hmem
      linarith
    -- Reduction to WLOG StrictMono h1 (by replacing U with -U if StrictAnti)
    have hmono_case : ∀ (V : ProbLaw → Fin 1 → ℝ) (hV : TransInvConvexCongr V)
        (hVO : OpenSimplexContinuous V)
        (hV0 : ∀ ν μ, canonProj hV ν = canonProj hV μ → V ν = V μ)
        (hV1_cont : Continuous (fun x => V (dirac x) 0))
        (hV1_mono : StrictMono (fun x => V (dirac x) 0)),
        (∀ ν, V ν 0 = V (dirac (suppMin ν)) 0) ∨ (∀ ν, V ν 0 = V (dirac (suppMax ν)) 0) := by
      intro V hV hVO hV0 hV1_cont hV1_mono
      letI : SemilatticeSup (CanonS hV) := canonSL hV
      let P : Set ℝ := {r : ℝ | V (unifLaw (by norm_num : 0 < 2) ![0, r]) 0 = V (dirac r) 0}
      -- Check the 4 properties of P!
      have hV_supp : ∀ ν μ : ProbLaw, supp ν = supp μ → V ν = V μ := by
        intro ν μ hs
        apply hV0 ν μ
        have h1' : suppNF ν = suppNF μ := Subtype.ext hs
        have h2' := congrArg (canonBase hV).γ h1'
        rwa [canonBase_γ_suppNF, canonBase_γ_suppNF] at h2'
      have hproj_u2 : ∀ a b : ℝ,
          canonProj hV (unifLaw (by norm_num : 0 < 2) ![a, b]) =
          canonProj hV (dirac a) ⊔ canonProj hV (dirac b) := by
        intro a b
        have hs : supp (unifLaw (by norm_num : 0 < 2) ![a, b]) =
            supp (mix2 (1 / 2) (by norm_num) (by norm_num) (dirac a) (dirac b)) := by
          rw [supp_unifLaw, supp_mix2 (by norm_num) (by norm_num), supp_dirac, supp_dirac]
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_union, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl) <;> simp)
        have hEq := hV_supp _ _ hs
        have hp := (canonProj_eq_iff hV _ _).mpr ⟨relLe_congr hV hEq rfl (relLe_refl _),
          relLe_congr hV hEq.symm rfl (relLe_refl _)⟩
        rw [hp, canonProj_mix2 hV (dirac a) (dirac b) (by norm_num) (by norm_num)]
      have hP_iff_le : ∀ r : ℝ, r ∈ P ↔ canonProj hV (dirac 0) ≤ canonProj hV (dirac r) := by
        intro r
        constructor
        · intro hr
          have hvec : V (unifLaw (by norm_num : 0 < 2) ![0, r]) = V (dirac r) := by
            funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hr
          have hp := (canonProj_eq_iff hV _ _).mpr ⟨relLe_congr hV hvec rfl (relLe_refl _),
            relLe_congr hV hvec.symm rfl (relLe_refl _)⟩
          rw [hproj_u2] at hp; exact le_sup_left.trans hp.le
        · intro hle
          have hsup : canonProj hV (dirac 0) ⊔ canonProj hV (dirac r) = canonProj hV (dirac r) :=
            sup_of_le_right hle
          rw [← hproj_u2] at hsup
          exact congrFun (hV0 _ _ hsup) 0
      have hP_closed : IsClosed P := by
        refine isClosed_eq ?_ hV1_cont
        exact ((continuous_apply 0).comp (continuous_unifLaw_of_openSimplexContinuous (by norm_num : 0 < 2) hVO)).comp
          (continuous_pi (fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]))
      have hP_add : ∀ r₁ ∈ P, ∀ r₂ ∈ P, r₁ + r₂ ∈ P := by
        intro r₁ hr₁ r₂ hr₂
        rw [hP_iff_le] at hr₁ hr₂ ⊢
        have h2' : canonProj hV (dirac r₁) ≤ canonProj hV (dirac (r₁ + r₂)) := by
          have hsh := (canonBase hV).T_mono r₁ hr₂
          change canonProj hV (shift r₁ (dirac 0)) ≤ canonProj hV (shift r₁ (dirac r₂)) at hsh
          rw [shift_dirac, shift_dirac, zero_add, add_comm] at hsh
          exact hsh
        exact hr₁.trans h2'
      have hP_anti : ∀ r : ℝ, r ∈ P → -r ∈ P → r = 0 := by
        intro r hr hnr
        rw [hP_iff_le] at hr hnr
        have h2' : canonProj hV (dirac r) ≤ canonProj hV (dirac 0) := by
          have hsh := (canonBase hV).T_mono r hnr
          change canonProj hV (shift r (dirac 0)) ≤ canonProj hV (shift r (dirac (-r))) at hsh
          rw [shift_dirac, shift_dirac, zero_add, neg_add_cancel] at hsh
          exact hsh
        have heq := le_antisymm h2' hr
        exact hV1_mono.injective (congrFun (hV0 _ _ heq) 0)
      have hP_nat : ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ P, (k : ℝ) * r ∈ P := by
        intro k hk r hr
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simpa using hr
          | succ k' =>
            have : ((k' + 1 + 1 : ℕ) : ℝ) * r = ((k' + 1 : ℕ) : ℝ) * r + r := by push_cast; ring
            rw [this]; exact hP_add _ (ih (by omega)) _ hr
      -- Either P ⊆ [0, ∞) or P ⊆ (-∞, 0] via Lemma 6.1!
      have hP_sign : (∀ r ∈ P, 0 ≤ r) ∨ (∀ r ∈ P, r ≤ 0) := by
        by_contra hboth
        push_neg at hboth
        obtain ⟨⟨r_neg, hrnP, hrn_lt⟩, ⟨r_pos, hrpP, hrp_gt⟩⟩ := hboth
        let a := r_pos
        let b := -r_neg
        have ha : 0 < a := hrp_gt
        have hb : 0 < b := by dsimp [b]; linarith
        by_cases hrat : ∃ q : ℚ, a / b = q
        · obtain ⟨q, hq⟩ := hrat
          have hq_pos : 0 < q := by
            have : (0 : ℝ) < (q : ℝ) := by rw [← hq]; exact div_pos ha hb
            exact_mod_cast this
          have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
          let pN : ℕ := q.num.toNat
          let qN : ℕ := q.den
          have hpN_pos : 1 ≤ pN := by omega
          have hqN_pos : 1 ≤ qN := q.pos
          have heq_ab : (qN : ℝ) * a = (pN : ℝ) * b := by
            have hq_eq : (q : ℝ) = (pN : ℝ) / (qN : ℝ) := by
              rw [Rat.cast_def]
              have : (q.num : ℝ) = (pN : ℝ) := by
                have h1 : (pN : ℤ) = q.num := Int.toNat_of_nonneg (by omega)
                exact_mod_cast h1.symm
              rw [this]
            rw [hq_eq] at hq
            have hqN_r : (qN : ℝ) ≠ 0 := by exact_mod_cast (by omega : qN ≠ 0)
            rw [div_eq_div_iff hb.ne' hqN_r] at hq
            linarith
          have hmem1 : (qN : ℝ) * a ∈ P := hP_nat qN hqN_pos a hrpP
          have hmem2 : -((qN : ℝ) * a) ∈ P := by
            have : -((qN : ℝ) * a) = (pN : ℝ) * r_neg := by dsimp [b] at heq_ab; linarith
            rw [this]; exact hP_nat pN hpN_pos r_neg hrnP
          have h0 := hP_anti _ hmem1 hmem2
          have hpos : 0 < (qN : ℝ) * a := mul_pos (by exact_mod_cast hqN_pos) ha
          linarith
        · push_neg at hrat
          have hdense := dense_pos_comb_incommensurable ha hb hrat
          have hsub : {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m : ℝ) * a - (n : ℝ) * b} ⊆ P := by
            rintro _ ⟨m, n, hm, hn, rfl⟩
            have h1' : (m : ℝ) * a ∈ P := hP_nat m hm a hrpP
            have h2' : (n : ℝ) * r_neg ∈ P := hP_nat n hn r_neg hrnP
            have heq : (m : ℝ) * a - (n : ℝ) * b = (m : ℝ) * a + (n : ℝ) * r_neg := by dsimp [b]; ring
            rw [heq]; exact hP_add _ h1' _ h2'
          have hP_univ : P = Set.univ := by
            rw [← hP_closed.closure_eq, Set.eq_univ_iff_forall]
            intro x
            exact closure_mono hsub (hdense x)
          have h1P : (1 : ℝ) ∈ P := by rw [hP_univ]; trivial
          have hm1P : (-1 : ℝ) ∈ P := by rw [hP_univ]; trivial
          exact one_ne_zero (hP_anti 1 h1P hm1P)
      rcases hP_sign with hpos | hneg
      · right; exact theorem4_caseB_pos hV hVO hV0 hV1_mono hpos
      · left
        -- Reflect via negPush ν (pushforward by x ↦ -x) and negate V!
        let negLin : SignedMeas →ₗ[ℝ] SignedMeas := Finsupp.lmapDomain ℝ ℝ (fun x : ℝ => -x)
        let negPush : ProbLaw → ProbLaw := fun ν =>
          ⟨negLin ν.1,
           ⟨fun y => by
              have hinj : Function.Injective (fun x : ℝ => -x) := neg_injective
              have hy : y = -(-y) := (neg_neg y).symm
              change 0 ≤ Finsupp.mapDomain (fun x : ℝ => -x) ν.1 y
              rw [hy, Finsupp.mapDomain_apply hinj]; exact ν.nonneg (-y),
            by
              rw [aug_apply]; change (Finsupp.mapDomain (fun x : ℝ => -x) ν.1).sum (fun _ p => p) = 1
              rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
              exact ν.sum_eq⟩⟩
        have hneg_inv : ∀ ν : ProbLaw, negPush (negPush ν) = ν := by
          intro ν; apply ProbLaw.ext; change Finsupp.mapDomain (fun x => -x) (Finsupp.mapDomain (fun x => -x) ν.1) = ν.1
          rw [← Finsupp.mapDomain_comp]
          have : ((fun x : ℝ => -x) ∘ (fun x : ℝ => -x)) = id := funext neg_neg
          rw [this, Finsupp.mapDomain_id]
        have hneg_shift : ∀ r ν, negPush (shift r ν) = shift (-r) (negPush ν) := by
          intro r ν; apply ProbLaw.ext
          change Finsupp.mapDomain (fun x => -x) (Finsupp.mapDomain (fun x => x + r) ν.1) =
            Finsupp.mapDomain (fun x => x + (-r)) (Finsupp.mapDomain (fun x => -x) ν.1)
          rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
          congr 1; funext x; dsimp; ring
        have hneg_mix2 : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ν μ : ProbLaw),
            negPush (mix2 t ht0 ht1 ν μ) = mix2 t ht0 ht1 (negPush ν) (negPush μ) := by
          intro t ht0 ht1 ν μ; apply ProbLaw.ext
          change negLin ((1 - t) • ν.1 + t • μ.1) = (1 - t) • negLin ν.1 + t • negLin μ.1
          rw [map_add, map_smul, map_smul]
        have hneg_dirac : ∀ x : ℝ, negPush (dirac x) = dirac (-x) := by
          intro x; apply ProbLaw.ext; exact Finsupp.mapDomain_single
        have hneg_supp : ∀ ν : ProbLaw, supp (negPush ν) = (supp ν).image (fun x => -x) := by
          intro ν; ext y
          simp only [mem_supp_iff, Finset.mem_image]
          have hval : (negPush ν).1 y = ν.1 (-y) := by
            have hinj : Function.Injective (fun x : ℝ => -x) := neg_injective
            conv_lhs => rw [show y = -(-y) from (neg_neg y).symm]
            exact Finsupp.mapDomain_apply hinj ν.1 (-y)
          rw [hval]
          exact ⟨fun h => ⟨-y, h, neg_neg y⟩, fun ⟨x, hx, hxy⟩ => by rw [← hxy, neg_neg]; exact hx⟩
        let Vt : ProbLaw → Fin 1 → ℝ := fun ν j => -V (negPush ν) j
        have hVt : TransInvConvexCongr Vt := by
          constructor
          · intro ν μ r hEq
            have h1' : V (negPush ν) = V (negPush μ) := by
              funext j; have := congrFun hEq j; dsimp [Vt] at this; linarith
            have h2' := hV.1 (negPush ν) (negPush μ) (-r) h1'
            funext j; dsimp [Vt]; rw [hneg_shift, hneg_shift, h2']
          · intro ν μ ζ t ht0 ht1 hEq
            have h1' : V (negPush ν) = V (negPush μ) := by
              funext j; have := congrFun hEq j; dsimp [Vt] at this; linarith
            have h2' := hV.2 (negPush ν) (negPush μ) (negPush ζ) t ht0 ht1 h1'
            funext j; dsimp [Vt]; rw [hneg_mix2, hneg_mix2, h2']
        have hVtO : OpenSimplexContinuous Vt := by
          intro k
          have heq : (fun px : openSimplex k × (Fin k → ℝ) => Vt (piOpen k px)) =
              (fun v : Fin 1 → ℝ => -v) ∘ (fun px : openSimplex k × (Fin k → ℝ) => V (piOpen k px)) ∘
                (fun px : openSimplex k × (Fin k → ℝ) => (px.1, fun i => -(px.2 i))) := by
            funext px; funext j; simp only [Function.comp_apply, Pi.neg_apply, Vt]
            congr 2; apply ProbLaw.ext; ext y
            have hval : (negPush (piOpen k px)).1 y = (piOpen k px).1 (-y) := by
              have hinj : Function.Injective (fun x : ℝ => -x) := neg_injective
              conv_lhs => rw [show y = -(-y) from (neg_neg y).symm]
              exact Finsupp.mapDomain_apply hinj _ (-y)
            rw [hval]
            simp only [piOpen, piParam, mix, Finsupp.finset_sum_apply, Finsupp.smul_apply,
              smul_eq_mul, dirac_apply, shift_zero]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases h : px.2 i = -y
            · simp [h]
            · simp [h, show -px.2 i ≠ y from fun he => h (by linarith)]
          rw [heq]
          exact continuous_neg.comp ((hVO k).comp (continuous_fst.prodMk (continuous_pi (fun i =>
            continuous_neg.comp ((continuous_apply i).comp continuous_snd)))))
        have hVt0 : ∀ ν μ : ProbLaw, canonProj hVt ν = canonProj hVt μ → Vt ν = Vt μ := by
          intro ν μ hp
          have hrel_iff : ∀ a b : ProbLaw, relLe Vt a b ↔ relLe V (negPush a) (negPush b) := by
            intro a b; constructor
            · rintro ⟨ζ, t, ht0, ht1, hEq⟩
              refine ⟨negPush ζ, t, ht0, ht1, ?_⟩
              funext j; have := congrFun hEq j; dsimp [Vt] at this; rw [hneg_mix2] at this; linarith
            · rintro ⟨ζ, t, ht0, ht1, hEq⟩
              refine ⟨negPush ζ, t, ht0, ht1, ?_⟩
              funext j; dsimp [Vt]; rw [hneg_mix2, hneg_inv, hEq]
          obtain ⟨h1', h2'⟩ := (canonProj_eq_iff hVt ν μ).mp hp
          have hpV : canonProj hV (negPush ν) = canonProj hV (negPush μ) :=
            (canonProj_eq_iff hV _ _).mpr ⟨(hrel_iff ν μ).mp h1', (hrel_iff μ ν).mp h2'⟩
          funext j; dsimp [Vt]; rw [hV0 _ _ hpV]
        have hVt1_mono : StrictMono (fun x : ℝ => Vt (dirac x) 0) := by
          intro x y hxy
          dsimp [Vt]; rw [hneg_dirac, hneg_dirac]
          linarith [hV1_mono (neg_lt_neg hxy)]
        have hPt_nonneg : ∀ r : ℝ, Vt (unifLaw (by norm_num : 0 < 2) ![0, r]) 0 = Vt (dirac r) 0 → 0 ≤ r := by
          intro r hr
          dsimp [Vt] at hr
          have hr' : V (negPush (unifLaw (by norm_num : 0 < 2) ![0, r])) 0 = V (dirac (-r)) 0 := by
            rw [hneg_dirac] at hr; linarith
          have hs : supp (negPush (unifLaw (by norm_num : 0 < 2) ![0, r])) =
              supp (unifLaw (by norm_num : 0 < 2) ![0, -r]) := by
            rw [hneg_supp, supp_unifLaw, supp_unifLaw]
            ext y; simp [Fin.exists_fin_two, eq_comm]
          rw [congrFun (hV_supp _ _ hs) 0] at hr'
          linarith [hneg (-r) hr']
        have hres := theorem4_caseB_pos hVt hVtO hVt0 hVt1_mono hPt_nonneg
        intro ν
        have hmax_neg : suppMax (negPush ν) = -suppMin ν := by
          apply le_antisymm
          · have hmem := suppMax_mem (negPush ν)
            rw [hneg_supp, Finset.mem_image] at hmem
            obtain ⟨x, hx, hxe⟩ := hmem
            linarith [suppMin_le ν hx]
          · exact le_suppMax (negPush ν) (by rw [hneg_supp]; exact Finset.mem_image.mpr ⟨suppMin ν, suppMin_mem ν, rfl⟩)
        have h1' := hres (negPush ν)
        dsimp [Vt] at h1'
        rw [hneg_inv, hmax_neg, hneg_dirac, neg_neg] at h1'
        linarith
    rcases continuous_strictMono_or_strictAnti_of_injective hh1_cont hh1_inj with hinc | hdec
    · rcases hmono_case U hU hO h0dim hh1_cont hinc with hmin | hmax
      · exact Or.inr (Or.inl ⟨h1, hh1_cont, Or.inl hinc, hmin⟩)
      · exact Or.inr (Or.inr ⟨h1, hh1_cont, Or.inl hinc, hmax⟩)
    · -- Flip U ↦ -U
      let Uneg : ProbLaw → Fin 1 → ℝ := fun ν j => -U ν j
      have hUneg : TransInvConvexCongr Uneg :=
        ⟨fun ν μ r hEq => by
          have h1' : U ν = U μ := by funext j; have := congrFun hEq j; dsimp [Uneg] at this; linarith
          funext j; dsimp [Uneg]; rw [hU.1 ν μ r h1'],
         fun ν μ ζ t ht0 ht1 hEq => by
          have h1' : U ν = U μ := by funext j; have := congrFun hEq j; dsimp [Uneg] at this; linarith
          funext j; dsimp [Uneg]; rw [hU.2 ν μ ζ t ht0 ht1 h1']⟩
      have hUnegO : OpenSimplexContinuous Uneg := fun k => continuous_neg.comp (hO k)
      have hUneg0 : ∀ ν μ, canonProj hUneg ν = canonProj hUneg μ → Uneg ν = Uneg μ := by
        intro ν μ hp
        have hrel_iff : ∀ a b, relLe Uneg a b ↔ relLe U a b := by
          intro a b; constructor
          · rintro ⟨ζ, t, ht0, ht1, hEq⟩
            refine ⟨ζ, t, ht0, ht1, ?_⟩
            funext j; have := congrFun hEq j; dsimp [Uneg] at this; linarith
          · rintro ⟨ζ, t, ht0, ht1, hEq⟩
            refine ⟨ζ, t, ht0, ht1, ?_⟩
            funext j; dsimp [Uneg]; rw [hEq]
        obtain ⟨h1', h2'⟩ := (canonProj_eq_iff hUneg ν μ).mp hp
        have hpU := (canonProj_eq_iff hU ν μ).mpr ⟨(hrel_iff ν μ).mp h1', (hrel_iff μ ν).mp h2'⟩
        funext j; dsimp [Uneg]; rw [h0dim ν μ hpU]
      have hinc' : StrictMono (fun x => Uneg (dirac x) 0) := fun x y hxy => by
        dsimp [Uneg]; linarith [hdec hxy]
      rcases hmono_case Uneg hUneg hUnegO hUneg0 hh1_cont.neg hinc' with hmin | hmax
      · exact Or.inr (Or.inl ⟨h1, hh1_cont, Or.inr hdec, fun ν => by have := hmin ν; dsimp [Uneg] at this; linarith⟩)
      · exact Or.inr (Or.inr ⟨h1, hh1_cont, Or.inr hdec, fun ν => by have := hmax ν; dsimp [Uneg] at this; linarith⟩)
  · -- G = c ℤ (c > 0) → impossible by no_continuous_inj_circle!
    exfalso
    refine no_continuous_inj_circle hc_pos hh1_cont ?_ ?_
    · intro x; exact (hG_iff (x + c) x).mpr (by rw [add_sub_cancel_left, hG_lat]; exact ⟨1, by simp⟩)
    · intro x y hEq
      have hmem := (hG_iff x y).mp hEq
      rwa [hG_lat] at hmem

-- Theorem 4: Complete Five-Family Classification of Scalar Open-Simplex-Continuous Bellman-Closed Statistics
theorem theorem4_scalar_open_simplex_dichotomy (U : ProbLaw → Fin 1 → ℝ) :
    (BellmanClosed U ∧ OpenSimplexContinuous U) ↔
      (∃ c : ℝ, ∀ ν : ProbLaw, U ν 0 = c) ∨
      (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι (expect id ν)) ∨
      (∃ (α : ℝ) (_ : α ≠ 0) (ι : ℝ → ℝ), Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι ((1 / α) * Real.log (expect (fun x => Real.exp (α * x)) ν))) ∨
      (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι (suppMin ν)) ∨
      (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι (suppMax ν)) := by
  constructor
  · rintro ⟨hB, hO⟩
    have hU : TransInvConvexCongr U := (bellmanClosed_iff_transInv_convexCongr U).mp hB
    by_cases hA : ∃ (s : CanonS hU) (ν₀ ν₁ : ProbLaw),
        canonProj hU ν₀ = s ∧ canonProj hU ν₁ = s ∧ U ν₀ ≠ U ν₁
    · obtain ⟨s, ν₀, ν₁, h0, h1, hne⟩ := hA
      rcases theorem4_caseA hU hO s ν₀ ν₁ h0 h1 hne with hmean | hent
      · exact Or.inr (Or.inl hmean)
      · exact Or.inr (Or.inr (Or.inl hent))
    · push_neg at hA
      have h0dim : ∀ ν μ : ProbLaw, canonProj hU ν = canonProj hU μ → U ν = U μ :=
        fun ν μ hp => hA (canonProj hU ν) ν μ rfl hp.symm
      rcases theorem4_caseB hU hO h0dim with hconst | hmin | hmax
      · exact Or.inl hconst
      · exact Or.inr (Or.inr (Or.inr (Or.inl hmin)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hmax)))
  · -- Converse (⇐): all five families are Bellman-closed and open-simplex continuous!
    rintro (⟨c, hc⟩ | ⟨ι, hι_cont, hι_mono, hU_eq⟩ | ⟨α, hα, ι, hι_cont, hι_mono, hU_eq⟩ |
            ⟨ι, hι_cont, hι_mono, hU_eq⟩ | ⟨ι, hι_cont, hι_mono, hU_eq⟩)
    · -- (1) Constant
      have hU : U = fun _ _ => c := by
        funext ν j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hc ν
      rw [hU]
      exact ⟨(bellmanClosed_iff_transInv_convexCongr _).mpr ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩,
        fun _ => continuous_const⟩
    · -- (2) Mean
      have hι_inj : Function.Injective ι := hι_mono.elim StrictMono.injective StrictAnti.injective
      constructor
      · rw [bellmanClosed_iff_transInv_convexCongr]
        constructor
        · intro ν μ r hEq
          have h1 : expect id ν = expect id μ := hι_inj (by
            have := congrFun hEq 0; rwa [hU_eq ν, hU_eq μ] at this)
          funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, expect_shift, expect_shift]
          have hadd : ∀ ζ : ProbLaw, expect (fun x => id (x + r)) ζ = expect id ζ + r := by
            intro ζ; unfold expect; rw [Finsupp.sum, Finsupp.sum]
            have hs : ∑ x ∈ ζ.1.support, ζ.1 x = 1 := ζ.sum_eq
            calc ∑ x ∈ ζ.1.support, ζ.1 x * (x + r)
                = (∑ x ∈ ζ.1.support, ζ.1 x * x) + (∑ x ∈ ζ.1.support, ζ.1 x) * r := by
                  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl (fun x _ => by ring)
              _ = (∑ x ∈ ζ.1.support, ζ.1 x * id x) + r := by rw [hs, one_mul]; rfl
          rw [hadd ν, hadd μ, h1]
        · intro ν μ ζ t ht0 ht1 hEq
          have h1 : expect id ν = expect id μ := hι_inj (by
            have := congrFun hEq 0; rwa [hU_eq ν, hU_eq μ] at this)
          funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, expect_mix2, expect_mix2, h1]
      · intro k
        refine continuous_pi (fun j => ?_)
        have hj : j = 0 := Subsingleton.elim j 0; subst hj
        have heq : (fun px : openSimplex k × (Fin k → ℝ) => U (piOpen k px) 0) =
            fun px => ι (∑ i : Fin k, px.1.1 i * px.2 i) := by
          funext px; rw [hU_eq, expect_piOpen]; rfl
        rw [heq]
        exact hι_cont.comp (continuous_finset_sum Finset.univ (fun i _ =>
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_apply i).comp continuous_snd)))
    · -- (3) Entropic risk
      have hι_inj : Function.Injective ι := hι_mono.elim StrictMono.injective StrictAnti.injective
      have hexp_pos : ∀ ν : ProbLaw, 0 < expect (fun x => Real.exp (α * x)) ν := by
        intro ν; unfold expect; rw [Finsupp.sum]
        obtain ⟨x₀, hx₀⟩ := supp_nonempty ν
        have hle : ν.1 x₀ * Real.exp (α * x₀) ≤ ∑ x ∈ ν.1.support, ν.1 x * Real.exp (α * x) :=
          Finset.single_le_sum (fun x _ => mul_nonneg (ν.nonneg x) (Real.exp_pos _).le) hx₀
        exact lt_of_lt_of_le (mul_pos ((mem_supp_iff ν x₀).mp hx₀) (Real.exp_pos _)) hle
      have hexp_eq : ∀ ν μ, U ν = U μ → expect (fun x => Real.exp (α * x)) ν = expect (fun x => Real.exp (α * x)) μ := by
        intro ν μ hEq
        have h0 := congrFun hEq 0
        rw [hU_eq ν, hU_eq μ] at h0
        have h1 := hι_inj h0
        have h2 : Real.log (expect (fun x => Real.exp (α * x)) ν) =
            Real.log (expect (fun x => Real.exp (α * x)) μ) :=
          mul_left_cancel₀ (one_div_ne_zero hα) h1
        exact Real.log_injOn_pos (hexp_pos ν) (hexp_pos μ) h2
      constructor
      · rw [bellmanClosed_iff_transInv_convexCongr]
        constructor
        · intro ν μ r hEq
          have h1 := hexp_eq ν μ hEq
          funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, expect_shift, expect_shift]
          have hmul : ∀ ζ : ProbLaw, expect (fun x => Real.exp (α * (x + r))) ζ =
              Real.exp (α * r) * expect (fun x => Real.exp (α * x)) ζ := by
            intro ζ; unfold expect; rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun x _ => by dsimp only; rw [mul_add, Real.exp_add]; ring)
          rw [hmul ν, hmul μ, h1]
        · intro ν μ ζ t ht0 ht1 hEq
          have h1 := hexp_eq ν μ hEq
          funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, expect_mix2, expect_mix2, h1]
      · intro k
        refine continuous_pi (fun j => ?_)
        have hj : j = 0 := Subsingleton.elim j 0; subst hj
        have heq : (fun px : openSimplex k × (Fin k → ℝ) => U (piOpen k px) 0) =
            fun px => ι ((1 / α) * Real.log (∑ i : Fin k, px.1.1 i * Real.exp (α * px.2 i))) := by
          funext px; rw [hU_eq, expect_piOpen]
        rw [heq]
        refine hι_cont.comp (continuous_const.mul ?_)
        have hsum_cont : Continuous (fun px : openSimplex k × (Fin k → ℝ) =>
            ∑ i : Fin k, px.1.1 i * Real.exp (α * px.2 i)) :=
          continuous_finset_sum Finset.univ (fun i _ =>
            ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
              (Real.continuous_exp.comp (continuous_const.mul ((continuous_apply i).comp continuous_snd))))
        have hsum_ne : ∀ px : openSimplex k × (Fin k → ℝ),
            ∑ i : Fin k, px.1.1 i * Real.exp (α * px.2 i) ≠ 0 := by
          intro px; rw [← expect_piOpen (fun x => Real.exp (α * x)) px]; exact (hexp_pos (piOpen k px)).ne'
        exact continuous_iff_continuousAt.mpr (fun px =>
          ContinuousAt.comp (g := Real.log)
            (f := fun q : openSimplex k × (Fin k → ℝ) => ∑ i : Fin k, q.1.1 i * Real.exp (α * q.2 i))
            (Real.continuousAt_log (hsum_ne px)) hsum_cont.continuousAt)
    · -- (4) Worst-case min
      have hι_inj : Function.Injective ι := hι_mono.elim StrictMono.injective StrictAnti.injective
      constructor
      · rw [bellmanClosed_iff_transInv_convexCongr]
        constructor
        · intro ν μ r hEq
          have h0 := congrFun hEq 0
          rw [hU_eq ν, hU_eq μ] at h0
          have h1 := hι_inj h0
          funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, suppMin_shift, suppMin_shift, h1]
        · intro ν μ ζ t ht0 ht1 hEq
          have h0 := congrFun hEq 0
          rw [hU_eq ν, hU_eq μ] at h0
          have h1 := hι_inj h0
          funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, suppMin_mix2 ht0 ht1, suppMin_mix2 ht0 ht1, h1]
      · intro k
        cases k with
        | zero =>
          have : IsEmpty (openSimplex 0 × (Fin 0 → ℝ)) := ⟨fun px => by have := px.1.2.2; simp at this⟩
          exact continuous_of_discreteTopology
        | succ k' =>
          refine continuous_pi (fun j => ?_)
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          have heq : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => U (piOpen (k' + 1) px) 0) =
              fun px => ι (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) px.2) := by
            funext px; rw [hU_eq, suppMin_piOpen (Nat.succ_pos k')]
          rw [heq]
          refine hι_cont.comp ?_
          have hinf_cont : ∀ (s : Finset (Fin (k' + 1))) (hs : s.Nonempty),
              Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => s.inf' hs px.2) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
            | @insert a s ha ih =>
              intro _
              by_cases hs : s.Nonempty
              · have : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
                    (insert a s).inf' (Finset.insert_nonempty a s) px.2) =
                    fun px => min (px.2 a) (s.inf' hs px.2) := by
                  funext px; exact Finset.inf'_insert hs _
                rw [this]
                exact ((continuous_apply a).comp continuous_snd).min (ih hs)
              · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
                simpa using (continuous_apply a).comp continuous_snd
          exact hinf_cont Finset.univ _
    · -- (5) Best-case max
      have hι_inj : Function.Injective ι := hι_mono.elim StrictMono.injective StrictAnti.injective
      constructor
      · rw [bellmanClosed_iff_transInv_convexCongr]
        constructor
        · intro ν μ r hEq
          have h0 := congrFun hEq 0
          rw [hU_eq ν, hU_eq μ] at h0
          have h1 := hι_inj h0
          funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, suppMax_shift, suppMax_shift, h1]
        · intro ν μ ζ t ht0 ht1 hEq
          have h0 := congrFun hEq 0
          rw [hU_eq ν, hU_eq μ] at h0
          have h1 := hι_inj h0
          funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
          rw [hU_eq, hU_eq, suppMax_mix2 ht0 ht1, suppMax_mix2 ht0 ht1, h1]
      · intro k
        cases k with
        | zero =>
          have : IsEmpty (openSimplex 0 × (Fin 0 → ℝ)) := ⟨fun px => by have := px.1.2.2; simp at this⟩
          exact continuous_of_discreteTopology
        | succ k' =>
          refine continuous_pi (fun j => ?_)
          have hj : j = 0 := Subsingleton.elim j 0; subst hj
          have heq : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => U (piOpen (k' + 1) px) 0) =
              fun px => ι (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) px.2) := by
            funext px; rw [hU_eq, suppMax_piOpen (Nat.succ_pos k')]
          rw [heq]
          refine hι_cont.comp ?_
          have hsup_cont : ∀ (s : Finset (Fin (k' + 1))) (hs : s.Nonempty),
              Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => s.sup' hs px.2) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
            | @insert a s ha ih =>
              intro _
              by_cases hs : s.Nonempty
              · have : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
                    (insert a s).sup' (Finset.insert_nonempty a s) px.2) =
                    fun px => max (px.2 a) (s.sup' hs px.2) := by
                  funext px; exact Finset.sup'_insert hs _
                rw [this]
                exact ((continuous_apply a).comp continuous_snd).max (ih hs)
              · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
                simpa using (continuous_apply a).comp continuous_snd
          exact hsup_cont Finset.univ _

-- ============================================================================
-- Section 7: New Closed-Form Vector Families (m ≥ 2)
-- ============================================================================

-- Example 7.1 (k = 1, m = 2): Bottom-1 atom and its exact probability (Bellman-closed, NOT open-simplex continuous)
def U_bottom1 (ν : ProbLaw) : Fin 2 → ℝ :=
  ![suppMin ν, ν.1 (suppMin ν)]

theorem example7_1_bottom1 :
    BellmanClosed U_bottom1 ∧ ¬ OpenSimplexContinuous U_bottom1 := by
  constructor
  · rw [bellmanClosed_iff_transInv_convexCongr]
    constructor
    · intro ν μ r hEq
      have hmin : suppMin ν = suppMin μ := congrFun hEq 0
      have hw : ν.1 (suppMin ν) = μ.1 (suppMin μ) := congrFun hEq 1
      funext j; fin_cases j
      · change suppMin (shift r ν) = suppMin (shift r μ)
        rw [suppMin_shift, suppMin_shift, hmin]
      · change (shift r ν).1 (suppMin (shift r ν)) = (shift r μ).1 (suppMin (shift r μ))
        rw [suppMin_shift, suppMin_shift, shift, shift, shiftLin_eval_add, shiftLin_eval_add, hw]
    · intro ν μ ζ t ht0 ht1 hEq
      have hmin : suppMin ν = suppMin μ := congrFun hEq 0
      have hw : ν.1 (suppMin ν) = μ.1 (suppMin μ) := congrFun hEq 1
      have hmin_eq : suppMin (mix2 t ht0.le ht1.le ν ζ) = suppMin (mix2 t ht0.le ht1.le μ ζ) := by
        rw [suppMin_mix2 ht0 ht1, suppMin_mix2 ht0 ht1, hmin]
      funext j; fin_cases j
      · exact hmin_eq
      · change (mix2 t ht0.le ht1.le ν ζ).1 (suppMin (mix2 t ht0.le ht1.le ν ζ)) =
          (mix2 t ht0.le ht1.le μ ζ).1 (suppMin (mix2 t ht0.le ht1.le μ ζ))
        rw [hmin_eq, suppMin_mix2 ht0 ht1]
        simp only [mix2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        congr 1; congr 1
        rcases le_total (suppMin μ) (suppMin ζ) with h | h
        · rw [min_eq_left h, ← hmin, hw, hmin]
        · rcases eq_or_lt_of_le h with heq | hlt
          · rw [min_eq_right h, heq, ← hmin, hw, hmin]
          · rw [min_eq_right h]
            have hν0 : ν.1 (suppMin ζ) = 0 := by
              by_contra hne
              have hmem : suppMin ζ ∈ supp ν := Finsupp.mem_support_iff.mpr hne
              linarith [suppMin_le ν hmem]
            have hμ0 : μ.1 (suppMin ζ) = 0 := by
              by_contra hne
              have hmem : suppMin ζ ∈ supp μ := Finsupp.mem_support_iff.mpr hne
              linarith [suppMin_le μ hmem]
            rw [hν0, hμ0]
  · intro hO
    -- Along x_n = (0, 1/(n+1)) with weights (1/2, 1/2), U_bottom1 jumps from 1/2 to 1!
    have hcont := (continuous_apply 1).comp (continuous_unifLaw_of_openSimplexContinuous (by norm_num : 0 < 2) hO)
    let xn : ℕ → (Fin 2 → ℝ) := fun n => ![0, 1 / ((n : ℝ) + 1)]
    have htend : Filter.Tendsto xn Filter.atTop (nhds (![0, 0] : Fin 2 → ℝ)) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · simpa [xn] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := (hcont.tendsto ![0, 0]).comp htend
    have hval_n : ∀ n, U_bottom1 (unifLaw (by norm_num : 0 < 2) (xn n)) 1 = 1 / 2 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hmin : suppMin (unifLaw (by norm_num : 0 < 2) (xn n)) = 0 := by
        rw [suppMin_unifLaw (by norm_num : 0 < 2)]
        have : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (xn n) = min (xn n 0) (xn n 1) := by
          apply le_antisymm
          · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))
          · refine Finset.le_inf' _ _ (fun i _ => ?_); fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]
        rw [this]; dsimp [xn]; exact min_eq_left hpos.le
      change (unifLaw (by norm_num : 0 < 2) (xn n)).1 (suppMin (unifLaw (by norm_num : 0 < 2) (xn n))) = 1 / 2
      rw [hmin]
      simp only [unifLaw, piOpen, piParam, mix, Fin.sum_univ_two, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, shift_zero, xn, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [dirac_apply, dirac_apply, if_pos rfl, if_neg hpos.ne']
      norm_num
    have hval_0 : U_bottom1 (unifLaw (by norm_num : 0 < 2) ![0, 0]) 1 = 1 := by
      have hmin : suppMin (unifLaw (by norm_num : 0 < 2) ![0, 0]) = 0 := by
        rw [suppMin_unifLaw (by norm_num : 0 < 2)]
        apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
          (Finset.le_inf' _ _ (fun i _ => by fin_cases i <;> simp))
      change (unifLaw (by norm_num : 0 < 2) ![0, 0]).1 (suppMin (unifLaw (by norm_num : 0 < 2) ![0, 0])) = 1
      rw [hmin]
      simp only [unifLaw, piOpen, piParam, mix, Fin.sum_univ_two, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, shift_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [dirac_apply, if_pos rfl]
      norm_num
    have hconst : Filter.Tendsto (fun n => U_bottom1 (unifLaw (by norm_num : 0 < 2) (xn n)) 1) Filter.atTop (nhds (1 / 2)) := by
      simp only [hval_n]; exact tendsto_const_nhds
    have hEq := tendsto_nhds_unique hconst hlim
    dsimp only [Function.comp_apply] at hEq
    rw [hval_0] at hEq; norm_num at hEq

-- Example 7.1 (general k ≥ 1, m = 2k): Bottom-k atoms and their exact probabilities
def bottomAtoms (k : ℕ) (ν : ProbLaw) : Finset ℝ :=
  Finset.image (fun j : Fin (min k (supp ν).card) => (supp ν).orderEmbOfFin rfl ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩) Finset.univ

def U_bottomK (k : ℕ) (ν : ProbLaw) : Fin (2 * k) → ℝ := fun idx =>
  let j : ℕ := idx.1 / 2
  let r : ℕ := min k (supp ν).card
  if idx.1 % 2 = 0 then
    if h : j < r then (supp ν).orderEmbOfFin rfl ⟨j, lt_of_lt_of_le h (min_le_right _ _)⟩
    else (supp ν).orderEmbOfFin rfl ⟨r - 1, by
      have hpos : 0 < (supp ν).card := Finset.card_pos.mpr (supp_nonempty ν)
      have hj : j < k := Nat.div_lt_of_lt_mul (by omega)
      omega⟩
  else
    if h : j < r then ν.1 ((supp ν).orderEmbOfFin rfl ⟨j, lt_of_lt_of_le h (min_le_right _ _)⟩)
    else 0

-- Example 7.2 (m = 2): Periodic Arc-Envelope Statistic U_{T, θ} (0 < θ ≤ T / 2)
def modRem (T : ℝ) (z : ℝ) : ℝ :=
  z - T * (Int.floor (z / T) : ℝ)

lemma modRem_nonneg {T : ℝ} (hT : 0 < T) (z : ℝ) : 0 ≤ modRem T z := by
  have := (le_div_iff₀ hT).mp (Int.floor_le (z / T))
  dsimp [modRem]; linarith

lemma modRem_lt {T : ℝ} (hT : 0 < T) (z : ℝ) : modRem T z < T := by
  have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (z / T))
  dsimp [modRem]; linarith

lemma modRem_add_int {T : ℝ} (hT : 0 < T) (z : ℝ) (k : ℤ) :
    modRem T (z + (k : ℝ) * T) = modRem T z := by
  dsimp [modRem]
  have hdiv : (z + (k : ℝ) * T) / T = z / T + (k : ℝ) := by field_simp [hT.ne']
  rw [hdiv, Int.floor_add_intCast]; push_cast; ring

lemma modRem_zero (T : ℝ) : modRem T 0 = 0 := by
  simp [modRem]

lemma modRem_add_neg {T : ℝ} (hT : 0 < T) (z : ℝ) :
    modRem T z = 0 ∨ modRem T z + modRem T (-z) = T := by
  by_cases h0 : modRem T z = 0
  · exact Or.inl h0
  · right
    have hpos : 0 < modRem T z := lt_of_le_of_ne (modRem_nonneg hT z) (Ne.symm h0)
    have hlt : modRem T z < T := modRem_lt hT z
    let k : ℤ := Int.floor (z / T)
    have hz : z = (k : ℝ) * T + modRem T z := by dsimp [modRem, k]; ring
    have hneg_div : (-z) / T = (-(k + 1) : ℤ) + (T - modRem T z) / T := by
      push_cast; field_simp [hT.ne']; linarith
    have hfl : Int.floor ((-z) / T) = -(k + 1) := by
      rw [Int.floor_eq_iff, hneg_div]
      constructor
      · have : 0 ≤ (T - modRem T z) / T := div_nonneg (by linarith) hT.le
        linarith
      · have : (T - modRem T z) / T < 1 := (div_lt_one hT).mpr (by linarith)
        linarith
    dsimp [modRem]
    rw [hfl]; push_cast; linarith

def arcSpanFrom (T : ℝ) (A : Finset ℝ) (hA : A.Nonempty) (x : ℝ) : ℝ :=
  A.sup' hA (fun y => modRem T (y - x))

def arcMinLen (T : ℝ) (A : Finset ℝ) (hA : A.Nonempty) : ℝ :=
  A.inf' hA (fun x => arcSpanFrom T A hA x)

def U_arc (T θ : ℝ) (ν : ProbLaw) : Fin 2 → ℝ :=
  let A := supp ν
  let hA := supp_nonempty ν
  let L := arcMinLen T A hA
  if L < θ then
    let x₀ : ℝ := (Finset.exists_mem_eq_inf' hA (fun x => arcSpanFrom T A hA x)).choose
    let c : ℝ := x₀ + L / 2
    ![(1 - L / θ) * Real.cos (2 * Real.pi * c / T),
      (1 - L / θ) * Real.sin (2 * Real.pi * c / T)]
  else ![0, 0]

-- Example 7.3(1) (m = 2): Diameter-truncated range U_θ (θ > 0)
def U_trunc (θ : ℝ) (ν : ProbLaw) : Fin 2 → ℝ :=
  let L := suppMax ν - suppMin ν
  ![max 0 (θ - L), max 0 (θ - L) * Real.arctan (suppMin ν)]

theorem example7_3_truncated_range {θ : ℝ} (hθ : 0 < θ) :
    BellmanClosed (U_trunc θ) ∧ OpenSimplexContinuous (U_trunc θ) := by
  have _ := hθ
  constructor
  · rw [bellmanClosed_iff_transInv_convexCongr]
    -- Helper: U_trunc θ ν = U_trunc θ μ ↔ (suppMax ν - suppMin ν ≥ θ ∧ suppMax μ - suppMin μ ≥ θ) ∨ (suppMin ν = suppMin μ ∧ suppMax ν = suppMax μ)
    have hiff : ∀ ν μ : ProbLaw, U_trunc θ ν = U_trunc θ μ →
        (θ ≤ suppMax ν - suppMin ν ∧ θ ≤ suppMax μ - suppMin μ) ∨
        (suppMin ν = suppMin μ ∧ suppMax ν = suppMax μ) := by
      intro ν μ hEq
      have h0 := congrFun hEq 0
      have h1 := congrFun hEq 1
      simp only [U_trunc, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      by_cases hν : θ ≤ suppMax ν - suppMin ν
      · left
        have hzero : max 0 (θ - (suppMax ν - suppMin ν)) = 0 := max_eq_left (by linarith)
        rw [hzero] at h0
        have hμ : θ ≤ suppMax μ - suppMin μ := by
          by_contra hlt; push_neg at hlt
          have : 0 < max 0 (θ - (suppMax μ - suppMin μ)) := lt_max_of_lt_right (by linarith)
          linarith
        exact ⟨hν, hμ⟩
      · right
        push_neg at hν
        have hpos : 0 < θ - (suppMax ν - suppMin ν) := by linarith
        have hmax1 : max 0 (θ - (suppMax ν - suppMin ν)) = θ - (suppMax ν - suppMin ν) := max_eq_right hpos.le
        rw [hmax1] at h0 h1
        have hpos2 : 0 < θ - (suppMax μ - suppMin μ) := by
          by_contra hle; push_neg at hle
          rw [max_eq_left hle] at h0; linarith
        have hmax2 : max 0 (θ - (suppMax μ - suppMin μ)) = θ - (suppMax μ - suppMin μ) := max_eq_right hpos2.le
        rw [hmax2] at h0 h1
        rw [← h0] at h1
        have ha : suppMin ν = suppMin μ := Real.arctan_strictMono.injective (mul_left_cancel₀ hpos.ne' h1)
        exact ⟨ha, by linarith⟩
    constructor
    · intro ν μ r hEq
      rcases hiff ν μ hEq with ⟨hν, hμ⟩ | ⟨ha, hb⟩
      · have h1 : suppMax (shift r ν) - suppMin (shift r ν) = suppMax ν - suppMin ν := by
          rw [suppMax_shift, suppMin_shift]; ring
        have h2 : suppMax (shift r μ) - suppMin (shift r μ) = suppMax μ - suppMin μ := by
          rw [suppMax_shift, suppMin_shift]; ring
        funext j; fin_cases j <;> simp [U_trunc, h1, h2, max_eq_left (by linarith : θ - (suppMax ν - suppMin ν) ≤ 0),
          max_eq_left (by linarith : θ - (suppMax μ - suppMin μ) ≤ 0)]
      · funext j; fin_cases j <;> simp [U_trunc, suppMin_shift, suppMax_shift, ha, hb]
    · intro ν μ ζ t ht0 ht1 hEq
      rcases hiff ν μ hEq with ⟨hν, hμ⟩ | ⟨ha, hb⟩
      · have h1 : θ ≤ suppMax (mix2 t ht0.le ht1.le ν ζ) - suppMin (mix2 t ht0.le ht1.le ν ζ) := by
          rw [suppMax_mix2 ht0 ht1, suppMin_mix2 ht0 ht1]
          linarith [le_max_left (suppMax ν) (suppMax ζ), min_le_left (suppMin ν) (suppMin ζ)]
        have h2 : θ ≤ suppMax (mix2 t ht0.le ht1.le μ ζ) - suppMin (mix2 t ht0.le ht1.le μ ζ) := by
          rw [suppMax_mix2 ht0 ht1, suppMin_mix2 ht0 ht1]
          linarith [le_max_left (suppMax μ) (suppMax ζ), min_le_left (suppMin μ) (suppMin ζ)]
        funext j; fin_cases j <;> simp [U_trunc, max_eq_left (sub_nonpos.mpr h1),
          max_eq_left (sub_nonpos.mpr h2)]
      · funext j; fin_cases j <;> simp [U_trunc, suppMin_mix2 ht0 ht1, suppMax_mix2 ht0 ht1, ha, hb]
  · -- OpenSimplexContinuous (U_trunc θ)
    intro k
    cases k with
    | zero =>
      have : IsEmpty (openSimplex 0 × (Fin 0 → ℝ)) := ⟨fun px => by have := px.1.2.2; simp at this⟩
      exact continuous_of_discreteTopology
    | succ k' =>
      have hmin_cont : Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => suppMin (piOpen (k' + 1) px)) := by
        have heq : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => suppMin (piOpen (k' + 1) px)) =
            fun px => Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) px.2 :=
          funext (fun px => suppMin_piOpen (Nat.succ_pos k') px)
        rw [heq]
        have haux : ∀ (s : Finset (Fin (k' + 1))) (hs : s.Nonempty),
            Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => s.inf' hs px.2) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | @insert a s ha ih =>
            intro _; by_cases hs : s.Nonempty
            · have : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
                  (insert a s).inf' (Finset.insert_nonempty a s) px.2) = fun px => min (px.2 a) (s.inf' hs px.2) :=
                funext (fun px => Finset.inf'_insert hs _)
              rw [this]; exact ((continuous_apply a).comp continuous_snd).min (ih hs)
            · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simpa using (continuous_apply a).comp continuous_snd
        exact haux Finset.univ _
      have hmax_cont : Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => suppMax (piOpen (k' + 1) px)) := by
        have heq : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => suppMax (piOpen (k' + 1) px)) =
            fun px => Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) px.2 :=
          funext (fun px => suppMax_piOpen (Nat.succ_pos k') px)
        rw [heq]
        have haux : ∀ (s : Finset (Fin (k' + 1))) (hs : s.Nonempty),
            Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => s.sup' hs px.2) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | @insert a s ha ih =>
            intro _; by_cases hs : s.Nonempty
            · have : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
                  (insert a s).sup' (Finset.insert_nonempty a s) px.2) = fun px => max (px.2 a) (s.sup' hs px.2) :=
                funext (fun px => Finset.sup'_insert hs _)
              rw [this]; exact ((continuous_apply a).comp continuous_snd).max (ih hs)
            · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simpa using (continuous_apply a).comp continuous_snd
        exact haux Finset.univ _
      have hfac_cont : Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
          max 0 (θ - (suppMax (piOpen (k' + 1) px) - suppMin (piOpen (k' + 1) px)))) :=
        continuous_const.max (continuous_const.sub (hmax_cont.sub hmin_cont))
      refine continuous_pi (fun j => ?_)
      fin_cases j
      · simpa [U_trunc] using hfac_cont
      · simpa [U_trunc] using hfac_cont.mul (Real.continuous_arctan.comp hmin_cont)

-- Example 7.3(2) (m = 4): Fiber-dropping hybrid U_hyb (θ > 0) — BellmanClosed, OpenSimplexContinuous,
-- AND explicit non-constant canonical fiber dimension (drops from 2 to 1)!
def U_hyb (θ : ℝ) (ν : ProbLaw) : Fin 4 → ℝ :=
  let L := suppMax ν - suppMin ν
  ![expect id ν,
    max 0 (θ - L),
    max 0 (θ - L) * Real.arctan (suppMin ν),
    max 0 (θ - L) * Real.arctan (expect (fun x => x ^ 2) ν)]

theorem example7_3_hybrid_bellman_and_open_cont {θ : ℝ} (hθ : 0 < θ) :
    BellmanClosed (U_hyb θ) ∧ OpenSimplexContinuous (U_hyb θ) := by
  have hiff : ∀ ν μ : ProbLaw, U_hyb θ ν = U_hyb θ μ →
      expect id ν = expect id μ ∧
      ((θ ≤ suppMax ν - suppMin ν ∧ θ ≤ suppMax μ - suppMin μ) ∨
       (suppMin ν = suppMin μ ∧ suppMax ν = suppMax μ ∧
        expect (fun x => x ^ 2) ν = expect (fun x => x ^ 2) μ)) := by
    intro ν μ hEq
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    have h2 := congrFun hEq 2
    have h3 := congrFun hEq 3
    simp only [U_hyb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h0 h1 h2 h3
    refine ⟨h0, ?_⟩
    by_cases hν : θ ≤ suppMax ν - suppMin ν
    · left
      have hz : max 0 (θ - (suppMax ν - suppMin ν)) = 0 := max_eq_left (by linarith)
      rw [hz] at h1
      have hμ : θ ≤ suppMax μ - suppMin μ := by
        by_contra hlt; push_neg at hlt
        have hpos_μ : (0 : ℝ) < θ - (suppMax μ - suppMin μ) := by linarith
        linarith [lt_of_lt_of_le hpos_μ (le_max_right (0 : ℝ) (θ - (suppMax μ - suppMin μ)))]
      exact ⟨hν, hμ⟩
    · right
      push_neg at hν
      have hpos : 0 < θ - (suppMax ν - suppMin ν) := by linarith
      have hm1 : max 0 (θ - (suppMax ν - suppMin ν)) = θ - (suppMax ν - suppMin ν) := max_eq_right hpos.le
      rw [hm1] at h1 h2 h3
      have hpos2 : 0 < θ - (suppMax μ - suppMin μ) := by
        by_contra hle; push_neg at hle; rw [max_eq_left hle] at h1; linarith
      have hm2 : max 0 (θ - (suppMax μ - suppMin μ)) = θ - (suppMax μ - suppMin μ) := max_eq_right hpos2.le
      rw [hm2] at h1 h2 h3
      rw [← h1] at h2 h3
      have ha : suppMin ν = suppMin μ := Real.arctan_strictMono.injective (mul_left_cancel₀ hpos.ne' h2)
      have hm2_eq : expect (fun x => x ^ 2) ν = expect (fun x => x ^ 2) μ :=
        Real.arctan_strictMono.injective (mul_left_cancel₀ hpos.ne' h3)
      exact ⟨ha, by linarith, hm2_eq⟩
  constructor
  · rw [bellmanClosed_iff_transInv_convexCongr]
    constructor
    · intro ν μ r hEq
      obtain ⟨hm1, hcases⟩ := hiff ν μ hEq
      have hm1_sh : expect id (shift r ν) = expect id (shift r μ) := by
        rw [expect_shift, expect_shift]
        have hadd : ∀ ζ : ProbLaw, expect (fun x => id (x + r)) ζ = expect id ζ + r := by
          intro ζ; unfold expect; rw [Finsupp.sum, Finsupp.sum]
          have hs : ∑ x ∈ ζ.1.support, ζ.1 x = 1 := ζ.sum_eq
          calc ∑ x ∈ ζ.1.support, ζ.1 x * (x + r)
              = (∑ x ∈ ζ.1.support, ζ.1 x * id x) + (∑ x ∈ ζ.1.support, ζ.1 x) * r := by
                rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun x _ => by simp only [id]; ring)
            _ = (∑ x ∈ ζ.1.support, ζ.1 x * id x) + r := by rw [hs, one_mul]
        rw [hadd ν, hadd μ, hm1]
      rcases hcases with ⟨hν, hμ⟩ | ⟨ha, hb, hm2⟩
      · have h1 : suppMax (shift r ν) - suppMin (shift r ν) = suppMax ν - suppMin ν := by
          rw [suppMax_shift, suppMin_shift]; ring
        have h2 : suppMax (shift r μ) - suppMin (shift r μ) = suppMax μ - suppMin μ := by
          rw [suppMax_shift, suppMin_shift]; ring
        funext j; fin_cases j
        · exact hm1_sh
        · simp [U_hyb, h1, h2, max_eq_left (by linarith : θ - (suppMax ν - suppMin ν) ≤ 0),
            max_eq_left (by linarith : θ - (suppMax μ - suppMin μ) ≤ 0)]
        · simp [U_hyb, h1, h2, max_eq_left (by linarith : θ - (suppMax ν - suppMin ν) ≤ 0),
            max_eq_left (by linarith : θ - (suppMax μ - suppMin μ) ≤ 0)]
        · simp [U_hyb, h1, h2, max_eq_left (by linarith : θ - (suppMax ν - suppMin ν) ≤ 0),
            max_eq_left (by linarith : θ - (suppMax μ - suppMin μ) ≤ 0)]
      · have hm2_sh : expect (fun x => x ^ 2) (shift r ν) = expect (fun x => x ^ 2) (shift r μ) := by
          rw [expect_shift, expect_shift]
          have hsq : ∀ ζ : ProbLaw, expect (fun x => (x + r) ^ 2) ζ =
              expect (fun x => x ^ 2) ζ + 2 * r * expect id ζ + r ^ 2 := by
            intro ζ; unfold expect; rw [Finsupp.sum, Finsupp.sum, Finsupp.sum]
            have hs : ∑ x ∈ ζ.1.support, ζ.1 x = 1 := ζ.sum_eq
            calc ∑ x ∈ ζ.1.support, ζ.1 x * (x + r) ^ 2
                = (∑ x ∈ ζ.1.support, ζ.1 x * x ^ 2) + 2 * r * (∑ x ∈ ζ.1.support, ζ.1 x * id x) +
                  (∑ x ∈ ζ.1.support, ζ.1 x) * r ^ 2 := by
                  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl (fun x _ => by simp only [id]; ring)
              _ = (∑ x ∈ ζ.1.support, ζ.1 x * x ^ 2) + 2 * r * (∑ x ∈ ζ.1.support, ζ.1 x * id x) + r ^ 2 := by
                  rw [hs, one_mul]
          rw [hsq ν, hsq μ, hm2, hm1]
        funext j; fin_cases j
        · exact hm1_sh
        · simp [U_hyb, suppMin_shift, suppMax_shift, ha, hb]
        · simp [U_hyb, suppMin_shift, suppMax_shift, ha, hb]
        · simp [U_hyb, suppMin_shift, suppMax_shift, ha, hb, hm2_sh]
    · intro ν μ ζ t ht0 ht1 hEq
      obtain ⟨hm1, hcases⟩ := hiff ν μ hEq
      have hm1_m : expect id (mix2 t ht0.le ht1.le ν ζ) = expect id (mix2 t ht0.le ht1.le μ ζ) := by
        rw [expect_mix2, expect_mix2, hm1]
      rcases hcases with ⟨hν, hμ⟩ | ⟨ha, hb, hm2⟩
      · have h1 : θ ≤ suppMax (mix2 t ht0.le ht1.le ν ζ) - suppMin (mix2 t ht0.le ht1.le ν ζ) := by
          rw [suppMax_mix2 ht0 ht1, suppMin_mix2 ht0 ht1]
          linarith [le_max_left (suppMax ν) (suppMax ζ), min_le_left (suppMin ν) (suppMin ζ)]
        have h2 : θ ≤ suppMax (mix2 t ht0.le ht1.le μ ζ) - suppMin (mix2 t ht0.le ht1.le μ ζ) := by
          rw [suppMax_mix2 ht0 ht1, suppMin_mix2 ht0 ht1]
          linarith [le_max_left (suppMax μ) (suppMax ζ), min_le_left (suppMin μ) (suppMin ζ)]
        funext j; fin_cases j
        · exact hm1_m
        · simp [U_hyb, max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2)]
        · simp [U_hyb, max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2)]
        · simp [U_hyb, max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2)]
      · have hm2_m : expect (fun x => x ^ 2) (mix2 t ht0.le ht1.le ν ζ) =
            expect (fun x => x ^ 2) (mix2 t ht0.le ht1.le μ ζ) := by
          rw [expect_mix2, expect_mix2, hm2]
        funext j; fin_cases j
        · exact hm1_m
        · simp [U_hyb, suppMin_mix2 ht0 ht1, suppMax_mix2 ht0 ht1, ha, hb]
        · simp [U_hyb, suppMin_mix2 ht0 ht1, suppMax_mix2 ht0 ht1, ha, hb]
        · simp [U_hyb, suppMin_mix2 ht0 ht1, suppMax_mix2 ht0 ht1, ha, hb, hm2_m]
  · -- OpenSimplexContinuous (U_hyb θ)
    intro k
    cases k with
    | zero =>
      have : IsEmpty (openSimplex 0 × (Fin 0 → ℝ)) := ⟨fun px => by have := px.1.2.2; simp at this⟩
      exact continuous_of_discreteTopology
    | succ k' =>
      have htrunc := (example7_3_truncated_range hθ).2 (k' + 1)
      have hfac_cont : Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
          max 0 (θ - (suppMax (piOpen (k' + 1) px) - suppMin (piOpen (k' + 1) px)))) :=
        (continuous_apply 0).comp htrunc
      have hm1_cont : Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
          expect id (piOpen (k' + 1) px)) := by
        have heq : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) => expect id (piOpen (k' + 1) px)) =
            fun px => ∑ i : Fin (k' + 1), px.1.1 i * px.2 i := funext (fun px => expect_piOpen id px)
        rw [heq]
        exact continuous_finset_sum Finset.univ (fun i _ =>
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_apply i).comp continuous_snd))
      have hm2_cont : Continuous (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
          expect (fun x => x ^ 2) (piOpen (k' + 1) px)) := by
        have heq : (fun px : openSimplex (k' + 1) × (Fin (k' + 1) → ℝ) =>
              expect (fun x => x ^ 2) (piOpen (k' + 1) px)) =
            fun px => ∑ i : Fin (k' + 1), px.1.1 i * (px.2 i) ^ 2 :=
          funext (fun px => expect_piOpen (fun x => x ^ 2) px)
        rw [heq]
        exact continuous_finset_sum Finset.univ (fun i _ =>
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
            (((continuous_apply i).comp continuous_snd).pow 2))
      refine continuous_pi (fun j => ?_)
      fin_cases j
      · simpa [U_hyb] using hm1_cont
      · simpa [U_hyb] using hfac_cont
      · simpa [U_hyb] using (continuous_apply 1).comp htrunc
      · simpa [U_hyb] using hfac_cont.mul (Real.continuous_arctan.comp hm2_cont)

-- Shared helper: any μ ∈ canonE hU s with aug μ = 0 is either 0 or C • (α - β) for α, β ∈ F_s (C > 0)
private lemma canonE_aug0_eq_smul_sub {m : ℕ} {U : ProbLaw → Fin m → ℝ}
    (hU : TransInvConvexCongr U) (s : CanonS hU) {μ : SignedMeas}
    (hμE : μ ∈ canonE hU s) (haug0 : aug μ = 0) :
    μ = 0 ∨ ∃ (C : ℝ) (α β : ProbLaw), 0 < C ∧ canonProj hU α = s ∧ canonProj hU β = s ∧
      μ = C • (α.1 - β.1) := by
  rw [canonE, Submodule.mem_span_set] at hμE
  obtain ⟨f, hf_supp, rfl⟩ := hμE
  let posS := f.support.filter (fun x => 0 < f x)
  let negS := f.support.filter (fun x => f x < 0)
  let C : ℝ := ∑ x ∈ posS, f x
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]; intro x h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hunion : posS ∪ negS = f.support := by
    ext x; simp only [posS, negS, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (lt_or_gt_of_ne (Finsupp.mem_support_iff.mp h)).elim
      (fun hlt => Or.inr ⟨h, hlt⟩) (fun hgt => Or.inl ⟨h, hgt⟩)⟩
  have hC_neg : ∑ x ∈ negS, (-f x) = C := by
    have hsum0 : ∑ x ∈ f.support, f x = 0 := by
      have haug_f : aug (f.sum (fun x r => r • x)) = ∑ x ∈ f.support, f x := by
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        obtain ⟨νx, _, hνx⟩ := hf_supp hx
        rw [map_smul, smul_eq_mul, hνx, νx.aug_eq, mul_one]
      linarith
    rw [← hunion, Finset.sum_union hdisj] at hsum0
    rw [Finset.sum_neg_distrib]; dsimp [C]; linarith
  have hC_nn : 0 ≤ C := Finset.sum_nonneg (fun x hx => (Finset.mem_filter.mp hx).2.le)
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · left
    have hf0 : f = 0 := by
      rw [← Finsupp.support_eq_empty]
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases lt_or_gt_of_ne (Finsupp.mem_support_iff.mp hx) with hlt | hgt
      · have hle : -f x ≤ ∑ y ∈ negS, (-f y) :=
          Finset.single_le_sum (f := fun y => -f y)
            (fun y hy => by linarith [(Finset.mem_filter.mp hy).2])
            (Finset.mem_filter.mpr ⟨hx, hlt⟩)
        linarith
      · have hle : f x ≤ ∑ y ∈ posS, f y :=
          Finset.single_le_sum (f := fun y => f y)
            (fun y hy => (Finset.mem_filter.mp hy).2.le)
            (Finset.mem_filter.mpr ⟨hx, hgt⟩)
        linarith
    rw [hf0, Finsupp.sum_zero_index]
  · right
    have hα_mem : (C⁻¹ • ∑ x ∈ posS, f x • x) ∈ stratumSet hU s := by
      have heq : C⁻¹ • ∑ x ∈ posS, f x • x = ∑ x ∈ posS, (f x / C) • x := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun x _ => by rw [smul_smul]; congr 1; ring)
      rw [heq]
      exact (convex_stratumSet hU s).sum_mem
        (fun x hx => div_nonneg (Finset.mem_filter.mp hx).2.le hC_pos.le)
        (by rw [← Finset.sum_div, div_self hC_pos.ne'])
        (fun x hx => hf_supp (Finset.mem_filter.mp hx).1)
    have hβ_mem : (C⁻¹ • ∑ x ∈ negS, (-f x) • x) ∈ stratumSet hU s := by
      have heq : C⁻¹ • ∑ x ∈ negS, (-f x) • x = ∑ x ∈ negS, (-f x / C) • x := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun x _ => by rw [smul_smul]; congr 1; ring)
      rw [heq]
      exact (convex_stratumSet hU s).sum_mem
        (fun x hx => div_nonneg (by linarith [(Finset.mem_filter.mp hx).2]) hC_pos.le)
        (by rw [← Finset.sum_div, hC_neg, div_self hC_pos.ne'])
        (fun x hx => hf_supp (Finset.mem_filter.mp hx).1)
    obtain ⟨α, hαs, hα_eq⟩ := hα_mem
    obtain ⟨β, hβs, hβ_eq⟩ := hβ_mem
    refine ⟨C, α, β, hC_pos, hαs, hβs, ?_⟩
    rw [← hα_eq, ← hβ_eq, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hC_pos.ne', one_smul, one_smul]
    rw [Finsupp.sum, ← hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl (fun x _ => by simp)

private lemma example7_3_finrank_s1 {θ : ℝ} (hθ : 0 < θ) :
    let hU := (bellmanClosed_iff_transInv_convexCongr (U_hyb θ)).mp
      (example7_3_hybrid_bellman_and_open_cont hθ).1
    let ν₁ : ProbLaw := unifLaw (by norm_num : 0 < 3) ![0, θ / 4, θ / 2]
    Module.finrank ℝ (canonV hU (canonProj hU ν₁)) = 2 := by
  intro hU ν₁
  letI : SemilatticeSup (CanonS hU) := canonSL hU
  let s₁ : CanonS hU := canonProj hU ν₁
  have hmin1 : suppMin ν₁ = 0 := by
    rw [suppMin_unifLaw (by norm_num : 0 < 3)]
    apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ (fun i _ => by fin_cases i <;> simp <;> linarith))
  have hmax1 : suppMax ν₁ = θ / 2 := by
    rw [suppMax_unifLaw (by norm_num : 0 < 3)]
    apply le_antisymm
      (Finset.sup'_le _ _ (fun i _ => by fin_cases i <;> simp <;> linarith))
      (Finset.le_sup' _ (Finset.mem_univ 2))
  let Φ₁ : SignedMeas →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun μ j => if j = 0 then Finsupp.linearCombination ℝ id μ
        else Finsupp.linearCombination ℝ (fun x : ℝ => x ^ 2) μ
      map_add' := fun μ₁ μ₂ => by funext j; simp only [Pi.add_apply]; split_ifs <;> simp [map_add]
      map_smul' := fun r μ => by funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [map_smul] }
  have hI1_ker : canonI hU s₁ ≤ LinearMap.ker Φ₁ := by
    rw [canonI, Submodule.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    obtain ⟨μa, hμa, ha_eq⟩ := a.2
    obtain ⟨μb, hμb, hb_eq⟩ := b.2
    have hUab : U_hyb θ μa = U_hyb θ μb := hab μa μb ha_eq.symm hb_eq.symm
    have hdiam_a : suppMax μa - suppMin μa < θ := by
      obtain ⟨ζ, t, ht0, ht1, hEq⟩ := ((canonProj_eq_iff hU μa ν₁).mp hμa).1
      have h1 : max 0 (θ - (suppMax ν₁ - suppMin ν₁)) =
          max 0 (θ - (suppMax (mix2 t ht0.le ht1.le μa ζ) - suppMin (mix2 t ht0.le ht1.le μa ζ))) :=
        congrFun hEq 1
      rw [hmin1, hmax1] at h1
      have hpos : 0 < max 0 (θ - (θ / 2 - 0)) := lt_max_of_lt_right (by linarith)
      rw [h1] at hpos
      by_contra hge; push_neg at hge
      have hge_m : θ ≤ suppMax (mix2 t ht0.le ht1.le μa ζ) - suppMin (mix2 t ht0.le ht1.le μa ζ) := by
        rw [suppMax_mix2 ht0 ht1, suppMin_mix2 ht0 ht1]
        linarith [le_max_left (suppMax μa) (suppMax ζ), min_le_left (suppMin μa) (suppMin ζ)]
      rw [max_eq_left (sub_nonpos.mpr hge_m)] at hpos
      exact lt_irrefl 0 hpos
    have hm1 : expect id μa = expect id μb := congrFun hUab 0
    have hm2 : expect (fun x => x ^ 2) μa = expect (fun x => x ^ 2) μb := by
      have h1 : max 0 (θ - (suppMax μa - suppMin μa)) = max 0 (θ - (suppMax μb - suppMin μb)) :=
        congrFun hUab 1
      have h3 : max 0 (θ - (suppMax μa - suppMin μa)) * Real.arctan (expect (fun x => x ^ 2) μa) =
          max 0 (θ - (suppMax μb - suppMin μb)) * Real.arctan (expect (fun x => x ^ 2) μb) :=
        congrFun hUab 3
      have hpos : 0 < θ - (suppMax μa - suppMin μa) := by linarith
      rw [max_eq_right hpos.le] at h1 h3
      rw [← h1] at h3
      exact Real.arctan_strictMono.injective (mul_left_cancel₀ hpos.ne' h3)
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    funext j
    simp only [Φ₁, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Pi.sub_apply, Pi.zero_apply, ha_eq, hb_eq]
    split_ifs
    · rw [← expect_eq_linearCombination, ← expect_eq_linearCombination, hm1, sub_self]
    · rw [← expect_eq_linearCombination, ← expect_eq_linearCombination, hm2, sub_self]
  let Φ₁Q : (SignedMeas ⧸ canonI hU s₁) →ₗ[ℝ] (Fin 2 → ℝ) := (canonI hU s₁).liftQ Φ₁ hI1_ker
  let Ψ₁ : canonV hU s₁ →ₗ[ℝ] (Fin 2 → ℝ) := Φ₁Q.comp (canonV hU s₁).subtype
  have hminmax : ∀ μ : ProbLaw, canonProj hU μ = s₁ → suppMin μ = 0 ∧ suppMax μ = θ / 2 := by
    intro μ hμ
    obtain ⟨hle1, hle2⟩ := (canonProj_eq_iff hU μ ν₁).mp hμ
    have hsub1 : suppMin ν₁ ≤ suppMin μ ∧ suppMax μ ≤ suppMax ν₁ := by
      obtain ⟨ζ, t, ht0, ht1, hEq⟩ := hle1
      have h1 : max 0 (θ - (suppMax ν₁ - suppMin ν₁)) =
          max 0 (θ - (suppMax (mix2 t ht0.le ht1.le μ ζ) - suppMin (mix2 t ht0.le ht1.le μ ζ))) :=
        congrFun hEq 1
      have h2 : max 0 (θ - (suppMax ν₁ - suppMin ν₁)) * Real.arctan (suppMin ν₁) =
          max 0 (θ - (suppMax (mix2 t ht0.le ht1.le μ ζ) - suppMin (mix2 t ht0.le ht1.le μ ζ))) *
            Real.arctan (suppMin (mix2 t ht0.le ht1.le μ ζ)) :=
        congrFun hEq 2
      rw [hmin1, hmax1] at h1 h2
      have hpos : 0 < θ - (θ / 2 - 0) := by linarith
      rw [max_eq_right hpos.le] at h1 h2
      have hpos_m : 0 < θ - (suppMax (mix2 t ht0.le ht1.le μ ζ) - suppMin (mix2 t ht0.le ht1.le μ ζ)) := by
        by_contra hle; push_neg at hle; rw [max_eq_left hle] at h1; linarith
      rw [max_eq_right hpos_m.le] at h1 h2
      rw [h1] at h2
      have ha := Real.arctan_strictMono.injective (mul_left_cancel₀ hpos_m.ne' h2)
      have hmin_m : suppMin (mix2 t ht0.le ht1.le μ ζ) = 0 := ha.symm
      have hmax_m : suppMax (mix2 t ht0.le ht1.le μ ζ) = θ / 2 := by linarith
      rw [suppMin_mix2 ht0 ht1] at hmin_m; rw [suppMax_mix2 ht0 ht1] at hmax_m
      rw [hmin1, hmax1]
      exact ⟨by linarith [min_le_left (suppMin μ) (suppMin ζ)],
             by linarith [le_max_left (suppMax μ) (suppMax ζ)]⟩
    have hsub2 : suppMin μ ≤ suppMin ν₁ ∧ suppMax ν₁ ≤ suppMax μ := by
      obtain ⟨ζ, t, ht0, ht1, hEq⟩ := hle2
      have h1 : max 0 (θ - (suppMax μ - suppMin μ)) =
          max 0 (θ - (suppMax (mix2 t ht0.le ht1.le ν₁ ζ) - suppMin (mix2 t ht0.le ht1.le ν₁ ζ))) :=
        congrFun hEq 1
      have h2 : max 0 (θ - (suppMax μ - suppMin μ)) * Real.arctan (suppMin μ) =
          max 0 (θ - (suppMax (mix2 t ht0.le ht1.le ν₁ ζ) - suppMin (mix2 t ht0.le ht1.le ν₁ ζ))) *
            Real.arctan (suppMin (mix2 t ht0.le ht1.le ν₁ ζ)) :=
        congrFun hEq 2
      have hdiam_μ : suppMax μ - suppMin μ ≤ θ / 2 := by linarith [hsub1.1, hsub1.2, hmin1, hmax1]
      have hpos_μ : 0 < θ - (suppMax μ - suppMin μ) := by linarith
      have hpos_m : 0 < θ - (suppMax (mix2 t ht0.le ht1.le ν₁ ζ) - suppMin (mix2 t ht0.le ht1.le ν₁ ζ)) := by
        rw [max_eq_right hpos_μ.le] at h1
        by_contra hle; push_neg at hle; rw [max_eq_left hle] at h1; linarith
      rw [max_eq_right hpos_μ.le, max_eq_right hpos_m.le] at h1 h2
      rw [h1] at h2
      have ha := Real.arctan_strictMono.injective (mul_left_cancel₀ hpos_m.ne' h2)
      have hb : suppMax μ = suppMax (mix2 t ht0.le ht1.le ν₁ ζ) := by linarith
      rw [suppMin_mix2 ht0 ht1] at ha; rw [suppMax_mix2 ht0 ht1] at hb
      exact ⟨by linarith [min_le_left (suppMin ν₁) (suppMin ζ)],
             by linarith [le_max_left (suppMax ν₁) (suppMax ζ)]⟩
    exact ⟨le_antisymm (by linarith [hsub2.1, hmin1]) (by linarith [hsub1.1, hmin1]),
           le_antisymm (by linarith [hsub1.2, hmax1]) (by linarith [hsub2.2, hmax1])⟩
  have hΨ₁_inj : Function.Injective Ψ₁ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨q, hqE, hqA⟩ hker
    simp only [Submodule.mem_bot]
    apply Subtype.ext
    change q = 0
    obtain ⟨μ, hμE, rfl⟩ := hqE
    have haug0 : aug μ = 0 := by simpa [canonAugQ] using hqA
    have hΦ0 : Φ₁ μ = 0 := by simpa [Ψ₁, Φ₁Q] using hker
    rcases canonE_aug0_eq_smul_sub hU s₁ hμE haug0 with rfl | ⟨C, α, β, hC_pos, hαs, hβs, rfl⟩
    · exact Submodule.Quotient.mk_zero _
    · have hΦαβ : Φ₁ (α.1 - β.1) = 0 := by
        rw [map_smul] at hΦ0
        exact (smul_eq_zero.mp hΦ0).resolve_left hC_pos.ne'
      have hm1_αβ : expect id α = expect id β := by
        have h0 : Finsupp.linearCombination ℝ id (α.1 - β.1) = 0 := by
          simpa [Φ₁] using congrFun hΦαβ 0
        rw [map_sub, ← expect_eq_linearCombination, ← expect_eq_linearCombination] at h0; linarith
      have hm2_αβ : expect (fun x => x ^ 2) α = expect (fun x => x ^ 2) β := by
        have h1 : Finsupp.linearCombination ℝ (fun x : ℝ => x ^ 2) (α.1 - β.1) = 0 := by
          simpa [Φ₁] using congrFun hΦαβ 1
        rw [map_sub, ← expect_eq_linearCombination, ← expect_eq_linearCombination] at h1; linarith
      obtain ⟨hα0, hα1⟩ := hminmax α hαs
      obtain ⟨hβ0, hβ1⟩ := hminmax β hβs
      have hUαβ : U_hyb θ α = U_hyb θ β := by
        funext j; fin_cases j <;> simp [U_hyb, hm1_αβ, hm2_αβ, hα0, hα1, hβ0, hβ1]
      exact (Submodule.Quotient.mk_eq_zero (canonI hU s₁)).mpr
        ((canonI hU s₁).smul_mem C ((canon_eq_iff_sub_mem_I hU hαs hβs).mp hUαβ))
  have hΨ₁_surj : Function.Surjective Ψ₁ := by
    let p_a : openSimplex 3 := ⟨![1 / 2, 1 / 4, 1 / 4], ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩⟩
    let p_b : openSimplex 3 := ⟨![1 / 4, 1 / 2, 1 / 4], ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩⟩
    let xs : Fin 3 → ℝ := ![0, θ / 4, θ / 2]
    let μ_a : ProbLaw := piOpen 3 (p_a, xs)
    let μ_b : ProbLaw := piOpen 3 (p_b, xs)
    have hproj_same : ∀ p : openSimplex 3, canonProj hU (piOpen 3 (p, xs)) = s₁ := by
      intro p
      have hs : supp (piOpen 3 (p, xs)) = supp ν₁ := by rw [supp_piOpen, supp_unifLaw]
      have h1' : suppNF (piOpen 3 (p, xs)) = suppNF ν₁ := Subtype.ext hs
      have h2' := congrArg (canonBase hU).γ h1'
      rwa [canonBase_γ_suppNF, canonBase_γ_suppNF] at h2'
    let v_a : canonV hU s₁ := ⟨Submodule.Quotient.mk (μ_a.1 - ν₁.1),
      ⟨Submodule.mem_map_of_mem (Submodule.sub_mem _ (Submodule.subset_span ⟨μ_a, hproj_same p_a, rfl⟩)
        (Submodule.subset_span ⟨ν₁, rfl, rfl⟩)),
       by simp [canonAugQ, map_sub, μ_a.aug_eq, ν₁.aug_eq]⟩⟩
    let v_b : canonV hU s₁ := ⟨Submodule.Quotient.mk (μ_b.1 - ν₁.1),
      ⟨Submodule.mem_map_of_mem (Submodule.sub_mem _ (Submodule.subset_span ⟨μ_b, hproj_same p_b, rfl⟩)
        (Submodule.subset_span ⟨ν₁, rfl, rfl⟩)),
       by simp [canonAugQ, map_sub, μ_b.aug_eq, ν₁.aug_eq]⟩⟩
    have hPa0 : Ψ₁ v_a 0 = -θ / 16 := by
      have hrew : Ψ₁ v_a 0 = expect id μ_a - expect id ν₁ := by
        simp [Ψ₁, Φ₁Q, Φ₁, v_a, map_sub, ← expect_eq_linearCombination]
      rw [hrew]; simp [μ_a, ν₁, unifLaw, expect_piOpen, p_a, xs, Fin.sum_univ_three]; ring
    have hPa1 : Ψ₁ v_a 1 = -5 * θ ^ 2 / 192 := by
      have hrew : Ψ₁ v_a 1 = expect (fun x => x ^ 2) μ_a - expect (fun x => x ^ 2) ν₁ := by
        simp [Ψ₁, Φ₁Q, Φ₁, v_a, map_sub, ← expect_eq_linearCombination]
      rw [hrew]; simp [μ_a, ν₁, unifLaw, expect_piOpen, p_a, xs, Fin.sum_univ_three]; ring
    have hPb0 : Ψ₁ v_b 0 = 0 := by
      have hrew : Ψ₁ v_b 0 = expect id μ_b - expect id ν₁ := by
        simp [Ψ₁, Φ₁Q, Φ₁, v_b, map_sub, ← expect_eq_linearCombination]
      rw [hrew]; simp [μ_b, ν₁, unifLaw, expect_piOpen, p_b, xs, Fin.sum_univ_three]; ring
    have hPb1 : Ψ₁ v_b 1 = -θ ^ 2 / 96 := by
      have hrew : Ψ₁ v_b 1 = expect (fun x => x ^ 2) μ_b - expect (fun x => x ^ 2) ν₁ := by
        simp [Ψ₁, Φ₁Q, Φ₁, v_b, map_sub, ← expect_eq_linearCombination]
      rw [hrew]; simp [μ_b, ν₁, unifLaw, expect_piOpen, p_b, xs, Fin.sum_univ_three]; ring
    intro y
    let c_a : ℝ := -(16 / θ) * y 0
    let c_b : ℝ := -(96 / θ ^ 2) * (y 1 - c_a * (-5 * θ ^ 2 / 192))
    refine ⟨c_a • v_a + c_b • v_b, ?_⟩
    ext j; fin_cases j
    · change Ψ₁ (c_a • v_a + c_b • v_b) 0 = y 0
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPa0, hPb0]
      dsimp [c_a]; field_simp [hθ.ne']; ring
    · change Ψ₁ (c_a • v_a + c_b • v_b) 1 = y 1
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPa1, hPb1]
      dsimp [c_b]; field_simp [hθ.ne']; ring
  have heqv := LinearEquiv.ofBijective Ψ₁ ⟨hΨ₁_inj, hΨ₁_surj⟩
  rw [heqv.finrank_eq, Module.finrank_fin_fun]

private lemma example7_3_finrank_s2 {θ : ℝ} (hθ : 0 < θ) :
    let hU := (bellmanClosed_iff_transInv_convexCongr (U_hyb θ)).mp
      (example7_3_hybrid_bellman_and_open_cont hθ).1
    let ν₂ : ProbLaw := unifLaw (by norm_num : 0 < 2) ![0, θ]
    Module.finrank ℝ (canonV hU (canonProj hU ν₂)) = 1 := by
  intro hU ν₂
  letI : SemilatticeSup (CanonS hU) := canonSL hU
  let s₂ : CanonS hU := canonProj hU ν₂
  have hmin2 : suppMin ν₂ = 0 := by
    rw [suppMin_unifLaw (by norm_num : 0 < 2)]
    apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ (fun i _ => by fin_cases i <;> simp [hθ.le]))
  have hmax2 : suppMax ν₂ = θ := by
    rw [suppMax_unifLaw (by norm_num : 0 < 2)]
    apply le_antisymm (Finset.sup'_le _ _ (fun i _ => by fin_cases i <;> simp [hθ.le]))
      (Finset.le_sup' _ (Finset.mem_univ 1))
  let Φ₂ : SignedMeas →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ id
  have hI2_ker : canonI hU s₂ ≤ LinearMap.ker Φ₂ := by
    rw [canonI, Submodule.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    obtain ⟨μa, _, ha_eq⟩ := a.2
    obtain ⟨μb, _, hb_eq⟩ := b.2
    have hm1 : expect id μa = expect id μb := congrFun (hab μa μb ha_eq.symm hb_eq.symm) 0
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ha_eq, hb_eq, map_sub, Φ₂,
      ← expect_eq_linearCombination, hm1, sub_self]
  let Φ₂Q : (SignedMeas ⧸ canonI hU s₂) →ₗ[ℝ] ℝ := (canonI hU s₂).liftQ Φ₂ hI2_ker
  let Ψ₂ : canonV hU s₂ →ₗ[ℝ] ℝ := Φ₂Q.comp (canonV hU s₂).subtype
  have hΨ₂_inj : Function.Injective Ψ₂ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨q, hqE, hqA⟩ hker
    simp only [Submodule.mem_bot]
    apply Subtype.ext
    change q = 0
    obtain ⟨μ, hμE, rfl⟩ := hqE
    have haug0 : aug μ = 0 := by simpa [canonAugQ] using hqA
    have hΦ0 : Φ₂ μ = 0 := by simpa [Ψ₂, Φ₂Q] using hker
    rcases canonE_aug0_eq_smul_sub hU s₂ hμE haug0 with rfl | ⟨C, α, β, hC_pos, hαs, hβs, rfl⟩
    · exact Submodule.Quotient.mk_zero _
    · have hΦαβ : Φ₂ (α.1 - β.1) = 0 := by
        rw [map_smul] at hΦ0; exact (smul_eq_zero.mp hΦ0).resolve_left hC_pos.ne'
      have hm1_αβ : expect id α = expect id β := by
        rw [map_sub, ← expect_eq_linearCombination, ← expect_eq_linearCombination] at hΦαβ; linarith
      have hdiam_ge : ∀ μ : ProbLaw, canonProj hU μ = s₂ → θ ≤ suppMax μ - suppMin μ := by
        intro μ hμ
        obtain ⟨ζ, t, ht0, ht1, hEq⟩ := ((canonProj_eq_iff hU μ ν₂).mp hμ).2
        have h1 : max 0 (θ - (suppMax μ - suppMin μ)) =
            max 0 (θ - (suppMax (mix2 t ht0.le ht1.le ν₂ ζ) - suppMin (mix2 t ht0.le ht1.le ν₂ ζ))) :=
          congrFun hEq 1
        have hge_m : θ ≤ suppMax (mix2 t ht0.le ht1.le ν₂ ζ) - suppMin (mix2 t ht0.le ht1.le ν₂ ζ) := by
          rw [suppMax_mix2 ht0 ht1, suppMin_mix2 ht0 ht1, hmin2, hmax2]
          linarith [le_max_left θ (suppMax ζ), min_le_left (0 : ℝ) (suppMin ζ)]
        rw [max_eq_left (sub_nonpos.mpr hge_m)] at h1
        by_contra hlt; push_neg at hlt
        have hpos_μ : (0 : ℝ) < θ - (suppMax μ - suppMin μ) := by linarith
        linarith [lt_of_lt_of_le hpos_μ (le_max_right (0 : ℝ) (θ - (suppMax μ - suppMin μ)))]
      have hαd := hdiam_ge α hαs
      have hβd := hdiam_ge β hβs
      have hUαβ : U_hyb θ α = U_hyb θ β := by
        funext j; fin_cases j
        · exact hm1_αβ
        · simp [U_hyb, max_eq_left (sub_nonpos.mpr hαd), max_eq_left (sub_nonpos.mpr hβd)]
        · simp [U_hyb, max_eq_left (sub_nonpos.mpr hαd), max_eq_left (sub_nonpos.mpr hβd)]
        · simp [U_hyb, max_eq_left (sub_nonpos.mpr hαd), max_eq_left (sub_nonpos.mpr hβd)]
      exact (Submodule.Quotient.mk_eq_zero (canonI hU s₂)).mpr
        ((canonI hU s₂).smul_mem C ((canon_eq_iff_sub_mem_I hU hαs hβs).mp hUαβ))
  have hΨ₂_surj : Function.Surjective Ψ₂ := by
    let p_b : openSimplex 2 := ⟨![1 / 4, 3 / 4], ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩⟩
    let μ_b : ProbLaw := piOpen 2 (p_b, ![0, θ])
    have hμb_s : canonProj hU μ_b = s₂ := by
      have hs : supp μ_b = supp ν₂ := by rw [supp_piOpen, supp_unifLaw]
      have h1' : suppNF μ_b = suppNF ν₂ := Subtype.ext hs
      have h2' := congrArg (canonBase hU).γ h1'
      rwa [canonBase_γ_suppNF, canonBase_γ_suppNF] at h2'
    let v : canonV hU s₂ := ⟨Submodule.Quotient.mk (μ_b.1 - ν₂.1),
      ⟨Submodule.mem_map_of_mem (Submodule.sub_mem _ (Submodule.subset_span ⟨μ_b, hμb_s, rfl⟩)
        (Submodule.subset_span ⟨ν₂, rfl, rfl⟩)),
       by simp [canonAugQ, map_sub, μ_b.aug_eq, ν₂.aug_eq]⟩⟩
    have hPv : Ψ₂ v = θ / 4 := by
      have hrew : Ψ₂ v = expect id μ_b - expect id ν₂ := by
        simp [Ψ₂, Φ₂Q, Φ₂, v, map_sub, ← expect_eq_linearCombination]
      rw [hrew]; simp [μ_b, ν₂, unifLaw, expect_piOpen, p_b, Fin.sum_univ_two]; ring
    intro y
    refine ⟨(4 * y / θ) • v, ?_⟩
    rw [map_smul, smul_eq_mul, hPv]; field_simp [hθ.ne']
  have heqv := LinearEquiv.ofBijective Ψ₂ ⟨hΨ₂_inj, hΨ₂_surj⟩
  rw [heqv.finrank_eq, Module.finrank_self]

-- Non-constant canonical fiber dimension of U_hyb θ: drops from finrank = 2 to finrank = 1!
theorem example7_3_hybrid_fiber_drop {θ : ℝ} (hθ : 0 < θ) :
    let hU := (bellmanClosed_iff_transInv_convexCongr (U_hyb θ)).mp
      (example7_3_hybrid_bellman_and_open_cont hθ).1
    ∃ s₁ s₂ : CanonS hU,
      Module.finrank ℝ (canonV hU s₁) = 2 ∧ Module.finrank ℝ (canonV hU s₂) = 1 :=
  ⟨_, _, example7_3_finrank_s1 hθ, example7_3_finrank_s2 hθ⟩

-- Example 7.2 (m = 2): Helpers + Bellman closure + open-simplex continuity of U_arc T θ (0 < θ ≤ T / 2)
private lemma arc_anchor_uniq {T θ : ℝ} (hT : 0 < T) (hθT : θ ≤ T / 2)
    (A : Finset ℝ) (hA : A.Nonempty) (x₁ x₂ : ℝ)
    (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A)
    (h1 : arcSpanFrom T A hA x₁ < θ) (h2 : arcSpanFrom T A hA x₂ < θ) :
    modRem T (x₂ - x₁) = 0 := by
  have hr1 : modRem T (x₂ - x₁) < θ := lt_of_le_of_lt (Finset.le_sup' (f := fun y => modRem T (y - x₁)) hx₂) h1
  have hr2 : modRem T (x₁ - x₂) < θ := lt_of_le_of_lt (Finset.le_sup' (f := fun y => modRem T (y - x₂)) hx₁) h2
  rcases modRem_add_neg hT (x₂ - x₁) with h0 | hsum
  · exact h0
  · have : -(x₂ - x₁) = x₁ - x₂ := by ring
    rw [this] at hsum; linarith

private lemma arc_mod0_iff {T : ℝ} (hT : 0 < T) (z : ℝ) :
    modRem T z = 0 ↔ ∃ k : ℤ, z = (k : ℝ) * T := by
  constructor
  · intro h0; exact ⟨Int.floor (z / T), by dsimp [modRem] at h0; linarith⟩
  · rintro ⟨k, rfl⟩
    simpa using (modRem_add_int hT 0 k).trans (modRem_zero T)

private lemma arc_span_congr {T : ℝ} (hT : 0 < T)
    (A : Finset ℝ) (hA : A.Nonempty) (x₁ x₂ : ℝ) (h0 : modRem T (x₂ - x₁) = 0) :
    arcSpanFrom T A hA x₂ = arcSpanFrom T A hA x₁ := by
  obtain ⟨k, hk⟩ := (arc_mod0_iff hT _).mp h0
  unfold arcSpanFrom
  have hpt : ∀ y : ℝ, modRem T (y - x₂) = modRem T (y - x₁) := fun y => by
    have : y - x₂ = (y - x₁) + ((-k : ℤ) : ℝ) * T := by push_cast; linarith
    rw [this, modRem_add_int hT]
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun y hy => by rw [hpt y]; exact Finset.le_sup' (f := fun z => modRem T (z - x₁)) hy)
  · exact Finset.sup'_le _ _ (fun y hy => by rw [← hpt y]; exact Finset.le_sup' (f := fun z => modRem T (z - x₂)) hy)

private lemma example7_2_bellman {T θ : ℝ} (hT : 0 < T) (hθ0 : 0 < θ) (hθT : θ ≤ T / 2) :
    BellmanClosed (U_arc T θ) := by
  have hmod0_iff := arc_mod0_iff hT
  -- Helper 3: A mod T is contained in a closed arc [a, a + L] mod T (0 ≤ L < θ) iff
  -- arcMinLen T A hA < θ AND the minimal arc [x₀, x₀ + L_min] ⊆ [a, a + L] mod T!
  -- Specifically: U_arc T θ ν depends ONLY on whether L < θ, and when L < θ, on (L, x₀ mod T)!
  have hU_eq_iff : ∀ ν μ : ProbLaw, U_arc T θ ν = U_arc T θ μ →
      (θ ≤ arcMinLen T (supp ν) (supp_nonempty ν) ∧ θ ≤ arcMinLen T (supp μ) (supp_nonempty μ)) ∨
      (arcMinLen T (supp ν) (supp_nonempty ν) < θ ∧
       arcMinLen T (supp ν) (supp_nonempty ν) = arcMinLen T (supp μ) (supp_nonempty μ) ∧
       ∃ (x₁ : ℝ) (x₂ : ℝ), x₁ ∈ supp ν ∧ x₂ ∈ supp μ ∧
         arcSpanFrom T (supp ν) (supp_nonempty ν) x₁ = arcMinLen T (supp ν) (supp_nonempty ν) ∧
         arcSpanFrom T (supp μ) (supp_nonempty μ) x₂ = arcMinLen T (supp μ) (supp_nonempty μ) ∧
         modRem T (x₂ - x₁) = 0) := by
    intro ν μ hEq
    let L₁ := arcMinLen T (supp ν) (supp_nonempty ν)
    let L₂ := arcMinLen T (supp μ) (supp_nonempty μ)
    have h0 := congrFun hEq 0
    have h1 := congrFun hEq 1
    by_cases hL1 : L₁ < θ
    · right
      have hL1_nn : 0 ≤ L₁ := Finset.le_inf' _ _ (fun x _ =>
        le_trans (modRem_nonneg hT _) (Finset.le_sup' (f := fun y => modRem T (y - x)) (supp_nonempty ν).choose_spec))
      have hr1 : 0 < 1 - L₁ / θ := by rw [sub_pos, div_lt_one hθ0]; exact hL1
      let x₁ := (Finset.exists_mem_eq_inf' (supp_nonempty ν) (fun x => arcSpanFrom T (supp ν) (supp_nonempty ν) x)).choose
      let x₂ := (Finset.exists_mem_eq_inf' (supp_nonempty μ) (fun x => arcSpanFrom T (supp μ) (supp_nonempty μ) x)).choose
      have hx₁ := (Finset.exists_mem_eq_inf' (supp_nonempty ν) (fun x => arcSpanFrom T (supp ν) (supp_nonempty ν) x)).choose_spec
      have hx₂ := (Finset.exists_mem_eq_inf' (supp_nonempty μ) (fun x => arcSpanFrom T (supp μ) (supp_nonempty μ) x)).choose_spec
      have hL2 : L₂ < θ := by
        by_contra hge
        have h0' : (1 - L₁ / θ) * Real.cos (2 * Real.pi * (x₁ + L₁ / 2) / T) = 0 := by
          simpa only [U_arc, L₁, L₂, x₁, if_pos hL1, if_neg hge, Matrix.cons_val_zero] using h0
        have h1' : (1 - L₁ / θ) * Real.sin (2 * Real.pi * (x₁ + L₁ / 2) / T) = 0 := by
          simpa only [U_arc, L₁, L₂, x₁, if_pos hL1, if_neg hge, Matrix.cons_val_one, Matrix.head_cons] using h1
        have hsq : (1 - L₁ / θ) ^ 2 = 0 := by
          have := Real.cos_sq_add_sin_sq (2 * Real.pi * (x₁ + L₁ / 2) / T)
          nlinarith
        nlinarith
      have h0' : (1 - L₁ / θ) * Real.cos (2 * Real.pi * (x₁ + L₁ / 2) / T) =
          (1 - L₂ / θ) * Real.cos (2 * Real.pi * (x₂ + L₂ / 2) / T) := by
        simpa only [U_arc, L₁, L₂, x₁, x₂, if_pos hL1, if_pos hL2, Matrix.cons_val_zero] using h0
      have h1' : (1 - L₁ / θ) * Real.sin (2 * Real.pi * (x₁ + L₁ / 2) / T) =
          (1 - L₂ / θ) * Real.sin (2 * Real.pi * (x₂ + L₂ / 2) / T) := by
        simpa only [U_arc, L₁, L₂, x₁, x₂, if_pos hL1, if_pos hL2, Matrix.cons_val_one, Matrix.head_cons] using h1
      have hr2 : 0 < 1 - L₂ / θ := by rw [sub_pos, div_lt_one hθ0]; exact hL2
      have hr_eq : 1 - L₁ / θ = 1 - L₂ / θ := by
        have hsq1 : (1 - L₁ / θ) ^ 2 = (1 - L₂ / θ) ^ 2 := by
          have c1 := Real.cos_sq_add_sin_sq (2 * Real.pi * (x₁ + L₁ / 2) / T)
          have c2 := Real.cos_sq_add_sin_sq (2 * Real.pi * (x₂ + L₂ / 2) / T)
          calc (1 - L₁ / θ) ^ 2
              = ((1 - L₁ / θ) * Real.cos (2 * Real.pi * (x₁ + L₁ / 2) / T)) ^ 2 +
                ((1 - L₁ / θ) * Real.sin (2 * Real.pi * (x₁ + L₁ / 2) / T)) ^ 2 := by
                  linear_combination -(1 - L₁ / θ) ^ 2 * c1
            _ = ((1 - L₂ / θ) * Real.cos (2 * Real.pi * (x₂ + L₂ / 2) / T)) ^ 2 +
                ((1 - L₂ / θ) * Real.sin (2 * Real.pi * (x₂ + L₂ / 2) / T)) ^ 2 := by rw [h0', h1']
            _ = (1 - L₂ / θ) ^ 2 := by linear_combination (1 - L₂ / θ) ^ 2 * c2
        nlinarith
      have hL_eq : L₁ = L₂ := by
        have : L₁ / θ = L₂ / θ := by linarith
        exact (div_left_inj' hθ0.ne').mp this
      rw [← hr_eq] at h0' h1'
      have hcos : Real.cos (2 * Real.pi * (x₁ + L₁ / 2) / T) = Real.cos (2 * Real.pi * (x₂ + L₂ / 2) / T) :=
        mul_left_cancel₀ hr1.ne' h0'
      have hsin : Real.sin (2 * Real.pi * (x₁ + L₁ / 2) / T) = Real.sin (2 * Real.pi * (x₂ + L₂ / 2) / T) :=
        mul_left_cancel₀ hr1.ne' h1'
      have hcos_sub : Real.cos (2 * Real.pi * (x₂ + L₂ / 2) / T - 2 * Real.pi * (x₁ + L₁ / 2) / T) = 1 := by
        rw [Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
      obtain ⟨k, hk⟩ := cos_eq_one_exists_int hcos_sub
      have hsub_eq : x₂ - x₁ = (k : ℝ) * T := by
        rw [hL_eq] at hk
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have h1' : (2 * Real.pi / T) * (x₂ - x₁) = (2 * Real.pi / T) * ((k : ℝ) * T) := by
          field_simp [hT.ne'] at hk ⊢; linarith
        exact mul_left_cancel₀ (div_ne_zero hpi hT.ne') h1'
      exact ⟨hL1, hL_eq, x₁, x₂, hx₁.1, hx₂.1, hx₁.2.symm, hx₂.2.symm, (hmod0_iff _).mpr ⟨k, hsub_eq⟩⟩
    · left
      push_neg at hL1
      refine ⟨hL1, ?_⟩
      by_contra hL2; push_neg at hL2
      let x₂ := (Finset.exists_mem_eq_inf' (supp_nonempty μ) (fun x => arcSpanFrom T (supp μ) (supp_nonempty μ) x)).choose
      have h0' : (0 : ℝ) = (1 - L₂ / θ) * Real.cos (2 * Real.pi * (x₂ + L₂ / 2) / T) := by
        simpa only [U_arc, L₁, L₂, x₂, if_neg (not_lt.mpr hL1), if_pos hL2, Matrix.cons_val_zero] using h0
      have h1' : (0 : ℝ) = (1 - L₂ / θ) * Real.sin (2 * Real.pi * (x₂ + L₂ / 2) / T) := by
        simpa only [U_arc, L₁, L₂, x₂, if_neg (not_lt.mpr hL1), if_pos hL2, Matrix.cons_val_one, Matrix.head_cons] using h1
      have hr2 : 0 < 1 - L₂ / θ := by rw [sub_pos, div_lt_one hθ0]; exact hL2
      have hsq : (1 - L₂ / θ) ^ 2 = 0 := by
        have c2 := Real.cos_sq_add_sin_sq (2 * Real.pi * (x₂ + L₂ / 2) / T)
        calc (1 - L₂ / θ) ^ 2
            = ((1 - L₂ / θ) * Real.cos (2 * Real.pi * (x₂ + L₂ / 2) / T)) ^ 2 +
              ((1 - L₂ / θ) * Real.sin (2 * Real.pi * (x₂ + L₂ / 2) / T)) ^ 2 := by
                linear_combination -(1 - L₂ / θ) ^ 2 * c2
          _ = 0 := by rw [← h0', ← h1']; ring
      nlinarith
  -- Helper 4: Union arc-envelope formula!
  -- For any nonempty A, B ⊆ ℝ, arcMinLen T (A ∪ B) < θ iff arcMinLen T A < θ ∧ arcMinLen T B < θ ∧
  -- the 4-point set {xA, xA + LA, xB, xB + LB} has arcMinLen < θ, AND in that case
  -- the minimal arc of A ∪ B depends ONLY on (xA mod T, LA, xB mod T, LB)!
  have hunion_arc : ∀ (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty) (a : ℝ) (L : ℝ),
      0 ≤ L → L < θ →
      ((∀ y ∈ A ∪ B, modRem T (y - a) ≤ L) ↔
       (∀ y ∈ A, modRem T (y - a) ≤ L) ∧ (∀ y ∈ B, modRem T (y - a) ≤ L)) := by
    intro A B _ _ a L _ _
    simp only [Finset.mem_union, or_imp, forall_and]
  have hcov_iff : ∀ (A : Finset ℝ) (hA : A.Nonempty) (x₀ : ℝ) (hx₀ : x₀ ∈ A)
      (hL0 : arcSpanFrom T A hA x₀ = arcMinLen T A hA) (hLt : arcMinLen T A hA < θ)
      (a L : ℝ) (hL_lt : L < θ),
      (∀ y ∈ A, modRem T (y - a) ≤ L) ↔
      (modRem T (x₀ - a) + arcMinLen T A hA ≤ L) := by
    intro A hA x₀ hx₀ hL0 hLt a L hL_lt
    let L₀ := arcMinLen T A hA
    constructor
    · intro hcov
      -- Pick y_max ∈ A achieving modRem T (y_max - x₀) = L₀!
      obtain ⟨ym, hymA, hym_eq⟩ := Finset.exists_mem_eq_sup' hA (fun y => modRem T (y - x₀))
      have hym_L0 : modRem T (ym - x₀) = L₀ := hym_eq.symm.trans hL0
      have h1 : modRem T (x₀ - a) ≤ L := hcov x₀ hx₀
      have h2 : modRem T (ym - a) ≤ L := hcov ym hymA
      -- Since modRem T (x₀ - a) < θ ≤ T/2 and modRem T (ym - x₀) < θ ≤ T/2, their sum is < T!
      have hsum_lt : modRem T (x₀ - a) + modRem T (ym - x₀) < T := by linarith
      -- Therefore modRem T (ym - a) = modRem T (x₀ - a) + modRem T (ym - x₀)!
      have hadd : modRem T (ym - a) = modRem T (x₀ - a) + modRem T (ym - x₀) := by
        let r1 := modRem T (x₀ - a)
        let r2 := modRem T (ym - x₀)
        have h1' : ∃ k1 : ℤ, x₀ - a = (k1 : ℝ) * T + r1 := ⟨Int.floor ((x₀ - a) / T), by dsimp [r1, modRem]; ring⟩
        have h2' : ∃ k2 : ℤ, ym - x₀ = (k2 : ℝ) * T + r2 := ⟨Int.floor ((ym - x₀) / T), by dsimp [r2, modRem]; ring⟩
        obtain ⟨k1, hk1⟩ := h1'; obtain ⟨k2, hk2⟩ := h2'
        have hy : ym - a = (r1 + r2) + ((k1 + k2 : ℤ) : ℝ) * T := by push_cast; linarith
        rw [hy, modRem_add_int hT]
        have hfl : Int.floor ((r1 + r2) / T) = 0 := by
          rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]
          exact ⟨div_nonneg (add_nonneg (modRem_nonneg hT _) (modRem_nonneg hT _)) hT.le,
                 (div_lt_one hT).mpr hsum_lt⟩
        change r1 + r2 - T * (Int.floor ((r1 + r2) / T) : ℝ) = r1 + r2; rw [hfl]; simp
      linarith
    · intro hle y hyA
      have hy_L0 : modRem T (y - x₀) ≤ L₀ := by
        dsimp only [L₀]; rw [← hL0]; exact Finset.le_sup' (f := fun z => modRem T (z - x₀)) hyA
      have hsum_lt : modRem T (x₀ - a) + modRem T (y - x₀) < T := by linarith
      have hadd : modRem T (y - a) = modRem T (x₀ - a) + modRem T (y - x₀) := by
        let r1 := modRem T (x₀ - a)
        let r2 := modRem T (y - x₀)
        have h1' : ∃ k1 : ℤ, x₀ - a = (k1 : ℝ) * T + r1 := ⟨Int.floor ((x₀ - a) / T), by dsimp [r1, modRem]; ring⟩
        have h2' : ∃ k2 : ℤ, y - x₀ = (k2 : ℝ) * T + r2 := ⟨Int.floor ((y - x₀) / T), by dsimp [r2, modRem]; ring⟩
        obtain ⟨k1, hk1⟩ := h1'; obtain ⟨k2, hk2⟩ := h2'
        have hy : y - a = (r1 + r2) + ((k1 + k2 : ℤ) : ℝ) * T := by push_cast; linarith
        rw [hy, modRem_add_int hT]
        have hfl : Int.floor ((r1 + r2) / T) = 0 := by
          rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]
          exact ⟨div_nonneg (add_nonneg (modRem_nonneg hT _) (modRem_nonneg hT _)) hT.le,
                 (div_lt_one hT).mpr hsum_lt⟩
        change r1 + r2 - T * (Int.floor ((r1 + r2) / T) : ℝ) = r1 + r2; rw [hfl]; simp
      linarith
  -- Helper 5: If U_arc ν = U_arc μ, then for every a ∈ ℝ and L < θ,
  -- (∀ y ∈ supp ν, modRem T (y - a) ≤ L) ↔ (∀ y ∈ supp μ, modRem T (y - a) ≤ L)!
  have hcov_same : ∀ (ν μ : ProbLaw), U_arc T θ ν = U_arc T θ μ →
      ∀ (a L : ℝ), L < θ →
        ((∀ y ∈ supp ν, modRem T (y - a) ≤ L) ↔ (∀ y ∈ supp μ, modRem T (y - a) ≤ L)) := by
    intro ν μ hEq a L hL_lt
    rcases hU_eq_iff ν μ hEq with ⟨hν, hμ⟩ | ⟨hL1, hLeq, x₁, x₂, hx₁, hx₂, hsp1, hsp2, hmod⟩
    · -- Neither has an arc of length < θ, so both sides are False!
      have hfalse : ∀ (ζ : ProbLaw), θ ≤ arcMinLen T (supp ζ) (supp_nonempty ζ) →
          ¬ (∀ y ∈ supp ζ, modRem T (y - a) ≤ L) := by
        intro ζ hζ hcov
        -- Pick x_min ∈ supp ζ minimizing modRem T (x - a)
        obtain ⟨xm, hxm, hxm_min⟩ := Finset.exists_min_image (supp ζ) (fun y => modRem T (y - a)) (supp_nonempty ζ)
        have hspan_le : arcSpanFrom T (supp ζ) (supp_nonempty ζ) xm ≤ L := by
          refine Finset.sup'_le _ _ (fun y hy => ?_)
          have h1 := hcov y hy
          have h2 := hxm_min y hy
          have hsub : modRem T (y - xm) = modRem T (y - a) - modRem T (xm - a) := by
            let r1 := modRem T (y - a); let r2 := modRem T (xm - a)
            have hk1 : ∃ k1 : ℤ, y - a = (k1 : ℝ) * T + r1 := ⟨Int.floor ((y - a) / T), by dsimp [r1, modRem]; ring⟩
            have hk2 : ∃ k2 : ℤ, xm - a = (k2 : ℝ) * T + r2 := ⟨Int.floor ((xm - a) / T), by dsimp [r2, modRem]; ring⟩
            obtain ⟨k1, hk1⟩ := hk1; obtain ⟨k2, hk2⟩ := hk2
            have hyx : y - xm = (r1 - r2) + ((k1 - k2 : ℤ) : ℝ) * T := by push_cast; linarith
            rw [hyx, modRem_add_int hT]
            have hfl : Int.floor ((r1 - r2) / T) = 0 := by
              rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]
              exact ⟨div_nonneg (by linarith) hT.le, (div_lt_one hT).mpr (by linarith [modRem_lt hT (y - a), modRem_nonneg hT (xm - a)])⟩
            change r1 - r2 - T * (Int.floor ((r1 - r2) / T) : ℝ) = r1 - r2; rw [hfl]; simp
          linarith [modRem_nonneg hT (xm - a)]
        have hmin_le : arcMinLen T (supp ζ) (supp_nonempty ζ) ≤ L :=
          le_trans (Finset.inf'_le (fun x => arcSpanFrom T (supp ζ) (supp_nonempty ζ) x) hxm) hspan_le
        linarith
      exact ⟨fun h => absurd h (hfalse ν hν), fun h => absurd h (hfalse μ hμ)⟩
    · rw [hcov_iff (supp ν) (supp_nonempty ν) x₁ hx₁ hsp1 hL1 a L hL_lt,
          hcov_iff (supp μ) (supp_nonempty μ) x₂ hx₂ hsp2 (hLeq ▸ hL1) a L hL_lt, hLeq]
      obtain ⟨k, hk⟩ := (hmod0_iff _).mp hmod
      have heq : modRem T (x₂ - a) = modRem T (x₁ - a) := by
        have : x₂ - a = (x₁ - a) + (k : ℝ) * T := by linarith
        rw [this, modRem_add_int hT]
      rw [heq]
  -- Helper 6: Converse — if two laws have identical arc coverages for all (a, L < θ), then U_arc ν = U_arc μ!
  have hU_of_cov : ∀ (ν μ : ProbLaw),
      (∀ (a L : ℝ), L < θ →
        ((∀ y ∈ supp ν, modRem T (y - a) ≤ L) ↔ (∀ y ∈ supp μ, modRem T (y - a) ≤ L))) →
      U_arc T θ ν = U_arc T θ μ := by
    intro ν μ hcov
    let L₁ := arcMinLen T (supp ν) (supp_nonempty ν)
    let L₂ := arcMinLen T (supp μ) (supp_nonempty μ)
    have hlt_iff : L₁ < θ ↔ L₂ < θ := by
      constructor
      · intro h1
        obtain ⟨x₁, hx₁, hx₁_eq⟩ := Finset.exists_mem_eq_inf' (supp_nonempty ν)
          (fun x => arcSpanFrom T (supp ν) (supp_nonempty ν) x)
        have hc1 : ∀ y ∈ supp ν, modRem T (y - x₁) ≤ L₁ := fun y hy => by
          dsimp only [L₁, arcMinLen]; rw [hx₁_eq]; exact Finset.le_sup' (f := fun z => modRem T (z - x₁)) hy
        have hc2 := (hcov x₁ L₁ h1).mp hc1
        obtain ⟨xm, hxm, hxm_min⟩ := Finset.exists_min_image (supp μ) (fun y => modRem T (y - x₁)) (supp_nonempty μ)
        have hsp_le : arcSpanFrom T (supp μ) (supp_nonempty μ) xm ≤ L₁ := by
          refine Finset.sup'_le _ _ (fun y hy => ?_)
          have hy1 := hc2 y hy; have hy2 := hxm_min y hy
          have hsub : modRem T (y - xm) = modRem T (y - x₁) - modRem T (xm - x₁) := by
            let r1 := modRem T (y - x₁); let r2 := modRem T (xm - x₁)
            obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, y - x₁ = (k1 : ℝ) * T + r1 := ⟨Int.floor ((y - x₁) / T), by dsimp [r1, modRem]; ring⟩
            obtain ⟨k2, hk2⟩ : ∃ k2 : ℤ, xm - x₁ = (k2 : ℝ) * T + r2 := ⟨Int.floor ((xm - x₁) / T), by dsimp [r2, modRem]; ring⟩
            have hyx : y - xm = (r1 - r2) + ((k1 - k2 : ℤ) : ℝ) * T := by push_cast; linarith
            rw [hyx, modRem_add_int hT]
            have hfl : Int.floor ((r1 - r2) / T) = 0 := by
              rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]
              exact ⟨div_nonneg (by linarith) hT.le, (div_lt_one hT).mpr (by linarith [modRem_lt hT (y - x₁), modRem_nonneg hT (xm - x₁)])⟩
            change r1 - r2 - T * (Int.floor ((r1 - r2) / T) : ℝ) = r1 - r2; rw [hfl]; simp
          linarith [modRem_nonneg hT (xm - x₁)]
        exact lt_of_le_of_lt (le_trans (Finset.inf'_le (fun x => arcSpanFrom T (supp μ) (supp_nonempty μ) x) hxm) hsp_le) h1
      · intro h2
        obtain ⟨x₂, hx₂, hx₂_eq⟩ := Finset.exists_mem_eq_inf' (supp_nonempty μ)
          (fun x => arcSpanFrom T (supp μ) (supp_nonempty μ) x)
        have hc2 : ∀ y ∈ supp μ, modRem T (y - x₂) ≤ L₂ := fun y hy => by
          dsimp only [L₂, arcMinLen]; rw [hx₂_eq]; exact Finset.le_sup' (f := fun z => modRem T (z - x₂)) hy
        have hc1 := (hcov x₂ L₂ h2).mpr hc2
        obtain ⟨xm, hxm, hxm_min⟩ := Finset.exists_min_image (supp ν) (fun y => modRem T (y - x₂)) (supp_nonempty ν)
        have hsp_le : arcSpanFrom T (supp ν) (supp_nonempty ν) xm ≤ L₂ := by
          refine Finset.sup'_le _ _ (fun y hy => ?_)
          have hy1 := hc1 y hy; have hy2 := hxm_min y hy
          have hsub : modRem T (y - xm) = modRem T (y - x₂) - modRem T (xm - x₂) := by
            let r1 := modRem T (y - x₂); let r2 := modRem T (xm - x₂)
            obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, y - x₂ = (k1 : ℝ) * T + r1 := ⟨Int.floor ((y - x₂) / T), by dsimp [r1, modRem]; ring⟩
            obtain ⟨k2, hk2⟩ : ∃ k2 : ℤ, xm - x₂ = (k2 : ℝ) * T + r2 := ⟨Int.floor ((xm - x₂) / T), by dsimp [r2, modRem]; ring⟩
            have hyx : y - xm = (r1 - r2) + ((k1 - k2 : ℤ) : ℝ) * T := by push_cast; linarith
            rw [hyx, modRem_add_int hT]
            have hfl : Int.floor ((r1 - r2) / T) = 0 := by
              rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]
              exact ⟨div_nonneg (by linarith) hT.le, (div_lt_one hT).mpr (by linarith [modRem_lt hT (y - x₂), modRem_nonneg hT (xm - x₂)])⟩
            change r1 - r2 - T * (Int.floor ((r1 - r2) / T) : ℝ) = r1 - r2; rw [hfl]; simp
          linarith [modRem_nonneg hT (xm - x₂)]
        exact lt_of_le_of_lt (le_trans (Finset.inf'_le (fun x => arcSpanFrom T (supp ν) (supp_nonempty ν) x) hxm) hsp_le) h2
    by_cases hL1 : L₁ < θ
    · have hL2 : L₂ < θ := hlt_iff.mp hL1
      let x₁ := (Finset.exists_mem_eq_inf' (supp_nonempty ν) (fun x => arcSpanFrom T (supp ν) (supp_nonempty ν) x)).choose
      let x₂ := (Finset.exists_mem_eq_inf' (supp_nonempty μ) (fun x => arcSpanFrom T (supp μ) (supp_nonempty μ) x)).choose
      have hx₁ := (Finset.exists_mem_eq_inf' (supp_nonempty ν) (fun x => arcSpanFrom T (supp ν) (supp_nonempty ν) x)).choose_spec
      have hx₂ := (Finset.exists_mem_eq_inf' (supp_nonempty μ) (fun x => arcSpanFrom T (supp μ) (supp_nonempty μ) x)).choose_spec
      have hc1 : ∀ y ∈ supp ν, modRem T (y - x₁) ≤ L₁ := fun y hy => by
        dsimp only [L₁, arcMinLen]; rw [hx₁.2]; exact Finset.le_sup' (f := fun z => modRem T (z - x₁)) hy
      have hc2 : ∀ y ∈ supp μ, modRem T (y - x₂) ≤ L₂ := fun y hy => by
        dsimp only [L₂, arcMinLen]; rw [hx₂.2]; exact Finset.le_sup' (f := fun z => modRem T (z - x₂)) hy
      have h12 : modRem T (x₂ - x₁) + L₂ ≤ L₁ :=
        (hcov_iff (supp μ) (supp_nonempty μ) x₂ hx₂.1 hx₂.2.symm hL2 x₁ L₁ hL1).mp ((hcov x₁ L₁ hL1).mp hc1)
      have h21 : modRem T (x₁ - x₂) + L₁ ≤ L₂ :=
        (hcov_iff (supp ν) (supp_nonempty ν) x₁ hx₁.1 hx₁.2.symm hL1 x₂ L₂ hL2).mp ((hcov x₂ L₂ hL2).mpr hc2)
      have hL_eq : L₁ = L₂ := by linarith [modRem_nonneg hT (x₂ - x₁), modRem_nonneg hT (x₁ - x₂)]
      have hmod0 : modRem T (x₂ - x₁) = 0 := by linarith [modRem_nonneg hT (x₂ - x₁)]
      obtain ⟨k, hk⟩ := (hmod0_iff _).mp hmod0
      have hx2_eq : x₂ = x₁ + (k : ℝ) * T := by linarith
      have hcos_eq : Real.cos (2 * Real.pi * (x₁ + L₁ / 2) / T) = Real.cos (2 * Real.pi * (x₂ + L₂ / 2) / T) := by
        have harg : 2 * Real.pi * (x₂ + L₂ / 2) / T = 2 * Real.pi * (x₁ + L₁ / 2) / T + (k : ℝ) * (2 * Real.pi) := by
          rw [hx2_eq, hL_eq]; field_simp [hT.ne']; ring
        rw [harg, Real.cos_add_int_mul_two_pi]
      have hsin_eq : Real.sin (2 * Real.pi * (x₁ + L₁ / 2) / T) = Real.sin (2 * Real.pi * (x₂ + L₂ / 2) / T) := by
        have harg : 2 * Real.pi * (x₂ + L₂ / 2) / T = 2 * Real.pi * (x₁ + L₁ / 2) / T + (k : ℝ) * (2 * Real.pi) := by
          rw [hx2_eq, hL_eq]; field_simp [hT.ne']; ring
        rw [harg, Real.sin_add_int_mul_two_pi]
      have hU1 : U_arc T θ ν = ![(1 - L₁ / θ) * Real.cos (2 * Real.pi * (x₁ + L₁ / 2) / T),
          (1 - L₁ / θ) * Real.sin (2 * Real.pi * (x₁ + L₁ / 2) / T)] := by
        dsimp only [U_arc]; rw [if_pos hL1]
      have hU2 : U_arc T θ μ = ![(1 - L₂ / θ) * Real.cos (2 * Real.pi * (x₂ + L₂ / 2) / T),
          (1 - L₂ / θ) * Real.sin (2 * Real.pi * (x₂ + L₂ / 2) / T)] := by
        dsimp only [U_arc]; rw [if_pos hL2]
      rw [hU1, hU2, hcos_eq, hsin_eq, hL_eq]
    · have hL2 : ¬ L₂ < θ := mt hlt_iff.mpr hL1
      dsimp only [U_arc]; rw [if_neg hL1, if_neg hL2]
  rw [bellmanClosed_iff_transInv_convexCongr]
  constructor
  · intro ν μ r hEq
    refine hU_of_cov (shift r ν) (shift r μ) (fun a L hL => ?_)
    simp only [supp_shift, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    have hrew : ∀ x : ℝ, x + r - a = x - (a - r) := fun x => by ring
    simp only [hrew]
    exact hcov_same ν μ hEq (a - r) L hL
  · intro ν μ ζ t ht0 ht1 hEq
    refine hU_of_cov (mix2 t ht0.le ht1.le ν ζ) (mix2 t ht0.le ht1.le μ ζ) (fun a L hL => ?_)
    rw [supp_mix2 ht0 ht1, supp_mix2 ht0 ht1]
    by_cases hL0 : 0 ≤ L
    · rw [hunion_arc _ _ (supp_nonempty ν) (supp_nonempty ζ) a L hL0 hL,
          hunion_arc _ _ (supp_nonempty μ) (supp_nonempty ζ) a L hL0 hL]
      exact and_congr_left (fun _ => hcov_same ν μ hEq a L hL)
    · push_neg at hL0
      obtain ⟨xν, hxν⟩ := supp_nonempty ν
      obtain ⟨xμ, hxμ⟩ := supp_nonempty μ
      exact ⟨fun h => absurd (h xν (Finset.mem_union_left _ hxν)) (not_le.mpr (lt_of_lt_of_le hL0 (modRem_nonneg hT _))),
             fun h => absurd (h xμ (Finset.mem_union_left _ hxμ)) (not_le.mpr (lt_of_lt_of_le hL0 (modRem_nonneg hT _)))⟩

private lemma example7_2_open_cont {T θ : ℝ} (hT : 0 < T) (hθ0 : 0 < θ) (hθT : θ ≤ T / 2) :
    OpenSimplexContinuous (U_arc T θ) := by
  intro k
  cases k with
  | zero =>
    have : IsEmpty (openSimplex 0 × (Fin 0 → ℝ)) := ⟨fun px => by have := px.1.2.2; simp at this⟩
    exact continuous_of_discreteTopology
  | succ k' =>
    rw [continuous_iff_seqContinuous]
    intro pxn px₀ hpx_tend
    have hx_tend : Filter.Tendsto (fun n => (pxn n).2) Filter.atTop (nhds px₀.2) :=
      continuous_snd.continuousAt.tendsto.comp hpx_tend
    let A₀ := supp (piOpen (k' + 1) px₀)
    let hA₀ := supp_nonempty (piOpen (k' + 1) px₀)
    let L₀ := arcMinLen T A₀ hA₀
    by_cases hL0 : L₀ < θ
    · -- Case 1: L₀ < θ! Lift all coordinates near x₀ to a single continuous interval of length < θ!
      let x_anc := (Finset.exists_mem_eq_inf' hA₀ (fun x => arcSpanFrom T A₀ hA₀ x)).choose
      have hx_anc := (Finset.exists_mem_eq_inf' hA₀ (fun x => arcSpanFrom T A₀ hA₀ x)).choose_spec
      have hA₀_eq : supp (piOpen (k' + 1) px₀) = Finset.univ.image px₀.2 := supp_piOpen px₀
      let ki : Fin (k' + 1) → ℤ := fun i => Int.floor ((px₀.2 i - x_anc) / T)
      let yn : ℕ → Fin (k' + 1) → ℝ := fun n i => (pxn n).2 i - (ki i : ℝ) * T
      let y₀ : Fin (k' + 1) → ℝ := fun i => px₀.2 i - (ki i : ℝ) * T
      have hy0_eq : ∀ i, y₀ i = x_anc + modRem T (px₀.2 i - x_anc) := fun i => by
        dsimp [y₀, ki, modRem]; ring
      have hy0_mem : ∀ i, y₀ i ∈ Set.Icc x_anc (x_anc + L₀) := by
        intro i
        rw [hy0_eq i]
        have hmem : px₀.2 i ∈ A₀ := by
          dsimp only [A₀]; rw [hA₀_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hle : modRem T (px₀.2 i - x_anc) ≤ L₀ := by
          dsimp only [L₀, arcMinLen]; rw [hx_anc.2]; exact Finset.le_sup' (f := fun z => modRem T (z - x_anc)) hmem
        exact ⟨by linarith [modRem_nonneg hT (px₀.2 i - x_anc)], by linarith⟩
      let ymin : ℕ → ℝ := fun n => Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (yn n)
      let ymax : ℕ → ℝ := fun n => Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (yn n)
      let y0min : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) y₀
      let y0max : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) y₀
      have hy0_min : y0min = x_anc := by
        apply le_antisymm
        · have hmem : x_anc ∈ supp (piOpen (k' + 1) px₀) := hx_anc.1
          rw [hA₀_eq, Finset.mem_image] at hmem
          obtain ⟨i₀, _, hi₀⟩ := hmem
          calc y0min ≤ y₀ i₀ := Finset.inf'_le y₀ (Finset.mem_univ i₀)
            _ = x_anc := by rw [hy0_eq i₀, hi₀, sub_self, modRem_zero T, add_zero]
        · exact Finset.le_inf' _ _ (fun i _ => (hy0_mem i).1)
      have hy0_max : y0max = x_anc + L₀ := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ (fun i _ => (hy0_mem i).2)
        · obtain ⟨ym, hymA, hym_eq⟩ := Finset.exists_mem_eq_sup' hA₀ (fun y => modRem T (y - x_anc))
          have hym' : ym ∈ supp (piOpen (k' + 1) px₀) := hymA
          rw [hA₀_eq, Finset.mem_image] at hym'
          obtain ⟨im, _, him⟩ := hym'
          have hL0' : modRem T (px₀.2 im - x_anc) = L₀ := by
            dsimp only [L₀, arcMinLen]; rw [him, ← hym_eq, hx_anc.2]; rfl
          calc x_anc + L₀ = y₀ im := by rw [hy0_eq im, hL0']
            _ ≤ y0max := Finset.le_sup' y₀ (Finset.mem_univ im)
      have hyn_tend : ∀ i, Filter.Tendsto (fun n => yn n i) Filter.atTop (nhds (y₀ i)) := fun i =>
        ((continuous_apply i).continuousAt.tendsto.comp hx_tend).sub tendsto_const_nhds
      have hymin_tend : Filter.Tendsto ymin Filter.atTop (nhds x_anc) := by
        rw [← hy0_min]
        have haux : ∀ (s : Finset (Fin (k' + 1))) (hs : s.Nonempty),
            Filter.Tendsto (fun n => s.inf' hs (yn n)) Filter.atTop (nhds (s.inf' hs y₀)) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | @insert a s ha ih =>
            intro _; by_cases hs : s.Nonempty
            · simp only [Finset.inf'_insert hs]; exact (hyn_tend a).min (ih hs)
            · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simpa using hyn_tend a
        exact haux Finset.univ _
      have hymax_tend : Filter.Tendsto ymax Filter.atTop (nhds (x_anc + L₀)) := by
        rw [← hy0_max]
        have haux : ∀ (s : Finset (Fin (k' + 1))) (hs : s.Nonempty),
            Filter.Tendsto (fun n => s.sup' hs (yn n)) Filter.atTop (nhds (s.sup' hs y₀)) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | @insert a s ha ih =>
            intro _; by_cases hs : s.Nonempty
            · simp only [Finset.sup'_insert hs]; exact (hyn_tend a).max (ih hs)
            · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; simpa using hyn_tend a
        exact haux Finset.univ _
      have hLn_tend : Filter.Tendsto (fun n => ymax n - ymin n) Filter.atTop (nhds L₀) := by
        simpa using hymax_tend.sub hymin_tend
      have hcn_tend : Filter.Tendsto (fun n => (ymin n + ymax n) / 2) Filter.atTop (nhds (x_anc + L₀ / 2)) := by
        have := (hymin_tend.add hymax_tend).div_const 2
        have heq : (x_anc + (x_anc + L₀)) / 2 = x_anc + L₀ / 2 := by ring
        rwa [heq] at this
      have hev : ∀ᶠ n in Filter.atTop, ymax n - ymin n < θ :=
        hLn_tend.eventually (isOpen_Iio.mem_nhds hL0)
      have hU_ev : ∀ᶠ n in Filter.atTop,
          U_arc T θ (piOpen (k' + 1) (pxn n)) =
            ![(1 - (ymax n - ymin n) / θ) * Real.cos (2 * Real.pi * ((ymin n + ymax n) / 2) / T),
              (1 - (ymax n - ymin n) / θ) * Real.sin (2 * Real.pi * ((ymin n + ymax n) / 2) / T)] := by
        filter_upwards [hev] with n hn
        let An := supp (piOpen (k' + 1) (pxn n))
        let hAn := supp_nonempty (piOpen (k' + 1) (pxn n))
        obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (yn n)
        obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (yn n)
        have hAn_eq : An = Finset.univ.image (pxn n).2 := supp_piOpen (pxn n)
        have hmin_mem : (pxn n).2 i_min ∈ An := by rw [hAn_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hmax_mem : (pxn n).2 i_max ∈ An := by rw [hAn_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hrem_i : ∀ i : Fin (k' + 1), modRem T ((pxn n).2 i - (pxn n).2 i_min) = yn n i - ymin n := by
          intro i
          have hdiff : (pxn n).2 i - (pxn n).2 i_min = (yn n i - ymin n) + ((ki i - ki i_min : ℤ) : ℝ) * T := by
            dsimp only [ymin]; rw [hi_min]; dsimp [yn]; push_cast; ring
          rw [hdiff, modRem_add_int hT]
          have hnn : 0 ≤ yn n i - ymin n := sub_nonneg.mpr (Finset.inf'_le (yn n) (Finset.mem_univ i))
          have hlt : yn n i - ymin n < T := lt_of_le_of_lt (sub_le_sub_right (Finset.le_sup' (yn n) (Finset.mem_univ i)) _) (by linarith)
          have hfl : Int.floor ((yn n i - ymin n) / T) = 0 := by
            rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]
            exact ⟨div_nonneg hnn hT.le, (div_lt_one hT).mpr hlt⟩
          dsimp [modRem]; rw [hfl]; simp
        have hsp_min : arcSpanFrom T An hAn ((pxn n).2 i_min) = ymax n - ymin n := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ (fun z hz => ?_)
            rw [hAn_eq, Finset.mem_image] at hz; obtain ⟨i, _, rfl⟩ := hz
            rw [hrem_i i]; exact sub_le_sub_right (Finset.le_sup' (yn n) (Finset.mem_univ i)) _
          · calc ymax n - ymin n = yn n i_max - ymin n := by dsimp only [ymax]; rw [hi_max]
              _ = modRem T ((pxn n).2 i_max - (pxn n).2 i_min) := (hrem_i i_max).symm
              _ ≤ arcSpanFrom T An hAn ((pxn n).2 i_min) := Finset.le_sup' (f := fun z => modRem T (z - _)) hmax_mem
        have hLn_le : arcMinLen T An hAn ≤ ymax n - ymin n :=
          hsp_min ▸ Finset.inf'_le (fun z => arcSpanFrom T An hAn z) hmin_mem
        have hLn_lt : arcMinLen T An hAn < θ := lt_of_le_of_lt hLn_le hn
        let xn_anc := (Finset.exists_mem_eq_inf' hAn (fun z => arcSpanFrom T An hAn z)).choose
        have hxn_anc := (Finset.exists_mem_eq_inf' hAn (fun z => arcSpanFrom T An hAn z)).choose_spec
        have hmod0 : modRem T ((pxn n).2 i_min - xn_anc) = 0 :=
          arc_anchor_uniq hT hθT An hAn xn_anc ((pxn n).2 i_min) hxn_anc.1 hmin_mem
            (by rw [← hxn_anc.2]; exact hLn_lt) (by rw [hsp_min]; exact hn)
        have hLn_eq : arcMinLen T An hAn = ymax n - ymin n := by
          dsimp only [arcMinLen]; rw [hxn_anc.2, ← arc_span_congr hT An hAn xn_anc ((pxn n).2 i_min) hmod0, hsp_min]
        obtain ⟨k1, hk1⟩ := (arc_mod0_iff hT _).mp hmod0
        have hcenter : xn_anc + arcMinLen T An hAn / 2 = (ymin n + ymax n) / 2 + ((ki i_min - k1 : ℤ) : ℝ) * T := by
          rw [hLn_eq]; dsimp only [ymin]; rw [hi_min]; dsimp [yn]; push_cast; linarith
        have hcos : Real.cos (2 * Real.pi * (xn_anc + arcMinLen T An hAn / 2) / T) =
            Real.cos (2 * Real.pi * ((ymin n + ymax n) / 2) / T) := by
          have harg : 2 * Real.pi * (xn_anc + arcMinLen T An hAn / 2) / T =
              2 * Real.pi * ((ymin n + ymax n) / 2) / T + ((ki i_min - k1 : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [hcenter]; field_simp [hT.ne']
          rw [harg, Real.cos_add_int_mul_two_pi]
        have hsin : Real.sin (2 * Real.pi * (xn_anc + arcMinLen T An hAn / 2) / T) =
            Real.sin (2 * Real.pi * ((ymin n + ymax n) / 2) / T) := by
          have harg : 2 * Real.pi * (xn_anc + arcMinLen T An hAn / 2) / T =
              2 * Real.pi * ((ymin n + ymax n) / 2) / T + ((ki i_min - k1 : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [hcenter]; field_simp [hT.ne']
          rw [harg, Real.sin_add_int_mul_two_pi]
        have hUn : U_arc T θ (piOpen (k' + 1) (pxn n)) =
            ![(1 - arcMinLen T An hAn / θ) * Real.cos (2 * Real.pi * (xn_anc + arcMinLen T An hAn / 2) / T),
              (1 - arcMinLen T An hAn / θ) * Real.sin (2 * Real.pi * (xn_anc + arcMinLen T An hAn / 2) / T)] := by
          dsimp only [U_arc]; rw [if_pos hLn_lt]
        rw [hUn, hcos, hsin, hLn_eq]
      have hU0_eq : U_arc T θ (piOpen (k' + 1) px₀) =
          ![(1 - L₀ / θ) * Real.cos (2 * Real.pi * (x_anc + L₀ / 2) / T),
            (1 - L₀ / θ) * Real.sin (2 * Real.pi * (x_anc + L₀ / 2) / T)] := by
        dsimp only [U_arc]; rw [if_pos hL0]
      have hlim_vec : Filter.Tendsto
          (fun n => (![(1 - (ymax n - ymin n) / θ) * Real.cos (2 * Real.pi * ((ymin n + ymax n) / 2) / T),
                       (1 - (ymax n - ymin n) / θ) * Real.sin (2 * Real.pi * ((ymin n + ymax n) / 2) / T)] : Fin 2 → ℝ))
          Filter.atTop (nhds (U_arc T θ (piOpen (k' + 1) px₀))) := by
        rw [hU0_eq, tendsto_pi_nhds]; intro j; fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          exact (tendsto_const_nhds.sub (hLn_tend.div_const θ)).mul
            (Real.continuous_cos.continuousAt.tendsto.comp
              ((tendsto_const_nhds.mul hcn_tend).div_const T))
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact (tendsto_const_nhds.sub (hLn_tend.div_const θ)).mul
            (Real.continuous_sin.continuousAt.tendsto.comp
              ((tendsto_const_nhds.mul hcn_tend).div_const T))
      exact hlim_vec.congr' (hU_ev.mono (fun _ h => h.symm))
    · -- Case 2: L₀ ≥ θ! Then U_arc (piOpen px₀) = ![0, 0] and for every ε > 0, eventually ‖U_arc (piOpen (pxn n))‖ < ε!
      have hU0 : U_arc T θ (piOpen (k' + 1) px₀) = ![0, 0] := by
        dsimp only [U_arc]; rw [if_neg hL0]
      change Filter.Tendsto (fun n => U_arc T θ (piOpen (k' + 1) (pxn n))) Filter.atTop
        (nhds (U_arc T θ (piOpen (k' + 1) px₀)))
      rw [hU0, Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := min (θ * ε / 2) (θ / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ_lt_θ : δ < θ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hev : ∀ᶠ n in Filter.atTop, θ - δ < arcMinLen T (supp (piOpen (k' + 1) (pxn n)))
          (supp_nonempty (piOpen (k' + 1) (pxn n))) := by
        by_contra hnot
        have hfreq : ∃ᶠ n in Filter.atTop, arcMinLen T (supp (piOpen (k' + 1) (pxn n)))
            (supp_nonempty (piOpen (k' + 1) (pxn n))) ≤ θ - δ := by
          simpa only [not_lt] using Filter.not_eventually.mp hnot
        have hex_i : ∀ n, arcMinLen T (supp (piOpen (k' + 1) (pxn n)))
            (supp_nonempty (piOpen (k' + 1) (pxn n))) ≤ θ - δ →
            ∃ i : Fin (k' + 1), ∀ j : Fin (k' + 1), modRem T ((pxn n).2 j - (pxn n).2 i) ≤ θ - δ := by
          intro n hle
          let An := supp (piOpen (k' + 1) (pxn n))
          let hAn := supp_nonempty (piOpen (k' + 1) (pxn n))
          obtain ⟨x_anc, hx_anc, hsp⟩ := Finset.exists_mem_eq_inf' hAn (fun z => arcSpanFrom T An hAn z)
          have hAn_eq : supp (piOpen (k' + 1) (pxn n)) = Finset.univ.image (pxn n).2 := supp_piOpen (pxn n)
          rw [hAn_eq, Finset.mem_image] at hx_anc
          obtain ⟨i, _, hi⟩ := hx_anc
          refine ⟨i, fun j => ?_⟩
          have hj_mem : (pxn n).2 j ∈ An := by
            dsimp only [An]; rw [hAn_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          have h1 : modRem T ((pxn n).2 j - x_anc) ≤ arcSpanFrom T An hAn x_anc :=
            Finset.le_sup' (f := fun z => modRem T (z - x_anc)) hj_mem
          rw [hi]
          exact le_trans h1 (hsp.symm.trans_le hle)
        have hex_i0 : ∃ i₀ : Fin (k' + 1), ∀ N : ℕ, ∃ n ≥ N,
            ∀ j : Fin (k' + 1), modRem T ((pxn n).2 j - (pxn n).2 i₀) ≤ θ - δ := by
          by_contra hno
          push_neg at hno
          let Nmax : ℕ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun i => (hno i).choose)
          rw [Filter.frequently_atTop] at hfreq
          obtain ⟨n, hn_ge, hn_le⟩ := hfreq Nmax
          obtain ⟨i, hi⟩ := hex_i n hn_le
          have hNi : (hno i).choose ≤ Nmax := Finset.le_sup' (f := fun i => (hno i).choose) (Finset.mem_univ i)
          obtain ⟨j, hj⟩ := (hno i).choose_spec n (le_trans hNi hn_ge)
          linarith [hi j]
        obtain ⟨i₀, hi₀⟩ := hex_i0
        have hrem0 : ∀ j : Fin (k' + 1), modRem T (px₀.2 j - px₀.2 i₀) ≤ θ - δ := by
          intro j
          let diff0 : ℝ := px₀.2 j - px₀.2 i₀
          have hdtend : Filter.Tendsto (fun n => (pxn n).2 j - (pxn n).2 i₀) Filter.atTop (nhds diff0) :=
            ((continuous_apply j).continuousAt.tendsto.comp hx_tend).sub
              ((continuous_apply i₀).continuousAt.tendsto.comp hx_tend)
          have hclose : ∀ η : ℝ, 0 < η → ∃ k : ℤ, -η ≤ diff0 - (k : ℝ) * T ∧ diff0 - (k : ℝ) * T ≤ θ - δ + η := by
            intro η hη
            obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdtend) η hη
            obtain ⟨n, hn_ge, hn_rem⟩ := hi₀ N
            have h1 := hN n hn_ge
            rw [Real.dist_eq, abs_lt] at h1
            let kn : ℤ := Int.floor (((pxn n).2 j - (pxn n).2 i₀) / T)
            have hrem_n : ((pxn n).2 j - (pxn n).2 i₀) - (kn : ℝ) * T = modRem T ((pxn n).2 j - (pxn n).2 i₀) := by
              dsimp [modRem, kn]; ring
            have hnn := modRem_nonneg hT ((pxn n).2 j - (pxn n).2 i₀)
            have hle := hn_rem j
            exact ⟨kn, by linarith, by linarith⟩
          let η : ℝ := min (δ / 4) ((T - (θ - δ)) / 4)
          have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
          obtain ⟨k₀, hk0_lo, hk0_hi⟩ := hclose η hη_pos
          have hsame : ∀ η' : ℝ, 0 < η' → η' ≤ η →
              -η' ≤ diff0 - (k₀ : ℝ) * T ∧ diff0 - (k₀ : ℝ) * T ≤ θ - δ + η' := by
            intro η' hη' hη'_le
            obtain ⟨k, hk_lo, hk_hi⟩ := hclose η' hη'
            have hk_eq : k = k₀ := by
              have hdiff_lt : |((k - k₀ : ℤ) : ℝ)| < 1 := by
                have h1 : |((k - k₀ : ℤ) : ℝ) * T| < T := by
                  rw [abs_lt]; push_cast
                  have hη1 : η ≤ (T - (θ - δ)) / 4 := min_le_right _ _
                  constructor <;> linarith
                rw [abs_mul, abs_of_pos hT] at h1
                exact (mul_lt_iff_lt_one_left hT).mp (by linarith)
              have hlt1 : (k - k₀ : ℤ) < 1 := by exact_mod_cast (abs_lt.mp hdiff_lt).2
              have hgt1 : (-1 : ℤ) < k - k₀ := by exact_mod_cast (abs_lt.mp hdiff_lt).1
              omega
            subst hk_eq; exact ⟨hk_lo, hk_hi⟩
          have hlo : 0 ≤ diff0 - (k₀ : ℝ) * T := by
            by_contra hneg; push_neg at hneg
            let η' := min (-(diff0 - (k₀ : ℝ) * T) / 2) η
            have h := (hsame η' (lt_min (by linarith) hη_pos) (min_le_right _ _)).1
            linarith [min_le_left (-(diff0 - (k₀ : ℝ) * T) / 2) η]
          have hhi : diff0 - (k₀ : ℝ) * T ≤ θ - δ := by
            by_contra hgt; push_neg at hgt
            let η' := min ((diff0 - (k₀ : ℝ) * T - (θ - δ)) / 2) η
            have h := (hsame η' (lt_min (by linarith) hη_pos) (min_le_right _ _)).2
            linarith [min_le_left ((diff0 - (k₀ : ℝ) * T - (θ - δ)) / 2) η]
          have hfl : Int.floor (diff0 / T) = k₀ := by
            rw [Int.floor_eq_iff]
            have h1 : 0 ≤ (diff0 - (k₀ : ℝ) * T) / T := div_nonneg hlo hT.le
            have h2 : (diff0 - (k₀ : ℝ) * T) / T < 1 := (div_lt_one hT).mpr (by linarith)
            have hrew : (diff0 - (k₀ : ℝ) * T) / T = diff0 / T - (k₀ : ℝ) := by field_simp [hT.ne']
            rw [hrew] at h1 h2; exact ⟨by linarith, by linarith⟩
          dsimp [modRem]; rw [hfl]; dsimp [diff0] at hhi; linarith
        have hA₀_eq : supp (piOpen (k' + 1) px₀) = Finset.univ.image px₀.2 := supp_piOpen px₀
        have hi₀_mem : px₀.2 i₀ ∈ A₀ := by
          dsimp only [A₀]; rw [hA₀_eq]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
        have hsp_le : arcSpanFrom T A₀ hA₀ (px₀.2 i₀) ≤ θ - δ := by
          refine Finset.sup'_le _ _ (fun z hz => ?_)
          have hz' : z ∈ supp (piOpen (k' + 1) px₀) := hz
          rw [hA₀_eq, Finset.mem_image] at hz'
          obtain ⟨j, _, rfl⟩ := hz'
          exact hrem0 j
        have hL0_le : L₀ ≤ θ - δ :=
          le_trans (Finset.inf'_le (fun z => arcSpanFrom T A₀ hA₀ z) hi₀_mem) hsp_le
        linarith [not_lt.mp hL0]
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun n hn => ?_⟩
      have hgt := hN n hn
      rw [dist_pi_lt_iff hε]
      intro j
      let An := supp (piOpen (k' + 1) (pxn n))
      let hAn := supp_nonempty (piOpen (k' + 1) (pxn n))
      let Ln := arcMinLen T An hAn
      by_cases hLn : Ln < θ
      · have hrad : 0 ≤ 1 - Ln / θ := sub_nonneg.mpr ((div_le_one hθ0).mpr hLn.le)
        have hrad_lt : 1 - Ln / θ < ε := by
          have h1 : θ - Ln < δ := by linarith
          have h2 : δ ≤ θ * ε / 2 := min_le_left _ _
          have h3 : (θ - Ln) / θ < ε := by
            rw [div_lt_iff₀ hθ0]; linarith
          have h4 : 1 - Ln / θ = (θ - Ln) / θ := by field_simp [hθ0.ne']
          linarith
        have hUn : U_arc T θ (piOpen (k' + 1) (pxn n)) =
            ![(1 - Ln / θ) * Real.cos (2 * Real.pi * ((Finset.exists_mem_eq_inf' hAn (fun x => arcSpanFrom T An hAn x)).choose + Ln / 2) / T),
              (1 - Ln / θ) * Real.sin (2 * Real.pi * ((Finset.exists_mem_eq_inf' hAn (fun x => arcSpanFrom T An hAn x)).choose + Ln / 2) / T)] := by
          dsimp only [U_arc]; rw [if_pos hLn]
        rw [hUn]
        fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hrad]
          calc (1 - Ln / θ) * |Real.cos _| ≤ (1 - Ln / θ) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hrad
            _ = 1 - Ln / θ := mul_one _
            _ < ε := hrad_lt
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq, sub_zero, abs_mul,
            abs_of_nonneg hrad]
          calc (1 - Ln / θ) * |Real.sin _| ≤ (1 - Ln / θ) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hrad
            _ = 1 - Ln / θ := mul_one _
            _ < ε := hrad_lt
      · have hUn : U_arc T θ (piOpen (k' + 1) (pxn n)) = ![0, 0] := by
          dsimp only [U_arc]; rw [if_neg hLn]
        rw [hUn]
        fin_cases j <;> simpa using hε

theorem example7_2_periodic_arc {T θ : ℝ} (hT : 0 < T) (hθ0 : 0 < θ) (hθT : θ ≤ T / 2) :
    BellmanClosed (U_arc T θ) ∧ OpenSimplexContinuous (U_arc T θ) :=
  ⟨example7_2_bellman hT hθ0 hθT, example7_2_open_cont hT hθ0 hθT⟩

end

end FrontierRL.BellmanClosed177

namespace FrontierRL.BellmanClosed177.Certificate

open scoped BigOperators Classical
open FrontierRL.BellmanClosed177

noncomputable section


-- 1. Algebraic Foundations: Remark 1.1, Lemma 2.1, Lemma 2.3, Lemma 2.4
def algebraicFoundations : Prop :=
  (∀ ν : ProbLaw,
    ∃ (n : ℕ) (_ : 1 ≤ n) (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) (r : Fin n → ℝ),
      ν = mix p hp r (fun _ => dirac 0)) ∧
  (∀ (m : ℕ) (U : ProbLaw → Fin m → ℝ),
    BellmanClosed U ↔ TransInvConvexCongr U) ∧
  (∀ (C : Type) (S : ConvexSpace C), S.IsOpen → S.IsCancellative) ∧
  (∀ (E : Type) [AddCommGroup E] [Module ℝ E]
    (K : Set E) (hK : Convex ℝ K) (C : ConvexCongruence K hK),
    C.quotientSpace.IsCancellative →
    ∀ ν μ : K,
      C.rel ν μ ↔
        ν.1 - μ.1 ∈ Submodule.span ℝ {v : E | ∃ a b : K, C.rel a b ∧ v = a.1 - b.1})

theorem checkedAlgebraicFoundations : algebraicFoundations :=
  ⟨mdp_horizon_one_realization,
   fun _ U => bellmanClosed_iff_transInv_convexCongr U,
   fun _ S hopen => open_convexSpace_cancellative S hopen,
   fun _ _ _ _ _ C hcanc ν μ => cancellative_quotient_iff_mem_span C hcanc ν μ⟩

-- 2. Proposition 3.3: Choice-Free Borel Encoding F ↪ ℝ
def borelEncoding : Prop :=
  ∃ U : ProbLaw → Fin 1 → ℝ,
    Function.Injective U ∧
    BellmanClosed U ∧
    @Measurable ProbLaw (Fin 1 → ℝ) weakBorel inferInstance U

theorem checkedBorelEncoding : borelEncoding :=
  proposition3_3_borel_encoding

-- 3. Theorem 1: Complete Unrestricted Algebraic Characterization (I ↔ II ↔ III ↔ IV, Canonical Uniqueness, Realizability)
def theorem1AlgebraicBundle : Prop :=
  (∀ (m : ℕ) (U : ProbLaw → Fin m → ℝ),
    (BellmanClosed U ↔ TransInvConvexCongr U) ∧
    (TransInvConvexCongr U ↔
      ∃ (B : AffineExpectationBundle) (ι : Set.range B.eval → Fin m → ℝ),
        Function.Injective ι ∧ ∀ ν : ProbLaw, U ν = ι ⟨B.eval ν, ⟨ν, rfl⟩⟩) ∧
    (TransInvConvexCongr U ↔
      ∃ P : ExpectedUtilityPresheaf,
        ∀ ν μ : ProbLaw, U ν = U μ ↔
          ∃ _ : P.base.γ (suppNF ν) = P.base.γ (suppNF μ),
            ∀ f ∈ P.W (P.base.γ (suppNF ν)),
              P.expectOn _ f ν = P.expectOn _ f μ)) ∧
  (∀ (m : ℕ) (U : ProbLaw → Fin m → ℝ) (hU : TransInvConvexCongr U),
    (canonicalBundle hU).IsCanonical ∧
    ∀ (B' : AffineExpectationBundle),
      B'.IsCanonical →
      (∀ ν μ : ProbLaw, B'.eval ν = B'.eval μ ↔ U ν = U μ) →
      Nonempty (BundleIso (canonicalBundle hU) B') ∧
      Subsingleton (BundleIso (canonicalBundle hU) B')) ∧
  (∀ (m : ℕ), 1 ≤ m → ∀ B : AffineExpectationBundle,
    ∃ (U : ProbLaw → Fin m → ℝ) (ι : Set.range B.eval → Fin m → ℝ),
      BellmanClosed U ∧ Function.Injective ι ∧
      (∀ ν : ProbLaw, U ν = ι ⟨B.eval ν, ⟨ν, rfl⟩⟩) ∧
      (B.IsCanonical → ∀ hU : TransInvConvexCongr U, Nonempty (BundleIso (canonicalBundle hU) B))) ∧
  (∀ (m : ℕ), 1 ≤ m → ∀ P : ExpectedUtilityPresheaf,
    ∃ U : ProbLaw → Fin m → ℝ,
      BellmanClosed U ∧
      ∀ ν μ : ProbLaw, U ν = U μ ↔
        ∃ _ : P.base.γ (suppNF ν) = P.base.γ (suppNF μ),
          ∀ f ∈ P.W (P.base.γ (suppNF ν)), P.expectOn _ f ν = P.expectOn _ f μ)

theorem checkedTheorem1AlgebraicBundle : theorem1AlgebraicBundle :=
  ⟨fun _ U => theorem1_equiv U,
   fun _ _ hU => ⟨canonicalBundle_isCanonical hU, fun B' hB' hrep => canonicalBundle_unique_iso hU B' hB' hrep⟩,
   fun _ hm B => theorem1_realizability_bundle hm B,
   fun _ hm P => theorem1_realizability_presheaf hm P⟩

-- 4. Full Axiom-Free Borsuk-Ulam on Cube Boundaries and Non-Embeddability of Δ_{m+1} into ℝ^m
def borsukUlamSimplex : Prop :=
  (∀ (m : ℕ) (f : (Fin (m + 1) → ℝ) → (Fin m → ℝ)),
    ContinuousOn f (CubeBoundarySet (m + 1)) →
    ∃ x ∈ CubeBoundarySet (m + 1), f x = f (-x)) ∧
  (∀ (m : ℕ) (F : (Fin (m + 2) → ℝ) → (Fin m → ℝ)),
    ContinuousOn F (stdSimplex ℝ (Fin (m + 2))) →
    ¬ Set.InjOn F (stdSimplex ℝ (Fin (m + 2))))

theorem checkedBorsukUlamSimplex : borsukUlamSimplex :=
  ⟨borsuk_ulam_cube, no_continuous_inj_simplex⟩

-- 5. Lemma 4.2: Mixture Continuity Implies Global Cancellativity and Linear Quotient
def mixtureCancellativity : Prop :=
  ∀ (m : ℕ) (U : ProbLaw → Fin m → ℝ) (hB : BellmanClosed U),
    MixtureContinuous U →
    let hU := (bellmanClosed_iff_transInv_convexCongr U).mp hB
    let I : Submodule ℝ SignedMeas :=
      Submodule.span ℝ {v : SignedMeas | ∃ ν μ : ProbLaw, U ν = U μ ∧ v = ν.1 - μ.1}
    (globalCongr hU).quotientSpace.IsCancellative ∧
    I ≤ LinearMap.ker aug ∧
    (∀ r : ℝ, ∀ v ∈ I, shiftLin r v ∈ I) ∧
    (∀ ν μ : ProbLaw, U ν = U μ ↔ ν.1 - μ.1 ∈ I)

theorem checkedMixtureCancellativity : mixtureCancellativity :=
  fun _ U hB hM => mixtureContinuous_implies_cancellative U hB hM

-- 6. Lemma 4.3: Finite-Dimensional Translation-Invariant Continuous Function Spaces (Classification, Uniqueness, Converse)
def translationInvariantODE : Prop :=
  (∀ (d : ℕ) (W : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ W],
    Module.finrank ℝ W = d + 1 →
    (∀ g ∈ W, Continuous g) →
    (fun _ : ℝ => (1 : ℝ)) ∈ W →
    (∀ r : ℝ, ∀ g ∈ W, (fun x => g (x + r)) ∈ W) →
    (∀ g ∈ W, Differentiable ℝ g ∧ deriv g ∈ W) ∧
    (∃ (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ),
      (∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p) ∧
      ((0, 0) ∈ pairs) ∧
      (∑ p ∈ pairs.filter (fun p => p.2 = 0), mult p +
        2 * ∑ p ∈ pairs.filter (fun p => 0 < p.2), mult p = d + 1) ∧
      W = ExpPolySubspace pairs mult)) ∧
  (∀ (pairs₁ pairs₂ : Finset (ℝ × ℝ)) (mult₁ mult₂ : ℝ × ℝ → ℕ),
    (∀ p ∈ pairs₁, 0 ≤ p.2 ∧ 1 ≤ mult₁ p) →
    (∀ p ∈ pairs₂, 0 ≤ p.2 ∧ 1 ≤ mult₂ p) →
    ExpPolySubspace pairs₁ mult₁ = ExpPolySubspace pairs₂ mult₂ →
    pairs₁ = pairs₂ ∧ ∀ p ∈ pairs₁, mult₁ p = mult₂ p) ∧
  (∀ (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ),
    (∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p) →
    (0, 0) ∈ pairs →
    (fun _ : ℝ => (1 : ℝ)) ∈ ExpPolySubspace pairs mult ∧
    (∀ g ∈ ExpPolySubspace pairs mult, Continuous g) ∧
    (∀ r : ℝ, ∀ g ∈ ExpPolySubspace pairs mult, (fun x => g (x + r)) ∈ ExpPolySubspace pairs mult) ∧
    Module.Finite ℝ (ExpPolySubspace pairs mult))

theorem checkedTranslationInvariantODE : translationInvariantODE :=
  ⟨fun _ W _ hdim hcont hone htrans => lemma4_3_classification W hdim hcont hone htrans,
   lemma4_3_uniqueness,
   expPolySubspace_converse⟩

-- 7. Theorem 2: Complete Continuous Characterization (A ↔ B ↔ C) and Unique Matrix Exponential Recursion (4.2)
def theorem2ContinuousCharacterization : Prop :=
  (∀ (m : ℕ) (U : ProbLaw → Fin m → ℝ),
    ((BellmanClosed U ∧ FinParamContinuous U) ↔ (BellmanClosed U ∧ BoundedSuppWeakContinuous U)) ∧
    ((BellmanClosed U ∧ FinParamContinuous U) ↔ HasExpPolyRep U)) ∧
  (∀ (d : ℕ) (f : ℝ → Fin d → ℝ) (pairs : Finset (ℝ × ℝ)) (mult : ℝ × ℝ → ℕ),
    LinearIndependent ℝ (Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin d => fun x => f x j)) →
    (∀ p ∈ pairs, 0 ≤ p.2 ∧ 1 ≤ mult p) →
    (0, 0) ∈ pairs →
    Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j))) =
      ExpPolySubspace pairs mult →
    ∃! M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      (∀ j : Fin (d + 1), M 0 j = 0) ∧
      (∀ r x : ℝ, (matExp (r • M)).mulVec (Fin.cons 1 (f x)) = Fin.cons 1 (f (x + r))))

theorem checkedTheorem2ContinuousCharacterization : theorem2ContinuousCharacterization :=
  ⟨fun _ U => theorem2_continuous_characterization U,
   fun _ f pairs mult hli hvalid h00 hW_eq => expPoly_matrix_recursion f pairs mult hli hvalid h00 hW_eq⟩

-- 8. Theorem 3A and Corollary 3A.1: Weak Continuity (Pure Trigonometric Polynomials, Even d = 2r ≤ m, Scalar Constancy)
def theorem3AWeakContinuity : Prop :=
  (∀ (m : ℕ) (U : ProbLaw → Fin m → ℝ),
    (BellmanClosed U ∧ WeakContinuous U) ↔ HasPureTrigWeakRep U) ∧
  (∀ U : ProbLaw → Fin 1 → ℝ,
    (BellmanClosed U ∧ WeakContinuous U) ↔ ∃ c : Fin 1 → ℝ, ∀ ν : ProbLaw, U ν = c)

theorem checkedTheorem3AWeakContinuity : theorem3AWeakContinuity :=
  ⟨fun _ U => theorem3A_weakly_continuous U, corollary3A_1_scalar_weak⟩

-- 9. Theorem 3B and Corollary 3B.1: Wasserstein-p Continuity (1 ≤ p < ∞, α_j = 0, Degree ≤ ⌊p⌋, Scalar Rigidity)
def theorem3BWpContinuity : Prop :=
  (∀ (p : ℝ), 1 ≤ p → ∀ (m : ℕ) (U : ProbLaw → Fin m → ℝ),
    (BellmanClosed U ∧ WpContinuous p U) ↔ HasWpRep p U) ∧
  (∀ (p : ℝ), 1 ≤ p → ∀ (m d : ℕ) (f : ℝ → Fin d → ℝ) (pairs : Finset (ℝ × ℝ))
    (mult : ℝ × ℝ → ℕ) (ι : (Fin d → ℝ) → (Fin m → ℝ)),
    (∀ q ∈ pairs, 0 ≤ q.2 ∧ 1 ≤ mult q ∧ q.1 = 0 ∧ mult q ≤ Nat.floor p + 1) →
    (0, 0) ∈ pairs →
    Submodule.span ℝ (Set.insert (fun _ : ℝ => (1 : ℝ)) (Set.range (fun j : Fin d => fun x => f x j))) =
      ExpPolySubspace pairs mult →
    ContinuousOn ι (convexHull ℝ (Set.range f)) →
    WpContinuous p (fun ν => ι (fun j => expect (fun x => f x j) ν))) ∧
  (∀ (p : ℝ), 1 ≤ p → ∀ U : ProbLaw → Fin 1 → ℝ,
    (BellmanClosed U ∧ WpContinuous p U) ↔
      (∃ c : ℝ, ∀ ν : ProbLaw, U ν 0 = c) ∨
      (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι (expect id ν)))

theorem checkedTheorem3BWpContinuity : theorem3BWpContinuity :=
  ⟨fun _ hp1 _ U => theorem3B_Wp_continuous hp1 U,
   fun _ hp1 _ _ f pairs mult ι hv h00 hW hcont =>
     wpContinuous_of_euclidean_continuous hp1 f pairs mult ι hv h00 hW hcont,
   fun _ hp1 U => corollary3B_1_scalar_Wp hp1 U⟩

-- 10. Lemma 6.1: Dense Positive Combinations of Incommensurable Reals
def incommensurableDensity : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → (∀ q : ℚ, a / b ≠ q) →
    Dense {x : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ x = (m : ℝ) * a - (n : ℝ) * b}

theorem checkedIncommensurableDensity : incommensurableDensity :=
  fun _ _ ha hb hirr => dense_pos_comb_incommensurable ha hb hirr

-- 11. Theorem 4: Complete Five-Family Dichotomy for Scalar Open-Simplex-Continuous Bellman-Closed Maps
def theorem4ScalarDichotomy : Prop :=
  ∀ U : ProbLaw → Fin 1 → ℝ,
    (BellmanClosed U ∧ OpenSimplexContinuous U) ↔
      (∃ c : ℝ, ∀ ν : ProbLaw, U ν 0 = c) ∨
      (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι (expect id ν)) ∨
      (∃ (α : ℝ) (_ : α ≠ 0) (ι : ℝ → ℝ), Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι ((1 / α) * Real.log (expect (fun x => Real.exp (α * x)) ν))) ∨
      (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι (suppMin ν)) ∨
      (∃ ι : ℝ → ℝ, Continuous ι ∧ (StrictMono ι ∨ StrictAnti ι) ∧
        ∀ ν : ProbLaw, U ν 0 = ι (suppMax ν))

theorem checkedTheorem4ScalarDichotomy : theorem4ScalarDichotomy :=
  theorem4_scalar_open_simplex_dichotomy

-- 12. Section 7: Closed-Form Vector Families (m ≥ 2) and Canonical Fiber-Dimension Drop
def section7VectorFamilies : Prop :=
  (BellmanClosed U_bottom1 ∧ ¬ OpenSimplexContinuous U_bottom1) ∧
  (∀ (T θ : ℝ), 0 < T → 0 < θ → θ ≤ T / 2 →
    BellmanClosed (U_arc T θ) ∧ OpenSimplexContinuous (U_arc T θ)) ∧
  (∀ θ : ℝ, 0 < θ →
    BellmanClosed (U_trunc θ) ∧ OpenSimplexContinuous (U_trunc θ)) ∧
  (∀ (θ : ℝ) (hθ : 0 < θ),
    BellmanClosed (U_hyb θ) ∧ OpenSimplexContinuous (U_hyb θ) ∧
    let hU := (bellmanClosed_iff_transInv_convexCongr (U_hyb θ)).mp
      (example7_3_hybrid_bellman_and_open_cont hθ).1
    ∃ s₁ s₂ : CanonS hU,
      Module.finrank ℝ (canonV hU s₁) = 2 ∧ Module.finrank ℝ (canonV hU s₂) = 1)

theorem checkedSection7VectorFamilies : section7VectorFamilies :=
  ⟨example7_1_bottom1,
   fun _ _ hT hθ0 hθT => example7_2_periodic_arc hT hθ0 hθT,
   fun _ hθ => example7_3_truncated_range hθ,
   fun _ hθ => ⟨(example7_3_hybrid_bellman_and_open_cont hθ).1,
     (example7_3_hybrid_bellman_and_open_cont hθ).2,
     example7_3_hybrid_fiber_drop hθ⟩⟩

end

end FrontierRL.BellmanClosed177.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.BellmanClosed177.Certificate.algebraicFoundations := FrontierRL.BellmanClosed177.Certificate.checkedAlgebraicFoundations
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedAlgebraicFoundations
example : FrontierRL.BellmanClosed177.Certificate.borelEncoding := FrontierRL.BellmanClosed177.Certificate.checkedBorelEncoding
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedBorelEncoding
example : FrontierRL.BellmanClosed177.Certificate.theorem1AlgebraicBundle := FrontierRL.BellmanClosed177.Certificate.checkedTheorem1AlgebraicBundle
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedTheorem1AlgebraicBundle
example : FrontierRL.BellmanClosed177.Certificate.borsukUlamSimplex := FrontierRL.BellmanClosed177.Certificate.checkedBorsukUlamSimplex
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedBorsukUlamSimplex
example : FrontierRL.BellmanClosed177.Certificate.mixtureCancellativity := FrontierRL.BellmanClosed177.Certificate.checkedMixtureCancellativity
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedMixtureCancellativity
example : FrontierRL.BellmanClosed177.Certificate.translationInvariantODE := FrontierRL.BellmanClosed177.Certificate.checkedTranslationInvariantODE
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedTranslationInvariantODE
example : FrontierRL.BellmanClosed177.Certificate.theorem2ContinuousCharacterization := FrontierRL.BellmanClosed177.Certificate.checkedTheorem2ContinuousCharacterization
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedTheorem2ContinuousCharacterization
example : FrontierRL.BellmanClosed177.Certificate.theorem3AWeakContinuity := FrontierRL.BellmanClosed177.Certificate.checkedTheorem3AWeakContinuity
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedTheorem3AWeakContinuity
example : FrontierRL.BellmanClosed177.Certificate.theorem3BWpContinuity := FrontierRL.BellmanClosed177.Certificate.checkedTheorem3BWpContinuity
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedTheorem3BWpContinuity
example : FrontierRL.BellmanClosed177.Certificate.incommensurableDensity := FrontierRL.BellmanClosed177.Certificate.checkedIncommensurableDensity
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedIncommensurableDensity
example : FrontierRL.BellmanClosed177.Certificate.theorem4ScalarDichotomy := FrontierRL.BellmanClosed177.Certificate.checkedTheorem4ScalarDichotomy
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedTheorem4ScalarDichotomy
example : FrontierRL.BellmanClosed177.Certificate.section7VectorFamilies := FrontierRL.BellmanClosed177.Certificate.checkedSection7VectorFamilies
#print axioms FrontierRL.BellmanClosed177.Certificate.checkedSection7VectorFamilies

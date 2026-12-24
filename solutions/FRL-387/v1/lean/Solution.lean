import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter

-- ===== Stage1a_Env.lean =====
namespace FrontierRL.SignedSSP387

-- Section 1: Augmented State Space and Finite Probability Distributions

inductive AugState (S : ℕ) where
  | state (s : Fin S)
  | goal
  deriving DecidableEq

namespace AugState

def toEquivOption (S : ℕ) : AugState S ≃ Option (Fin S) where
  toFun
    | .state s => some s
    | .goal => none
  invFun
    | some s => .state s
    | none => .goal
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (S : ℕ) : Fintype (AugState S) :=
  Fintype.ofEquiv (Option (Fin S)) (toEquivOption S).symm

instance (S : ℕ) : Nonempty (AugState S) := ⟨.goal⟩

instance (S : ℕ) : MeasurableSpace (AugState S) := ⊤

instance (S : ℕ) : DiscreteMeasurableSpace (AugState S) := ⟨fun _ => trivial⟩

lemma card_eq (S : ℕ) : Fintype.card (AugState S) = S + 1 := by
  rw [Fintype.card_congr (toEquivOption S), Fintype.card_option, Fintype.card_fin]

lemma sum_eq {S : ℕ} {M : Type*} [AddCommMonoid M] (f : AugState S → M) :
    ∑ x : AugState S, f x = f .goal + ∑ s : Fin S, f (.state s) := by
  rw [← Equiv.sum_comp (toEquivOption S).symm, Fintype.sum_option]
  rfl

def extZero {S : ℕ} (f : Fin S → ℝ) : AugState S → ℝ
  | .state s => f s
  | .goal => 0

@[simp] lemma extZero_state {S : ℕ} (f : Fin S → ℝ) (s : Fin S) :
    extZero f (.state s) = f s := rfl

@[simp] lemma extZero_goal {S : ℕ} (f : Fin S → ℝ) :
    extZero f .goal = 0 := rfl

end AugState

-- Cast-free vector snoc helper

def snocVec {α : Type*} {n : ℕ} (v : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i => if h : i.1 < n then v ⟨i.1, h⟩ else x

@[simp] lemma snocVec_lt {α : Type*} {n : ℕ} (v : Fin n → α) (x : α)
    (i : Fin (n + 1)) (h : i.1 < n) :
    snocVec v x i = v ⟨i.1, h⟩ := by
  simp [snocVec, h]

@[simp] lemma snocVec_last {α : Type*} {n : ℕ} (v : Fin n → α) (x : α)
    (i : Fin (n + 1)) (h : i.1 = n) :
    snocVec v x i = x := by
  have hnot : ¬ i.1 < n := by omega
  simp [snocVec, hnot]

-- Finite probability distributions and discrete variance

def IsDist {α : Type*} [Fintype α] (q : α → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1

def dot {α : Type*} [Fintype α] (q f : α → ℝ) : ℝ :=
  ∑ x, q x * f x

def varDist {α : Type*} [Fintype α] (q f : α → ℝ) : ℝ :=
  ∑ x, q x * (f x - dot q f) ^ 2

lemma IsDist.le_one {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q) (x : α) :
    q x ≤ 1 := by
  calc q x ≤ ∑ y, q y := Finset.single_le_sum (fun y _ => hq.1 y) (Finset.mem_univ x)
    _ = 1 := hq.2

lemma dot_const {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q) (c : ℝ) :
    dot q (fun _ => c) = c := by
  simp [dot, ← Finset.sum_mul, hq.2]

lemma dot_add {α : Type*} [Fintype α] (q f g : α → ℝ) :
    dot q (fun x => f x + g x) = dot q f + dot q g := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_sub {α : Type*} [Fintype α] (q f g : α → ℝ) :
    dot q (fun x => f x - g x) = dot q f - dot q g := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul {α : Type*} [Fintype α] (q f : α → ℝ) (c : ℝ) :
    dot q (fun x => c * f x) = c * dot q f := by
  simp only [dot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma dot_mono {α : Type*} [Fintype α] {q f g : α → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hfg : ∀ x, f x ≤ g x) : dot q f ≤ dot q g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hq x)

lemma abs_dot_le {α : Type*} [Fintype α] {q f : α → ℝ} (hq : IsDist q) {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) : |dot q f| ≤ B := by
  calc |dot q f| ≤ ∑ x, |q x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, q x * |f x| := by
      refine Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hq.1 x)]
    _ ≤ ∑ x, q x * B := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hq.1 x)
    _ = B := by rw [← Finset.sum_mul, hq.2, one_mul]

lemma varDist_nonneg {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q) (f : α → ℝ) :
    0 ≤ varDist q f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 x) (sq_nonneg _)

lemma varDist_eq_dot_sq_sub {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q) (f : α → ℝ) :
    varDist q f = dot q (fun x => f x ^ 2) - (dot q f) ^ 2 := by
  have h1 : ∀ x, q x * (f x - dot q f) ^ 2 =
      q x * f x ^ 2 - 2 * dot q f * (q x * f x) + q x * (dot q f) ^ 2 := by
    intro x; ring
  simp only [varDist, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hq.2, one_mul]
  change dot q (fun x => f x ^ 2) - 2 * dot q f * dot q f + (dot q f) ^ 2 = _
  ring

lemma varDist_le_dot_sub_sq {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q)
    (f : α → ℝ) (c : ℝ) :
    varDist q f ≤ dot q (fun x => (f x - c) ^ 2) := by
  have h1 : dot q (fun x => (f x - c) ^ 2) = varDist q f + (dot q f - c) ^ 2 := by
    rw [varDist_eq_dot_sq_sub hq]
    have hexp : ∀ x, q x * (f x - c) ^ 2 = q x * f x ^ 2 - 2 * c * (q x * f x) + q x * c ^ 2 := by
      intro x; ring
    simp only [dot, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hq.2, one_mul]
    ring
  linarith [sq_nonneg (dot q f - c)]

lemma varDist_le_sq_bound {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q)
    {f : α → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    varDist q f ≤ B ^ 2 := by
  calc varDist q f ≤ dot q (fun x => (f x - 0) ^ 2) := varDist_le_dot_sub_sq hq f 0
    _ = dot q (fun x => f x ^ 2) := by simp [dot]
    _ ≤ dot q (fun _ => B ^ 2) := dot_mono hq.1 fun x => by
      have := hf x
      nlinarith [abs_le.mp this]
    _ = B ^ 2 := dot_const hq _

lemma varDist_sub_le {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q) (f g : α → ℝ) :
    varDist q (fun x => f x - g x) ≤ 2 * varDist q f + 2 * varDist q g := by
  simp only [varDist, dot_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hq0 := hq.1 x
  nlinarith [sq_nonneg ((f x - dot q f) + (g x - dot q g))]

lemma varDist_sq_le {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q)
    {f : α → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    varDist q (fun x => f x ^ 2) ≤ 4 * B ^ 2 * varDist q f := by
  have hdot : |dot q f| ≤ B := abs_dot_le hq hf
  calc varDist q (fun x => f x ^ 2)
      ≤ dot q (fun x => (f x ^ 2 - (dot q f) ^ 2) ^ 2) :=
        varDist_le_dot_sub_sq hq (fun x => f x ^ 2) ((dot q f) ^ 2)
    _ ≤ dot q (fun x => 4 * B ^ 2 * (f x - dot q f) ^ 2) := by
        refine dot_mono hq.1 fun x => ?_
        have hsum : |f x + dot q f| ≤ 2 * B := by
          calc |f x + dot q f| ≤ |f x| + |dot q f| := abs_add_le _ _
            _ ≤ B + B := add_le_add (hf x) hdot
            _ = 2 * B := by ring
        have hsq : (f x + dot q f) ^ 2 ≤ 4 * B ^ 2 := by
          have := abs_le.mp hsum
          nlinarith
        have hfac : (f x ^ 2 - (dot q f) ^ 2) ^ 2 = (f x + dot q f) ^ 2 * (f x - dot q f) ^ 2 := by
          ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = 4 * B ^ 2 * varDist q f := by
        simpa [varDist] using dot_smul q (fun x => (f x - dot q f) ^ 2) (4 * B ^ 2)

lemma varDist_telescoping_id {α : Type*} [Fintype α] {q : α → ℝ} (hq : IsDist q)
    (h : α → ℝ) (c : ℝ) :
    varDist q h = (dot q (fun x => h x ^ 2) - c ^ 2) + (c + dot q h) * (c - dot q h) := by
  rw [varDist_eq_dot_sq_sub hq]
  ring

-- Discrete probability measure from a finite distribution

noncomputable def distMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (q : α → ℝ) : Measure α :=
  ∑ x, ENNReal.ofReal (q x) • Measure.dirac x

lemma distMeasure_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (q : α → ℝ) (s : Set α) :
    distMeasure q s = ∑ x, ENNReal.ofReal (q x) * s.indicator 1 x := by
  simp [distMeasure, Measure.finset_sum_apply, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]

lemma distMeasure_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [DecidableEq α] (q : α → ℝ) (x : α) :
    distMeasure q {x} = ENNReal.ofReal (q x) := by
  rw [distMeasure_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [Set.indicator_of_notMem, hyx]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

lemma isProbabilityMeasure_distMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {q : α → ℝ} (hq : IsDist q) :
    IsProbabilityMeasure (distMeasure q) := by
  constructor
  rw [distMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hq.1 x), hq.2, ENNReal.ofReal_one]

lemma lintegral_distMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [DecidableEq α] (q : α → ℝ) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂distMeasure q = ∑ x, ENNReal.ofReal (q x) * f x := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [distMeasure_singleton, mul_comm]

lemma integral_distMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [DecidableEq α] {q : α → ℝ} (hq : IsDist q) (f : α → ℝ) :
    ∫ x, f x ∂distMeasure q = dot q f := by
  haveI : IsProbabilityMeasure (distMeasure q) := isProbabilityMeasure_distMeasure hq
  rw [integral_fintype _ (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Measure.real, distMeasure_singleton, ENNReal.toReal_ofReal (hq.1 x), smul_eq_mul]

-- Section 2: Infinite Product Space Splitting for Stationary Step Measures

section InfSplit

variable {X : Type*} [MeasurableSpace X]

noncomputable def infMeasure (ν : Measure X) [IsProbabilityMeasure ν] : Measure (ℕ → X) :=
  Measure.infinitePi (fun _ : ℕ => ν)

instance (ν : Measure X) [IsProbabilityMeasure ν] : IsProbabilityMeasure (infMeasure ν) := by
  unfold infMeasure; infer_instance

def prefixEnv (k : ℕ) (ω : ℕ → X) : Fin k → X := fun i => ω i.1

def shiftEnv (k : ℕ) (ω : ℕ → X) : ℕ → X := fun t => ω (t + k)

def mergeEnv (k : ℕ) (p : (Fin k → X) × (ℕ → X)) : ℕ → X :=
  fun n => if h : n < k then p.1 ⟨n, h⟩ else p.2 (n - k)

def splitEnvEquiv (k : ℕ) : (ℕ → X) ≃ᵐ (Fin k → X) × (ℕ → X) where
  toFun ω := (prefixEnv k ω, shiftEnv k ω)
  invFun := mergeEnv k
  left_inv ω := by
    funext n
    by_cases h : n < k
    · simp [mergeEnv, prefixEnv, h]
    · simp [mergeEnv, shiftEnv, h, Nat.sub_add_cancel (Nat.le_of_not_lt h)]
  right_inv p := by
    rcases p with ⟨w, ω⟩
    refine Prod.ext (funext fun i => ?_) (funext fun t => ?_)
    · change mergeEnv k (w, ω) i.1 = w i
      unfold mergeEnv
      rw [dif_pos i.2]
    · change mergeEnv k (w, ω) (t + k) = ω t
      have hnot : ¬ t + k < k := by omega
      unfold mergeEnv
      rw [dif_neg hnot, Nat.add_sub_cancel]
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_lambda _ fun i => measurable_pi_apply i.1
    · exact measurable_pi_lambda _ fun t => measurable_pi_apply (t + k)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun n => ?_
    change Measurable (fun p : (Fin k → X) × (ℕ → X) => mergeEnv k p n)
    by_cases h : n < k
    · simp only [mergeEnv, dif_pos h]
      exact (measurable_pi_apply (⟨n, h⟩ : Fin k)).comp measurable_fst
    · simp only [mergeEnv, dif_neg h]
      exact (measurable_pi_apply (n - k)).comp measurable_snd

lemma measurePreserving_splitEnvEquiv_symm (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving (splitEnvEquiv (X := X) k).symm
      ((Measure.pi (fun _ : Fin k => ν)).prod (infMeasure ν)) (infMeasure ν) where
  measurable := (splitEnvEquiv k).symm.measurable
  map_eq := by
    refine Measure.eq_infinitePi (fun _ => ν) fun s t ht => ?_
    rw [Measure.map_apply (splitEnvEquiv k).symm.measurable (.pi s.countable_toSet ht)]
    let t₁ : Fin k → Set X := fun i => if i.1 ∈ s then t i.1 else Set.univ
    let s₂ : Finset ℕ := (s.filter (fun n => k ≤ n)).image (fun n => n - k)
    let t₂ : ℕ → Set X := fun m => t (m + k)
    have hpre : (splitEnvEquiv (X := X) k).symm ⁻¹' ((s : Set ℕ).pi t) =
        (Set.univ.pi t₁) ×ˢ ((s₂ : Set ℕ).pi t₂) := by
      ext ⟨w, ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        Set.mem_univ, forall_const, t₁, s₂, t₂, Finset.mem_image, Finset.mem_filter]
      change (∀ i ∈ s, mergeEnv k (w, ω) i ∈ t i) ↔ _
      constructor
      · intro h
        refine ⟨fun i => ?_, fun m hm => ?_⟩
        · by_cases hi : i.1 ∈ s
          · rw [if_pos hi]
            have := h i.1 hi
            unfold mergeEnv at this
            rwa [dif_pos i.2] at this
          · simp [hi]
        · rcases hm with ⟨n, ⟨hns, hkn⟩, rfl⟩
          have hnot : ¬ n < k := not_lt.mpr hkn
          have hsub : n - k + k = n := Nat.sub_add_cancel hkn
          rw [hsub]
          have := h n hns
          unfold mergeEnv at this
          rwa [dif_neg hnot] at this
      · rintro ⟨h₁, h₂⟩ n hns
        by_cases hnk : n < k
        · unfold mergeEnv
          rw [dif_pos hnk]
          have := h₁ ⟨n, hnk⟩
          simpa [hns] using this
        · have hkn : k ≤ n := Nat.le_of_not_lt hnk
          have hsub : n - k + k = n := Nat.sub_add_cancel hkn
          unfold mergeEnv
          rw [dif_neg hnk]
          have := h₂ (n - k) ⟨n, ⟨hns, hkn⟩, rfl⟩
          rwa [hsub] at this
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    unfold infMeasure
    rw [Measure.infinitePi_pi]
    · have hprod₁ : (∏ i : Fin k, ν (t₁ i)) = ∏ n ∈ s.filter (fun n => n < k), ν (t n) := by
        have h_eq : ∏ i : Fin k, ν (t₁ i) =
            ∏ n ∈ Finset.range k, if n ∈ s then ν (t n) else 1 := by
          rw [← Fin.prod_univ_eq_prod_range (fun n => if n ∈ s then ν (t n) else 1) k]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i.1 ∈ s <;> simp [t₁, hi]
        rw [h_eq, Finset.prod_ite, Finset.prod_const_one, mul_one]
        have hset_eq : (Finset.range k).filter (fun n => n ∈ s) = s.filter (fun n => n < k) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_range]
          tauto
        rw [hset_eq]
      have hprod₂ : (∏ m ∈ s₂, ν (t₂ m)) = ∏ n ∈ s.filter (fun n => k ≤ n), ν (t n) := by
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun n hn => ?_
          simp only [Finset.mem_filter] at hn
          dsimp only [t₂]
          rw [Nat.sub_add_cancel hn.2]
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
          dsimp only at hab
          omega
      rw [hprod₁, hprod₂, ← Finset.prod_union]
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext n
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hnk : n < k
          · exact Or.inl ⟨h, hnk⟩
          · exact Or.inr ⟨h, Nat.le_of_not_lt hnk⟩
      · rw [Finset.disjoint_filter]
        intro n _ h1 h2; omega
    · intro m hm
      simp only [s₂, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨n, ⟨hns, hkn⟩, rfl⟩
      simpa [t₂, Nat.sub_add_cancel hkn] using ht n hns

lemma measurePreserving_splitEnvEquiv (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving (splitEnvEquiv (X := X) k)
      (infMeasure ν) ((Measure.pi (fun _ : Fin k => ν)).prod (infMeasure ν)) :=
  (measurePreserving_splitEnvEquiv_symm ν k).symm

lemma measurePreserving_prefixEnv (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving (prefixEnv (X := X) k)
      (infMeasure ν) (Measure.pi (fun _ : Fin k => ν)) :=
  MeasurePreserving.comp MeasureTheory.measurePreserving_fst
    (measurePreserving_splitEnvEquiv ν k)

lemma lintegral_infMeasure_split [Fintype X] [DiscreteMeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ)
    (f : (Fin k → X) → (ℕ → X) → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, f (prefixEnv k ω) (shiftEnv k ω) ∂infMeasure ν =
      ∑ w : Fin k → X, (Measure.pi (fun _ : Fin k => ν) {w}) *
        ∫⁻ ω', f w ω' ∂infMeasure ν := by
  have hmp := measurePreserving_splitEnvEquiv ν k
  have h1 : ∫⁻ ω, f (prefixEnv k ω) (shiftEnv k ω) ∂infMeasure ν =
      ∫⁻ p, Function.uncurry f p ∂((Measure.pi (fun _ : Fin k => ν)).prod (infMeasure ν)) := by
    rw [← hmp.lintegral_comp hf]
    rfl
  rw [h1, lintegral_prod _ hf.aemeasurable, lintegral_fintype]
  refine Finset.sum_congr rfl fun w _ => by rw [mul_comm]; rfl

lemma integral_infMeasure_split [Fintype X] [DiscreteMeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ)
    (f : (Fin k → X) → (ℕ → X) → ℝ)
    (hf : Integrable (Function.uncurry f)
      ((Measure.pi (fun _ : Fin k => ν)).prod (infMeasure ν))) :
    ∫ ω, f (prefixEnv k ω) (shiftEnv k ω) ∂infMeasure ν =
      ∑ w : Fin k → X, (Measure.pi (fun _ : Fin k => ν)).real {w} *
        ∫ ω', f w ω' ∂infMeasure ν := by
  have hmp := measurePreserving_splitEnvEquiv ν k
  have h1 : ∫ ω, f (prefixEnv k ω) (shiftEnv k ω) ∂infMeasure ν =
      ∫ p, Function.uncurry f p ∂((Measure.pi (fun _ : Fin k => ν)).prod (infMeasure ν)) := by
    rw [← hmp.integral_comp' (f := splitEnvEquiv k) (g := Function.uncurry f)]
    rfl
  rw [h1, integral_prod _ hf, integral_fintype _ Integrable.of_finite]
  refine Finset.sum_congr rfl fun w _ => by simp [smul_eq_mul]

lemma lintegral_infMeasure_prefix [Fintype X] [DiscreteMeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ)
    (f : (Fin k → X) → ℝ≥0∞) :
    ∫⁻ ω, f (prefixEnv k ω) ∂infMeasure ν =
      ∑ w : Fin k → X, (Measure.pi (fun _ : Fin k => ν) {w}) * f w := by
  have h := lintegral_infMeasure_split ν k (fun w _ => f w)
    ((Measurable.of_discrete).comp measurable_fst)
  simpa [lintegral_const, measure_univ, mul_one] using h

lemma integral_infMeasure_prefix [Fintype X] [DiscreteMeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ)
    (f : (Fin k → X) → ℝ) :
    ∫ ω, f (prefixEnv k ω) ∂infMeasure ν =
      ∑ w : Fin k → X, (Measure.pi (fun _ : Fin k => ν)).real {w} * f w := by
  have hmp := measurePreserving_prefixEnv ν k
  have h1 : ∫ ω, f (prefixEnv k ω) ∂infMeasure ν =
      ∫ w, f w ∂Measure.pi (fun _ : Fin k => ν) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable]
  rw [h1, integral_fintype _ Integrable.of_finite]
  refine Finset.sum_congr rfl fun w _ => by simp [smul_eq_mul]

lemma measure_pi_singleton {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (w : ∀ i, α i) :
    Measure.pi μ {w} = ∏ i, μ i {w i} := by
  have hset : ({w} : Set (∀ i, α i)) = Set.univ.pi (fun i => {w i}) := by
    ext x
    simp [funext_iff]
  rw [hset, Measure.pi_pi]

end InfSplit

-- Section 3: Signed-Reward Stochastic-Path MDP Model

structure SignedSSP (S A : ℕ) where
  s₀ : Fin S
  r : Fin S → Fin A → ℝ
  r_bound : ∀ s a, |r s a| ≤ 1
  P : Fin S → Fin A → AugState S → ℝ
  P_nonneg : ∀ s a s', 0 ≤ P s a s'
  P_sum : ∀ s a, ∑ s', P s a s' = 1

namespace SignedSSP

variable {S A : ℕ} (M : SignedSSP S A)

lemma P_isDist (s : Fin S) (a : Fin A) : IsDist (M.P s a) :=
  ⟨M.P_nonneg s a, M.P_sum s a⟩

abbrev StepTable (S A : ℕ) := Fin S × Fin A → AugState S

abbrev EpEnv (S A : ℕ) := ℕ → StepTable S A

noncomputable def transMeasure (s : Fin S) (a : Fin A) : Measure (AugState S) :=
  distMeasure (M.P s a)

instance (s : Fin S) (a : Fin A) : IsProbabilityMeasure (M.transMeasure s a) :=
  isProbabilityMeasure_distMeasure (M.P_isDist s a)

noncomputable def stepMeasure : Measure (StepTable S A) :=
  Measure.pi (fun sa : Fin S × Fin A => M.transMeasure sa.1 sa.2)

instance : IsProbabilityMeasure M.stepMeasure := by
  unfold stepMeasure; infer_instance

noncomputable def epEnvMeasure : Measure (EpEnv S A) :=
  infMeasure M.stepMeasure

instance : IsProbabilityMeasure M.epEnvMeasure := by
  unfold epEnvMeasure; infer_instance

lemma lintegral_stepMeasure_eval (s : Fin S) (a : Fin A) (g : AugState S → ℝ≥0∞) :
    ∫⁻ x, g (x (s, a)) ∂M.stepMeasure = ∑ y : AugState S, ENNReal.ofReal (M.P s a y) * g y := by
  have hmp : MeasurePreserving (Function.eval (s, a)) M.stepMeasure (M.transMeasure s a) :=
    measurePreserving_eval (fun sa : Fin S × Fin A => M.transMeasure sa.1 sa.2) (s, a)
  rw [← lintegral_distMeasure, ← transMeasure, ← hmp.map_eq,
    lintegral_map Measurable.of_discrete hmp.measurable]

lemma integral_stepMeasure_eval (s : Fin S) (a : Fin A) (g : AugState S → ℝ) :
    ∫ x, g (x (s, a)) ∂M.stepMeasure = dot (M.P s a) g := by
  have hmp : MeasurePreserving (Function.eval (s, a)) M.stepMeasure (M.transMeasure s a) :=
    measurePreserving_eval (fun sa : Fin S × Fin A => M.transMeasure sa.1 sa.2) (s, a)
  rw [← integral_distMeasure (M.P_isDist s a), ← transMeasure, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]

lemma sum_stepMeasure_eval_ennreal (s : Fin S) (a : Fin A) (g : AugState S → ℝ≥0∞) :
    ∑ x : StepTable S A, M.stepMeasure {x} * g (x (s, a)) =
      ∑ y : AugState S, ENNReal.ofReal (M.P s a y) * g y := by
  rw [← lintegral_stepMeasure_eval M s a g, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

lemma sum_stepMeasure_eval_real (s : Fin S) (a : Fin A) (g : AugState S → ℝ) :
    ∑ x : StepTable S A, M.stepMeasure.real {x} * g (x (s, a)) = dot (M.P s a) g := by
  rw [← integral_stepMeasure_eval M s a g, integral_fintype _ Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => by simp [smul_eq_mul]

lemma sum_pi_one_step_ennreal (g : StepTable S A → ℝ≥0∞) :
    ∑ w : Fin 1 → StepTable S A, (Measure.pi (fun _ : Fin 1 => M.stepMeasure) {w}) * g (w 0) =
      ∑ x : StepTable S A, M.stepMeasure {x} * g x := by
  let e : StepTable S A ≃ (Fin 1 → StepTable S A) :=
    { toFun := fun x _ => x
      invFun := fun w => w 0
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun i => by fin_cases i; rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measure_pi_singleton, Fin.prod_univ_one]
  rfl

lemma sum_pi_one_step_real (g : StepTable S A → ℝ) :
    ∑ w : Fin 1 → StepTable S A,
      (Measure.pi (fun _ : Fin 1 => M.stepMeasure)).real {w} * g (w 0) =
      ∑ x : StepTable S A, M.stepMeasure.real {x} * g x := by
  let e : StepTable S A ≃ (Fin 1 → StepTable S A) :=
    { toFun := fun x _ => x
      invFun := fun w => w 0
      left_inv := fun _ => rfl
      right_inv := fun w => funext fun i => by fin_cases i; rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Measure.real, measure_pi_singleton, Fin.prod_univ_one]
  rfl

end SignedSSP

-- Section 4: Policies, Single-Episode Trajectories, and Multi-Episode Learners

abbrev EpHist (S A : ℕ) (t : ℕ) := Fin t → Fin S × Fin A

def DetPolicy (S A : ℕ) := ∀ (t : ℕ), EpHist S A t → Fin S → Fin A

abbrev StatDetPolicy (S A : ℕ) := Fin S → Fin A

def StatDetPolicy.toDet {S A : ℕ} (π : StatDetPolicy S A) : DetPolicy S A :=
  fun _ _ s => π s

structure RandPolicy.{u} (S A : ℕ) where
  Ω₀ : Type u
  instMeas : MeasurableSpace Ω₀
  ν₀ : Measure Ω₀
  instProb : IsProbabilityMeasure ν₀
  act : Ω₀ → DetPolicy S A
  meas : ∀ t h s, Measurable (fun ω₀ => act ω₀ t h s)

attribute [instance] RandPolicy.instMeas RandPolicy.instProb

noncomputable def DetPolicy.toRand {S A : ℕ} (π : DetPolicy S A) : RandPolicy.{0} S A where
  Ω₀ := Unit
  instMeas := inferInstance
  ν₀ := Measure.dirac ()
  instProb := inferInstance
  act := fun _ => π
  meas := fun _ _ _ => measurable_const

-- Finite-prefix single-episode rollout

def epTracePrefix {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) :
    (t : ℕ) → (Fin t → SignedSSP.StepTable S A) → AugState S × EpHist S A t
  | 0, _ => (.state s₁, Fin.elim0)
  | t + 1, w =>
    let prev := epTracePrefix π s₁ t (fun i => w i.castSucc)
    match prev.1 with
    | .goal => (.goal, snocVec prev.2 (s₁, π 0 Fin.elim0 s₁))
    | .state s =>
      let a := π t prev.2 s
      (w (Fin.last t) (s, a), snocVec prev.2 (s, a))

def epTrace {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) (t : ℕ) :
    AugState S × EpHist S A t :=
  epTracePrefix π s₁ t (prefixEnv t ω)

def epState {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) (t : ℕ) :
    AugState S :=
  (epTrace π s₁ ω t).1

lemma epTrace_zero {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) :
    epTrace π s₁ ω 0 = (.state s₁, Fin.elim0) := rfl

lemma epState_zero {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) :
    epState π s₁ ω 0 = .state s₁ := rfl

lemma epTrace_succ {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) (t : ℕ) :
    epTrace π s₁ ω (t + 1) =
      match (epTrace π s₁ ω t).1 with
      | .goal => (.goal, snocVec (epTrace π s₁ ω t).2 (s₁, π 0 Fin.elim0 s₁))
      | .state s =>
        let a := π t (epTrace π s₁ ω t).2 s
        (ω t (s, a), snocVec (epTrace π s₁ ω t).2 (s, a)) := rfl

lemma epState_goal_succ {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A)
    {t : ℕ} (h : epState π s₁ ω t = .goal) :
    epState π s₁ ω (t + 1) = .goal := by
  simp only [epState, epTrace_succ] at h ⊢
  rw [h]

lemma epState_goal_mono {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : epState π s₁ ω t₁ = .goal) :
    epState π s₁ ω t₂ = .goal := by
  induction hle with
  | refl => exact h
  | step _ ih => exact epState_goal_succ π s₁ ω ih

lemma measurable_epTrace {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (t : ℕ) :
    Measurable (fun ω => epTrace π s₁ ω t) :=
  (Measurable.of_discrete).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.1)

lemma measurable_epState {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (t : ℕ) :
    Measurable (fun ω => epState π s₁ ω t) :=
  (Measurable.of_discrete).comp (measurable_epTrace π s₁ t)

lemma measurableSet_epState_ne_goal {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (t : ℕ) :
    MeasurableSet {ω | epState π s₁ ω t ≠ .goal} :=
  (measurable_epState π s₁ t) (MeasurableSet.of_discrete (s := {x : AugState S | x ≠ .goal}))

lemma measurableSet_epState_eq_goal {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (t : ℕ) :
    MeasurableSet {ω | epState π s₁ ω t = .goal} :=
  (measurable_epState π s₁ t) (MeasurableSet.of_discrete (s := {x : AugState S | x = .goal}))

-- Continuation policy after k steps given a prefix history

def contHist {S A : ℕ} {k : ℕ} (h₀ : EpHist S A k) {t : ℕ} (h : EpHist S A t) :
    EpHist S A (k + t) :=
  fun i => if hi : i.1 < k then h₀ ⟨i.1, hi⟩ else h ⟨i.1 - k, by omega⟩

def contPolicy {S A : ℕ} (π : DetPolicy S A) {k : ℕ} (h₀ : EpHist S A k) : DetPolicy S A :=
  fun t h s => π (k + t) (contHist h₀ h) s

lemma contHist_zero_eq {S A : ℕ} {k : ℕ} (h₀ : EpHist S A k) :
    contHist h₀ (Fin.elim0 : EpHist S A 0) = h₀ := by
  funext i
  simp [contHist]

lemma contHist_snocVec {S A : ℕ} {k t : ℕ} (h₀ : EpHist S A k) (h : EpHist S A t)
    (sa : Fin S × Fin A) :
    contHist h₀ (snocVec h sa) = snocVec (contHist h₀ h) sa := by
  funext i
  by_cases hi : i.1 < k
  · have hlt : i.1 < k + t := by omega
    simp [contHist, snocVec, hi, hlt]
  · by_cases hit : i.1 < k + t
    · have hsub : i.1 - k < t := by omega
      simp [contHist, snocVec, hi, hit, hsub]
    · have hsub : ¬ i.1 - k < t := by omega
      simp [contHist, snocVec, hi, hit, hsub]

lemma epTrace_add {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A)
    (k : ℕ) {s_k : Fin S} (hk : epState π s₁ ω k = .state s_k) :
    ∀ t : ℕ,
      epState π s₁ ω (k + t) = epState (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t ∧
      (epState π s₁ ω (k + t) ≠ .goal →
        (epTrace π s₁ ω (k + t)).2 =
          contHist (epTrace π s₁ ω k).2
            (epTrace (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t).2) := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simpa [epState_zero] using hk, fun _ => ?_⟩
    simp [epTrace_zero, contHist_zero_eq]
  | succ t ih =>
    rcases ih with ⟨ihs, ihh⟩
    by_cases hgoal : epState π s₁ ω (k + t) = .goal
    · have hgoal' : epState (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t = .goal := by
        rwa [← ihs]
      have h1 : epState π s₁ ω (k + (t + 1)) = .goal := epState_goal_succ π s₁ ω hgoal
      have h2 : epState (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) (t + 1) = .goal :=
        epState_goal_succ _ _ _ hgoal'
      exact ⟨by rw [h1, h2], fun h => (h h1).elim⟩
    · cases hst : epState π s₁ ω (k + t) with
      | goal => exact (hgoal hst).elim
      | state s =>
        have hst' : epState (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t = .state s := by
          rw [← ihs, hst]
        have hhist := ihh hgoal
        have hact : π (k + t) (epTrace π s₁ ω (k + t)).2 s =
            contPolicy π (epTrace π s₁ ω k).2 t
              (epTrace (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t).2 s := by
          simp [contPolicy, hhist]
        have htr1 : epTrace π s₁ ω (k + (t + 1)) =
            (ω (k + t) (s, π (k + t) (epTrace π s₁ ω (k + t)).2 s),
             snocVec (epTrace π s₁ ω (k + t)).2
               (s, π (k + t) (epTrace π s₁ ω (k + t)).2 s)) := by
          change epTrace π s₁ ω ((k + t) + 1) = _
          rw [epTrace_succ]
          change (match epState π s₁ ω (k + t) with | .goal => _ | .state s => _) = _
          rw [hst]
        have htr2 : epTrace (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) (t + 1) =
            (shiftEnv k ω t (s, contPolicy π (epTrace π s₁ ω k).2 t
                (epTrace (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t).2 s),
             snocVec (epTrace (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t).2
               (s, contPolicy π (epTrace π s₁ ω k).2 t
                (epTrace (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t).2 s)) := by
          rw [epTrace_succ]
          change (match epState (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) t with
            | .goal => _ | .state s => _) = _
          rw [hst']
        refine ⟨?_, fun _ => ?_⟩
        · simp only [epState, htr1, htr2, shiftEnv, hact, Nat.add_comm t k]
        · rw [htr1, htr2]
          dsimp only
          rw [hact, hhist, contHist_snocVec]

-- Hitting time tau (in ℕ∞) and episode returns

noncomputable def epTau {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ n : ℕ, t = n ∧ epState π s₁ ω n = .goal}

lemma epTau_le_nat_iff {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A)
    (n : ℕ) :
    epTau π s₁ ω ≤ n ↔ epState π s₁ ω n = .goal := by
  constructor
  · intro hle
    by_contra hne
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ epTau π s₁ ω := by
      refine le_sInf ?_
      rintro t ⟨m, rfl, hm⟩
      have hnm : n < m := by
        by_contra h
        exact hne (epState_goal_mono π s₁ ω (Nat.le_of_not_lt h) hm)
      exact_mod_cast Nat.succ_le_of_lt hnm
    have hcontra : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := le_trans hge hle
    have : n + 1 ≤ n := by exact_mod_cast hcontra
    omega
  · intro hgoal
    exact sInf_le ⟨n, rfl, hgoal⟩

lemma nat_lt_epTau_iff {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A)
    (n : ℕ) :
    (n : ℕ∞) < epTau π s₁ ω ↔ epState π s₁ ω n ≠ .goal := by
  rw [← not_le, epTau_le_nat_iff]

lemma one_le_epTau {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) :
    (1 : ℕ∞) ≤ epTau π s₁ ω := by
  have h0 : (0 : ℕ∞) < epTau π s₁ ω := by
    rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, nat_lt_epTau_iff, epState_zero]
    simp
  exact Order.succ_le_of_lt h0

lemma epTau_ne_top_iff {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) :
    epTau π s₁ ω ≠ ⊤ ↔ ∃ n : ℕ, epState π s₁ ω n = .goal := by
  constructor
  · intro hne
    cases h : epTau π s₁ ω with
    | top => exact (hne h).elim
    | coe n =>
      exact ⟨n, (epTau_le_nat_iff π s₁ ω n).mp (by rw [h])⟩
  · rintro ⟨n, hn⟩
    exact ne_top_of_le_ne_top (by simp) ((epTau_le_nat_iff π s₁ ω n).mpr hn)

lemma epTau_add_of_not_goal {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A)
    (k : ℕ) {s_k : Fin S} (hk : epState π s₁ ω k = .state s_k) :
    epTau π s₁ ω = (k : ℕ∞) + epTau (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) := by
  apply le_antisymm
  · by_cases htop : epTau (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) = ⊤
    · rw [htop, add_top]; exact le_top
    · cases hm : epTau (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) with
      | top => exact (htop hm).elim
      | coe m =>
        have hgoal' : epState (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) m = .goal :=
          (epTau_le_nat_iff _ _ _ m).mp (by rw [hm])
        have hgoal : epState π s₁ ω (k + m) = .goal := by
          rw [(epTrace_add π s₁ ω k hk m).1, hgoal']
        exact_mod_cast (epTau_le_nat_iff π s₁ ω (k + m)).mpr hgoal
  · by_cases htop : epTau π s₁ ω = ⊤
    · rw [htop]; exact le_top
    · cases hn : epTau π s₁ ω with
      | top => exact (htop hn).elim
      | coe n =>
        have hgoal : epState π s₁ ω n = .goal := (epTau_le_nat_iff π s₁ ω n).mp (by rw [hn])
        have hkn : k ≤ n := by
          by_contra hlt
          have hkg := epState_goal_mono π s₁ ω (Nat.le_of_lt (lt_of_not_ge hlt)) hgoal
          rw [hk] at hkg; cases hkg
        have hgoal' : epState (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω) (n - k) =
            .goal := by
          rw [← (epTrace_add π s₁ ω k hk (n - k)).1, Nat.add_sub_of_le hkn, hgoal]
        have hle' := (epTau_le_nat_iff _ _ _ (n - k)).mpr hgoal'
        calc (k : ℕ∞) + epTau (contPolicy π (epTrace π s₁ ω k).2) s_k (shiftEnv k ω)
            ≤ (k : ℕ∞) + ((n - k : ℕ) : ℕ∞) := add_le_add_left hle' _
          _ = ((k + (n - k) : ℕ) : ℕ∞) := by norm_cast
          _ = (n : ℕ∞) := by rw [Nat.add_sub_of_le hkn]

lemma tsum_nat_one_ennreal : (∑' _n : ℕ, (1 : ℝ≥0∞)) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hc)
  refine lt_of_lt_of_le hN ?_
  calc (N : ℝ≥0∞) = ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' _n : ℕ, (1 : ℝ≥0∞) := ENNReal.sum_le_tsum _

lemma epTau_ennreal_eq_tsum {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) :
    (epTau π s₁ ω : ℝ≥0∞) =
      ∑' n : ℕ, Set.indicator {ω' | epState π s₁ ω' n ≠ .goal} (fun _ => (1 : ℝ≥0∞)) ω := by
  by_cases htop : epTau π s₁ ω = ⊤
  · rw [htop]
    have h1 : ∀ n : ℕ,
        Set.indicator {ω' | epState π s₁ ω' n ≠ .goal} (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
      intro n
      have hne : ω ∈ {ω' | epState π s₁ ω' n ≠ .goal} :=
        (nat_lt_epTau_iff π s₁ ω n).mp (by rw [htop]; simp)
      rw [Set.indicator_of_mem hne]
    simp_rw [h1]
    rw [tsum_nat_one_ennreal]
    rfl
  · cases hn : epTau π s₁ ω with
    | top => exact (htop hn).elim
    | coe m =>
      have h1 : ∀ n : ℕ,
          Set.indicator {ω' | epState π s₁ ω' n ≠ .goal} (fun _ => (1 : ℝ≥0∞)) ω =
          if n < m then 1 else 0 := by
        intro n
        by_cases hnm : n < m
        · have hne : ω ∈ {ω' | epState π s₁ ω' n ≠ .goal} :=
            (nat_lt_epTau_iff π s₁ ω n).mp (by rw [hn]; exact_mod_cast hnm)
          simp [Set.indicator_of_mem hne, hnm]
        · have hnot : ω ∉ {ω' | epState π s₁ ω' n ≠ .goal} := by
            simp only [Set.mem_setOf_eq, not_not]
            exact (epTau_le_nat_iff π s₁ ω n).mp (by rw [hn]; exact_mod_cast Nat.le_of_not_lt hnm)
          simp [Set.indicator_of_notMem hnot, hnm]
      simp_rw [h1]
      rw [tsum_eq_sum (s := Finset.range m) (fun n hn => by simp [Finset.mem_range.not.mp hn])]
      simp [Finset.filter_true_of_mem]

lemma measurable_epTau_ennreal {S A : ℕ} (π : DetPolicy S A) (s₁ : Fin S) :
    Measurable (fun ω => (epTau π s₁ ω : ℝ≥0∞)) := by
  have heq : (fun ω => (epTau π s₁ ω : ℝ≥0∞)) =
      fun ω => ∑' n : ℕ, Set.indicator {ω' | epState π s₁ ω' n ≠ .goal} (fun _ => (1 : ℝ≥0∞)) ω :=
    funext (epTau_ennreal_eq_tsum π s₁)
  rw [heq]
  exact Measurable.ennreal_tsum fun n =>
    measurable_const.indicator (measurableSet_epState_ne_goal π s₁ n)

lemma lintegral_epTau_eq_tsum {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S) :
    ∫⁻ ω, (epTau π s₁ ω : ℝ≥0∞) ∂M.epEnvMeasure =
      ∑' n : ℕ, M.epEnvMeasure {ω | epState π s₁ ω n ≠ .goal} := by
  simp_rw [epTau_ennreal_eq_tsum]
  rw [lintegral_tsum]
  · refine tsum_congr fun n => ?_
    rw [lintegral_indicator (measurableSet_epState_ne_goal π s₁ n)]
    simp
  · intro n
    exact (measurable_const.indicator (measurableSet_epState_ne_goal π s₁ n)).aemeasurable

-- Episode step rewards and total episode return

def epStepReward {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : SignedSSP.EpEnv S A) (t : ℕ) : ℝ :=
  match epTrace π s₁ ω t with
  | (.goal, _) => 0
  | (.state s, h) => M.r s (π t h s)

lemma measurable_epStepReward {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S)
    (t : ℕ) : Measurable (fun ω => epStepReward M π s₁ ω t) := by
  have hcomp : (fun ω => epStepReward M π s₁ ω t) =
      (fun p : AugState S × EpHist S A t =>
        match p with | (.goal, _) => 0 | (.state s, h) => M.r s (π t h s)) ∘
      (fun ω => epTrace π s₁ ω t) := rfl
  rw [hcomp]
  exact (Measurable.of_discrete).comp (measurable_epTrace π s₁ t)

lemma abs_epStepReward_le {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : SignedSSP.EpEnv S A) (t : ℕ) :
    |epStepReward M π s₁ ω t| ≤ if epState π s₁ ω t = .goal then 0 else 1 := by
  unfold epStepReward epState
  cases h : epTrace π s₁ ω t with
  | mk st hist =>
    cases st with
    | goal => simp
    | state s => simpa using M.r_bound s (π t hist s)

def epTruncReturn {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : SignedSSP.EpEnv S A) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, epStepReward M π s₁ ω t

lemma measurable_epTruncReturn {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S)
    (N : ℕ) : Measurable (fun ω => epTruncReturn M π s₁ ω N) :=
  Finset.measurable_sum _ fun t _ => measurable_epStepReward M π s₁ t

noncomputable def epReturn {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : SignedSSP.EpEnv S A) : ℝ :=
  if epTau π s₁ ω = ⊤ then 0 else epTruncReturn M π s₁ ω (epTau π s₁ ω).toNat

lemma epTruncReturn_eq_epReturn_of_le {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A)
    (s₁ : Fin S) (ω : SignedSSP.EpEnv S A) {N : ℕ} (h : epTau π s₁ ω ≤ N) :
    epTruncReturn M π s₁ ω N = epReturn M π s₁ ω := by
  have hne : epTau π s₁ ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  rw [epReturn, if_neg hne]
  cases hm : epTau π s₁ ω with
  | top => exact (hne hm).elim
  | coe m =>
    have hmN : m ≤ N := by exact_mod_cast hm ▸ h
    simp only [ENat.toNat_coe]
    unfold epTruncReturn
    symm
    refine Finset.sum_subset (Finset.range_mono hmN) fun t ht ht' => ?_
    have hmt : m ≤ t := by
      simp only [Finset.mem_range] at ht ht'
      omega
    have hgoal : epState π s₁ ω t = .goal :=
      (epTau_le_nat_iff π s₁ ω t).mp (by rw [hm]; exact_mod_cast hmt)
    unfold epStepReward
    cases htr : epTrace π s₁ ω t with
    | mk st hist =>
      have : st = .goal := by simpa [epState, htr] using hgoal
      subst this
      rfl

lemma abs_epReturn_le_tau {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : SignedSSP.EpEnv S A) :
    |epReturn M π s₁ ω| ≤ ((epTau π s₁ ω).toNat : ℝ) := by
  by_cases htop : epTau π s₁ ω = ⊤
  · simp [epReturn, htop]
  · rw [epReturn, if_neg htop, epTruncReturn]
    calc |∑ t ∈ Finset.range (epTau π s₁ ω).toNat, epStepReward M π s₁ ω t|
        ≤ ∑ t ∈ Finset.range (epTau π s₁ ω).toNat, |epStepReward M π s₁ ω t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range (epTau π s₁ ω).toNat, (1 : ℝ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hb := abs_epStepReward_le M π s₁ ω t
          split_ifs at hb <;> linarith
      _ = ((epTau π s₁ ω).toNat : ℝ) := by simp

lemma measurable_epReturn {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S) :
    Measurable (fun ω => epReturn M π s₁ ω) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N ω => Set.indicator {ω' | epState π s₁ ω' N = .goal}
      (fun ω' => epTruncReturn M π s₁ ω' N) ω)
    (fun N => (measurable_epTruncReturn M π s₁ N).indicator
      (measurableSet_epState_eq_goal π s₁ N)) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases htop : epTau π s₁ ω = ⊤
  · have h0 : ∀ N : ℕ, Set.indicator {ω' | epState π s₁ ω' N = .goal}
        (fun ω' => epTruncReturn M π s₁ ω' N) ω = 0 := by
      intro N
      have hne : ω ∉ {ω' | epState π s₁ ω' N = .goal} :=
        (nat_lt_epTau_iff π s₁ ω N).mp (by rw [htop]; simp)
      rw [Set.indicator_of_notMem hne]
    simp_rw [h0]
    rw [epReturn, if_pos htop]
    exact tendsto_const_nhds
  · cases hm : epTau π s₁ ω with
    | top => exact (htop hm).elim
    | coe m =>
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
      have hle : epTau π s₁ ω ≤ N := by rw [hm]; exact_mod_cast hN
      have hmem : ω ∈ {ω' | epState π s₁ ω' N = .goal} :=
        (epTau_le_nat_iff π s₁ ω N).mp hle
      rw [Set.indicator_of_mem hmem, epTruncReturn_eq_epReturn_of_le M π s₁ ω hle]

lemma epReturn_peel_one {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : SignedSSP.EpEnv S A) (hfin : epTau π s₁ ω ≠ ⊤) :
    epReturn M π s₁ ω = M.r s₁ (π 0 Fin.elim0 s₁) +
      match ω 0 (s₁, π 0 Fin.elim0 s₁) with
      | .goal => 0
      | .state s' =>
        epReturn M (contPolicy π (epTrace π s₁ ω 1).2) s' (shiftEnv 1 ω) := by
  have h1st : epState π s₁ ω 1 = ω 0 (s₁, π 0 Fin.elim0 s₁) := rfl
  cases hnext : ω 0 (s₁, π 0 Fin.elim0 s₁) with
  | goal =>
    have htau1 : epTau π s₁ ω = 1 := by
      apply le_antisymm
      · exact (epTau_le_nat_iff π s₁ ω 1).mpr (by rw [h1st, hnext])
      · exact one_le_epTau π s₁ ω
    rw [epReturn, if_neg hfin, htau1]
    simp [epTruncReturn, epStepReward, epTrace_zero]
  | state s' =>
    have h1 : epState π s₁ ω 1 = .state s' := by rw [h1st, hnext]
    have htau_add := epTau_add_of_not_goal π s₁ ω 1 h1
    have hfin' : epTau (contPolicy π (epTrace π s₁ ω 1).2) s' (shiftEnv 1 ω) ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at htau_add
      exact hfin htau_add
    cases hm : epTau (contPolicy π (epTrace π s₁ ω 1).2) s' (shiftEnv 1 ω) with
    | top => exact (hfin' hm).elim
    | coe m =>
      have htau_eq : epTau π s₁ ω = ((1 + m : ℕ) : ℕ∞) := by
        rw [htau_add, hm]; norm_cast
      dsimp only
      rw [epReturn, if_neg hfin, epReturn, if_neg hfin', htau_eq, hm]
      simp only [ENat.toNat_coe, epTruncReturn]
      have hsum_split : ∀ f : ℕ → ℝ,
          ∑ t ∈ Finset.range (1 + m), f t = f 0 + ∑ t ∈ Finset.range m, f (1 + t) := by
        intro f
        rw [Nat.add_comm 1 m, Finset.sum_range_succ', add_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ => by rw [Nat.add_comm]
      rw [hsum_split]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < m := Finset.mem_range.mp ht
      have hne' : epState (contPolicy π (epTrace π s₁ ω 1).2) s' (shiftEnv 1 ω) t ≠ .goal :=
        (nat_lt_epTau_iff _ _ _ t).mp (by rw [hm]; exact_mod_cast hlt)
      have hadd := epTrace_add π s₁ ω 1 h1 t
      have hne : epState π s₁ ω (1 + t) ≠ .goal := by rw [hadd.1]; exact hne'
      unfold epStepReward
      have hst1 : (epTrace π s₁ ω (1 + t)).1 =
          (epTrace (contPolicy π (epTrace π s₁ ω 1).2) s' (shiftEnv 1 ω) t).1 := hadd.1
      have hhist1 : (epTrace π s₁ ω (1 + t)).2 =
          contHist (epTrace π s₁ ω 1).2
            (epTrace (contPolicy π (epTrace π s₁ ω 1).2) s' (shiftEnv 1 ω) t).2 := hadd.2 hne
      cases htr2 : epTrace (contPolicy π (epTrace π s₁ ω 1).2) s' (shiftEnv 1 ω) t with
      | mk st2 hist2 =>
        cases st2 with
        | goal => exact (hne' (by simp [epState, htr2])).elim
        | state s2 =>
          cases htr1 : epTrace π s₁ ω (1 + t) with
          | mk st1 hist1 =>
            have hst_eq : st1 = .state s2 := by simpa [htr1, htr2] using hst1
            subst hst_eq
            have hhist_eq : hist1 = contHist (epTrace π s₁ ω 1).2 hist2 := by
              simpa [htr1, htr2] using hhist1
            subst hhist_eq
            rfl

-- Single-episode expectations

noncomputable def epValue {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A) (s₁ : Fin S) : ℝ :=
  ∫ ω, epReturn M π s₁ ω ∂M.epEnvMeasure

noncomputable def epSecondMoment {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A)
    (s₁ : Fin S) : ℝ :=
  ∫ ω, (epReturn M π s₁ ω) ^ 2 ∂M.epEnvMeasure

noncomputable def epExpTau {S A : ℕ} (M : SignedSSP S A) (π : DetPolicy S A)
    (s₁ : Fin S) : ℝ≥0∞ :=
  ∫⁻ ω, (epTau π s₁ ω : ℝ≥0∞) ∂M.epEnvMeasure

noncomputable def epRandValue {S A : ℕ} (M : SignedSSP S A) (π : RandPolicy S A)
    (s₁ : Fin S) : ℝ :=
  ∫ p, epReturn M (π.act p.1) s₁ p.2 ∂(π.ν₀.prod M.epEnvMeasure)

noncomputable def epRandSecondMoment {S A : ℕ} (M : SignedSSP S A) (π : RandPolicy S A)
    (s₁ : Fin S) : ℝ :=
  ∫ p, (epReturn M (π.act p.1) s₁ p.2) ^ 2 ∂(π.ν₀.prod M.epEnvMeasure)

noncomputable def epRandExpTau {S A : ℕ} (M : SignedSSP S A) (π : RandPolicy S A)
    (s₁ : Fin S) : ℝ≥0∞ :=
  ∫⁻ p, (epTau (π.act p.1) s₁ p.2 : ℝ≥0∞) ∂(π.ν₀.prod M.epEnvMeasure)

-- Admissibility and optimal quantities

def SignedSSP.AllReach {S A : ℕ} (M : SignedSSP S A) : Prop :=
  ∀ (π : DetPolicy S A) (s : Fin S), ∀ᵐ ω ∂M.epEnvMeasure, epTau π s ω ≠ ⊤

noncomputable def SignedSSP.Vstar {S A : ℕ} (M : SignedSSP S A) (s : Fin S) : ℝ :=
  sSup {v : ℝ | ∃ π : DetPolicy S A, v = epValue M π s}

def SignedSSP.Admissible {S A : ℕ} (M : SignedSSP S A) : Prop :=
  M.AllReach ∧ 1 ≤ |M.Vstar M.s₀|

noncomputable def SignedSSP.Tmax {S A : ℕ} (M : SignedSSP S A) : ℝ :=
  sSup {t : ℝ | ∃ (π : DetPolicy S A) (s : Fin S), t = (epExpTau M π s).toReal}

noncomputable def SignedSSP.Rmax {S A : ℕ} (M : SignedSSP S A) : ℝ :=
  sSup {r : ℝ | ∃ (π : DetPolicy S A) (s : Fin S), r = Real.sqrt (epSecondMoment M π s)}

def SignedSSP.IsOptimalPolicy {S A : ℕ} (M : SignedSSP S A) (π : StatDetPolicy S A) : Prop :=
  ∀ s : Fin S, epValue M π.toDet s = M.Vstar s

noncomputable def SignedSSP.Rstar {S A : ℕ} (M : SignedSSP S A) (π : StatDetPolicy S A) : ℝ :=
  Finset.univ.sup' ⟨M.s₀, Finset.mem_univ _⟩ (fun s => Real.sqrt (epSecondMoment M π.toDet s))

-- Multi-episode learners and regret

abbrev MultiHist (S A : ℕ) (u : ℕ) := Fin u → Fin S × Fin A × AugState S

def DetLearner (S A : ℕ) := ∀ (u : ℕ), MultiHist S A u → Fin S → Fin A

structure RandLearner.{u} (S A : ℕ) where
  Ω₀ : Type u
  instMeas : MeasurableSpace Ω₀
  ν₀ : Measure Ω₀
  instProb : IsProbabilityMeasure ν₀
  act : Ω₀ → DetLearner S A
  meas : ∀ t h s, Measurable (fun ω₀ => act ω₀ t h s)

attribute [instance] RandLearner.instMeas RandLearner.instProb

noncomputable def DetLearner.toRand {S A : ℕ} (alg : DetLearner S A) : RandLearner.{0} S A where
  Ω₀ := Unit
  instMeas := inferInstance
  ν₀ := Measure.dirac ()
  instProb := inferInstance
  act := fun _ => alg
  meas := fun _ _ _ => measurable_const

def UniversalLearner.{u} :=
  ∀ (S A : ℕ) (_hA : 0 < A) (_s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (_hr : ∀ s a, |r s a| ≤ 1) (K : ℕ) (_hK : 1 ≤ K) (Rstar : ℝ) (_hR : 1 ≤ Rstar),
    RandLearner.{u} S A

-- Multi-episode trajectory on EpEnv

def multiTracePrefix {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) :
    (u : ℕ) → (Fin u → SignedSSP.StepTable S A) → Fin S × ℕ × MultiHist S A u
  | 0, _ => (s₀, 0, Fin.elim0)
  | u + 1, w =>
    let prev := multiTracePrefix s₀ alg u (fun i => w i.castSucc)
    let s := prev.1
    let ep := prev.2.1
    let h := prev.2.2
    let a := alg u h s
    let s' := w (Fin.last u) (s, a)
    match s' with
    | .goal => (s₀, ep + 1, snocVec h (s, a, .goal))
    | .state s_next => (s_next, ep, snocVec h (s, a, .state s_next))

def multiTrace {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) (u : ℕ) :
    Fin S × ℕ × MultiHist S A u :=
  multiTracePrefix s₀ alg u (prefixEnv u ω)

def multiState {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) (u : ℕ) :
    Fin S :=
  (multiTrace s₀ alg ω u).1

def multiEpDone {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) (u : ℕ) :
    ℕ :=
  (multiTrace s₀ alg ω u).2.1

def multiHist {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) (u : ℕ) :
    MultiHist S A u :=
  (multiTrace s₀ alg ω u).2.2

def multiAction {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) (u : ℕ) :
    Fin A :=
  alg u (multiHist s₀ alg ω u) (multiState s₀ alg ω u)

def multiNext {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) (u : ℕ) :
    AugState S :=
  ω u (multiState s₀ alg ω u, multiAction s₀ alg ω u)

lemma multiTrace_succ {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A)
    (u : ℕ) :
    multiTrace s₀ alg ω (u + 1) =
      match multiNext s₀ alg ω u with
      | .goal => (s₀, multiEpDone s₀ alg ω u + 1,
          snocVec (multiHist s₀ alg ω u) (multiState s₀ alg ω u, multiAction s₀ alg ω u, .goal))
      | .state s_next => (s_next, multiEpDone s₀ alg ω u,
          snocVec (multiHist s₀ alg ω u)
            (multiState s₀ alg ω u, multiAction s₀ alg ω u, .state s_next)) := rfl

lemma multiEpDone_zero {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) :
    multiEpDone s₀ alg ω 0 = 0 := rfl

lemma multiEpDone_succ {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A)
    (u : ℕ) :
    multiEpDone s₀ alg ω (u + 1) =
      match multiNext s₀ alg ω u with
      | .goal => multiEpDone s₀ alg ω u + 1
      | .state _ => multiEpDone s₀ alg ω u := by
  unfold multiEpDone
  rw [multiTrace_succ]
  cases multiNext s₀ alg ω u <;> rfl

lemma multiEpDone_mono {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) :
    Monotone (multiEpDone s₀ alg ω) := by
  refine monotone_nat_of_le_succ fun u => ?_
  rw [multiEpDone_succ]
  cases multiNext s₀ alg ω u <;> simp

lemma measurable_multiTrace {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (u : ℕ) :
    Measurable (fun ω => multiTrace s₀ alg ω u) :=
  (Measurable.of_discrete).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.1)

lemma measurable_multiEpDone {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (u : ℕ) :
    Measurable (fun ω => multiEpDone s₀ alg ω u) :=
  (Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A u => p.2.1)).comp
    (measurable_multiTrace s₀ alg u)

lemma measurableSet_multiEpDone_lt {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (u K : ℕ) :
    MeasurableSet {ω | multiEpDone s₀ alg ω u < K} :=
  (measurable_multiEpDone s₀ alg u) (MeasurableSet.of_discrete (s := {n | n < K}))

noncomputable def multiTau {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (ω : SignedSSP.EpEnv S A) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ n : ℕ, t = n ∧ K ≤ multiEpDone s₀ alg ω n}

lemma multiTau_le_nat_iff {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (ω : SignedSSP.EpEnv S A) (n : ℕ) :
    multiTau s₀ alg K ω ≤ n ↔ K ≤ multiEpDone s₀ alg ω n := by
  constructor
  · intro hle
    by_contra hlt
    have hge : ((n + 1 : ℕ) : ℕ∞) ≤ multiTau s₀ alg K ω := by
      refine le_sInf ?_
      rintro t ⟨m, rfl, hm⟩
      have hnm : n < m := by
        by_contra h
        exact hlt (le_trans hm (multiEpDone_mono s₀ alg ω (Nat.le_of_not_lt h)))
      exact_mod_cast Nat.succ_le_of_lt hnm
    have : n + 1 ≤ n := by exact_mod_cast le_trans hge hle
    omega
  · intro hK
    exact sInf_le ⟨n, rfl, hK⟩

lemma nat_lt_multiTau_iff {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (ω : SignedSSP.EpEnv S A) (n : ℕ) :
    (n : ℕ∞) < multiTau s₀ alg K ω ↔ multiEpDone s₀ alg ω n < K := by
  rw [← not_le, multiTau_le_nat_iff, not_le]

lemma multiTau_ennreal_eq_tsum {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (ω : SignedSSP.EpEnv S A) :
    (multiTau s₀ alg K ω : ℝ≥0∞) =
      ∑' n : ℕ, Set.indicator {ω' | multiEpDone s₀ alg ω' n < K} (fun _ => (1 : ℝ≥0∞)) ω := by
  by_cases htop : multiTau s₀ alg K ω = ⊤
  · rw [htop]
    have h1 : ∀ n : ℕ,
        Set.indicator {ω' | multiEpDone s₀ alg ω' n < K} (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
      intro n
      have hlt : ω ∈ {ω' | multiEpDone s₀ alg ω' n < K} :=
        (nat_lt_multiTau_iff s₀ alg K ω n).mp (by rw [htop]; simp)
      rw [Set.indicator_of_mem hlt]
    simp_rw [h1]
    rw [tsum_nat_one_ennreal]
    rfl
  · cases hn : multiTau s₀ alg K ω with
    | top => exact (htop hn).elim
    | coe m =>
      have h1 : ∀ n : ℕ,
          Set.indicator {ω' | multiEpDone s₀ alg ω' n < K} (fun _ => (1 : ℝ≥0∞)) ω =
          if n < m then 1 else 0 := by
        intro n
        by_cases hnm : n < m
        · have hlt : ω ∈ {ω' | multiEpDone s₀ alg ω' n < K} :=
            (nat_lt_multiTau_iff s₀ alg K ω n).mp (by rw [hn]; exact_mod_cast hnm)
          simp [Set.indicator_of_mem hlt, hnm]
        · have hnot : ω ∉ {ω' | multiEpDone s₀ alg ω' n < K} := by
            simp only [Set.mem_setOf_eq, not_lt]
            exact (multiTau_le_nat_iff s₀ alg K ω n).mp (by rw [hn]; exact_mod_cast Nat.le_of_not_lt hnm)
          simp [Set.indicator_of_notMem hnot, hnm]
      simp_rw [h1]
      rw [tsum_eq_sum (s := Finset.range m) (fun n hn => by simp [Finset.mem_range.not.mp hn])]
      simp [Finset.filter_true_of_mem]

lemma measurable_multiTau_ennreal {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ) :
    Measurable (fun ω => (multiTau s₀ alg K ω : ℝ≥0∞)) := by
  have heq : (fun ω => (multiTau s₀ alg K ω : ℝ≥0∞)) =
      fun ω => ∑' n : ℕ, Set.indicator {ω' | multiEpDone s₀ alg ω' n < K} (fun _ => (1 : ℝ≥0∞)) ω :=
    funext (multiTau_ennreal_eq_tsum s₀ alg K)
  rw [heq]
  exact Measurable.ennreal_tsum fun n =>
    measurable_const.indicator (measurableSet_multiEpDone_lt s₀ alg n K)

def multiTruncReturn {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A)
    (ω : SignedSSP.EpEnv S A) (N : ℕ) : ℝ :=
  ∑ u ∈ Finset.range N, M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)

noncomputable def multiReturn {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A) (K : ℕ)
    (ω : SignedSSP.EpEnv S A) : ℝ :=
  if multiTau M.s₀ alg K ω = ⊤ then 0
  else multiTruncReturn M alg ω (multiTau M.s₀ alg K ω).toNat

noncomputable def multiRegret {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A) (K : ℕ)
    (ω : SignedSSP.EpEnv S A) : ℝ :=
  (K : ℝ) * M.Vstar M.s₀ - multiReturn M alg K ω

noncomputable def expRegretDet {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A)
    (K : ℕ) : ℝ :=
  ∫ ω, multiRegret M alg K ω ∂M.epEnvMeasure

noncomputable def expRegret {S A : ℕ} (M : SignedSSP S A) (alg : RandLearner S A)
    (K : ℕ) : ℝ :=
  ∫ p, multiRegret M (alg.act p.1) K p.2 ∂(alg.ν₀.prod M.epEnvMeasure)

-- First-episode correspondence between DetLearner and DetPolicy

def epHistToMultiHist {S A : ℕ} : (t : ℕ) → EpHist S A t → Fin S → MultiHist S A t
  | 0, _, _ => Fin.elim0
  | t + 1, h, cur =>
    fun i =>
      let sa := h i
      let nextSt : Fin S :=
        if hi : i.1 + 1 < t + 1 then (h ⟨i.1 + 1, hi⟩).1 else cur
      (sa.1, sa.2, .state nextSt)

def DetLearner.toFirstEpPolicy {S A : ℕ} (alg : DetLearner S A) : DetPolicy S A :=
  fun t h s => alg t (epHistToMultiHist t h s) s

lemma epTrace_toFirstEpPolicy_eq {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (ω : SignedSSP.EpEnv S A) :
    ∀ t : ℕ,
      (multiEpDone s₀ alg ω t = 0 →
        epState alg.toFirstEpPolicy s₀ ω t = .state (multiState s₀ alg ω t) ∧
        epHistToMultiHist t (epTrace alg.toFirstEpPolicy s₀ ω t).2 (multiState s₀ alg ω t) =
          multiHist s₀ alg ω t) ∧
      (epState alg.toFirstEpPolicy s₀ ω t = .goal ↔ 1 ≤ multiEpDone s₀ alg ω t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun _ => ⟨rfl, ?_⟩, by simp [epState_zero, multiEpDone_zero]⟩
    funext i; exact i.elim0
  | succ t ih =>
    rcases ih with ⟨ih0, ihg⟩
    by_cases h0 : multiEpDone s₀ alg ω t = 0
    · rcases ih0 h0 with ⟨hst, hhist⟩
      have hact : alg.toFirstEpPolicy t (epTrace alg.toFirstEpPolicy s₀ ω t).2
          (multiState s₀ alg ω t) = multiAction s₀ alg ω t := by
        simp [DetLearner.toFirstEpPolicy, hhist, multiAction]
      have htr : epTrace alg.toFirstEpPolicy s₀ ω (t + 1) =
          (multiNext s₀ alg ω t,
           snocVec (epTrace alg.toFirstEpPolicy s₀ ω t).2
             (multiState s₀ alg ω t, multiAction s₀ alg ω t)) := by
        rw [epTrace_succ]
        change (match epState alg.toFirstEpPolicy s₀ ω t with | .goal => _ | .state s => _) = _
        rw [hst]
        dsimp only
        rw [hact]
        rfl
      have hnext_ep := multiEpDone_succ s₀ alg ω t
      cases hnx : multiNext s₀ alg ω t with
      | goal =>
        have hdone : multiEpDone s₀ alg ω (t + 1) = 1 := by rw [hnext_ep, hnx, h0]
        refine ⟨fun h => by omega, ?_⟩
        simp [epState, htr, hnx, hdone]
      | state s_next =>
        have hdone : multiEpDone s₀ alg ω (t + 1) = 0 := by rw [hnext_ep, hnx, h0]
        have hst_next : multiState s₀ alg ω (t + 1) = s_next := by
          unfold multiState
          rw [multiTrace_succ, hnx]
        have hmh_next : multiHist s₀ alg ω (t + 1) =
            snocVec (multiHist s₀ alg ω t)
              (multiState s₀ alg ω t, multiAction s₀ alg ω t, AugState.state s_next) := by
          unfold multiHist
          rw [multiTrace_succ, hnx]
          rfl
        refine ⟨fun _ => ⟨by simp [epState, htr, hnx, hst_next], ?_⟩, ?_⟩
        · rw [htr, hmh_next, hst_next]
          dsimp only
          funext i
          by_cases hit : i.1 < t
          · rw [snocVec_lt _ _ i hit]
            rw [← hhist]
            cases t with
            | zero => omega
            | succ t' =>
              have hlt1 : i.1 < t' + 1 := hit
              simp only [epHistToMultiHist, snocVec_lt _ _ i hlt1]
              by_cases hi1 : i.1 + 1 < t' + 1
              · have hlt2 : i.1 + 1 < t' + 1 + 1 := by omega
                simp [hlt2, hi1]
              · have heq : i.1 + 1 = t' + 1 := by omega
                have hlt2 : i.1 + 1 < t' + 1 + 1 := by omega
                simp [hlt2, hi1, snocVec_last _ _ ⟨i.1 + 1, hlt2⟩ heq]
          · have heq : i.1 = t := by omega
            have hnot : ¬ i.1 + 1 < t + 1 := by omega
            simp only [epHistToMultiHist, snocVec_last _ _ i heq, dif_neg hnot]
        · simp [epState, htr, hnx, hdone]
    · have h1 : 1 ≤ multiEpDone s₀ alg ω t := by omega
      have h1' : 1 ≤ multiEpDone s₀ alg ω (t + 1) :=
        le_trans h1 (multiEpDone_mono s₀ alg ω (Nat.le_succ t))
      have hgt : epState alg.toFirstEpPolicy s₀ ω t = .goal := ihg.mpr h1
      have hgt' : epState alg.toFirstEpPolicy s₀ ω (t + 1) = .goal :=
        epState_goal_succ _ _ _ hgt
      exact ⟨fun h => by omega, by simp [hgt', h1']⟩

lemma multiTau_one_eq_epTau {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (ω : SignedSSP.EpEnv S A) :
    multiTau s₀ alg 1 ω = epTau alg.toFirstEpPolicy s₀ ω := by
  unfold multiTau epTau
  congr 1
  ext t
  constructor
  · rintro ⟨n, rfl, hn⟩
    exact ⟨n, rfl, (epTrace_toFirstEpPolicy_eq s₀ alg ω n).2.mpr hn⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨n, rfl, (epTrace_toFirstEpPolicy_eq s₀ alg ω n).2.mp hn⟩

lemma multiReturn_one_eq_epReturn {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A)
    (ω : SignedSSP.EpEnv S A) :
    multiReturn M alg 1 ω = epReturn M alg.toFirstEpPolicy M.s₀ ω := by
  rw [multiReturn, epReturn, multiTau_one_eq_epTau]
  split_ifs with htop
  · rfl
  · unfold multiTruncReturn epTruncReturn
    refine Finset.sum_congr rfl fun u hu => ?_
    have hlt : (u : ℕ∞) < epTau alg.toFirstEpPolicy M.s₀ ω := by
      cases hm : epTau alg.toFirstEpPolicy M.s₀ ω with
      | top => exact (htop hm).elim
      | coe m =>
        rw [hm, ENat.toNat_coe] at hu
        exact_mod_cast Finset.mem_range.mp hu
    have hne : epState alg.toFirstEpPolicy M.s₀ ω u ≠ .goal :=
      (nat_lt_epTau_iff _ _ _ u).mp hlt
    have h0 : multiEpDone M.s₀ alg ω u = 0 := by
      by_contra h
      exact hne ((epTrace_toFirstEpPolicy_eq M.s₀ alg ω u).2.mpr (by omega))
    rcases (epTrace_toFirstEpPolicy_eq M.s₀ alg ω u).1 h0 with ⟨hst, hhist⟩
    unfold epStepReward
    cases htr : epTrace alg.toFirstEpPolicy M.s₀ ω u with
    | mk st hist =>
      have hst_eq : st = .state (multiState M.s₀ alg ω u) := by
        simpa [epState, htr] using hst
      subst hst_eq
      dsimp only
      have hact : alg.toFirstEpPolicy u hist (multiState M.s₀ alg ω u) =
          multiAction M.s₀ alg ω u := by
        simp [DetLearner.toFirstEpPolicy, multiAction, ← hhist, htr]
      rw [hact]

end FrontierRL.SignedSSP387

-- ===== Stage1b_Prop11.lean =====
namespace FrontierRL.SignedSSP387

-- Section 5: Proposition 1.1 Part 1 (Reachability Tower and Uniform Geometric Tails)

namespace SignedSSP

variable {S A : ℕ} (M : SignedSSP S A)

noncomputable def posTrans : Finset (Fin S × Fin A × AugState S) :=
  Finset.univ.filter (fun x => 0 < M.P x.1 x.2.1 x.2.2)

lemma posTrans_nonempty (hA : 0 < A) : M.posTrans.Nonempty := by
  let a₀ : Fin A := ⟨0, hA⟩
  have hsum : (0 : ℝ) < ∑ y : AugState S, M.P M.s₀ a₀ y := by
    rw [M.P_sum]; norm_num
  have hex : ∃ y ∈ (Finset.univ : Finset (AugState S)), 0 < M.P M.s₀ a₀ y := by
    by_contra hall
    push_neg at hall
    have hle : ∑ y : AugState S, M.P M.s₀ a₀ y ≤ 0 :=
      Finset.sum_nonpos fun y hy => hall y hy
    linarith
  rcases hex with ⟨y, _, hy⟩
  exact ⟨(M.s₀, a₀, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩

noncomputable def pMin (hA : 0 < A) : ℝ :=
  M.posTrans.inf' (M.posTrans_nonempty hA) (fun x => M.P x.1 x.2.1 x.2.2)

lemma pMin_pos (hA : 0 < A) : 0 < M.pMin hA := by
  unfold pMin
  rw [Finset.lt_inf'_iff]
  intro x hx
  exact (Finset.mem_filter.mp hx).2

lemma pMin_le_of_pos (hA : 0 < A) {s : Fin S} {a : Fin A} {y : AugState S}
    (hy : 0 < M.P s a y) : M.pMin hA ≤ M.P s a y := by
  have hmem : (s, a, y) ∈ M.posTrans :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ (s, a, y), hy⟩
  exact Finset.inf'_le (fun x : Fin S × Fin A × AugState S => M.P x.1 x.2.1 x.2.2) hmem

lemma pMin_le_one (hA : 0 < A) : M.pMin hA ≤ 1 := by
  obtain ⟨x, hx⟩ := M.posTrans_nonempty hA
  exact le_trans (M.pMin_le_of_pos hA (Finset.mem_filter.mp hx).2)
    ((M.P_isDist x.1 x.2.1).le_one x.2.2)

-- Inductive reachability tower U_k

noncomputable def reachSet : ℕ → Finset (AugState S)
  | 0 => {.goal}
  | k + 1 =>
    letI := Classical.decPred (fun x : AugState S =>
      match x with
      | .goal => False
      | .state s => ∀ a : Fin A, 0 < ∑ y ∈ reachSet k, M.P s a y)
    reachSet k ∪ Finset.univ.filter (fun x =>
      match x with
      | .goal => False
      | .state s => ∀ a : Fin A, 0 < ∑ y ∈ reachSet k, M.P s a y)

lemma reachSet_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : M.reachSet k₁ ⊆ M.reachSet k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih Finset.subset_union_left

lemma goal_mem_reachSet (k : ℕ) : AugState.goal ∈ M.reachSet k := by
  cases k with
  | zero => simp [reachSet]
  | succ k => exact M.reachSet_mono (Nat.zero_le (k + 1)) (by simp [reachSet])

-- Trapped invariant set lemma (for reachability tower)

private lemma trapped_measure_eq_one (U : Finset (Fin S)) (π : StatDetPolicy S A)
    (htrap : ∀ s ∈ U, ∑ s' ∈ U, M.P s (π s) (.state s') = 1) :
    ∀ t : ℕ, ∀ s ∈ U,
      M.epEnvMeasure {ω | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s ω t = .state s'} = 1 := by
  have hmU : ∀ (s : Fin S) (k : ℕ),
      MeasurableSet {ω : EpEnv S A | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s ω k = .state s'} :=
    fun s k => (measurable_epState (StatDetPolicy.toDet π) s k)
      (MeasurableSet.of_discrete (s := {x : AugState S | ∃ s' ∈ U, x = .state s'}))
  intro t
  induction t with
  | zero =>
    intro s hs
    have hset : {ω : EpEnv S A | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s ω 0 = .state s'} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, epState_zero]
      exact ⟨s, hs, rfl⟩
    rw [hset, measure_univ]
  | succ t ih =>
    intro s hs
    let f : (Fin 1 → StepTable S A) → EpEnv S A → ℝ≥0∞ := fun w ω' =>
      match w 0 (s, π s) with
      | .goal => 0
      | .state s₁ =>
        Set.indicator {ω'' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω'' t = .state s'}
          (fun _ => (1 : ℝ≥0∞)) ω'
    have hmeas : Measurable (Function.uncurry f) := by
      have hsum_f : Function.uncurry f = fun p =>
          ∑ w₀ : Fin 1 → StepTable S A,
            Set.indicator {q : (Fin 1 → StepTable S A) × EpEnv S A | q.1 = w₀}
              (fun q => f w₀ q.2) p := by
        funext ⟨w, ω'⟩
        rw [Finset.sum_eq_single w]
        · simp
        · intro w₀ _ hw₀; simp [Set.indicator_of_notMem, Ne.symm hw₀]
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      rw [hsum_f]
      refine Finset.measurable_sum _ fun w₀ _ => ?_
      refine Measurable.indicator ?_ (measurable_fst (MeasurableSet.of_discrete (s := {w₀})))
      dsimp only [f]
      cases w₀ 0 (s, π s) with
      | goal => exact measurable_const
      | state s₁ => exact (measurable_const.indicator (hmU s₁ t)).comp measurable_snd
    have hsplit : M.epEnvMeasure {ω | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s ω (t + 1) = .state s'} =
        ∫⁻ ω, Set.indicator {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s ω' (t + 1) = .state s'}
          (fun _ => (1 : ℝ≥0∞)) ω ∂M.epEnvMeasure := by
      rw [lintegral_indicator (hmU s (t + 1))]
      simp
    rw [hsplit]
    have hcongr : ∀ ω : EpEnv S A,
        Set.indicator {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s ω' (t + 1) = .state s'}
          (fun _ => (1 : ℝ≥0∞)) ω =
        f (prefixEnv 1 ω) (shiftEnv 1 ω) := by
      intro ω
      have h1 : epState (StatDetPolicy.toDet π) s ω 1 = ω 0 (s, π s) := rfl
      dsimp only [f, prefixEnv]
      simp only [Fin.val_zero]
      cases hnx : ω 0 (s, π s) with
      | goal =>
        have hgoal1 : epState (StatDetPolicy.toDet π) s ω 1 = .goal := by rw [h1, hnx]
        have hgoalt := epState_goal_mono (StatDetPolicy.toDet π) s ω
          (Nat.succ_le_succ (Nat.zero_le t)) hgoal1
        rw [Set.indicator_of_notMem]
        rintro ⟨s', _, heq⟩; rw [hgoalt] at heq; cases heq
      | state s₁ =>
        have hs1 : epState (StatDetPolicy.toDet π) s ω 1 = .state s₁ := by rw [h1, hnx]
        have hadd := (epTrace_add (StatDetPolicy.toDet π) s ω 1 hs1 t).1
        have hcont : contPolicy (StatDetPolicy.toDet π) (epTrace (StatDetPolicy.toDet π) s ω 1).2 =
            StatDetPolicy.toDet π := rfl
        rw [hcont, Nat.add_comm] at hadd
        by_cases hm : ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s ω (t + 1) = .state s'
        · have hm' : ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ (shiftEnv 1 ω) t = .state s' := by
            rwa [← hadd]
          simp only [Set.indicator, Set.mem_setOf_eq, if_pos hm, if_pos hm']
        · have hm' : ¬ ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ (shiftEnv 1 ω) t = .state s' := by
            rwa [← hadd]
          simp only [Set.indicator, Set.mem_setOf_eq, if_neg hm, if_neg hm']
    simp_rw [hcongr]
    rw [epEnvMeasure, lintegral_infMeasure_split M.stepMeasure 1 f hmeas]
    have hinner : ∀ w : Fin 1 → StepTable S A,
        (∫⁻ ω', f w ω' ∂infMeasure M.stepMeasure) =
        match w 0 (s, π s) with
        | .goal => 0
        | .state s₁ => M.epEnvMeasure {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω' t = .state s'} := by
      intro w
      dsimp only [f]
      cases w 0 (s, π s) with
      | goal => simp
      | state s₁ =>
        rw [lintegral_indicator (hmU s₁ t)]
        simp [epEnvMeasure]
    simp_rw [hinner]
    rw [M.sum_pi_one_step_ennreal (fun x => match x (s, π s) with
        | .goal => 0
        | .state s₁ => M.epEnvMeasure {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω' t = .state s'}),
      M.sum_stepMeasure_eval_ennreal s (π s) (fun y => match y with
        | .goal => 0
        | .state s₁ => M.epEnvMeasure {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω' t = .state s'})]
    rw [AugState.sum_eq]
    simp only [mul_zero, zero_add]
    have hge : (1 : ℝ≥0∞) ≤ ∑ s₁ : Fin S,
        ENNReal.ofReal (M.P s (π s) (.state s₁)) *
          M.epEnvMeasure {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω' t = .state s'} := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (∑ s₁ ∈ U, M.P s (π s) (.state s₁)) := by
            rw [htrap s hs, ENNReal.ofReal_one]
        _ = ∑ s₁ ∈ U, ENNReal.ofReal (M.P s (π s) (.state s₁)) :=
            ENNReal.ofReal_sum_of_nonneg (fun s₁ _ => M.P_nonneg s (π s) (.state s₁))
        _ = ∑ s₁ ∈ U, ENNReal.ofReal (M.P s (π s) (.state s₁)) *
              M.epEnvMeasure {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω' t = .state s'} := by
            refine Finset.sum_congr rfl fun s₁ hs₁ => by rw [ih s₁ hs₁, mul_one]
        _ ≤ ∑ s₁ : Fin S, ENNReal.ofReal (M.P s (π s) (.state s₁)) *
              M.epEnvMeasure {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω' t = .state s'} :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le _)
    have hle : ∑ s₁ : Fin S,
        ENNReal.ofReal (M.P s (π s) (.state s₁)) *
          M.epEnvMeasure {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω' t = .state s'} ≤ 1 := by
      calc ∑ s₁ : Fin S, ENNReal.ofReal (M.P s (π s) (.state s₁)) *
            M.epEnvMeasure {ω' | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω' t = .state s'}
          ≤ ∑ s₁ : Fin S, ENNReal.ofReal (M.P s (π s) (.state s₁)) * 1 := by
            refine Finset.sum_le_sum fun s₁ _ => mul_le_mul_left' (prob_le_one) _
        _ ≤ ∑ y : AugState S, ENNReal.ofReal (M.P s (π s) y) := by
            simp only [mul_one]
            rw [AugState.sum_eq]
            exact le_add_self
        _ = 1 := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => M.P_nonneg s (π s) y),
              M.P_sum, ENNReal.ofReal_one]
    exact le_antisymm hle hge

lemma reachSet_step_exists (hreach : M.AllReach) (hA : 0 < A) {k : ℕ}
    (hne : M.reachSet k ≠ Finset.univ) :
    ∃ s : Fin S, AugState.state s ∉ M.reachSet k ∧
      ∀ a : Fin A, 0 < ∑ y ∈ M.reachSet k, M.P s a y := by
  by_contra hall
  push_neg at hall
  let U : Finset (Fin S) := Finset.univ.filter (fun s => AugState.state s ∉ M.reachSet k)
  have hU_nonempty : U.Nonempty := by
    by_contra hUempty
    rw [Finset.not_nonempty_iff_eq_empty] at hUempty
    apply hne
    ext x
    simp only [Finset.mem_univ, iff_true]
    cases x with
    | goal => exact M.goal_mem_reachSet k
    | state s =>
      by_contra hnot
      have : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hUempty] at this
      exact Finset.notMem_empty s this
  have hex_act : ∀ s : Fin S, ∃ a : Fin A,
      s ∈ U → ∑ y ∈ M.reachSet k, M.P s a y = 0 := by
    intro s
    by_cases hs : s ∈ U
    · have hnot : AugState.state s ∉ M.reachSet k := (Finset.mem_filter.mp hs).2
      obtain ⟨a, ha⟩ := hall s hnot
      have hge : 0 ≤ ∑ y ∈ M.reachSet k, M.P s a y :=
        Finset.sum_nonneg fun y _ => M.P_nonneg s a y
      exact ⟨a, fun _ => le_antisymm ha hge⟩
    · exact ⟨⟨0, hA⟩, fun h => (hs h).elim⟩
  choose π hπ using hex_act
  have htrap : ∀ s ∈ U, ∑ s' ∈ U, M.P s (π s) (.state s') = 1 := by
    intro s hs
    have hzero : ∑ y ∈ M.reachSet k, M.P s (π s) y = 0 := hπ s hs
    have hcomp : ∑ y ∈ Finset.univ \ M.reachSet k, M.P s (π s) y = 1 := by
      have htot := M.P_sum s (π s)
      rw [← Finset.sum_sdiff (Finset.subset_univ (M.reachSet k))] at htot
      linarith
    have hbij : ∑ s' ∈ U, M.P s (π s) (.state s') =
        ∑ y ∈ Finset.univ \ M.reachSet k, M.P s (π s) y := by
      refine Finset.sum_bij (fun s' _ => AugState.state s') ?_ ?_ ?_ ?_
      · intro s' hs'
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs').2⟩
      · intro s₁ _ s₂ _ h; cases h; rfl
      · intro y hy
        have hnot := (Finset.mem_sdiff.mp hy).2
        cases y with
        | goal => exact (hnot (M.goal_mem_reachSet k)).elim
        | state s' => exact ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, hcomp]
  obtain ⟨s₁, hs₁⟩ := hU_nonempty
  have hzero_t : ∀ t : ℕ, M.epEnvMeasure {ω | epState (StatDetPolicy.toDet π) s₁ ω t = .goal} = 0 := by
    intro t
    have h1 := M.trapped_measure_eq_one U π htrap t s₁ hs₁
    have hdisj : Disjoint {ω : EpEnv S A | epState (StatDetPolicy.toDet π) s₁ ω t = .goal}
        {ω : EpEnv S A | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω t = .state s'} := by
      rw [Set.disjoint_left]
      rintro ω hgoal ⟨s', _, hst⟩
      rw [hgoal] at hst; cases hst
    have hsum : M.epEnvMeasure {ω | epState (StatDetPolicy.toDet π) s₁ ω t = .goal} +
        M.epEnvMeasure {ω | ∃ s' ∈ U, epState (StatDetPolicy.toDet π) s₁ ω t = .state s'} ≤ 1 := by
      rw [← measure_union hdisj ((measurable_epState (StatDetPolicy.toDet π) s₁ t)
        (MeasurableSet.of_discrete (s := {x : AugState S | ∃ s' ∈ U, x = .state s'})))]
      exact prob_le_one
    rw [h1] at hsum
    have h0 : M.epEnvMeasure {ω | epState (StatDetPolicy.toDet π) s₁ ω t = .goal} ≤ 0 := by
      have hsum' : M.epEnvMeasure {ω | epState (StatDetPolicy.toDet π) s₁ ω t = .goal} + 1 ≤ 0 + 1 := by
        simpa using hsum
      exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hsum'
    exact le_antisymm h0 (zero_le _)
  have hreach_s₁ : M.epEnvMeasure {ω | epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤} = 1 := by
    have hae := hreach (StatDetPolicy.toDet π) s₁
    rw [ae_iff] at hae
    have hcompl : {ω : EpEnv S A | epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤}ᶜ =
        {ω | ¬ epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤} := rfl
    have hmeas : MeasurableSet {ω : EpEnv S A | epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤} := by
      have h_eq : {ω : EpEnv S A | epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤} =
          ⋃ t : ℕ, {ω | epState (StatDetPolicy.toDet π) s₁ ω t = .goal} := by
        ext ω; simp [epTau_ne_top_iff]
      rw [h_eq]
      exact MeasurableSet.iUnion fun t => measurableSet_epState_eq_goal (StatDetPolicy.toDet π) s₁ t
    have hsum : M.epEnvMeasure {ω | epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤} +
        M.epEnvMeasure {ω | epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤}ᶜ = 1 := by
      rw [measure_add_measure_compl hmeas, measure_univ]
    rw [hcompl, hae, add_zero] at hsum
    exact hsum
  have hzero_reach : M.epEnvMeasure {ω | epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤} = 0 := by
    have h_eq : {ω : EpEnv S A | epTau (StatDetPolicy.toDet π) s₁ ω ≠ ⊤} =
        ⋃ t : ℕ, {ω | epState (StatDetPolicy.toDet π) s₁ ω t = .goal} := by
      ext ω; simp [epTau_ne_top_iff]
    rw [h_eq]
    exact measure_iUnion_null hzero_t
  rw [hzero_reach] at hreach_s₁
  exact zero_ne_one hreach_s₁

lemma reachSet_card_ge (hreach : M.AllReach) (hA : 0 < A) :
    ∀ k : ℕ, min (k + 1) (S + 1) ≤ (M.reachSet k).card := by
  intro k
  induction k with
  | zero => simp [reachSet]
  | succ k ih =>
    by_cases hfull : M.reachSet k = Finset.univ
    · have hsub : M.reachSet (k + 1) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun x =>
          M.reachSet_mono (Nat.le_succ k) (hfull.symm ▸ Finset.mem_univ x)
      rw [hsub, Finset.card_univ, AugState.card_eq]
      exact min_le_right _ _
    · obtain ⟨s, hs_not, hs_pos⟩ := M.reachSet_step_exists hreach hA hfull
      have hmem : AugState.state s ∈ M.reachSet (k + 1) := by
        simp only [reachSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr hs_pos
      have hss : M.reachSet k ⊂ M.reachSet (k + 1) := by
        rw [Finset.ssubset_iff_of_subset (M.reachSet_mono (Nat.le_succ k))]
        exact ⟨.state s, hmem, hs_not⟩
      have hlt : (M.reachSet k).card < (M.reachSet (k + 1)).card := Finset.card_lt_card hss
      have hle_univ : (M.reachSet k).card < S + 1 := by
        have hlt' : M.reachSet k ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hfull⟩
        simpa [AugState.card_eq] using Finset.card_lt_card hlt'
      omega

lemma reachSet_eq_univ (hreach : M.AllReach) (hA : 0 < A) :
    M.reachSet S = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  have h1 := M.reachSet_card_ge hreach hA S
  have h2 : (M.reachSet S).card ≤ S + 1 := by
    simpa [AugState.card_eq] using Finset.card_le_univ (M.reachSet S)
  rw [AugState.card_eq]
  omega

-- Inductive lower bound on P(tau <= k) along reachSet

lemma prob_epTau_le_of_mem_reachSet (hA : 0 < A) :
    ∀ k : ℕ, ∀ (π : DetPolicy S A) (s : Fin S),
      AugState.state s ∈ M.reachSet k →
      ENNReal.ofReal ((M.pMin hA) ^ k) ≤ M.epEnvMeasure {ω | epTau π s ω ≤ k} := by
  intro k
  induction k with
  | zero =>
    intro π s hs
    simp [reachSet] at hs
  | succ k ih =>
    intro π s hs
    have hpm_pos : 0 < M.pMin hA := M.pMin_pos hA
    have hpm_le : M.pMin hA ≤ 1 := M.pMin_le_one hA
    simp only [reachSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with hmem_k | hpos_all
    · calc ENNReal.ofReal ((M.pMin hA) ^ (k + 1))
          ≤ ENNReal.ofReal ((M.pMin hA) ^ k) := by
            apply ENNReal.ofReal_le_ofReal
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hpm_pos.le k) hpm_le
        _ ≤ M.epEnvMeasure {ω | epTau π s ω ≤ k} := ih π s hmem_k
        _ ≤ M.epEnvMeasure {ω | epTau π s ω ≤ ((k + 1 : ℕ) : ℕ∞)} := by
            apply measure_mono
            intro ω hω
            have hle : (k : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ k
            exact le_trans hω hle
    · let a := π 0 Fin.elim0 s
      have hsum_pos : 0 < ∑ y ∈ M.reachSet k, M.P s a y := hpos_all a
      have hex : ∃ y ∈ M.reachSet k, 0 < M.P s a y := by
        by_contra hall
        push_neg at hall
        have hle := Finset.sum_nonpos fun y hy => hall y hy
        linarith
      rcases hex with ⟨y₀, hy₀_mem, hy₀_pos⟩
      have hPy₀ : M.pMin hA ≤ M.P s a y₀ := M.pMin_le_of_pos hA hy₀_pos
      have hset_eq : {ω : EpEnv S A | epTau π s ω ≤ ((k + 1 : ℕ) : ℕ∞)} =
          {ω : EpEnv S A | epState π s ω (k + 1) = .goal} := by
        ext ω; exact epTau_le_nat_iff π s ω (k + 1)
      rw [hset_eq]
      let f : (Fin 1 → StepTable S A) → EpEnv S A → ℝ≥0∞ := fun w ω' =>
        match w 0 (s, a) with
        | .goal => 1
        | .state s' =>
          Set.indicator {ω'' | epState (contPolicy π (snocVec Fin.elim0 (s, a))) s' ω'' k = .goal}
            (fun _ => (1 : ℝ≥0∞)) ω'
      have hmeas_f : Measurable (Function.uncurry f) := by
        have hsum_f : Function.uncurry f = fun p =>
            ∑ w₀ : Fin 1 → StepTable S A,
              Set.indicator {q : (Fin 1 → StepTable S A) × EpEnv S A | q.1 = w₀}
                (fun q => f w₀ q.2) p := by
          funext ⟨w, ω'⟩
          rw [Finset.sum_eq_single w]
          · simp
          · intro w₀ _ hw₀; simp [Set.indicator_of_notMem, Ne.symm hw₀]
          · intro hw; exact (hw (Finset.mem_univ w)).elim
        rw [hsum_f]
        refine Finset.measurable_sum _ fun w₀ _ => ?_
        refine Measurable.indicator ?_ (measurable_fst (MeasurableSet.of_discrete (s := {w₀})))
        dsimp only [f]
        cases w₀ 0 (s, a) with
        | goal => exact measurable_const
        | state s' =>
          exact (measurable_const.indicator
            (measurableSet_epState_eq_goal _ s' k)).comp measurable_snd
      have hcongr : ∀ ω : EpEnv S A,
          Set.indicator {ω' | epState π s ω' (k + 1) = .goal} (fun _ => (1 : ℝ≥0∞)) ω =
          f (prefixEnv 1 ω) (shiftEnv 1 ω) := by
        intro ω
        have h1 : epState π s ω 1 = ω 0 (s, a) := rfl
        have hhist1 : (epTrace π s ω 1).2 = snocVec Fin.elim0 (s, a) := rfl
        dsimp only [f, prefixEnv]
        simp only [Fin.val_zero]
        cases hnx : ω 0 (s, a) with
        | goal =>
          have hgoal : epState π s ω (k + 1) = .goal :=
            epState_goal_mono π s ω (Nat.succ_le_succ (Nat.zero_le k)) (by rw [h1, hnx])
          simp only [Set.indicator, Set.mem_setOf_eq, if_pos hgoal]
        | state s' =>
          have hs' : epState π s ω 1 = .state s' := by rw [h1, hnx]
          have hadd := (epTrace_add π s ω 1 hs' k).1
          rw [hhist1, Nat.add_comm] at hadd
          by_cases hg : epState π s ω (k + 1) = .goal
          · have hg' : epState (contPolicy π (snocVec Fin.elim0 (s, a))) s' (shiftEnv 1 ω) k = .goal := by
              rwa [← hadd]
            simp only [Set.indicator, Set.mem_setOf_eq, if_pos hg, if_pos hg']
          · have hg' : ¬ epState (contPolicy π (snocVec Fin.elim0 (s, a))) s' (shiftEnv 1 ω) k = .goal := by
              rwa [← hadd]
            simp only [Set.indicator, Set.mem_setOf_eq, if_neg hg, if_neg hg']
      have hlhs : M.epEnvMeasure {ω | epState π s ω (k + 1) = .goal} =
          ∫⁻ ω, f (prefixEnv 1 ω) (shiftEnv 1 ω) ∂M.epEnvMeasure := by
        simp_rw [← hcongr]
        rw [lintegral_indicator (measurableSet_epState_eq_goal π s (k + 1))]
        simp
      rw [hlhs, epEnvMeasure, lintegral_infMeasure_split M.stepMeasure 1 f hmeas_f]
      have hinner : ∀ w : Fin 1 → StepTable S A,
          ∫⁻ ω', f w ω' ∂infMeasure M.stepMeasure =
          match w 0 (s, a) with
          | .goal => 1
          | .state s' => M.epEnvMeasure
              {ω'' | epTau (contPolicy π (snocVec Fin.elim0 (s, a))) s' ω'' ≤ k} := by
        intro w
        dsimp only [f]
        cases w 0 (s, a) with
        | goal => simp
        | state s' =>
          rw [lintegral_indicator (measurableSet_epState_eq_goal _ s' k)]
          simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, epEnvMeasure]
          congr 1; ext ω''; exact (epTau_le_nat_iff _ s' ω'' k).symm
      simp_rw [hinner]
      rw [M.sum_pi_one_step_ennreal (fun x => match x (s, a) with
          | .goal => 1
          | .state s' => M.epEnvMeasure
              {ω'' | epTau (contPolicy π (snocVec Fin.elim0 (s, a))) s' ω'' ≤ k}),
        M.sum_stepMeasure_eval_ennreal s a (fun y => match y with
          | .goal => 1
          | .state s' => M.epEnvMeasure
              {ω'' | epTau (contPolicy π (snocVec Fin.elim0 (s, a))) s' ω'' ≤ k})]
      let g_y : AugState S → ℝ≥0∞ := fun y =>
        ENNReal.ofReal (M.P s a y) *
          (match y with
          | .goal => 1
          | .state s' => M.epEnvMeasure
              {ω'' | epTau (contPolicy π (snocVec Fin.elim0 (s, a))) s' ω'' ≤ k})
      have hterm : ENNReal.ofReal ((M.pMin hA) ^ (k + 1)) ≤ g_y y₀ := by
        dsimp only [g_y]
        rw [pow_succ', ENNReal.ofReal_mul hpm_pos.le]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal hPy₀) ?_
        cases y₀ with
        | goal =>
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hpm_pos.le hpm_le)
        | state s' => exact ih _ s' hy₀_mem
      exact le_trans hterm (Finset.single_le_sum (f := g_y) (fun _ _ => zero_le _) (Finset.mem_univ y₀))

-- Block iteration lemma for uniform tail bounds

lemma tail_block_iter {L : ℕ} {q : ℝ} (hq0 : 0 ≤ q)
    (hblock : ∀ (π : DetPolicy S A) (s : Fin S),
      M.epEnvMeasure {ω | (L : ℕ∞) < epTau π s ω} ≤ ENNReal.ofReal q) :
    ∀ m : ℕ, ∀ (π : DetPolicy S A) (s : Fin S),
      M.epEnvMeasure {ω | ((m * L : ℕ) : ℕ∞) < epTau π s ω} ≤ ENNReal.ofReal (q ^ m) := by
  intro m
  induction m with
  | zero =>
    intro π s
    simp only [zero_mul, pow_zero, ENNReal.ofReal_one]
    exact prob_le_one
  | succ m ih =>
    intro π s
    have hset : {ω : EpEnv S A | (((m + 1) * L : ℕ) : ℕ∞) < epTau π s ω} =
        {ω : EpEnv S A | epState π s ω (L + m * L) ≠ .goal} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [nat_lt_epTau_iff]
      have : (m + 1) * L = L + m * L := by ring
      rw [this]
    rw [hset]
    let f : (Fin L → StepTable S A) → EpEnv S A → ℝ≥0∞ := fun w ω' =>
      match (epTracePrefix π s L w).1 with
      | .goal => 0
      | .state s_L =>
        Set.indicator {ω'' | epState (contPolicy π (epTracePrefix π s L w).2) s_L ω'' (m * L) ≠ .goal}
          (fun _ => (1 : ℝ≥0∞)) ω'
    have hmeas_f : Measurable (Function.uncurry f) := by
      have hsum_f : Function.uncurry f = fun p =>
          ∑ w₀ : Fin L → StepTable S A,
            Set.indicator {q : (Fin L → StepTable S A) × EpEnv S A | q.1 = w₀}
              (fun q => f w₀ q.2) p := by
        funext ⟨w, ω'⟩
        rw [Finset.sum_eq_single w]
        · simp
        · intro w₀ _ hw₀; simp [Set.indicator_of_notMem, Ne.symm hw₀]
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      rw [hsum_f]
      refine Finset.measurable_sum _ fun w₀ _ => ?_
      refine Measurable.indicator ?_ (measurable_fst (MeasurableSet.of_discrete (s := {w₀})))
      dsimp only [f]
      cases (epTracePrefix π s L w₀).1 with
      | goal => exact measurable_const
      | state s_L =>
        exact (measurable_const.indicator
          (measurableSet_epState_ne_goal _ s_L (m * L))).comp measurable_snd
    have hcongr : ∀ ω : EpEnv S A,
        Set.indicator {ω' | epState π s ω' (L + m * L) ≠ .goal} (fun _ => (1 : ℝ≥0∞)) ω =
        f (prefixEnv L ω) (shiftEnv L ω) := by
      intro ω
      dsimp only [f]
      cases hL : (epTracePrefix π s L (prefixEnv L ω)).1 with
      | goal =>
        have hgoalL : epState π s ω L = .goal := hL
        have hgoal := epState_goal_mono π s ω (Nat.le_add_right L (m * L)) hgoalL
        rw [Set.indicator_of_notMem (by simp [hgoal])]
      | state s_L =>
        dsimp only
        have hsL : epState π s ω L = .state s_L := hL
        have hadd := (epTrace_add π s ω L hsL (m * L)).1
        by_cases hne : epState π s ω (L + m * L) ≠ .goal
        · have hne' : epState (contPolicy π (epTracePrefix π s L (prefixEnv L ω)).2) s_L (shiftEnv L ω) (m * L) ≠ .goal := by
            change epState (contPolicy π (epTrace π s ω L).2) s_L (shiftEnv L ω) (m * L) ≠ .goal
            rw [← hadd]; exact hne
          simp only [Set.indicator, Set.mem_setOf_eq, if_pos hne, if_pos hne']
        · have hne' : ¬ epState (contPolicy π (epTracePrefix π s L (prefixEnv L ω)).2) s_L (shiftEnv L ω) (m * L) ≠ .goal := by
            change ¬ epState (contPolicy π (epTrace π s ω L).2) s_L (shiftEnv L ω) (m * L) ≠ .goal
            rw [← hadd]; exact hne
          simp only [Set.indicator, Set.mem_setOf_eq, if_neg hne, if_neg hne']
    have hlhs : M.epEnvMeasure {ω | epState π s ω (L + m * L) ≠ .goal} =
        ∫⁻ ω, f (prefixEnv L ω) (shiftEnv L ω) ∂M.epEnvMeasure := by
      simp_rw [← hcongr]
      rw [lintegral_indicator (measurableSet_epState_ne_goal π s (L + m * L))]
      simp
    rw [hlhs, epEnvMeasure, lintegral_infMeasure_split M.stepMeasure L f hmeas_f]
    have hle_sum : ∑ w : Fin L → StepTable S A,
        (Measure.pi (fun _ : Fin L => M.stepMeasure) {w}) *
          ∫⁻ ω', f w ω' ∂infMeasure M.stepMeasure ≤
        ∑ w : Fin L → StepTable S A,
        (Measure.pi (fun _ : Fin L => M.stepMeasure) {w}) *
          ((if (epTracePrefix π s L w).1 ≠ .goal then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (q ^ m)) := by
      refine Finset.sum_le_sum fun w _ => mul_le_mul_left' ?_ _
      dsimp only [f]
      cases (epTracePrefix π s L w).1 with
      | goal => simp
      | state s_L =>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, one_mul]
        rw [lintegral_indicator (measurableSet_epState_ne_goal _ s_L (m * L))]
        simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
        have heq : {ω'' : EpEnv S A | epState (contPolicy π (epTracePrefix π s L w).2) s_L ω'' (m * L) ≠ .goal} =
            {ω'' : EpEnv S A | ((m * L : ℕ) : ℕ∞) < epTau (contPolicy π (epTracePrefix π s L w).2) s_L ω''} := by
          ext ω''; exact (nat_lt_epTau_iff _ s_L ω'' (m * L)).symm
        rw [heq]
        exact ih _ s_L
    have hpref : ∑ w : Fin L → StepTable S A,
        (Measure.pi (fun _ : Fin L => M.stepMeasure) {w}) *
          (if (epTracePrefix π s L w).1 ≠ .goal then (1 : ℝ≥0∞) else 0) =
        M.epEnvMeasure {ω | (L : ℕ∞) < epTau π s ω} := by
      rw [← lintegral_infMeasure_prefix M.stepMeasure L
        (fun w => if (epTracePrefix π s L w).1 ≠ .goal then (1 : ℝ≥0∞) else 0)]
      have hcongr2 : ∀ ω : EpEnv S A,
          (if (epTracePrefix π s L (prefixEnv L ω)).1 ≠ .goal then (1 : ℝ≥0∞) else 0) =
          Set.indicator {ω' | (L : ℕ∞) < epTau π s ω'} (fun _ => (1 : ℝ≥0∞)) ω := by
        intro ω
        change (if epState π s ω L ≠ .goal then (1 : ℝ≥0∞) else 0) = _
        by_cases hne : epState π s ω L ≠ .goal
        · have hmem : (L : ℕ∞) < epTau π s ω := (nat_lt_epTau_iff π s ω L).mpr hne
          simp only [Set.indicator, Set.mem_setOf_eq, if_pos hne, if_pos hmem]
        · have hnot : ¬ (L : ℕ∞) < epTau π s ω := by
            rwa [nat_lt_epTau_iff]
          simp only [Set.indicator, Set.mem_setOf_eq, if_neg hne, if_neg hnot]
      simp_rw [hcongr2]
      have hmeas_lt : MeasurableSet {ω' : EpEnv S A | (L : ℕ∞) < epTau π s ω'} := by
        have heq : {ω' : EpEnv S A | (L : ℕ∞) < epTau π s ω'} = {ω' | epState π s ω' L ≠ .goal} := by
          ext ω'; exact nat_lt_epTau_iff π s ω' L
        rw [heq]
        exact measurableSet_epState_ne_goal π s L
      rw [lintegral_indicator hmeas_lt]
      simp [epEnvMeasure]
    calc _ ≤ ∑ w : Fin L → StepTable S A,
          (Measure.pi (fun _ : Fin L => M.stepMeasure) {w}) *
            ((if (epTracePrefix π s L w).1 ≠ .goal then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (q ^ m)) := hle_sum
      _ = (∑ w : Fin L → StepTable S A,
          (Measure.pi (fun _ : Fin L => M.stepMeasure) {w}) *
            (if (epTracePrefix π s L w).1 ≠ .goal then (1 : ℝ≥0∞) else 0)) *
          ENNReal.ofReal (q ^ m) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => by rw [mul_assoc]
      _ = M.epEnvMeasure {ω | (L : ℕ∞) < epTau π s ω} * ENNReal.ofReal (q ^ m) := by
          rw [hpref]
      _ ≤ ENNReal.ofReal q * ENNReal.ofReal (q ^ m) := mul_le_mul_right' (hblock π s) _
      _ = ENNReal.ofReal (q ^ (m + 1)) := by
          rw [← ENNReal.ofReal_mul hq0, pow_succ']

-- Proposition 1.1 Part 1a: Uniform (1 - pMin^S)^m geometric tail

lemma prop11_geom_tail_pMin (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A)
    (s : Fin S) (m : ℕ) :
    M.epEnvMeasure {ω | ((m * S : ℕ) : ℕ∞) < epTau π s ω} ≤
      ENNReal.ofReal ((1 - (M.pMin hA) ^ S) ^ m) := by
  have hpm0 : 0 < M.pMin hA := M.pMin_pos hA
  have hpm1 : M.pMin hA ≤ 1 := M.pMin_le_one hA
  have hq0 : 0 ≤ 1 - (M.pMin hA) ^ S := by
    linarith [pow_le_one₀ hpm0.le hpm1 (n := S)]
  refine M.tail_block_iter hq0 (fun π' s' => ?_) m π s
  have hmem : AugState.state s' ∈ M.reachSet S := by
    rw [M.reachSet_eq_univ hreach hA]; exact Finset.mem_univ _
  have hle := M.prob_epTau_le_of_mem_reachSet hA S π' s' hmem
  have hcompl : {ω : EpEnv S A | (S : ℕ∞) < epTau π' s' ω} =
      {ω : EpEnv S A | epTau π' s' ω ≤ S}ᶜ := by
    ext ω; simp [not_le]
  have hmeas : MeasurableSet {ω : EpEnv S A | epTau π' s' ω ≤ S} := by
    have heq : {ω : EpEnv S A | epTau π' s' ω ≤ S} = {ω | epState π' s' ω S = .goal} := by
      ext ω; exact epTau_le_nat_iff π' s' ω S
    rw [heq]; exact measurableSet_epState_eq_goal π' s' S
  rw [hcompl, prob_compl_eq_one_sub hmeas, ENNReal.ofReal_sub _ (pow_nonneg hpm0.le S),
    ENNReal.ofReal_one]
  exact tsub_le_tsub_left hle 1

-- Expected hitting time upper bound from block geometric tail

lemma epExpTau_le_of_geom_tail {L : ℕ} (hL : 0 < L) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (π : DetPolicy S A) (s : Fin S)
    (htail : ∀ m : ℕ, M.epEnvMeasure {ω | ((m * L : ℕ) : ℕ∞) < epTau π s ω} ≤
      ENNReal.ofReal (q ^ m)) :
    epExpTau M π s ≤ ENNReal.ofReal ((L : ℝ) / (1 - q)) := by
  rw [epExpTau, lintegral_epTau_eq_tsum]
  have hgroup : ∑' n : ℕ, M.epEnvMeasure {ω | epState π s ω n ≠ .goal} =
      ∑' m : ℕ, ∑ r ∈ Finset.range L, M.epEnvMeasure {ω | epState π s ω (m * L + r) ≠ .goal} := by
    have hbij : (∑' p : ℕ × Fin L,
        M.epEnvMeasure {ω | epState π s ω (p.1 * L + p.2.1) ≠ .goal}) =
        ∑' n : ℕ, M.epEnvMeasure {ω | epState π s ω n ≠ .goal} := by
      let e : ℕ × Fin L ≃ ℕ :=
        { toFun := fun p => p.1 * L + p.2.1
          invFun := fun n => (n / L, ⟨n % L, Nat.mod_lt n hL⟩)
          left_inv := fun ⟨m, ⟨r, hr⟩⟩ => by
            ext
            · simp [Nat.add_div_of_dvd_right (Nat.dvd_mul_left L m), Nat.div_eq_of_lt hr,
                Nat.mul_div_cancel m hL]
            · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
          right_inv := fun n => by
            dsimp only
            rw [Nat.mul_comm, Nat.div_add_mod] }
      exact e.tsum_eq (fun n => M.epEnvMeasure {ω | epState π s ω n ≠ .goal})
    rw [← hbij, ENNReal.tsum_prod']
    refine tsum_congr fun m => ?_
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range
      (fun r => M.epEnvMeasure {ω | epState π s ω (m * L + r) ≠ .goal}) L]
  rw [hgroup]
  have hstep : ∀ m : ℕ,
      ∑ r ∈ Finset.range L, M.epEnvMeasure {ω | epState π s ω (m * L + r) ≠ .goal} ≤
      (L : ℝ≥0∞) * ENNReal.ofReal (q ^ m) := by
    intro m
    calc ∑ r ∈ Finset.range L, M.epEnvMeasure {ω | epState π s ω (m * L + r) ≠ .goal}
        ≤ ∑ _r ∈ Finset.range L, M.epEnvMeasure {ω | ((m * L : ℕ) : ℕ∞) < epTau π s ω} := by
          refine Finset.sum_le_sum fun r _ => measure_mono fun ω hω => ?_
          rw [Set.mem_setOf_eq, nat_lt_epTau_iff]
          intro hgoal
          exact hω (epState_goal_mono π s ω (Nat.le_add_right (m * L) r) hgoal)
      _ = (L : ℝ≥0∞) * M.epEnvMeasure {ω | ((m * L : ℕ) : ℕ∞) < epTau π s ω} := by simp
      _ ≤ (L : ℝ≥0∞) * ENNReal.ofReal (q ^ m) := mul_le_mul_left' (htail m) _
  calc ∑' m : ℕ, ∑ r ∈ Finset.range L, M.epEnvMeasure {ω | epState π s ω (m * L + r) ≠ .goal}
      ≤ ∑' m : ℕ, (L : ℝ≥0∞) * ENNReal.ofReal (q ^ m) := ENNReal.tsum_le_tsum hstep
    _ = (L : ℝ≥0∞) * ∑' m : ℕ, (ENNReal.ofReal q) ^ m := by
        rw [ENNReal.tsum_mul_left]
        congr 1; refine tsum_congr fun m => ENNReal.ofReal_pow hq0 m
    _ = (L : ℝ≥0∞) * (1 - ENNReal.ofReal q)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((L : ℝ) / (1 - q)) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg L),
          ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by linarith),
          ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]

lemma epExpTau_le_pMin_bound (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s : Fin S) :
    epExpTau M π s ≤ ENNReal.ofReal ((S : ℝ) * (M.pMin hA)⁻¹ ^ S) := by
  have hS : 0 < S := Fin.pos M.s₀
  have hpm0 : 0 < M.pMin hA := M.pMin_pos hA
  have hpm1 : M.pMin hA ≤ 1 := M.pMin_le_one hA
  have hq0 : 0 ≤ 1 - (M.pMin hA) ^ S := by linarith [pow_le_one₀ hpm0.le hpm1 (n := S)]
  have hq1 : 1 - (M.pMin hA) ^ S < 1 := by linarith [pow_pos hpm0 S]
  have h1 := M.epExpTau_le_of_geom_tail hS hq0 hq1 π s (M.prop11_geom_tail_pMin hreach hA π s)
  have heq : (S : ℝ) / (1 - (1 - (M.pMin hA) ^ S)) = (S : ℝ) * (M.pMin hA)⁻¹ ^ S := by
    rw [sub_sub_cancel, div_eq_mul_inv, inv_pow]
  rwa [heq] at h1

lemma one_le_epExpTau (π : DetPolicy S A) (s : Fin S) :
    (1 : ℝ≥0∞) ≤ epExpTau M π s := by
  calc (1 : ℝ≥0∞) = ∫⁻ _ω, (1 : ℝ≥0∞) ∂M.epEnvMeasure := by simp
    _ ≤ ∫⁻ ω, (epTau π s ω : ℝ≥0∞) ∂M.epEnvMeasure := by
        refine lintegral_mono fun ω => ?_
        simpa using ENat.toENNReal_le.mpr (one_le_epTau π s ω)

lemma Tmax_bounds (hreach : M.AllReach) (hA : 0 < A) :
    1 ≤ M.Tmax ∧ M.Tmax ≤ (S : ℝ) * (M.pMin hA)⁻¹ ^ S ∧
    ∀ (π : DetPolicy S A) (s : Fin S), epExpTau M π s ≤ ENNReal.ofReal M.Tmax := by
  let π₀ : DetPolicy S A := fun _ _ _ => ⟨0, hA⟩
  have hnonneg : 0 ≤ (S : ℝ) * (M.pMin hA)⁻¹ ^ S :=
    mul_nonneg (Nat.cast_nonneg S) (pow_nonneg (inv_nonneg.mpr (M.pMin_pos hA).le) S)
  have hbdd : BddAbove {t : ℝ | ∃ (π : DetPolicy S A) (s : Fin S), t = (epExpTau M π s).toReal} := by
    refine ⟨(S : ℝ) * (M.pMin hA)⁻¹ ^ S, ?_⟩
    rintro t ⟨π, s, rfl⟩
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (M.epExpTau_le_pMin_bound hreach hA π s)
    rwa [ENNReal.toReal_ofReal hnonneg] at hle
  have hne : {t : ℝ | ∃ (π : DetPolicy S A) (s : Fin S), t = (epExpTau M π s).toReal}.Nonempty :=
    ⟨(epExpTau M π₀ M.s₀).toReal, π₀, M.s₀, rfl⟩
  have hge1 : 1 ≤ M.Tmax := by
    have h1 : 1 ≤ (epExpTau M π₀ M.s₀).toReal := by
      have hfin : epExpTau M π₀ M.s₀ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (M.epExpTau_le_pMin_bound hreach hA π₀ M.s₀)
      simpa using ENNReal.toReal_mono hfin (M.one_le_epExpTau π₀ M.s₀)
    exact le_trans h1 (le_csSup hbdd ⟨π₀, M.s₀, rfl⟩)
  have hleU : M.Tmax ≤ (S : ℝ) * (M.pMin hA)⁻¹ ^ S := by
    refine csSup_le hne ?_
    rintro t ⟨π, s, rfl⟩
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top (M.epExpTau_le_pMin_bound hreach hA π s)
    rwa [ENNReal.toReal_ofReal hnonneg] at hle
  refine ⟨hge1, hleU, fun π s => ?_⟩
  have hfin : epExpTau M π s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (M.epExpTau_le_pMin_bound hreach hA π s)
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨π, s, rfl⟩)

-- Tmax-scale tail (2^{-m}) and second moment E[tau^2] <= 12 t₀^2 <= 108 Tmax^2

lemma prop11_half_tail (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s : Fin S)
    (m : ℕ) :
    let t₀ := Nat.ceil (2 * M.Tmax)
    M.epEnvMeasure {ω | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
  intro t₀
  have hT1 : 1 ≤ M.Tmax := (M.Tmax_bounds hreach hA).1
  have ht0_ge : 2 * M.Tmax ≤ (t₀ : ℝ) := Nat.le_ceil _
  have ht0_pos : (0 : ℝ) < (t₀ : ℝ) := by linarith
  refine M.tail_block_iter (by norm_num) (fun π' s' => ?_) m π s
  have hmarkov : ENNReal.ofReal (t₀ : ℝ) * M.epEnvMeasure {ω | (t₀ : ℕ∞) < epTau π' s' ω} ≤
      epExpTau M π' s' := by
    calc ENNReal.ofReal (t₀ : ℝ) * M.epEnvMeasure {ω | (t₀ : ℕ∞) < epTau π' s' ω}
        ≤ ENNReal.ofReal (t₀ : ℝ) *
            M.epEnvMeasure {ω | ENNReal.ofReal (t₀ : ℝ) ≤ (epTau π' s' ω : ℝ≥0∞)} := by
          refine mul_le_mul_left' (measure_mono fun ω hω => ?_) _
          rw [Set.mem_setOf_eq, ENNReal.ofReal_natCast]
          exact_mod_cast le_of_lt hω
      _ ≤ ∫⁻ ω, (epTau π' s' ω : ℝ≥0∞) ∂M.epEnvMeasure :=
          mul_meas_ge_le_lintegral₀ (measurable_epTau_ennreal π' s').aemeasurable _
  have hleT := (M.Tmax_bounds hreach hA).2.2 π' s'
  have hmul : ENNReal.ofReal (t₀ : ℝ) * M.epEnvMeasure {ω | (t₀ : ℕ∞) < epTau π' s' ω} ≤
      ENNReal.ofReal (t₀ : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) := by
    refine le_trans (le_trans hmarkov hleT) ?_
    rw [← ENNReal.ofReal_mul ht0_pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr ht0_pos).ne'
    ENNReal.ofReal_ne_top).mp hmul

lemma sum_sq_half_pow_le_twelve (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ m ≤ 12 := by
  let f : ℕ → ℝ := fun m => (2 * (m : ℝ) ^ 2 + 8 * (m : ℝ) + 12) * (1 / 2 : ℝ) ^ m
  have hdiff : ∀ m : ℕ, ((m + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ m = f m - f (m + 1) := by
    intro m
    dsimp only [f]
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hdiff]
  have htel : ∑ m ∈ Finset.range N, (f m - f (m + 1)) = f 0 - f N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel]
  have hf0 : f 0 = 12 := by simp [f]
  have hfN : 0 ≤ f N := by
    dsimp only [f]
    positivity
  linarith

lemma prop11_epTau_sq_bound (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s : Fin S) :
    let t₀ := Nat.ceil (2 * M.Tmax)
    ∫⁻ ω, (epTau π s ω : ℝ≥0∞) ^ 2 ∂M.epEnvMeasure ≤ ENNReal.ofReal (12 * (t₀ : ℝ) ^ 2) ∧
    (12 * (t₀ : ℝ) ^ 2 ≤ 108 * M.Tmax ^ 2) := by
  intro t₀
  have hT1 : 1 ≤ M.Tmax := (M.Tmax_bounds hreach hA).1
  have ht0_le : (t₀ : ℝ) ≤ 3 * M.Tmax := by
    have hceil : (t₀ : ℝ) < 2 * M.Tmax + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have ht0_pos : 0 < t₀ := Nat.ceil_pos.mpr (by linarith)
  have h108 : 12 * (t₀ : ℝ) ^ 2 ≤ 108 * M.Tmax ^ 2 := by nlinarith
  refine ⟨?_, h108⟩
  have hae : ∀ᵐ ω ∂M.epEnvMeasure, epTau π s ω ≠ ⊤ := hreach π s
  have hpt : ∀ᵐ ω ∂M.epEnvMeasure,
      (epTau π s ω : ℝ≥0∞) ^ 2 ≤
        ∑' m : ℕ, Set.indicator {ω' | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω'}
          (fun _ => ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * (t₀ : ℝ) ^ 2)) ω := by
    filter_upwards [hae] with ω hfin
    cases hn : epTau π s ω with
    | top => exact (hfin hn).elim
    | coe n =>
      have hn1 : 1 ≤ n := by
        have := one_le_epTau π s ω
        rw [hn] at this; exact_mod_cast this
      let m := (n - 1) / t₀
      have hgt : ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω := by
        rw [hn]
        have h1 : m * t₀ ≤ n - 1 := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le (n - 1) t₀
        exact_mod_cast (show m * t₀ < n by omega)
      have hle : n ≤ (m + 1) * t₀ := by
        have hlt : n - 1 < m * t₀ + t₀ := Nat.lt_div_mul_add (a := n - 1) ht0_pos
        have hm1 : (m + 1) * t₀ = m * t₀ + t₀ := by ring
        omega
      have hterm : ((n : ℝ≥0∞) ^ 2) ≤
          Set.indicator {ω' | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω'}
            (fun _ => ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * (t₀ : ℝ) ^ 2)) ω := by
        have hmem : ω ∈ {ω' | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω'} := hgt
        rw [Set.indicator_of_mem hmem]
        have hcast : ((n : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((n : ℝ) ^ 2) := by
          rw [ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
        rw [hcast]
        apply ENNReal.ofReal_le_ofReal
        have hleR : (n : ℝ) ≤ ((m + 1 : ℝ) * (t₀ : ℝ)) := by exact_mod_cast hle
        nlinarith
      exact le_trans hterm (ENNReal.le_tsum m)
  calc ∫⁻ ω, (epTau π s ω : ℝ≥0∞) ^ 2 ∂M.epEnvMeasure
      ≤ ∫⁻ ω, ∑' m : ℕ, Set.indicator {ω' | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω'}
          (fun _ => ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * (t₀ : ℝ) ^ 2)) ω ∂M.epEnvMeasure :=
        lintegral_mono_ae hpt
    _ = ∑' m : ℕ, ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * (t₀ : ℝ) ^ 2) *
          M.epEnvMeasure {ω | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω} := by
        rw [lintegral_tsum]
        · refine tsum_congr fun m => ?_
          have hmset : MeasurableSet {ω' : EpEnv S A | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω'} := by
            have heq : {ω' : EpEnv S A | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω'} =
                {ω' | epState π s ω' (m * t₀) ≠ .goal} := by
              ext ω'; exact nat_lt_epTau_iff π s ω' (m * t₀)
            rw [heq]; exact measurableSet_epState_ne_goal π s (m * t₀)
          rw [lintegral_indicator hmset, lintegral_const, Measure.restrict_apply_univ]
        · intro m
          have hmset : MeasurableSet {ω' : EpEnv S A | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω'} := by
            have heq : {ω' : EpEnv S A | ((m * t₀ : ℕ) : ℕ∞) < epTau π s ω'} =
                {ω' | epState π s ω' (m * t₀) ≠ .goal} := by
              ext ω'; exact nat_lt_epTau_iff π s ω' (m * t₀)
            rw [heq]; exact measurableSet_epState_ne_goal π s (m * t₀)
          exact (measurable_const.indicator hmset).aemeasurable
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * (t₀ : ℝ) ^ 2) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
        refine ENNReal.tsum_le_tsum fun m =>
          mul_le_mul_left' (M.prop11_half_tail hreach hA π s m) _
    _ ≤ ENNReal.ofReal (12 * (t₀ : ℝ) ^ 2) := by
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun N => ?_
        have hrew : ∀ m : ℕ, ENNReal.ofReal (((m + 1 : ℝ) ^ 2) * (t₀ : ℝ) ^ 2) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ m) =
            ENNReal.ofReal (((t₀ : ℝ) ^ 2) * (((m + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ m)) := by
          intro m
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        simp_rw [hrew]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity), ← Finset.mul_sum]
        apply ENNReal.ofReal_le_ofReal
        have h12 := sum_sq_half_pow_le_twelve N
        nlinarith [sq_nonneg (t₀ : ℝ)]

lemma integrable_epTau_toNat (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s : Fin S) :
    Integrable (fun ω => ((epTau π s ω).toNat : ℝ)) M.epEnvMeasure := by
  have hmeas : Measurable (fun ω => ((epTau π s ω).toNat : ℝ)) := by
    have heq : (fun ω => ((epTau π s ω).toNat : ℝ)) =
        fun ω => (epTau π s ω : ℝ≥0∞).toReal := by
      funext ω
      cases epTau π s ω <;> simp
    rw [heq]
    exact (measurable_epTau_ennreal π s).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ ω, ‖((epTau π s ω).toNat : ℝ)‖ₑ ∂M.epEnvMeasure ≤ epExpTau M π s := by
    refine lintegral_mono fun ω => ?_
    rw [Real.enorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    cases epTau π s ω <;> simp
  exact lt_of_le_of_lt hle (lt_of_le_of_lt ((M.Tmax_bounds hreach hA).2.2 π s) ENNReal.ofReal_lt_top)

lemma integrable_epReturn (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s : Fin S) :
    Integrable (fun ω => epReturn M π s ω) M.epEnvMeasure := by
  refine (M.integrable_epTau_toNat hreach hA π s).mono' (measurable_epReturn M π s).aestronglyMeasurable ?_
  filter_upwards with ω
  simpa [Real.norm_eq_abs] using abs_epReturn_le_tau M π s ω

lemma integrable_epReturn_sq (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s : Fin S) :
    Integrable (fun ω => (epReturn M π s ω) ^ 2) M.epEnvMeasure := by
  refine ⟨((measurable_epReturn M π s).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ ω, ‖(epReturn M π s ω) ^ 2‖ₑ ∂M.epEnvMeasure ≤
      ∫⁻ ω, (epTau π s ω : ℝ≥0∞) ^ 2 ∂M.epEnvMeasure := by
    refine lintegral_mono fun ω => ?_
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    have hab := abs_epReturn_le_tau M π s ω
    have hsq : (epReturn M π s ω) ^ 2 ≤ ((epTau π s ω).toNat : ℝ) ^ 2 := by
      nlinarith [abs_nonneg (epReturn M π s ω), sq_abs (epReturn M π s ω)]
    calc ENNReal.ofReal ((epReturn M π s ω) ^ 2)
        ≤ ENNReal.ofReal (((epTau π s ω).toNat : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hsq
      _ = ((epTau π s ω).toNat : ℝ≥0∞) ^ 2 := by
          rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ (epTau π s ω : ℝ≥0∞) ^ 2 := by
          cases epTau π s ω <;> simp
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (M.prop11_epTau_sq_bound hreach hA π s).1 ENNReal.ofReal_lt_top)

lemma epSecondMoment_le_108 (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s : Fin S) :
    epSecondMoment M π s ≤ 108 * M.Tmax ^ 2 := by
  have hint := M.integrable_epReturn_sq hreach hA π s
  rw [epSecondMoment, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
    hint.aestronglyMeasurable]
  have hle : ∫⁻ ω, ENNReal.ofReal ((epReturn M π s ω) ^ 2) ∂M.epEnvMeasure ≤
      ENNReal.ofReal (108 * M.Tmax ^ 2) := by
    have h1 := M.prop11_epTau_sq_bound hreach hA π s
    calc ∫⁻ ω, ENNReal.ofReal ((epReturn M π s ω) ^ 2) ∂M.epEnvMeasure
        ≤ ∫⁻ ω, (epTau π s ω : ℝ≥0∞) ^ 2 ∂M.epEnvMeasure := by
          refine lintegral_mono fun ω => ?_
          have hab := abs_epReturn_le_tau M π s ω
          have hsq : (epReturn M π s ω) ^ 2 ≤ ((epTau π s ω).toNat : ℝ) ^ 2 := by
            nlinarith [abs_nonneg (epReturn M π s ω), sq_abs (epReturn M π s ω)]
          calc ENNReal.ofReal ((epReturn M π s ω) ^ 2)
              ≤ ENNReal.ofReal (((epTau π s ω).toNat : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hsq
            _ = ((epTau π s ω).toNat : ℝ≥0∞) ^ 2 := by
                rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ (epTau π s ω : ℝ≥0∞) ^ 2 := by cases epTau π s ω <;> simp
      _ ≤ ENNReal.ofReal (12 * (Nat.ceil (2 * M.Tmax) : ℝ) ^ 2) := h1.1
      _ ≤ ENNReal.ofReal (108 * M.Tmax ^ 2) := ENNReal.ofReal_le_ofReal h1.2
  have hnonneg : 0 ≤ 108 * M.Tmax ^ 2 := by positivity
  have hres := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hnonneg] at hres

lemma Rmax_le_sqrt108_Tmax (hreach : M.AllReach) (hA : 0 < A) :
    M.Rmax ≤ Real.sqrt 108 * M.Tmax := by
  let π₀ : DetPolicy S A := fun _ _ _ => ⟨0, hA⟩
  have hT0 : 0 ≤ M.Tmax := le_trans zero_le_one (M.Tmax_bounds hreach hA).1
  refine csSup_le ⟨Real.sqrt (epSecondMoment M π₀ M.s₀), π₀, M.s₀, rfl⟩ ?_
  rintro r ⟨π, s, rfl⟩
  calc Real.sqrt (epSecondMoment M π s)
      ≤ Real.sqrt (108 * M.Tmax ^ 2) := Real.sqrt_le_sqrt (M.epSecondMoment_le_108 hreach hA π s)
    _ = Real.sqrt 108 * M.Tmax := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT0]

-- Section 6: Proposition 1.1 Part 2 (Value, Second-Moment, and Variance Bellman Equations)

lemma epValue_sq_le_epSecondMoment (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A)
    (s : Fin S) :
    (epValue M π s) ^ 2 ≤ epSecondMoment M π s := by
  have hint1 := M.integrable_epReturn hreach hA π s
  have hint2 := M.integrable_epReturn_sq hreach hA π s
  have hvar : 0 ≤ ∫ ω, (epReturn M π s ω - epValue M π s) ^ 2 ∂M.epEnvMeasure :=
    integral_nonneg fun ω => sq_nonneg _
  have hsub_int : Integrable (fun ω => (epReturn M π s ω) ^ 2 - 2 * epValue M π s * epReturn M π s ω)
      M.epEnvMeasure := hint2.sub (hint1.const_mul (2 * epValue M π s))
  have hexp : (fun ω => (epReturn M π s ω - epValue M π s) ^ 2) =
      fun ω => ((epReturn M π s ω) ^ 2 - 2 * epValue M π s * epReturn M π s ω) +
        (epValue M π s) ^ 2 := by
    funext ω; ring
  rw [hexp, integral_add hsub_int (integrable_const ((epValue M π s) ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * epValue M π s)),
    integral_const_mul, integral_const] at hvar
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hvar
  change 0 ≤ epSecondMoment M π s - 2 * epValue M π s * epValue M π s + (epValue M π s) ^ 2 at hvar
  linarith

lemma prop11_bellman_stationary (hreach : M.AllReach) (hA : 0 < A) (π : StatDetPolicy S A) :
    let V : Fin S → ℝ := fun s => epValue M π.toDet s
    let W : Fin S → ℝ := fun s => epSecondMoment M π.toDet s
    let Sig : Fin S → ℝ := fun s => W s - (V s) ^ 2
    (∀ s : Fin S, 0 ≤ Sig s) ∧
    (∀ s : Fin S, V s = M.r s (π s) + dot (M.P s (π s)) (AugState.extZero V)) ∧
    (∀ s : Fin S, W s = (M.r s (π s)) ^ 2 +
      2 * M.r s (π s) * dot (M.P s (π s)) (AugState.extZero V) +
      dot (M.P s (π s)) (AugState.extZero W)) ∧
    (∀ s : Fin S, Sig s = varDist (M.P s (π s)) (AugState.extZero V) +
      dot (M.P s (π s)) (AugState.extZero Sig)) := by
  intro V W Sig
  have hSig0 : ∀ s, 0 ≤ Sig s := fun s => sub_nonneg.mpr (M.epValue_sq_le_epSecondMoment hreach hA π.toDet s)
  have hV : ∀ s, V s = M.r s (π s) + dot (M.P s (π s)) (AugState.extZero V) := by
    intro s
    let f : (Fin 1 → StepTable S A) → EpEnv S A → ℝ := fun w ω' =>
      M.r s (π s) + match w 0 (s, π s) with
        | .goal => 0
        | .state s' => epReturn M π.toDet s' ω'
    have hpeel : (fun ω => epReturn M π.toDet s ω) =ᵐ[M.epEnvMeasure]
        fun ω => f (prefixEnv 1 ω) (shiftEnv 1 ω) := by
      filter_upwards [hreach π.toDet s] with ω hfin
      have h1 := epReturn_peel_one M π.toDet s ω hfin
      have hcont : contPolicy π.toDet (epTrace π.toDet s ω 1).2 = π.toDet := rfl
      simpa [f, prefixEnv, StatDetPolicy.toDet, hcont] using h1
    have hint_f : Integrable (Function.uncurry f)
        ((Measure.pi (fun _ : Fin 1 => M.stepMeasure)).prod M.epEnvMeasure) := by
      have hsum : Function.uncurry f = fun p =>
          ∑ w₀ : Fin 1 → StepTable S A,
            Set.indicator {q : (Fin 1 → StepTable S A) × EpEnv S A | q.1 = w₀}
              (fun q => f w₀ q.2) p := by
        funext ⟨w, ω'⟩
        rw [Finset.sum_eq_single w]
        · simp
        · intro w₀ _ hw₀; simp [Set.indicator_of_notMem, Ne.symm hw₀]
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      rw [hsum]
      refine integrable_finset_sum _ fun w₀ _ => ?_
      have hprod_int : Integrable (fun q : (Fin 1 → StepTable S A) × EpEnv S A => f w₀ q.2)
          ((Measure.pi (fun _ : Fin 1 => M.stepMeasure)).prod M.epEnvMeasure) := by
        have h2 : Integrable (fun ω' : EpEnv S A => f w₀ ω') M.epEnvMeasure := by
          dsimp only [f]
          cases w₀ 0 (s, π s) with
          | goal => dsimp only; exact integrable_const _
          | state s' => dsimp only; exact (integrable_const _).add (M.integrable_epReturn hreach hA π.toDet s')
        exact h2.comp_snd (Measure.pi (fun _ : Fin 1 => M.stepMeasure))
      exact hprod_int.indicator (measurable_fst (MeasurableSet.of_discrete (s := {w₀})))
    change epValue M π.toDet s = _
    rw [epValue, integral_congr_ae hpeel]
    change ∫ ω, f (prefixEnv 1 ω) (shiftEnv 1 ω) ∂infMeasure M.stepMeasure = _
    rw [integral_infMeasure_split M.stepMeasure 1 f hint_f]
    have hinner : ∀ w : Fin 1 → StepTable S A,
        ∫ ω', f w ω' ∂infMeasure M.stepMeasure =
        M.r s (π s) + AugState.extZero V (w 0 (s, π s)) := by
      intro w
      dsimp only [f]
      cases hnx : w 0 (s, π s) with
      | goal => simp [AugState.extZero]
      | state s' =>
        dsimp only
        change ∫ ω', (M.r s (π s) + epReturn M π.toDet s' ω') ∂M.epEnvMeasure = _
        rw [integral_add (integrable_const _) (M.integrable_epReturn hreach hA π.toDet s')]
        simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        rfl
    simp_rw [hinner]
    rw [M.sum_pi_one_step_real (fun x => M.r s (π s) + AugState.extZero V (x (s, π s))),
      M.sum_stepMeasure_eval_real s (π s) (fun y => M.r s (π s) + AugState.extZero V y),
      dot_add, dot_const (M.P_isDist s (π s))]
  have hW : ∀ s, W s = (M.r s (π s)) ^ 2 +
      2 * M.r s (π s) * dot (M.P s (π s)) (AugState.extZero V) +
      dot (M.P s (π s)) (AugState.extZero W) := by
    intro s
    let f : (Fin 1 → StepTable S A) → EpEnv S A → ℝ := fun w ω' =>
      (M.r s (π s) + match w 0 (s, π s) with
        | .goal => 0
        | .state s' => epReturn M π.toDet s' ω') ^ 2
    have hpeel : (fun ω => (epReturn M π.toDet s ω) ^ 2) =ᵐ[M.epEnvMeasure]
        fun ω => f (prefixEnv 1 ω) (shiftEnv 1 ω) := by
      filter_upwards [hreach π.toDet s] with ω hfin
      have h1 := epReturn_peel_one M π.toDet s ω hfin
      have hcont : contPolicy π.toDet (epTrace π.toDet s ω 1).2 = π.toDet := rfl
      simp only [f, prefixEnv, Fin.val_zero]
      rw [h1]
      simp only [StatDetPolicy.toDet, hcont]
    have hint_f : Integrable (Function.uncurry f)
        ((Measure.pi (fun _ : Fin 1 => M.stepMeasure)).prod M.epEnvMeasure) := by
      have hsum : Function.uncurry f = fun p =>
          ∑ w₀ : Fin 1 → StepTable S A,
            Set.indicator {q : (Fin 1 → StepTable S A) × EpEnv S A | q.1 = w₀}
              (fun q => f w₀ q.2) p := by
        funext ⟨w, ω'⟩
        rw [Finset.sum_eq_single w]
        · simp
        · intro w₀ _ hw₀; simp [Set.indicator_of_notMem, Ne.symm hw₀]
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      rw [hsum]
      refine integrable_finset_sum _ fun w₀ _ => ?_
      have hprod_int : Integrable (fun q : (Fin 1 → StepTable S A) × EpEnv S A => f w₀ q.2)
          ((Measure.pi (fun _ : Fin 1 => M.stepMeasure)).prod M.epEnvMeasure) := by
        have h2 : Integrable (fun ω' : EpEnv S A => f w₀ ω') M.epEnvMeasure := by
          dsimp only [f]
          cases w₀ 0 (s, π s) with
          | goal => dsimp only; exact integrable_const _
          | state s' =>
            dsimp only
            have hsq : (fun ω' => (M.r s (π s) + epReturn M π.toDet s' ω') ^ 2) =
                fun ω' => ((M.r s (π s)) ^ 2 + 2 * M.r s (π s) * epReturn M π.toDet s' ω') +
                  (epReturn M π.toDet s' ω') ^ 2 := by funext ω'; ring
            rw [hsq]
            exact ((integrable_const _).add
              ((M.integrable_epReturn hreach hA π.toDet s').const_mul _)).add
              (M.integrable_epReturn_sq hreach hA π.toDet s')
        exact h2.comp_snd (Measure.pi (fun _ : Fin 1 => M.stepMeasure))
      exact hprod_int.indicator (measurable_fst (MeasurableSet.of_discrete (s := {w₀})))
    change epSecondMoment M π.toDet s = _
    rw [epSecondMoment, integral_congr_ae hpeel]
    change ∫ ω, f (prefixEnv 1 ω) (shiftEnv 1 ω) ∂infMeasure M.stepMeasure = _
    rw [integral_infMeasure_split M.stepMeasure 1 f hint_f]
    have hinner : ∀ w : Fin 1 → StepTable S A,
        ∫ ω', f w ω' ∂infMeasure M.stepMeasure =
        (M.r s (π s)) ^ 2 + 2 * M.r s (π s) * AugState.extZero V (w 0 (s, π s)) +
          AugState.extZero W (w 0 (s, π s)) := by
      intro w
      dsimp only [f]
      cases hnx : w 0 (s, π s) with
      | goal => simp [AugState.extZero]
      | state s' =>
        dsimp only
        change ∫ ω', (M.r s (π s) + epReturn M π.toDet s' ω') ^ 2 ∂M.epEnvMeasure = _
        have hsq : (fun ω' => (M.r s (π s) + epReturn M π.toDet s' ω') ^ 2) =
            fun ω' => ((M.r s (π s)) ^ 2 + 2 * M.r s (π s) * epReturn M π.toDet s' ω') +
              (epReturn M π.toDet s' ω') ^ 2 := by funext ω'; ring
        have hint_left : Integrable (fun ω' => (M.r s (π s)) ^ 2 + 2 * M.r s (π s) * epReturn M π.toDet s' ω')
            M.epEnvMeasure :=
          (integrable_const _).add ((M.integrable_epReturn hreach hA π.toDet s').const_mul _)
        rw [hsq, integral_add hint_left (M.integrable_epReturn_sq hreach hA π.toDet s'),
          integral_add (integrable_const _)
            ((M.integrable_epReturn hreach hA π.toDet s').const_mul _),
          integral_const_mul]
        simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        rfl
    simp_rw [hinner]
    rw [M.sum_pi_one_step_real (fun x => (M.r s (π s)) ^ 2 +
          2 * M.r s (π s) * AugState.extZero V (x (s, π s)) +
          AugState.extZero W (x (s, π s))),
      M.sum_stepMeasure_eval_real s (π s) (fun y => (M.r s (π s)) ^ 2 +
          2 * M.r s (π s) * AugState.extZero V y + AugState.extZero W y),
      dot_add, dot_add, dot_const (M.P_isDist s (π s)), dot_smul]
  refine ⟨hSig0, hV, hW, fun s => ?_⟩
  have hVs := hV s
  have hWs := hW s
  have hvar := varDist_eq_dot_sq_sub (M.P_isDist s (π s)) (AugState.extZero V)
  have hWsub : dot (M.P s (π s)) (AugState.extZero W) =
      dot (M.P s (π s)) (AugState.extZero Sig) +
      dot (M.P s (π s)) (fun y => (AugState.extZero V y) ^ 2) := by
    rw [← dot_add]
    congr 1; funext y
    cases y <;> simp [Sig]
  have hVsq : (V s) ^ 2 = (M.r s (π s)) ^ 2 +
      2 * M.r s (π s) * dot (M.P s (π s)) (AugState.extZero V) +
      (dot (M.P s (π s)) (AugState.extZero V)) ^ 2 := by
    rw [hVs]; ring
  dsimp only [Sig]
  linarith

-- Section 7: Proposition 1.1 Part 3 (Bellman Optimality Operator and Nonnegative Regret)

noncomputable def bellmanOp (hA : 0 < A) (V : Fin S → ℝ) (s : Fin S) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hA⟩, Finset.mem_univ _⟩
    (fun a => M.r s a + dot (M.P s a) (AugState.extZero V))

noncomputable def subOp (hA : 0 < A) (f : Fin S → ℝ) (s : Fin S) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hA⟩, Finset.mem_univ _⟩
    (fun a => ∑ s' : Fin S, M.P s a (.state s') * f s')

lemma subOp_nonneg (hA : 0 < A) {f : Fin S → ℝ} (hf : ∀ s, 0 ≤ f s) (s : Fin S) :
    0 ≤ M.subOp hA f s := by
  refine le_trans ?_ (Finset.le_sup' (fun a => ∑ s' : Fin S, M.P s a (.state s') * f s')
    (Finset.mem_univ ⟨0, hA⟩))
  exact Finset.sum_nonneg fun s' _ => mul_nonneg (M.P_nonneg s _ _) (hf s')

lemma subOp_mono (hA : 0 < A) {f g : Fin S → ℝ} (hfg : ∀ s, f s ≤ g s) (s : Fin S) :
    M.subOp hA f s ≤ M.subOp hA g s := by
  unfold subOp
  rw [Finset.sup'_le_iff]
  intro a _
  refine le_trans ?_ (Finset.le_sup' (fun a => ∑ s' : Fin S, M.P s a (.state s') * g s')
    (Finset.mem_univ a))
  exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hfg s') (M.P_nonneg s a _)

lemma subOp_smul (hA : 0 < A) {c : ℝ} (hc : 0 ≤ c) (f : Fin S → ℝ) (s : Fin S) :
    M.subOp hA (fun s' => c * f s') s = c * M.subOp hA f s := by
  apply le_antisymm
  · unfold subOp
    rw [Finset.sup'_le_iff]
    intro a _
    have hsum : ∑ s' : Fin S, M.P s a (.state s') * (c * f s') =
        c * ∑ s' : Fin S, M.P s a (.state s') * f s' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun a => ∑ s' : Fin S, M.P s a (.state s') * f s') (Finset.mem_univ a)) hc
  · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hA⟩, Finset.mem_univ _⟩
      (fun a => ∑ s' : Fin S, M.P s a (.state s') * f s')
    change c * Finset.univ.sup' _ _ ≤ _
    rw [ha]
    have hsum : c * ∑ s' : Fin S, M.P s a (.state s') * f s' =
        ∑ s' : Fin S, M.P s a (.state s') * (c * f s') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
    rw [hsum]
    exact Finset.le_sup' (fun a => ∑ s' : Fin S, M.P s a (.state s') * (c * f s'))
      (Finset.mem_univ a)

lemma abs_bellmanOp_sub_le (hA : 0 < A) (V W : Fin S → ℝ) (s : Fin S) :
    |M.bellmanOp hA V s - M.bellmanOp hA W s| ≤ M.subOp hA (fun s' => |V s' - W s'|) s := by
  have hone : ∀ (U₁ U₂ : Fin S → ℝ),
      M.bellmanOp hA U₁ s - M.bellmanOp hA U₂ s ≤ M.subOp hA (fun s' => |U₁ s' - U₂ s'|) s := by
    intro U₁ U₂
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hA⟩, Finset.mem_univ _⟩
      (fun a => M.r s a + dot (M.P s a) (AugState.extZero U₁))
    have h2 : M.r s a + dot (M.P s a) (AugState.extZero U₂) ≤ M.bellmanOp hA U₂ s :=
      Finset.le_sup' (fun a => M.r s a + dot (M.P s a) (AugState.extZero U₂)) (Finset.mem_univ a)
    change Finset.univ.sup' _ _ - _ ≤ _
    rw [ha]
    have hdiff : M.r s a + dot (M.P s a) (AugState.extZero U₁) -
        (M.r s a + dot (M.P s a) (AugState.extZero U₂)) =
        ∑ s' : Fin S, M.P s a (.state s') * (U₁ s' - U₂ s') := by
      have hsub := dot_sub (M.P s a) (AugState.extZero U₁) (AugState.extZero U₂)
      have hsum : dot (M.P s a) (fun y => AugState.extZero U₁ y - AugState.extZero U₂ y) =
          ∑ s' : Fin S, M.P s a (.state s') * (U₁ s' - U₂ s') := by
        unfold dot
        rw [AugState.sum_eq]
        simp
      linarith
    calc M.r s a + dot (M.P s a) (AugState.extZero U₁) - M.bellmanOp hA U₂ s
        ≤ ∑ s' : Fin S, M.P s a (.state s') * (U₁ s' - U₂ s') := by linarith
      _ ≤ ∑ s' : Fin S, M.P s a (.state s') * |U₁ s' - U₂ s'| :=
          Finset.sum_le_sum fun s' _ =>
            mul_le_mul_of_nonneg_left (le_abs_self _) (M.P_nonneg s a _)
      _ ≤ M.subOp hA (fun s' => |U₁ s' - U₂ s'|) s :=
          Finset.le_sup' (fun a => ∑ s' : Fin S, M.P s a (.state s') * |U₁ s' - U₂ s'|)
            (Finset.mem_univ a)
  rw [abs_le]
  refine ⟨?_, hone V W⟩
  have hsym := hone W V
  have heq : (fun s' => |W s' - V s'|) = fun s' => |V s' - W s'| := by
    funext s'; exact abs_sub_comm _ _
  rw [heq] at hsym
  linarith

lemma abs_bellmanOp_iter_sub_le (hA : 0 < A) (t : ℕ) (V W : Fin S → ℝ) (s : Fin S) :
    |(M.bellmanOp hA)^[t] V s - (M.bellmanOp hA)^[t] W s| ≤
      (M.subOp hA)^[t] (fun _ => dist V W) s := by
  induction t generalizing V W s with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    simpa [Real.dist_eq] using dist_le_pi_dist V W s
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc |M.bellmanOp hA ((M.bellmanOp hA)^[t] V) s - M.bellmanOp hA ((M.bellmanOp hA)^[t] W) s|
        ≤ M.subOp hA (fun s' => |(M.bellmanOp hA)^[t] V s' - (M.bellmanOp hA)^[t] W s'|) s :=
          M.abs_bellmanOp_sub_le hA _ _ s
      _ ≤ M.subOp hA ((M.subOp hA)^[t] (fun _ => dist V W)) s :=
          M.subOp_mono hA (fun s' => ih V W s') s

lemma subOp_iter_one_eq_policy_tail (hA : 0 < A) :
    ∀ t : ℕ, ∃ π : DetPolicy S A, ∀ s : Fin S,
      (M.subOp hA)^[t] (fun _ => (1 : ℝ)) s =
        (M.epEnvMeasure {ω | (t : ℕ∞) < epTau π s ω}).toReal := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun _ _ _ => ⟨0, hA⟩, fun s => ?_⟩
    simp only [Function.iterate_zero, id_eq]
    have hset : {ω : EpEnv S A | ((0 : ℕ) : ℕ∞) < epTau (fun _ _ _ => ⟨0, hA⟩) s ω} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, nat_lt_epTau_iff, epState_zero]
      simp
    rw [hset, measure_univ, ENNReal.toReal_one]
  | succ t ih =>
    obtain ⟨π_sub, hπ_sub⟩ := ih
    have hex_act : ∀ s : Fin S, ∃ a : Fin A,
        M.subOp hA ((M.subOp hA)^[t] (fun _ => (1 : ℝ))) s =
          ∑ s' : Fin S, M.P s a (.state s') * (M.subOp hA)^[t] (fun _ => (1 : ℝ)) s' := by
      intro s
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hA⟩, Finset.mem_univ _⟩
        (fun a => ∑ s' : Fin S, M.P s a (.state s') * (M.subOp hA)^[t] (fun _ => (1 : ℝ)) s')
      exact ⟨a, ha⟩
    choose act₀ hact₀ using hex_act
    let π : DetPolicy S A := fun k h s =>
      if hk : k = 0 then act₀ s
      else π_sub (k - 1) (fun i => h ⟨i.1 + 1, by omega⟩) s
    refine ⟨π, fun s => ?_⟩
    rw [Function.iterate_succ_apply', hact₀ s]
    have hcont : ∀ h₁ : EpHist S A 1, contPolicy π h₁ = π_sub := by
      intro h₁
      funext k h s'
      have hcast : ∀ (n m : ℕ) (heq : n = m) (g₁ : EpHist S A n) (g₂ : EpHist S A m),
          (∀ i : Fin n, g₁ i = g₂ ⟨i.1, by omega⟩) → π_sub n g₁ s' = π_sub m g₂ s' := by
        intro n m heq g₁ g₂ hg
        subst heq
        congr 1
        funext i
        exact hg i
      simp only [contPolicy, π]
      have hne : 1 + k ≠ 0 := by omega
      rw [dif_neg hne]
      exact hcast (1 + k - 1) k (by omega) _ h (fun i => by simp [contHist])
    have hset : {ω : EpEnv S A | ((t + 1 : ℕ) : ℕ∞) < epTau π s ω} =
        {ω : EpEnv S A | epState π s ω (1 + t) ≠ .goal} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [nat_lt_epTau_iff, Nat.add_comm]
    rw [hset]
    let f : (Fin 1 → StepTable S A) → EpEnv S A → ℝ≥0∞ := fun w ω' =>
      match w 0 (s, act₀ s) with
      | .goal => 0
      | .state s' =>
        Set.indicator {ω'' | epState π_sub s' ω'' t ≠ .goal} (fun _ => (1 : ℝ≥0∞)) ω'
    have hmeas_f : Measurable (Function.uncurry f) := by
      have hsum_f : Function.uncurry f = fun p =>
          ∑ w₀ : Fin 1 → StepTable S A,
            Set.indicator {q : (Fin 1 → StepTable S A) × EpEnv S A | q.1 = w₀}
              (fun q => f w₀ q.2) p := by
        funext ⟨w, ω'⟩
        rw [Finset.sum_eq_single w]
        · simp
        · intro w₀ _ hw₀; simp [Set.indicator_of_notMem, Ne.symm hw₀]
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      rw [hsum_f]
      refine Finset.measurable_sum _ fun w₀ _ => ?_
      refine Measurable.indicator ?_ (measurable_fst (MeasurableSet.of_discrete (s := {w₀})))
      dsimp only [f]
      cases w₀ 0 (s, act₀ s) with
      | goal => exact measurable_const
      | state s' =>
        exact (measurable_const.indicator
          (measurableSet_epState_ne_goal π_sub s' t)).comp measurable_snd
    have hcongr : ∀ ω : EpEnv S A,
        Set.indicator {ω' | epState π s ω' (1 + t) ≠ .goal} (fun _ => (1 : ℝ≥0∞)) ω =
        f (prefixEnv 1 ω) (shiftEnv 1 ω) := by
      intro ω
      have h1 : epState π s ω 1 = ω 0 (s, act₀ s) := by
        simp [epState, epTrace_succ, epTrace_zero, π]
      dsimp only [f, prefixEnv]
      simp only [Fin.val_zero]
      cases hnx : ω 0 (s, act₀ s) with
      | goal =>
        have hgoal := epState_goal_mono π s ω (Nat.le_add_right 1 t) (by rw [h1, hnx])
        rw [Set.indicator_of_notMem (by simp [hgoal])]
      | state s' =>
        have hs' : epState π s ω 1 = .state s' := by rw [h1, hnx]
        have hadd := (epTrace_add π s ω 1 hs' t).1
        rw [hcont] at hadd
        by_cases hne : epState π s ω (1 + t) ≠ .goal
        · have hne' : epState π_sub s' (shiftEnv 1 ω) t ≠ .goal := by rwa [← hadd]
          simp only [Set.indicator, Set.mem_setOf_eq, if_pos hne, if_pos hne']
        · have hne' : ¬ epState π_sub s' (shiftEnv 1 ω) t ≠ .goal := by rwa [← hadd]
          simp only [Set.indicator, Set.mem_setOf_eq, if_neg hne, if_neg hne']
    have hmeas_eq : M.epEnvMeasure {ω | epState π s ω (1 + t) ≠ .goal} =
        ∑ s' : Fin S, ENNReal.ofReal (M.P s (act₀ s) (.state s')) *
          M.epEnvMeasure {ω'' | (t : ℕ∞) < epTau π_sub s' ω''} := by
      have hlhs : M.epEnvMeasure {ω | epState π s ω (1 + t) ≠ .goal} =
          ∫⁻ ω, f (prefixEnv 1 ω) (shiftEnv 1 ω) ∂M.epEnvMeasure := by
        simp_rw [← hcongr]
        rw [lintegral_indicator (measurableSet_epState_ne_goal π s (1 + t))]
        simp
      rw [hlhs, epEnvMeasure, lintegral_infMeasure_split M.stepMeasure 1 f hmeas_f]
      have hinner : ∀ w : Fin 1 → StepTable S A,
          ∫⁻ ω', f w ω' ∂infMeasure M.stepMeasure =
          match w 0 (s, act₀ s) with
          | .goal => 0
          | .state s' => M.epEnvMeasure {ω'' | (t : ℕ∞) < epTau π_sub s' ω''} := by
        intro w
        dsimp only [f]
        cases w 0 (s, act₀ s) with
        | goal => simp
        | state s' =>
          rw [lintegral_indicator (measurableSet_epState_ne_goal π_sub s' t)]
          simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, epEnvMeasure]
          congr 1; ext ω''; exact (nat_lt_epTau_iff π_sub s' ω'' t).symm
      simp_rw [hinner]
      rw [M.sum_pi_one_step_ennreal (fun x => match x (s, act₀ s) with
            | .goal => 0
            | .state s' => M.epEnvMeasure {ω'' | (t : ℕ∞) < epTau π_sub s' ω''}),
        M.sum_stepMeasure_eval_ennreal s (act₀ s) (fun y => match y with
            | .goal => 0
            | .state s' => M.epEnvMeasure {ω'' | (t : ℕ∞) < epTau π_sub s' ω''}),
        AugState.sum_eq]
      simp [epEnvMeasure]
    rw [hmeas_eq, ENNReal.toReal_sum (fun s' _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.P_nonneg s (act₀ s) (.state s')), hπ_sub s']

lemma contracting_bellmanOp_pow_S (hreach : M.AllReach) (hA : 0 < A) :
    let q : ℝ≥0 := ⟨1 - (M.pMin hA) ^ S, by
      linarith [pow_le_one₀ (M.pMin_pos hA).le (M.pMin_le_one hA) (n := S)]⟩
    ContractingWith q ((M.bellmanOp hA)^[S]) := by
  intro q
  have hq_lt : q < 1 := by
    change (1 - (M.pMin hA) ^ S : ℝ) < 1
    linarith [pow_pos (M.pMin_pos hA) S]
  refine ⟨hq_lt, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
  rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg q) dist_nonneg)]
  intro s
  have h1 := M.abs_bellmanOp_iter_sub_le hA S V W s
  have hsmul : ∀ t : ℕ, ∀ s' : Fin S,
      (M.subOp hA)^[t] (fun _ => dist V W) s' = dist V W * (M.subOp hA)^[t] (fun _ => (1 : ℝ)) s' := by
    intro t
    induction t with
    | zero => intro s'; simp
    | succ t iht =>
      intro s'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have heq : (M.subOp hA)^[t] (fun _ => dist V W) =
          fun s'' => dist V W * (M.subOp hA)^[t] (fun _ => (1 : ℝ)) s'' := funext iht
      rw [heq, M.subOp_smul hA dist_nonneg]
  rw [Real.dist_eq]
  obtain ⟨π, hπ⟩ := M.subOp_iter_one_eq_policy_tail hA S
  have htail := M.prop11_geom_tail_pMin hreach hA π s 1
  simp only [one_mul, pow_one] at htail
  have hle_q : (M.subOp hA)^[S] (fun _ => (1 : ℝ)) s ≤ (q : ℝ) := by
    rw [hπ s]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    rwa [ENNReal.toReal_ofReal q.2] at h1
  calc |(M.bellmanOp hA)^[S] V s - (M.bellmanOp hA)^[S] W s|
      ≤ (M.subOp hA)^[S] (fun _ => dist V W) s := h1
    _ = dist V W * (M.subOp hA)^[S] (fun _ => (1 : ℝ)) s := hsmul S s
    _ ≤ dist V W * (q : ℝ) := mul_le_mul_of_nonneg_left hle_q dist_nonneg
    _ = (q : ℝ) * dist V W := mul_comm _ _

noncomputable def bellmanFixedPoint (hreach : M.AllReach) (hA : 0 < A) : Fin S → ℝ :=
  (M.contracting_bellmanOp_pow_S hreach hA).fixedPoint ((M.bellmanOp hA)^[S])

lemma bellmanOp_fixedPoint (hreach : M.AllReach) (hA : 0 < A) :
    M.bellmanOp hA (M.bellmanFixedPoint hreach hA) = M.bellmanFixedPoint hreach hA := by
  have hc := M.contracting_bellmanOp_pow_S hreach hA
  have hfix : ((M.bellmanOp hA)^[S]) (M.bellmanFixedPoint hreach hA) =
      M.bellmanFixedPoint hreach hA := hc.fixedPoint_isFixedPt
  have hfix2 : ((M.bellmanOp hA)^[S]) (M.bellmanOp hA (M.bellmanFixedPoint hreach hA)) =
      M.bellmanOp hA (M.bellmanFixedPoint hreach hA) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]
  exact hc.fixedPoint_unique hfix2

noncomputable def bellmanGap (hreach : M.AllReach) (hA : 0 < A) (s : Fin S) (a : Fin A) : ℝ :=
  M.bellmanFixedPoint hreach hA s - M.r s a -
    dot (M.P s a) (AugState.extZero (M.bellmanFixedPoint hreach hA))

lemma bellmanGap_nonneg (hreach : M.AllReach) (hA : 0 < A) (s : Fin S) (a : Fin A) :
    0 ≤ M.bellmanGap hreach hA s a := by
  unfold bellmanGap
  have hfix := congrFun (M.bellmanOp_fixedPoint hreach hA) s
  rw [← hfix]
  have hle : M.r s a + dot (M.P s a) (AugState.extZero (M.bellmanFixedPoint hreach hA)) ≤
      M.bellmanOp hA (M.bellmanFixedPoint hreach hA) s :=
    Finset.le_sup' (fun a' => M.r s a' + dot (M.P s a')
      (AugState.extZero (M.bellmanFixedPoint hreach hA))) (Finset.mem_univ a)
  linarith

-- Single-episode telescoping of Bellman gap

noncomputable def epStepGap (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : EpEnv S A) (t : ℕ) : ℝ :=
  match epTrace π s₁ ω t with
  | (.goal, _) => 0
  | (.state s, h) => M.bellmanGap hreach hA s (π t h s)

lemma epStepGap_nonneg (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : EpEnv S A) (t : ℕ) :
    0 ≤ M.epStepGap hreach hA π s₁ ω t := by
  unfold epStepGap
  cases epTrace π s₁ ω t with
  | mk st h =>
    cases st with
    | goal => exact le_refl 0
    | state s => exact M.bellmanGap_nonneg hreach hA s (π t h s)

lemma measurable_epStepGap (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s₁ : Fin S)
    (t : ℕ) : Measurable (fun ω => M.epStepGap hreach hA π s₁ ω t) := by
  have hcomp : (fun ω => M.epStepGap hreach hA π s₁ ω t) =
      (fun p : AugState S × EpHist S A t =>
        match p with | (.goal, _) => 0 | (.state s, h) => M.bellmanGap hreach hA s (π t h s)) ∘
      (fun ω => epTrace π s₁ ω t) := rfl
  rw [hcomp]
  exact (Measurable.of_discrete).comp (measurable_epTrace π s₁ t)

noncomputable def epTruncGap (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : EpEnv S A) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, M.epStepGap hreach hA π s₁ ω t

noncomputable def epGapSum (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s₁ : Fin S)
    (ω : EpEnv S A) : ℝ :=
  if epTau π s₁ ω = ⊤ then 0 else M.epTruncGap hreach hA π s₁ ω (epTau π s₁ ω).toNat

lemma integrable_epStepGap (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s₁ : Fin S)
    (t : ℕ) : Integrable (fun ω => M.epStepGap hreach hA π s₁ ω t) M.epEnvMeasure := by
  let Mg := Finset.univ.sup' ⟨(M.s₀, ⟨0, hA⟩), Finset.mem_univ _⟩
    (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
  refine Integrable.of_bound (M.measurable_epStepGap hreach hA π s₁ t).aestronglyMeasurable Mg
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (M.epStepGap_nonneg hreach hA π s₁ ω t)]
  unfold epStepGap
  cases epTrace π s₁ ω t with
  | mk st h =>
    cases st with
    | goal =>
      exact le_trans (M.bellmanGap_nonneg hreach hA M.s₀ ⟨0, hA⟩)
        (Finset.le_sup' (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
          (Finset.mem_univ (M.s₀, ⟨0, hA⟩)))
    | state s =>
      exact Finset.le_sup' (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
        (Finset.mem_univ (s, π t h s))

lemma epTrunc_gap_telescoping (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A)
    (s₁ : Fin S) (N : ℕ) :
    M.bellmanFixedPoint hreach hA s₁ -
      ∫ ω, (epTruncReturn M π s₁ ω N +
        AugState.extZero (M.bellmanFixedPoint hreach hA) (epState π s₁ ω N)) ∂M.epEnvMeasure =
      ∫ ω, M.epTruncGap hreach hA π s₁ ω N ∂M.epEnvMeasure := by
  let V := M.bellmanFixedPoint hreach hA
  induction N with
  | zero =>
    simp [epTruncReturn, epTruncGap, epState_zero]
  | succ N ih =>
    have hstep_int :
        ∫ ω, (AugState.extZero V (epState π s₁ ω N) - epStepReward M π s₁ ω N -
          AugState.extZero V (epState π s₁ ω (N + 1))) ∂M.epEnvMeasure =
        ∫ ω, M.epStepGap hreach hA π s₁ ω N ∂M.epEnvMeasure := by
      let g : (Fin N → StepTable S A) → (Fin 1 → StepTable S A) → ℝ := fun w u =>
        match (epTracePrefix π s₁ N w).1 with
        | .goal => 0
        | .state s =>
          let a := π N (epTracePrefix π s₁ N w).2 s
          V s - M.r s a - AugState.extZero V (u 0 (s, a))
      have hcongr : ∀ ω : EpEnv S A,
          AugState.extZero V (epState π s₁ ω N) - epStepReward M π s₁ ω N -
            AugState.extZero V (epState π s₁ ω (N + 1)) =
          g (prefixEnv N ω) (prefixEnv 1 (shiftEnv N ω)) := by
        intro ω
        have hsucc : epState π s₁ ω (N + 1) =
            match (epTrace π s₁ ω N).1 with
            | .goal => .goal
            | .state s => ω N (s, π N (epTrace π s₁ ω N).2 s) := by
          unfold epState
          rw [epTrace_succ]
          cases (epTrace π s₁ ω N).1 <;> rfl
        rw [hsucc]
        unfold epState epStepReward
        dsimp only [g, epTrace, prefixEnv, shiftEnv]
        cases htr : epTracePrefix π s₁ N (prefixEnv N ω) with
        | mk st h =>
          cases st with
          | goal => simp
          | state s => simp
      have hbound : ∃ C : ℝ, ∀ p : (Fin N → StepTable S A) × EpEnv S A,
          ‖g p.1 (prefixEnv 1 p.2)‖ ≤ C := by
        let Mv := Finset.univ.sup' ⟨M.s₀, Finset.mem_univ _⟩ (fun s => |V s|)
        refine ⟨2 * Mv + 1, fun ⟨w, ω'⟩ => ?_⟩
        rw [Real.norm_eq_abs]
        dsimp only [g]
        cases (epTracePrefix π s₁ N w).1 with
        | goal =>
          have : 0 ≤ Mv := le_trans (abs_nonneg _)
            (Finset.le_sup' (fun s => |V s|) (Finset.mem_univ M.s₀))
          simp; linarith
        | state s =>
          have h1 : |V s| ≤ Mv := Finset.le_sup' (fun s => |V s|) (Finset.mem_univ s)
          have h2 : |M.r s (π N (epTracePrefix π s₁ N w).2 s)| ≤ 1 := M.r_bound _ _
          have h3 : |AugState.extZero V (prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s))| ≤ Mv := by
            cases prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s) with
            | goal =>
              rw [AugState.extZero_goal, abs_zero]
              exact le_trans (abs_nonneg _) (Finset.le_sup' (fun s => |V s|) (Finset.mem_univ M.s₀))
            | state s' => exact Finset.le_sup' (fun s => |V s|) (Finset.mem_univ s')
          have hle1 : |V s - M.r s (π N (epTracePrefix π s₁ N w).2 s) -
              AugState.extZero V (prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s))| ≤
              |V s| + |M.r s (π N (epTracePrefix π s₁ N w).2 s)| +
              |AugState.extZero V (prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s))| := by
            calc |V s - M.r s (π N (epTracePrefix π s₁ N w).2 s) -
                  AugState.extZero V (prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s))|
                ≤ |V s - M.r s (π N (epTracePrefix π s₁ N w).2 s)| +
                  |AugState.extZero V (prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s))| :=
                  abs_sub _ _
              _ ≤ |V s| + |M.r s (π N (epTracePrefix π s₁ N w).2 s)| +
                  |AugState.extZero V (prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s))| :=
                  add_le_add_right (abs_sub _ _) _
          linarith
      have hmeas_g : Measurable (fun p : (Fin N → StepTable S A) × EpEnv S A =>
          g p.1 (prefixEnv 1 p.2)) :=
        (Measurable.of_discrete (f := Function.uncurry g)).comp
          (measurable_fst.prodMk ((measurePreserving_prefixEnv M.stepMeasure 1).measurable.comp measurable_snd))
      have hint_g : Integrable (fun p : (Fin N → StepTable S A) × EpEnv S A =>
          g p.1 (prefixEnv 1 p.2))
          ((Measure.pi (fun _ : Fin N => M.stepMeasure)).prod (infMeasure M.stepMeasure)) :=
        Integrable.of_bound hmeas_g.aestronglyMeasurable hbound.choose (ae_of_all _ hbound.choose_spec)
      simp_rw [hcongr]
      change ∫ ω, g (prefixEnv N ω) (prefixEnv 1 (shiftEnv N ω)) ∂infMeasure M.stepMeasure = _
      rw [integral_infMeasure_split M.stepMeasure N (fun w ω' => g w (prefixEnv 1 ω')) hint_g]
      have hinner : ∀ w : Fin N → StepTable S A,
          ∫ ω', g w (prefixEnv 1 ω') ∂infMeasure M.stepMeasure =
          match (epTracePrefix π s₁ N w).1 with
          | .goal => 0
          | .state s => M.bellmanGap hreach hA s (π N (epTracePrefix π s₁ N w).2 s) := by
        intro w
        rw [integral_infMeasure_prefix M.stepMeasure 1 (fun u => g w u)]
        dsimp only [g]
        cases (epTracePrefix π s₁ N w).1 with
        | goal => simp
        | state s =>
          let a := π N (epTracePrefix π s₁ N w).2 s
          rw [M.sum_pi_one_step_real (fun x => V s - M.r s a - AugState.extZero V (x (s, a))),
            M.sum_stepMeasure_eval_real s a (fun y => V s - M.r s a - AugState.extZero V y),
            dot_sub, dot_const (M.P_isDist s a)]
          rfl
      simp_rw [hinner]
      symm
      have heq_gap : (fun ω => M.epStepGap hreach hA π s₁ ω N) =
          fun ω => (fun w => match (epTracePrefix π s₁ N w).1 with
            | .goal => 0
            | .state s => M.bellmanGap hreach hA s (π N (epTracePrefix π s₁ N w).2 s))
            (prefixEnv N ω) := by
        funext ω
        unfold epStepGap epTrace
        cases htr : epTracePrefix π s₁ N (prefixEnv N ω) with
        | mk st h => cases st <;> simp [htr]
      rw [heq_gap]
      exact integral_infMeasure_prefix M.stepMeasure N
        (fun w => match (epTracePrefix π s₁ N w).1 with
          | .goal => 0
          | .state s => M.bellmanGap hreach hA s (π N (epTracePrefix π s₁ N w).2 s))
    have hint_ret : ∀ k, Integrable (fun ω => epTruncReturn M π s₁ ω k) M.epEnvMeasure := by
      intro k
      refine Integrable.of_bound (measurable_epTruncReturn M π s₁ k).aestronglyMeasurable k
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, epTruncReturn]
      calc |∑ t ∈ Finset.range k, epStepReward M π s₁ ω t|
          ≤ ∑ t ∈ Finset.range k, |epStepReward M π s₁ ω t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
            have := abs_epStepReward_le M π s₁ ω t; split_ifs at this <;> linarith
        _ = (k : ℝ) := by simp
    have hint_V : ∀ k, Integrable (fun ω => AugState.extZero V (epState π s₁ ω k)) M.epEnvMeasure := by
      intro k
      let Mv := Finset.univ.sup' ⟨M.s₀, Finset.mem_univ _⟩ (fun s => |V s|)
      refine Integrable.of_bound
        (((Measurable.of_discrete (f := AugState.extZero V)).comp (measurable_epState π s₁ k)).aestronglyMeasurable) Mv
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      cases epState π s₁ ω k with
      | goal =>
        rw [AugState.extZero_goal, abs_zero]
        exact le_trans (abs_nonneg _) (Finset.le_sup' (fun s => |V s|) (Finset.mem_univ M.s₀))
      | state s => exact Finset.le_sup' (fun s => |V s|) (Finset.mem_univ s)
    have hint_step_r : Integrable (fun ω => epStepReward M π s₁ ω N) M.epEnvMeasure :=
      Integrable.of_bound (measurable_epStepReward M π s₁ N).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]; have := abs_epStepReward_le M π s₁ ω N; split_ifs at this <;> linarith)
    have hint_gap_trunc : Integrable (fun ω => M.epTruncGap hreach hA π s₁ ω N) M.epEnvMeasure :=
      integrable_finset_sum _ fun t _ => M.integrable_epStepGap hreach hA π s₁ t
    have hint_gap_step : Integrable (fun ω => M.epStepGap hreach hA π s₁ ω N) M.epEnvMeasure :=
      M.integrable_epStepGap hreach hA π s₁ N
    have hsum_ret : ∀ ω, epTruncReturn M π s₁ ω (N + 1) =
        epTruncReturn M π s₁ ω N + epStepReward M π s₁ ω N := fun ω =>
      Finset.sum_range_succ _ N
    have hsum_gap : ∀ ω, M.epTruncGap hreach hA π s₁ ω (N + 1) =
        M.epTruncGap hreach hA π s₁ ω N + M.epStepGap hreach hA π s₁ ω N := fun ω =>
      Finset.sum_range_succ _ N
    have hint_ret_add : Integrable (fun ω => epTruncReturn M π s₁ ω N + epStepReward M π s₁ ω N)
        M.epEnvMeasure := (hint_ret N).add hint_step_r
    have hint_V_sub : Integrable (fun ω => AugState.extZero V (epState π s₁ ω N) - epStepReward M π s₁ ω N)
        M.epEnvMeasure := (hint_V N).sub hint_step_r
    simp_rw [hsum_ret, hsum_gap]
    rw [integral_add hint_ret_add (hint_V (N + 1)),
      integral_add (hint_ret N) hint_step_r,
      integral_add hint_gap_trunc hint_gap_step]
    rw [integral_add (hint_ret N) (hint_V N)] at ih
    rw [integral_sub hint_V_sub (hint_V (N + 1)),
      integral_sub (hint_V N) hint_step_r] at hstep_int
    linarith

lemma prop11_gap_identity (hreach : M.AllReach) (hA : 0 < A) (π : DetPolicy S A) (s₁ : Fin S) :
    M.bellmanFixedPoint hreach hA s₁ - epValue M π s₁ =
      ∫ ω, M.epGapSum hreach hA π s₁ ω ∂M.epEnvMeasure ∧
    0 ≤ M.bellmanFixedPoint hreach hA s₁ - epValue M π s₁ := by
  let V := M.bellmanFixedPoint hreach hA
  let Mv := Finset.univ.sup' ⟨M.s₀, Finset.mem_univ _⟩ (fun s => |V s|)
  have hMv : 0 ≤ Mv := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun s => |V s|) (Finset.mem_univ M.s₀))
  have hlhs_lim : Tendsto (fun N : ℕ =>
      ∫ ω, (epTruncReturn M π s₁ ω N + AugState.extZero V (epState π s₁ ω N)) ∂M.epEnvMeasure)
      atTop (nhds (epValue M π s₁)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun ω => ((epTau π s₁ ω).toNat : ℝ) + Mv) ?_ ?_ ?_ ?_
    · intro N
      have hmv : Measurable (fun ω => AugState.extZero V (epState π s₁ ω N)) :=
        (Measurable.of_discrete (f := AugState.extZero V)).comp (measurable_epState π s₁ N)
      exact ((measurable_epTruncReturn M π s₁ N).add hmv).aestronglyMeasurable
    · exact (M.integrable_epTau_toNat hreach hA π s₁).add (integrable_const Mv)
    · intro N
      filter_upwards [hreach π s₁] with ω hfin
      rw [Real.norm_eq_abs]
      have hret : |epTruncReturn M π s₁ ω N| ≤ ((epTau π s₁ ω).toNat : ℝ) := by
        cases hm : epTau π s₁ ω with
        | top => exact (hfin hm).elim
        | coe m =>
          simp only [ENat.toNat_coe]
          by_cases hNm : m ≤ N
          · rw [epTruncReturn_eq_epReturn_of_le M π s₁ ω (by rw [hm]; exact_mod_cast hNm)]
            simpa [hm] using abs_epReturn_le_tau M π s₁ ω
          · unfold epTruncReturn
            calc |∑ t ∈ Finset.range N, epStepReward M π s₁ ω t|
                ≤ ∑ t ∈ Finset.range N, |epStepReward M π s₁ ω t| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _t ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
                  have := abs_epStepReward_le M π s₁ ω t; split_ifs at this <;> linarith
              _ = (N : ℝ) := by simp
              _ ≤ (m : ℝ) := by exact_mod_cast le_of_not_ge hNm
      have hv : |AugState.extZero V (epState π s₁ ω N)| ≤ Mv := by
        cases epState π s₁ ω N with
        | goal => simpa using hMv
        | state s => exact Finset.le_sup' (fun s => |V s|) (Finset.mem_univ s)
      exact le_trans (abs_add_le _ _) (add_le_add hret hv)
    · filter_upwards [hreach π s₁] with ω hfin
      cases hm : epTau π s₁ ω with
      | top => exact (hfin hm).elim
      | coe m =>
        refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
        have hle : epTau π s₁ ω ≤ N := by rw [hm]; exact_mod_cast hN
        have hgoal : epState π s₁ ω N = .goal := (epTau_le_nat_iff π s₁ ω N).mp hle
        rw [epTruncReturn_eq_epReturn_of_le M π s₁ ω hle, hgoal, AugState.extZero_goal, add_zero]
  have hrhs_lim : Tendsto (fun N : ℕ =>
      ∫ ω, M.epTruncGap hreach hA π s₁ ω N ∂M.epEnvMeasure)
      atTop (nhds (V s₁ - epValue M π s₁)) := by
    have heq : (fun N : ℕ => ∫ ω, M.epTruncGap hreach hA π s₁ ω N ∂M.epEnvMeasure) =
        fun N => V s₁ - ∫ ω, (epTruncReturn M π s₁ ω N +
          AugState.extZero V (epState π s₁ ω N)) ∂M.epEnvMeasure := by
      funext N; exact (M.epTrunc_gap_telescoping hreach hA π s₁ N).symm
    rw [heq]
    exact tendsto_const_nhds.sub hlhs_lim
  have hnonneg_lim : 0 ≤ V s₁ - epValue M π s₁ :=
    ge_of_tendsto hrhs_lim (Eventually.of_forall fun N =>
      integral_nonneg fun ω => Finset.sum_nonneg fun t _ => M.epStepGap_nonneg hreach hA π s₁ ω t)
  have hmono_gap : ∀ ω, Monotone (fun N => ENNReal.ofReal (M.epTruncGap hreach hA π s₁ ω N)) := by
    intro ω N₁ N₂ hle
    apply ENNReal.ofReal_le_ofReal
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
      (fun t _ _ => M.epStepGap_nonneg hreach hA π s₁ ω t)
  have hsup_gap : ∀ᵐ ω ∂M.epEnvMeasure,
      (⨆ N : ℕ, ENNReal.ofReal (M.epTruncGap hreach hA π s₁ ω N)) =
        ENNReal.ofReal (M.epGapSum hreach hA π s₁ ω) := by
    filter_upwards [hreach π s₁] with ω hfin
    cases hm : epTau π s₁ ω with
    | top => exact (hfin hm).elim
    | coe m =>
      have hge : ∀ N, m ≤ N → M.epTruncGap hreach hA π s₁ ω N = M.epGapSum hreach hA π s₁ ω := by
        intro N hN
        rw [epGapSum, if_neg hfin, hm, ENat.toNat_coe]
        unfold epTruncGap
        symm
        refine Finset.sum_subset (Finset.range_mono hN) fun t ht ht' => ?_
        have hmt : m ≤ t := by simp only [Finset.mem_range] at ht ht'; omega
        have hgoal : epState π s₁ ω t = .goal :=
          (epTau_le_nat_iff π s₁ ω t).mp (by rw [hm]; exact_mod_cast hmt)
        unfold epStepGap
        cases htr : epTrace π s₁ ω t with
        | mk st hist =>
          have : st = .goal := by simpa [epState, htr] using hgoal
          subst this; rfl
      apply le_antisymm
      · refine iSup_le fun N => ?_
        by_cases hN : m ≤ N
        · rw [hge N hN]
        · exact le_trans (hmono_gap ω (le_of_not_ge hN)) (by dsimp only; rw [hge m le_rfl])
      · rw [← hge m le_rfl]
        exact le_iSup (fun N => ENNReal.ofReal (M.epTruncGap hreach hA π s₁ ω N)) m
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (M.epGapSum hreach hA π s₁ ω) ∂M.epEnvMeasure =
      ENNReal.ofReal (V s₁ - epValue M π s₁) := by
    rw [← lintegral_congr_ae hsup_gap,
      lintegral_iSup (f := fun N ω => ENNReal.ofReal (M.epTruncGap hreach hA π s₁ ω N))
        (fun N => (Finset.measurable_sum _ fun t _ =>
          M.measurable_epStepGap hreach hA π s₁ t).ennreal_ofReal)
        (fun _ _ h ω => hmono_gap ω h)]
    have htend : Tendsto (fun N : ℕ =>
        ∫⁻ ω, ENNReal.ofReal (M.epTruncGap hreach hA π s₁ ω N) ∂M.epEnvMeasure)
        atTop (nhds (ENNReal.ofReal (V s₁ - epValue M π s₁))) := by
      have heq : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal (M.epTruncGap hreach hA π s₁ ω N) ∂M.epEnvMeasure =
          ENNReal.ofReal (∫ ω, M.epTruncGap hreach hA π s₁ ω N ∂M.epEnvMeasure) := by
        intro N
        have hint : Integrable (fun ω => M.epTruncGap hreach hA π s₁ ω N) M.epEnvMeasure :=
          integrable_finset_sum _ fun t _ => M.integrable_epStepGap hreach hA π s₁ t
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun ω => Finset.sum_nonneg fun t _ => M.epStepGap_nonneg hreach hA π s₁ ω t)).symm
      simp_rw [heq]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrhs_lim
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ h =>
      lintegral_mono fun ω => hmono_gap ω h) htend
  have hmeas_gapSum : Measurable (fun ω => M.epGapSum hreach hA π s₁ ω) := by
    refine measurable_of_tendsto_metrizable
      (f := fun N ω => Set.indicator {ω' | epState π s₁ ω' N = .goal}
        (fun ω' => M.epTruncGap hreach hA π s₁ ω' N) ω)
      (fun N => (Finset.measurable_sum _ fun t _ =>
        M.measurable_epStepGap hreach hA π s₁ t).indicator
        (measurableSet_epState_eq_goal π s₁ N)) ?_
    rw [tendsto_pi_nhds]
    intro ω
    by_cases htop : epTau π s₁ ω = ⊤
    · have h0 : ∀ N : ℕ, Set.indicator {ω' | epState π s₁ ω' N = .goal}
          (fun ω' => M.epTruncGap hreach hA π s₁ ω' N) ω = 0 := by
        intro N
        have hne : epState π s₁ ω N ≠ .goal := (nat_lt_epTau_iff π s₁ ω N).mp (by rw [htop]; simp)
        simp only [Set.indicator, Set.mem_setOf_eq, if_neg hne]
      simp_rw [h0]
      rw [epGapSum, if_pos htop]
      exact tendsto_const_nhds
    · cases hm : epTau π s₁ ω with
      | top => exact (htop hm).elim
      | coe m =>
        refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
        have hle : epTau π s₁ ω ≤ N := by rw [hm]; exact_mod_cast hN
        have hmem : ω ∈ {ω' | epState π s₁ ω' N = .goal} := (epTau_le_nat_iff π s₁ ω N).mp hle
        rw [Set.indicator_of_mem hmem, epGapSum, if_neg htop, hm, ENat.toNat_coe]
        unfold epTruncGap
        symm
        refine Finset.sum_subset (Finset.range_mono hN) fun t ht ht' => ?_
        have hmt : m ≤ t := by simp only [Finset.mem_range] at ht ht'; omega
        have hgoal : epState π s₁ ω t = .goal :=
          (epTau_le_nat_iff π s₁ ω t).mp (by rw [hm]; exact_mod_cast hmt)
        unfold epStepGap
        cases htr : epTrace π s₁ ω t with
        | mk st hist =>
          have : st = .goal := by simpa [epState, htr] using hgoal
          subst this; rfl
  have hnonneg_gapSum : ∀ ω, 0 ≤ M.epGapSum hreach hA π s₁ ω := fun ω => by
    unfold epGapSum
    split_ifs
    · exact le_refl 0
    · exact Finset.sum_nonneg fun t _ => M.epStepGap_nonneg hreach hA π s₁ ω t
  refine ⟨?_, hnonneg_lim⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_gapSum) hmeas_gapSum.aestronglyMeasurable,
    hlint_eq, ENNReal.toReal_ofReal hnonneg_lim]

lemma prop11_exists_optimal (hreach : M.AllReach) (hA : 0 < A) :
    ∃ π_star : StatDetPolicy S A,
      M.IsOptimalPolicy π_star ∧
      (∀ s : Fin S, M.Vstar s = M.bellmanFixedPoint hreach hA s) ∧
      (∀ s : Fin S, M.Vstar s = M.bellmanOp hA M.Vstar s) := by
  have hex : ∀ s : Fin S, ∃ a : Fin A,
      M.bellmanFixedPoint hreach hA s =
        M.r s a + dot (M.P s a) (AugState.extZero (M.bellmanFixedPoint hreach hA)) := by
    intro s
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hA⟩, Finset.mem_univ _⟩
      (fun a => M.r s a + dot (M.P s a) (AugState.extZero (M.bellmanFixedPoint hreach hA)))
    have hfix := congrFun (M.bellmanOp_fixedPoint hreach hA) s
    exact ⟨a, hfix.symm.trans ha⟩
  choose π_star hπ_star using hex
  have hgap0 : ∀ s : Fin S, M.bellmanGap hreach hA s (π_star s) = 0 := fun s => by
    unfold bellmanGap; linarith [hπ_star s]
  have hval_eq : ∀ s : Fin S, epValue M (StatDetPolicy.toDet π_star) s =
      M.bellmanFixedPoint hreach hA s := by
    intro s
    have hid := (M.prop11_gap_identity hreach hA (StatDetPolicy.toDet π_star) s).1
    have hzero : ∀ ω, M.epGapSum hreach hA (StatDetPolicy.toDet π_star) s ω = 0 := by
      intro ω
      unfold epGapSum
      split_ifs
      · rfl
      · refine Finset.sum_eq_zero fun t _ => ?_
        unfold epStepGap
        cases epTrace (StatDetPolicy.toDet π_star) s ω t with
        | mk st h =>
          cases st with
          | goal => rfl
          | state s' => exact hgap0 s'
    simp_rw [hzero] at hid
    simp only [integral_zero] at hid
    linarith
  have hVstar : ∀ s : Fin S, M.Vstar s = M.bellmanFixedPoint hreach hA s := by
    intro s
    unfold Vstar
    apply le_antisymm
    · refine csSup_le ⟨epValue M (StatDetPolicy.toDet π_star) s, StatDetPolicy.toDet π_star, rfl⟩ ?_
      rintro v ⟨π, rfl⟩
      linarith [(M.prop11_gap_identity hreach hA π s).2]
    · rw [← hval_eq s]
      refine le_csSup ?_ ⟨StatDetPolicy.toDet π_star, rfl⟩
      refine ⟨M.bellmanFixedPoint hreach hA s, ?_⟩
      rintro v ⟨π, rfl⟩
      linarith [(M.prop11_gap_identity hreach hA π s).2]
  refine ⟨π_star, fun s => by rw [hval_eq s, hVstar s], hVstar, fun s => ?_⟩
  have hfun : M.Vstar = M.bellmanFixedPoint hreach hA := funext hVstar
  rw [hfun]
  exact (congrFun (M.bellmanOp_fixedPoint hreach hA) s).symm

lemma Rstar_ge_abs_Vstar (hreach : M.AllReach) (hA : 0 < A) {π_star : StatDetPolicy S A}
    (hopt : M.IsOptimalPolicy π_star) (s : Fin S) :
    |M.Vstar s| ≤ M.Rstar π_star := by
  have hsq := M.epValue_sq_le_epSecondMoment hreach hA π_star.toDet s
  rw [hopt s] at hsq
  calc |M.Vstar s| = Real.sqrt ((M.Vstar s) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (epSecondMoment M π_star.toDet s) := Real.sqrt_le_sqrt hsq
    _ ≤ M.Rstar π_star :=
        Finset.le_sup' (fun s' => Real.sqrt (epSecondMoment M π_star.toDet s')) (Finset.mem_univ s)

lemma one_le_Rstar (hadm : M.Admissible) (hA : 0 < A) {π_star : StatDetPolicy S A}
    (hopt : M.IsOptimalPolicy π_star) :
    1 ≤ M.Rstar π_star :=
  le_trans hadm.2 (M.Rstar_ge_abs_Vstar hadm.1 hA hopt M.s₀)

-- Randomized policy lift of Proposition 1.1 Parts 1 and 3

lemma measurable_rand_epTrace.{u} (π : RandPolicy.{u} S A) (s : Fin S) (t : ℕ) :
    Measurable (fun p : π.Ω₀ × EpEnv S A => epTrace (π.act p.1) s p.2 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hm_a0 : Measurable (fun p : π.Ω₀ × EpEnv S A => π.act p.1 0 Fin.elim0 s) :=
      (π.meas 0 Fin.elim0 s).comp measurable_fst
    have hm_cur : Measurable (fun p : π.Ω₀ × EpEnv S A =>
        match (epTrace (π.act p.1) s p.2 t).1 with
        | .goal => π.act p.1 0 Fin.elim0 s
        | .state st => π.act p.1 t (epTrace (π.act p.1) s p.2 t).2 st) := by
      refine measurable_to_countable' fun a => ?_
      have hpre : (fun p : π.Ω₀ × EpEnv S A =>
          match (epTrace (π.act p.1) s p.2 t).1 with
          | .goal => π.act p.1 0 Fin.elim0 s
          | .state st => π.act p.1 t (epTrace (π.act p.1) s p.2 t).2 st) ⁻¹' {a} =
          ⋃ (x : AugState S × EpHist S A t),
            {p | epTrace (π.act p.1) s p.2 t = x} ∩
            {p | (match x.1 with | .goal => π.act p.1 0 Fin.elim0 s | .state st => π.act p.1 t x.2 st) = a} := by
        ext p; simp
      rw [hpre]
      refine MeasurableSet.iUnion fun x =>
        MeasurableSet.inter (ih (MeasurableSet.of_discrete (s := {x}))) ?_
      cases x.1 with
      | goal => exact hm_a0 (MeasurableSet.of_discrete (s := {a}))
      | state st => exact ((π.meas t x.2 st).comp measurable_fst) (MeasurableSet.of_discrete (s := {a}))
    have hm_w : Measurable (fun p : π.Ω₀ × EpEnv S A => p.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have hstep : (fun p : π.Ω₀ × EpEnv S A => epTrace (π.act p.1) s p.2 (t + 1)) =
        (fun q : (AugState S × EpHist S A t) × Fin A × Fin A × StepTable S A =>
          match q.1.1 with
          | .goal => (AugState.goal, snocVec q.1.2 (s, q.2.1))
          | .state st => (q.2.2.2 (st, q.2.2.1), snocVec q.1.2 (st, q.2.2.1))) ∘
        (fun p => (epTrace (π.act p.1) s p.2 t, π.act p.1 0 Fin.elim0 s,
          (match (epTrace (π.act p.1) s p.2 t).1 with
            | .goal => π.act p.1 0 Fin.elim0 s
            | .state st => π.act p.1 t (epTrace (π.act p.1) s p.2 t).2 st), p.2 t)) := by
      funext ⟨ω₀, ω⟩
      rw [Function.comp_apply, epTrace_succ]
      cases htr : (epTrace (π.act ω₀) s ω t).1 <;> rfl
    rw [hstep]
    exact (Measurable.of_discrete).comp (ih.prodMk (hm_a0.prodMk (hm_cur.prodMk hm_w)))

lemma measurable_rand_epTau_ennreal.{u} (π : RandPolicy.{u} S A) (s : Fin S) :
    Measurable (fun p : π.Ω₀ × EpEnv S A => (epTau (π.act p.1) s p.2 : ℝ≥0∞)) := by
  have heq : (fun p : π.Ω₀ × EpEnv S A => (epTau (π.act p.1) s p.2 : ℝ≥0∞)) =
      fun p => ∑' n : ℕ, Set.indicator {q : π.Ω₀ × EpEnv S A | epState (π.act q.1) s q.2 n ≠ .goal}
        (fun _ => (1 : ℝ≥0∞)) p := by
    funext ⟨ω₀, ω⟩; simpa using epTau_ennreal_eq_tsum (π.act ω₀) s ω
  rw [heq]
  exact Measurable.ennreal_tsum fun n => measurable_const.indicator
    (((Measurable.of_discrete (f := fun x : AugState S × EpHist S A n => x.1)).comp
      (measurable_rand_epTrace π s n)) (MeasurableSet.of_discrete (s := {x : AugState S | x ≠ .goal})))

lemma randPolicy_epTau_tails.{u} (hreach : M.AllReach) (hA : 0 < A)
    (π : RandPolicy.{u} S A) (s : Fin S) (m : ℕ) :
    (π.ν₀.prod M.epEnvMeasure) {p | ((m * S : ℕ) : ℕ∞) < epTau (π.act p.1) s p.2} ≤
      ENNReal.ofReal ((1 - (M.pMin hA) ^ S) ^ m) ∧
    (π.ν₀.prod M.epEnvMeasure)
      {p | ((m * Nat.ceil (2 * M.Tmax) : ℕ) : ℕ∞) < epTau (π.act p.1) s p.2} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ∧
    ∫⁻ p, (epTau (π.act p.1) s p.2 : ℝ≥0∞) ^ 2 ∂(π.ν₀.prod M.epEnvMeasure) ≤
      ENNReal.ofReal (108 * M.Tmax ^ 2) := by
  have hbound : ∀ k : ℕ, ∀ B : ℝ≥0∞,
      (∀ ω₀, M.epEnvMeasure {ω | (k : ℕ∞) < epTau (π.act ω₀) s ω} ≤ B) →
      (π.ν₀.prod M.epEnvMeasure) {p | (k : ℕ∞) < epTau (π.act p.1) s p.2} ≤ B := by
    intro k B hB
    have hset : {p : π.Ω₀ × EpEnv S A | (k : ℕ∞) < epTau (π.act p.1) s p.2} =
        {p | epState (π.act p.1) s p.2 k ≠ .goal} := by
      ext p; exact nat_lt_epTau_iff (π.act p.1) s p.2 k
    have hm : MeasurableSet {p : π.Ω₀ × EpEnv S A | epState (π.act p.1) s p.2 k ≠ .goal} :=
      ((Measurable.of_discrete (f := fun x : AugState S × EpHist S A k => x.1)).comp
        (measurable_rand_epTrace π s k)) (MeasurableSet.of_discrete (s := {x : AugState S | x ≠ .goal}))
    rw [hset, Measure.prod_apply hm]
    calc ∫⁻ ω₀, M.epEnvMeasure (Prod.mk ω₀ ⁻¹' {p | epState (π.act p.1) s p.2 k ≠ .goal}) ∂π.ν₀
        ≤ ∫⁻ _ω₀, B ∂π.ν₀ := by
          refine lintegral_mono fun ω₀ => ?_
          have heq : Prod.mk ω₀ ⁻¹' {p : π.Ω₀ × EpEnv S A | epState (π.act p.1) s p.2 k ≠ .goal} =
              {ω | (k : ℕ∞) < epTau (π.act ω₀) s ω} := by
            ext ω; exact (nat_lt_epTau_iff (π.act ω₀) s ω k).symm
          rw [heq]; exact hB ω₀
      _ = B := by simp
  refine ⟨hbound (m * S) _ (fun ω₀ => M.prop11_geom_tail_pMin hreach hA (π.act ω₀) s m),
    hbound (m * Nat.ceil (2 * M.Tmax)) _ (fun ω₀ => M.prop11_half_tail hreach hA (π.act ω₀) s m), ?_⟩
  rw [lintegral_prod _ ((measurable_rand_epTau_ennreal π s).pow_const 2).aemeasurable]
  calc ∫⁻ ω₀, (∫⁻ ω, (epTau (π.act ω₀) s ω : ℝ≥0∞) ^ 2 ∂M.epEnvMeasure) ∂π.ν₀
      ≤ ∫⁻ _ω₀, ENNReal.ofReal (108 * M.Tmax ^ 2) ∂π.ν₀ :=
        lintegral_mono fun ω₀ => le_trans (M.prop11_epTau_sq_bound hreach hA (π.act ω₀) s).1
          (ENNReal.ofReal_le_ofReal (M.prop11_epTau_sq_bound hreach hA (π.act ω₀) s).2)
    _ = ENNReal.ofReal (108 * M.Tmax ^ 2) := by simp

lemma randPolicy_value_le_Vstar.{u} (hreach : M.AllReach) (hA : 0 < A)
    (π : RandPolicy.{u} S A) (s : Fin S) :
    epRandValue M π s ≤ M.Vstar s := by
  obtain ⟨_, _, hVstar, _⟩ := M.prop11_exists_optimal hreach hA
  have hm_ret : Measurable (fun p : π.Ω₀ × EpEnv S A => epReturn M (π.act p.1) s p.2) := by
    let stepR : ℕ → π.Ω₀ × EpEnv S A → ℝ := fun t p => epStepReward M (π.act p.1) s p.2 t
    have hm_step : ∀ t, Measurable (stepR t) := fun t => by
      have hm_act : Measurable (fun p : π.Ω₀ × EpEnv S A =>
          match epTrace (π.act p.1) s p.2 t with
          | (.goal, _) => (0 : ℝ)
          | (.state st, h) => M.r st (π.act p.1 t h st)) := by
        have hsum : (fun p : π.Ω₀ × EpEnv S A =>
            match epTrace (π.act p.1) s p.2 t with
            | (.goal, _) => (0 : ℝ)
            | (.state st, h) => M.r st (π.act p.1 t h st)) =
            fun p => ∑ x : AugState S × EpHist S A t,
              Set.indicator {q : π.Ω₀ × EpEnv S A | epTrace (π.act q.1) s q.2 t = x}
                (fun q => match x with | (.goal, _) => 0 | (.state st, h) => M.r st (π.act q.1 t h st)) p := by
          funext p
          rw [Finset.sum_eq_single (epTrace (π.act p.1) s p.2 t)]
          · simp
          · intro x _ hx; simp [Set.indicator_of_notMem, Ne.symm hx]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum]
        refine Finset.measurable_sum _ fun x _ => Measurable.indicator ?_
          ((measurable_rand_epTrace π s t) (MeasurableSet.of_discrete (s := {x})))
        cases x with
        | mk st h =>
          cases st with
          | goal => exact measurable_const
          | state s' => exact (Measurable.of_discrete (f := M.r s')).comp ((π.meas t h s').comp measurable_fst)
      exact hm_act
    refine measurable_of_tendsto_metrizable
      (f := fun N p => Set.indicator {q : π.Ω₀ × EpEnv S A | epState (π.act q.1) s q.2 N = .goal}
        (fun q => epTruncReturn M (π.act q.1) s q.2 N) p)
      (fun N => (Finset.measurable_sum _ fun t _ => hm_step t).indicator
        (((Measurable.of_discrete (f := fun x : AugState S × EpHist S A N => x.1)).comp
          (measurable_rand_epTrace π s N)) (MeasurableSet.of_discrete (s := {AugState.goal})))) ?_
    rw [tendsto_pi_nhds]; rintro ⟨ω₀, ω⟩
    by_cases htop : epTau (π.act ω₀) s ω = ⊤
    · have h0 : ∀ N, Set.indicator {q : π.Ω₀ × EpEnv S A | epState (π.act q.1) s q.2 N = .goal}
          (fun q => epTruncReturn M (π.act q.1) s q.2 N) (ω₀, ω) = 0 := fun N => by
        have hne : epState (π.act ω₀) s ω N ≠ .goal :=
          (nat_lt_epTau_iff (π.act ω₀) s ω N).mp (by rw [htop]; simp)
        simp only [Set.indicator, Set.mem_setOf_eq, if_neg hne]
      simp_rw [h0]; rw [epReturn, if_pos htop]; exact tendsto_const_nhds
    · cases hm : epTau (π.act ω₀) s ω with
      | top => exact (htop hm).elim
      | coe m =>
        refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
        have hle : epTau (π.act ω₀) s ω ≤ N := by rw [hm]; exact_mod_cast hN
        have hgoal : epState (π.act ω₀) s ω N = .goal := (epTau_le_nat_iff _ s ω N).mp hle
        simp only [Set.indicator, Set.mem_setOf_eq, if_pos hgoal]
        exact epTruncReturn_eq_epReturn_of_le M (π.act ω₀) s ω hle
  have hint_prod : Integrable (fun p : π.Ω₀ × EpEnv S A => epReturn M (π.act p.1) s p.2)
      (π.ν₀.prod M.epEnvMeasure) := by
    refine ⟨hm_ret.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : ∫⁻ p, ‖epReturn M (π.act p.1) s p.2‖ₑ ∂(π.ν₀.prod M.epEnvMeasure) ≤
        ENNReal.ofReal M.Tmax := by
      calc ∫⁻ p, ‖epReturn M (π.act p.1) s p.2‖ₑ ∂(π.ν₀.prod M.epEnvMeasure)
          ≤ ∫⁻ p, (epTau (π.act p.1) s p.2 : ℝ≥0∞) ∂(π.ν₀.prod M.epEnvMeasure) := by
            refine lintegral_mono fun ⟨ω₀, ω⟩ => ?_
            rw [Real.enorm_eq_ofReal_abs]
            calc ENNReal.ofReal |epReturn M (π.act ω₀) s ω|
                ≤ ENNReal.ofReal ((epTau (π.act ω₀) s ω).toNat : ℝ) :=
                  ENNReal.ofReal_le_ofReal (abs_epReturn_le_tau M (π.act ω₀) s ω)
              _ = ((epTau (π.act ω₀) s ω).toNat : ℝ≥0∞) := ENNReal.ofReal_natCast _
              _ ≤ (epTau (π.act ω₀) s ω : ℝ≥0∞) := by cases epTau (π.act ω₀) s ω <;> simp
        _ = ∫⁻ ω₀, epExpTau M (π.act ω₀) s ∂π.ν₀ :=
            lintegral_prod _ (measurable_rand_epTau_ennreal π s).aemeasurable
        _ ≤ ∫⁻ _ω₀, ENNReal.ofReal M.Tmax ∂π.ν₀ :=
            lintegral_mono fun ω₀ => (M.Tmax_bounds hreach hA).2.2 (π.act ω₀) s
        _ = ENNReal.ofReal M.Tmax := by simp
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  unfold epRandValue
  rw [integral_prod _ hint_prod]
  have hint_ω0 : Integrable (fun ω₀ => epValue M (π.act ω₀) s) π.ν₀ :=
    hint_prod.integral_prod_left
  calc ∫ ω₀, epValue M (π.act ω₀) s ∂π.ν₀
      ≤ ∫ _ω₀, M.Vstar s ∂π.ν₀ := by
        refine integral_mono hint_ω0 (integrable_const _) fun ω₀ => ?_
        rw [hVstar s]
        linarith [(M.prop11_gap_identity hreach hA (π.act ω₀) s).2]
    _ = M.Vstar s := by simp

-- Section 8: Multi-Episode Stopping Times and Nonnegative Episode Regret

def contMultiHist {S A : ℕ} {k : ℕ} (h₀ : MultiHist S A k) {u : ℕ} (h : MultiHist S A u) :
    MultiHist S A (k + u) :=
  fun i => if hi : i.1 < k then h₀ ⟨i.1, hi⟩ else h ⟨i.1 - k, by omega⟩

lemma contMultiHist_zero_eq {S A : ℕ} {k : ℕ} (h₀ : MultiHist S A k) :
    contMultiHist h₀ (Fin.elim0 : MultiHist S A 0) = h₀ := by
  funext i; simp [contMultiHist]

lemma contMultiHist_snocVec {S A : ℕ} {k u : ℕ} (h₀ : MultiHist S A k) (h : MultiHist S A u)
    (x : Fin S × Fin A × AugState S) :
    contMultiHist h₀ (snocVec h x) = snocVec (contMultiHist h₀ h) x := by
  funext i
  by_cases hi : i.1 < k
  · have hlt : i.1 < k + u := by omega
    simp [contMultiHist, snocVec, hi, hlt]
  · by_cases hiu : i.1 < k + u
    · have hsub : i.1 - k < u := by omega
      simp [contMultiHist, snocVec, hi, hiu, hsub]
    · have hsub : ¬ i.1 - k < u := by omega
      simp [contMultiHist, snocVec, hi, hiu, hsub]

def contLearner {S A : ℕ} (alg : DetLearner S A) {k : ℕ} (h₀ : MultiHist S A k) :
    DetLearner S A :=
  fun u h s => alg (k + u) (contMultiHist h₀ h) s

lemma multiTrace_add {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : EpEnv S A)
    (k : ℕ) (hst : multiState s₀ alg ω k = s₀) :
    ∀ u : ℕ,
      multiState s₀ alg ω (k + u) =
        multiState s₀ (contLearner alg (multiHist s₀ alg ω k)) (shiftEnv k ω) u ∧
      multiEpDone s₀ alg ω (k + u) =
        multiEpDone s₀ alg ω k +
          multiEpDone s₀ (contLearner alg (multiHist s₀ alg ω k)) (shiftEnv k ω) u ∧
      multiHist s₀ alg ω (k + u) =
        contMultiHist (multiHist s₀ alg ω k)
          (multiHist s₀ (contLearner alg (multiHist s₀ alg ω k)) (shiftEnv k ω) u) := by
  intro u
  induction u with
  | zero =>
    refine ⟨hst, by simp [multiEpDone_zero], ?_⟩
    change multiHist s₀ alg ω k = contMultiHist (multiHist s₀ alg ω k) Fin.elim0
    rw [contMultiHist_zero_eq]
  | succ u ih =>
    rcases ih with ⟨ihs, ihe, ihh⟩
    let alg' := contLearner alg (multiHist s₀ alg ω k)
    have hact : multiAction s₀ alg ω (k + u) = multiAction s₀ alg' (shiftEnv k ω) u := by
      simp only [multiAction, alg', contLearner, ihs, ihh]
    have hnx : multiNext s₀ alg ω (k + u) = multiNext s₀ alg' (shiftEnv k ω) u := by
      simp only [multiNext, shiftEnv, ihs, hact, Nat.add_comm u k]
      rfl
    have htr1 : multiTrace s₀ alg ω (k + (u + 1)) = multiTrace s₀ alg ω ((k + u) + 1) := rfl
    have htrL : multiTrace s₀ alg ω (k + (u + 1)) =
        match multiNext s₀ alg' (shiftEnv k ω) u with
        | .goal => (s₀, multiEpDone s₀ alg ω (k + u) + 1,
            snocVec (multiHist s₀ alg ω (k + u))
              (multiState s₀ alg ω (k + u), multiAction s₀ alg ω (k + u), .goal))
        | .state s_next => (s_next, multiEpDone s₀ alg ω (k + u),
            snocVec (multiHist s₀ alg ω (k + u))
              (multiState s₀ alg ω (k + u), multiAction s₀ alg ω (k + u), .state s_next)) := by
      rw [htr1, multiTrace_succ, hnx]
      rfl
    have htrR := multiTrace_succ s₀ alg' (shiftEnv k ω) u
    cases hnx' : multiNext s₀ alg' (shiftEnv k ω) u with
    | goal =>
      rw [hnx'] at htrL htrR
      change (multiTrace s₀ alg ω (k + (u + 1))).1 = (multiTrace s₀ alg' (shiftEnv k ω) (u + 1)).1 ∧
        (multiTrace s₀ alg ω (k + (u + 1))).2.1 =
          multiEpDone s₀ alg ω k + (multiTrace s₀ alg' (shiftEnv k ω) (u + 1)).2.1 ∧
        (multiTrace s₀ alg ω (k + (u + 1))).2.2 =
          contMultiHist (multiHist s₀ alg ω k) (multiTrace s₀ alg' (shiftEnv k ω) (u + 1)).2.2
      rw [htrL, htrR]
      simp [ihs, ihe, ihh, hact, contMultiHist_snocVec, Nat.add_assoc, alg']
    | state s_next =>
      rw [hnx'] at htrL htrR
      change (multiTrace s₀ alg ω (k + (u + 1))).1 = (multiTrace s₀ alg' (shiftEnv k ω) (u + 1)).1 ∧
        (multiTrace s₀ alg ω (k + (u + 1))).2.1 =
          multiEpDone s₀ alg ω k + (multiTrace s₀ alg' (shiftEnv k ω) (u + 1)).2.1 ∧
        (multiTrace s₀ alg ω (k + (u + 1))).2.2 =
          contMultiHist (multiHist s₀ alg ω k) (multiTrace s₀ alg' (shiftEnv k ω) (u + 1)).2.2
      rw [htrL, htrR]
      simp [ihs, ihe, ihh, hact, contMultiHist_snocVec, alg']

lemma multiState_eq_s0_of_multiTau_eq {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (ω : EpEnv S A) {K n : ℕ} (h : multiTau s₀ alg K ω = n) :
    multiState s₀ alg ω n = s₀ ∧ multiEpDone s₀ alg ω n = K := by
  cases n with
  | zero =>
    have hle : K ≤ multiEpDone s₀ alg ω 0 := (multiTau_le_nat_iff s₀ alg K ω 0).mp (by rw [h])
    rw [multiEpDone_zero] at hle ⊢
    exact ⟨rfl, by omega⟩
  | succ m =>
    have hle : K ≤ multiEpDone s₀ alg ω (m + 1) :=
      (multiTau_le_nat_iff s₀ alg K ω (m + 1)).mp (by rw [h])
    have hlt : multiEpDone s₀ alg ω m < K :=
      (nat_lt_multiTau_iff s₀ alg K ω m).mp (by rw [h]; exact_mod_cast Nat.lt_succ_self m)
    have hstep := multiEpDone_succ s₀ alg ω m
    cases hnx : multiNext s₀ alg ω m with
    | goal =>
      rw [hnx] at hstep
      dsimp only at hstep
      have hle' : K ≤ multiEpDone s₀ alg ω m + 1 := by rwa [hstep] at hle
      have heqK : multiEpDone s₀ alg ω (m + 1) = K :=
        hstep.trans (le_antisymm (Nat.succ_le_of_lt hlt) hle')
      have hst : multiState s₀ alg ω (m + 1) = s₀ := by
        unfold multiState; rw [multiTrace_succ, hnx]
      exact ⟨hst, heqK⟩
    | state s_next =>
      rw [hnx] at hstep
      dsimp only at hstep
      rw [hstep] at hle
      omega

lemma multiTau_succ_decomp {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : EpEnv S A)
    (K n : ℕ) (h : multiTau s₀ alg K ω = n) :
    multiTau s₀ alg (K + 1) ω =
      (n : ℕ∞) + epTau (contLearner alg (multiHist s₀ alg ω n)).toFirstEpPolicy s₀ (shiftEnv n ω) := by
  rcases multiState_eq_s0_of_multiTau_eq s₀ alg ω h with ⟨hst, hep⟩
  rw [← multiTau_one_eq_epTau]
  let alg' := contLearner alg (multiHist s₀ alg ω n)
  apply le_antisymm
  · by_cases htop : multiTau s₀ alg' 1 (shiftEnv n ω) = ⊤
    · rw [htop, add_top]; exact le_top
    · cases hm : multiTau s₀ alg' 1 (shiftEnv n ω) with
      | top => exact (htop hm).elim
      | coe m =>
        have h1 : 1 ≤ multiEpDone s₀ alg' (shiftEnv n ω) m :=
          (multiTau_le_nat_iff s₀ alg' 1 (shiftEnv n ω) m).mp (by rw [hm])
        have hadd := (multiTrace_add s₀ alg ω n hst m).2.1
        change multiEpDone s₀ alg ω (n + m) = multiEpDone s₀ alg ω n +
          multiEpDone s₀ alg' (shiftEnv n ω) m at hadd
        have hge : K + 1 ≤ multiEpDone s₀ alg ω (n + m) := by rw [hadd, hep]; omega
        have hle := (multiTau_le_nat_iff s₀ alg (K + 1) ω (n + m)).mpr hge
        exact_mod_cast hle
  · by_cases htop : multiTau s₀ alg (K + 1) ω = ⊤
    · rw [htop]; exact le_top
    · cases hl : multiTau s₀ alg (K + 1) ω with
      | top => exact (htop hl).elim
      | coe l =>
        have hnl : n ≤ l := by
          have h1 : multiTau s₀ alg K ω ≤ multiTau s₀ alg (K + 1) ω := by
            unfold multiTau
            refine le_sInf ?_
            rintro t ⟨m, rfl, hm⟩
            exact sInf_le ⟨m, rfl, by omega⟩
          rw [h, hl] at h1; exact_mod_cast h1
        have hge : K + 1 ≤ multiEpDone s₀ alg ω l :=
          (multiTau_le_nat_iff s₀ alg (K + 1) ω l).mp (by rw [hl])
        have hadd := (multiTrace_add s₀ alg ω n hst (l - n)).2.1
        change multiEpDone s₀ alg ω (n + (l - n)) = multiEpDone s₀ alg ω n +
          multiEpDone s₀ alg' (shiftEnv n ω) (l - n) at hadd
        rw [Nat.add_sub_of_le hnl, hep] at hadd
        have h1 : 1 ≤ multiEpDone s₀ alg' (shiftEnv n ω) (l - n) := by omega
        have hle' := (multiTau_le_nat_iff s₀ alg' 1 (shiftEnv n ω) (l - n)).mpr h1
        calc (n : ℕ∞) + multiTau s₀ alg' 1 (shiftEnv n ω)
            ≤ (n : ℕ∞) + ((l - n : ℕ) : ℕ∞) := add_le_add_left hle' _
          _ = ((n + (l - n) : ℕ) : ℕ∞) := by norm_cast
          _ = (l : ℕ∞) := by rw [Nat.add_sub_of_le hnl]

lemma multiTau_exp_le (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A) :
    ∀ K : ℕ,
      ∫⁻ ω, (multiTau M.s₀ alg K ω : ℝ≥0∞) ∂M.epEnvMeasure ≤
        ENNReal.ofReal ((K : ℝ) * M.Tmax) := by
  intro K
  have hT0 : 0 ≤ M.Tmax := le_trans zero_le_one (M.Tmax_bounds hreach hA).1
  induction K with
  | zero =>
    have h0 : ∀ ω, multiTau M.s₀ alg 0 ω = 0 := fun ω =>
      le_antisymm ((multiTau_le_nat_iff M.s₀ alg 0 ω 0).mpr (Nat.zero_le _)) (zero_le _)
    simp [h0]
  | succ K ih =>
    have haeK : ∀ᵐ ω ∂M.epEnvMeasure, multiTau M.s₀ alg K ω ≠ ⊤ := by
      have hfin : ∫⁻ ω, (multiTau M.s₀ alg K ω : ℝ≥0∞) ∂M.epEnvMeasure ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top ih
      filter_upwards [ae_lt_top (measurable_multiTau_ennreal M.s₀ alg K) hfin] with ω hlt
      intro htop; rw [htop] at hlt; exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt
    have hmeas_eqK : ∀ n : ℕ, MeasurableSet {ω : EpEnv S A | multiTau M.s₀ alg K ω = n} := by
      intro n
      have heq : {ω : EpEnv S A | multiTau M.s₀ alg K ω = (n : ℕ∞)} =
          {ω | (multiTau M.s₀ alg K ω : ℝ≥0∞) = (n : ℝ≥0∞)} := by
        ext ω
        simp only [Set.mem_setOf_eq]
        constructor
        · intro h; rw [h]; rfl
        · intro h; exact ENat.toENNReal_inj.mp h
      rw [heq]
      exact (measurable_multiTau_ennreal M.s₀ alg K) (measurableSet_singleton _)
    have hpart : ∀ᵐ ω ∂M.epEnvMeasure,
        (multiTau M.s₀ alg (K + 1) ω : ℝ≥0∞) =
          (multiTau M.s₀ alg K ω : ℝ≥0∞) +
          ∑' n : ℕ, Set.indicator {ω' | multiTau M.s₀ alg K ω' = n}
            (fun ω' => (epTau (contLearner alg (multiHist M.s₀ alg ω' n)).toFirstEpPolicy
              M.s₀ (shiftEnv n ω') : ℝ≥0∞)) ω := by
      filter_upwards [haeK] with ω hfin
      cases hn : multiTau M.s₀ alg K ω with
      | top => exact (hfin hn).elim
      | coe n =>
        rw [tsum_eq_single n]
        · have hmem : ω ∈ {ω' | multiTau M.s₀ alg K ω' = (n : ℕ∞)} := hn
          rw [Set.indicator_of_mem hmem, multiTau_succ_decomp M.s₀ alg ω K n hn]
          simp
        · intro m hmn
          have hnot : ω ∉ {ω' | multiTau M.s₀ alg K ω' = (m : ℕ∞)} := by
            simp only [Set.mem_setOf_eq, hn]; exact_mod_cast hmn.symm
          rw [Set.indicator_of_notMem hnot]
    have hstep_le : ∀ n : ℕ,
        ∫⁻ ω, Set.indicator {ω' | multiTau M.s₀ alg K ω' = n}
          (fun ω' => (epTau (contLearner alg (multiHist M.s₀ alg ω' n)).toFirstEpPolicy
            M.s₀ (shiftEnv n ω') : ℝ≥0∞)) ω ∂M.epEnvMeasure ≤
        M.epEnvMeasure {ω | multiTau M.s₀ alg K ω = n} * ENNReal.ofReal M.Tmax := by
      intro n
      let P_eq : (Fin n → StepTable S A) → Prop := fun w =>
        K ≤ (multiTracePrefix M.s₀ alg n w).2.1 ∧
        ∀ m (hm : m < n), (multiTracePrefix M.s₀ alg m (fun i => w ⟨i.1, lt_trans i.2 hm⟩)).2.1 < K
      let f : (Fin n → StepTable S A) → EpEnv S A → ℝ≥0∞ := fun w ω' =>
        if P_eq w then
          (epTau (contLearner alg (multiTracePrefix M.s₀ alg n w).2.2).toFirstEpPolicy M.s₀ ω' : ℝ≥0∞)
        else 0
      have hmeas_f : Measurable (Function.uncurry f) := by
        have hsum_f : Function.uncurry f = fun p =>
            ∑ w₀ : Fin n → StepTable S A,
              Set.indicator {q : (Fin n → StepTable S A) × EpEnv S A | q.1 = w₀}
                (fun q => f w₀ q.2) p := by
          funext ⟨w, ω'⟩
          rw [Finset.sum_eq_single w]
          · simp
          · intro w₀ _ hw₀; simp [Set.indicator_of_notMem, Ne.symm hw₀]
          · intro hw; exact (hw (Finset.mem_univ w)).elim
        rw [hsum_f]
        refine Finset.measurable_sum _ fun w₀ _ => ?_
        refine Measurable.indicator ?_ (measurable_fst (MeasurableSet.of_discrete (s := {w₀})))
        dsimp only [f]
        split_ifs
        · exact (measurable_epTau_ennreal _ M.s₀).comp measurable_snd
        · exact measurable_const
      have hiff : ∀ ω : EpEnv S A, multiTau M.s₀ alg K ω = n ↔ P_eq (prefixEnv n ω) := by
        intro ω
        constructor
        · intro heq
          refine ⟨(multiTau_le_nat_iff M.s₀ alg K ω n).mp (by rw [heq]), fun m hm => ?_⟩
          exact (nat_lt_multiTau_iff M.s₀ alg K ω m).mp (by rw [heq]; exact_mod_cast hm)
        · rintro ⟨hge, hlt⟩
          apply le_antisymm
          · exact (multiTau_le_nat_iff M.s₀ alg K ω n).mpr hge
          · by_contra hnot
            cases hl : multiTau M.s₀ alg K ω with
            | top => exact hnot (by rw [hl]; exact le_top)
            | coe l =>
              have hln : l < n := by
                have : (l : ℕ∞) < (n : ℕ∞) := lt_of_not_ge (by rwa [hl] at hnot)
                exact_mod_cast this
              have h1 := hlt l hln
              have h2 := (multiTau_le_nat_iff M.s₀ alg K ω l).mp (by rw [hl])
              change multiEpDone M.s₀ alg ω l < K at h1
              omega
      have hcongr : ∀ ω : EpEnv S A,
          Set.indicator {ω' | multiTau M.s₀ alg K ω' = n}
            (fun ω' => (epTau (contLearner alg (multiHist M.s₀ alg ω' n)).toFirstEpPolicy
              M.s₀ (shiftEnv n ω') : ℝ≥0∞)) ω =
          f (prefixEnv n ω) (shiftEnv n ω) := by
        intro ω
        dsimp only [f]
        by_cases hmem : multiTau M.s₀ alg K ω = n
        · simp only [Set.indicator, Set.mem_setOf_eq, if_pos hmem, if_pos ((hiff ω).mp hmem)]; rfl
        · simp only [Set.indicator, Set.mem_setOf_eq, if_neg hmem,
            if_neg (fun hp => hmem ((hiff ω).mpr hp))]
      simp_rw [hcongr]
      rw [epEnvMeasure, lintegral_infMeasure_split M.stepMeasure n f hmeas_f]
      have hpref : M.epEnvMeasure {ω | multiTau M.s₀ alg K ω = n} =
          ∑ w : Fin n → StepTable S A,
            (Measure.pi (fun _ : Fin n => M.stepMeasure) {w}) * (if P_eq w then 1 else 0) := by
        rw [← lintegral_infMeasure_prefix M.stepMeasure n (fun w => if P_eq w then 1 else 0)]
        have hcongr2 : ∀ ω : EpEnv S A,
            (if P_eq (prefixEnv n ω) then (1 : ℝ≥0∞) else 0) =
            Set.indicator {ω' | multiTau M.s₀ alg K ω' = n} (fun _ => (1 : ℝ≥0∞)) ω := by
          intro ω
          by_cases hmem : multiTau M.s₀ alg K ω = n
          · simp only [Set.indicator, Set.mem_setOf_eq, if_pos hmem, if_pos ((hiff ω).mp hmem)]
          · simp only [Set.indicator, Set.mem_setOf_eq, if_neg hmem,
              if_neg (fun hp => hmem ((hiff ω).mpr hp))]
        simp_rw [hcongr2]
        rw [lintegral_indicator (hmeas_eqK n)]
        simp [epEnvMeasure]
      change _ ≤ M.epEnvMeasure {ω | multiTau M.s₀ alg K ω = n} * ENNReal.ofReal M.Tmax
      rw [hpref, Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_left' ?_ _
      dsimp only [f]
      split_ifs
      · simpa using (M.Tmax_bounds hreach hA).2.2 _ M.s₀
      · simp
    calc ∫⁻ ω, (multiTau M.s₀ alg (K + 1) ω : ℝ≥0∞) ∂M.epEnvMeasure
        = ∫⁻ ω, ((multiTau M.s₀ alg K ω : ℝ≥0∞) +
            ∑' n : ℕ, Set.indicator {ω' | multiTau M.s₀ alg K ω' = n}
              (fun ω' => (epTau (contLearner alg (multiHist M.s₀ alg ω' n)).toFirstEpPolicy
                M.s₀ (shiftEnv n ω') : ℝ≥0∞)) ω) ∂M.epEnvMeasure :=
          lintegral_congr_ae hpart
      _ = ∫⁻ ω, (multiTau M.s₀ alg K ω : ℝ≥0∞) ∂M.epEnvMeasure +
          ∑' n : ℕ, ∫⁻ ω, Set.indicator {ω' | multiTau M.s₀ alg K ω' = n}
            (fun ω' => (epTau (contLearner alg (multiHist M.s₀ alg ω' n)).toFirstEpPolicy
              M.s₀ (shiftEnv n ω') : ℝ≥0∞)) ω ∂M.epEnvMeasure := by
          rw [lintegral_add_left (measurable_multiTau_ennreal M.s₀ alg K), lintegral_tsum]
          intro n
          have hmeas_n : Measurable (fun ω' : EpEnv S A =>
              (epTau (contLearner alg (multiHist M.s₀ alg ω' n)).toFirstEpPolicy
                M.s₀ (shiftEnv n ω') : ℝ≥0∞)) := by
            have hsum_n : (fun ω' : EpEnv S A =>
                (epTau (contLearner alg (multiHist M.s₀ alg ω' n)).toFirstEpPolicy
                  M.s₀ (shiftEnv n ω') : ℝ≥0∞)) = fun ω' =>
                ∑ h₀ : MultiHist S A n,
                  Set.indicator {ω'' | multiHist M.s₀ alg ω'' n = h₀}
                    (fun ω'' => (epTau (contLearner alg h₀).toFirstEpPolicy
                      M.s₀ (shiftEnv n ω'') : ℝ≥0∞)) ω' := by
              funext ω'
              rw [Finset.sum_eq_single (multiHist M.s₀ alg ω' n)]
              · simp
              · intro h₀ _ hh₀; simp [Set.indicator_of_notMem, Ne.symm hh₀]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hsum_n]
            refine Finset.measurable_sum _ fun h₀ _ => ?_
            have hm_sh : Measurable (shiftEnv (X := StepTable S A) n) :=
              measurable_pi_lambda _ fun t => measurable_pi_apply (t + n)
            have hm_h : MeasurableSet {ω'' : EpEnv S A | multiHist M.s₀ alg ω'' n = h₀} :=
              ((Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A n => p.2.2)).comp
                (measurable_multiTrace M.s₀ alg n)) (MeasurableSet.of_discrete (s := {h₀}))
            exact ((measurable_epTau_ennreal _ M.s₀).comp hm_sh).indicator hm_h
          exact (hmeas_n.indicator (hmeas_eqK n)).aemeasurable
      _ ≤ ENNReal.ofReal ((K : ℝ) * M.Tmax) +
          ∑' n : ℕ, M.epEnvMeasure {ω | multiTau M.s₀ alg K ω = n} * ENNReal.ofReal M.Tmax :=
          add_le_add ih (ENNReal.tsum_le_tsum hstep_le)
      _ = ENNReal.ofReal ((K : ℝ) * M.Tmax) +
          (∑' n : ℕ, M.epEnvMeasure {ω | multiTau M.s₀ alg K ω = n}) * ENNReal.ofReal M.Tmax := by
          rw [ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal ((K : ℝ) * M.Tmax) + 1 * ENNReal.ofReal M.Tmax := by
          refine add_le_add_left (mul_le_mul_right' ?_ _) _
          have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ =>
              {ω : EpEnv S A | multiTau M.s₀ alg K ω = n}) := by
            intro n₁ n₂ hne
            rw [Function.onFun, Set.disjoint_left]
            intro ω h1 h2
            rw [Set.mem_setOf_eq] at h1 h2
            have : (n₁ : ℕ∞) = (n₂ : ℕ∞) := h1.symm.trans h2
            exact hne (by exact_mod_cast this)
          rw [← measure_iUnion hdisj hmeas_eqK]
          exact prob_le_one
      _ = ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * M.Tmax) := by
          rw [one_mul, ← ENNReal.ofReal_add (by positivity) hT0]
          congr 1; push_cast; ring

lemma multiTau_ae_ne_top (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A) (K : ℕ) :
    ∀ᵐ ω ∂M.epEnvMeasure, multiTau M.s₀ alg K ω ≠ ⊤ := by
  have hfin : ∫⁻ ω, (multiTau M.s₀ alg K ω : ℝ≥0∞) ∂M.epEnvMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (M.multiTau_exp_le hreach hA alg K)
  filter_upwards [ae_lt_top (measurable_multiTau_ennreal M.s₀ alg K) hfin] with ω hlt
  intro htop; rw [htop] at hlt; exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt

lemma integrable_multiTau_toNat (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A) (K : ℕ) :
    Integrable (fun ω => ((multiTau M.s₀ alg K ω).toNat : ℝ)) M.epEnvMeasure := by
  have hmeas : Measurable (fun ω => ((multiTau M.s₀ alg K ω).toNat : ℝ)) := by
    have heq : (fun ω => ((multiTau M.s₀ alg K ω).toNat : ℝ)) =
        fun ω => (multiTau M.s₀ alg K ω : ℝ≥0∞).toReal := by
      funext ω; cases multiTau M.s₀ alg K ω <;> simp
    rw [heq]
    exact (measurable_multiTau_ennreal M.s₀ alg K).ennreal_toReal
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ ω, ‖((multiTau M.s₀ alg K ω).toNat : ℝ)‖ₑ ∂M.epEnvMeasure ≤
      ∫⁻ ω, (multiTau M.s₀ alg K ω : ℝ≥0∞) ∂M.epEnvMeasure := by
    refine lintegral_mono fun ω => ?_
    rw [Real.enorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    cases multiTau M.s₀ alg K ω <;> simp
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (M.multiTau_exp_le hreach hA alg K) ENNReal.ofReal_lt_top)

lemma integral_multiTau_le (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A) (K : ℕ) :
    ∫ ω, ((multiTau M.s₀ alg K ω).toNat : ℝ) ∂M.epEnvMeasure ≤ (K : ℝ) * M.Tmax := by
  have hint := M.integrable_multiTau_toNat hreach hA alg K
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Nat.cast_nonneg _)
    hint.aestronglyMeasurable]
  have hle : ∫⁻ ω, ENNReal.ofReal ((multiTau M.s₀ alg K ω).toNat : ℝ) ∂M.epEnvMeasure ≤
      ENNReal.ofReal ((K : ℝ) * M.Tmax) := by
    refine le_trans (lintegral_mono fun ω => ?_) (M.multiTau_exp_le hreach hA alg K)
    rw [ENNReal.ofReal_natCast]
    cases multiTau M.s₀ alg K ω <;> simp
  have hT0 : 0 ≤ (K : ℝ) * M.Tmax :=
    mul_nonneg (Nat.cast_nonneg K) (le_trans zero_le_one (M.Tmax_bounds hreach hA).1)
  have hres := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hT0] at hres

-- Reusable measurability/integrability for stopped multi-episode sums

lemma measurable_multiStoppedSum (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (f : Fin S → Fin A → ℝ) :
    Measurable (fun ω : EpEnv S A =>
      if multiTau s₀ alg K ω = ⊤ then 0 else
        ∑ u ∈ Finset.range (multiTau s₀ alg K ω).toNat,
          f (multiState s₀ alg ω u) (multiAction s₀ alg ω u)) := by
  let stepF : ℕ → EpEnv S A → ℝ := fun u ω =>
    if multiEpDone s₀ alg ω u < K then f (multiState s₀ alg ω u) (multiAction s₀ alg ω u) else 0
  have hm_step : ∀ u, Measurable (stepF u) := fun u =>
    (Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A u =>
      if p.2.1 < K then f p.1 (alg u p.2.2 p.1) else 0)).comp (measurable_multiTrace s₀ alg u)
  refine measurable_of_tendsto_metrizable
    (f := fun N ω => Set.indicator {ω' | K ≤ multiEpDone s₀ alg ω' N}
      (fun ω' => ∑ u ∈ Finset.range N, stepF u ω') ω)
    (fun N => (Finset.measurable_sum _ fun u _ => hm_step u).indicator
      ((measurable_multiEpDone s₀ alg N) (MeasurableSet.of_discrete (s := {n | K ≤ n})))) ?_
  rw [tendsto_pi_nhds]; intro ω
  by_cases htop : multiTau s₀ alg K ω = ⊤
  · have h0 : ∀ N, Set.indicator {ω' | K ≤ multiEpDone s₀ alg ω' N}
        (fun ω' => ∑ u ∈ Finset.range N, stepF u ω') ω = 0 := fun N => by
      have hlt : multiEpDone s₀ alg ω N < K :=
        (nat_lt_multiTau_iff s₀ alg K ω N).mp (by rw [htop]; simp)
      simp only [Set.indicator, Set.mem_setOf_eq, if_neg (not_le.mpr hlt)]
    simp_rw [h0]; rw [if_pos htop]; exact tendsto_const_nhds
  · cases hm : multiTau s₀ alg K ω with
    | top => exact (htop hm).elim
    | coe m =>
      refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
      have hgeN : K ≤ multiEpDone s₀ alg ω N :=
        (multiTau_le_nat_iff s₀ alg K ω N).mp (by rw [hm]; exact_mod_cast hN)
      simp only [Set.indicator, Set.mem_setOf_eq, if_pos hgeN]
      simp only [ENat.coe_ne_top, ↓reduceIte, ENat.toNat_coe]
      symm
      calc ∑ u ∈ Finset.range m, f (multiState s₀ alg ω u) (multiAction s₀ alg ω u)
          = ∑ u ∈ Finset.range m, stepF u ω := Finset.sum_congr rfl fun u hu => by
              have hlt := (nat_lt_multiTau_iff s₀ alg K ω u).mp
                (by rw [hm]; exact_mod_cast Finset.mem_range.mp hu)
              simp [stepF, hlt]
        _ = ∑ u ∈ Finset.range N, stepF u ω :=
            Finset.sum_subset (Finset.range_mono hN) fun u hu hu' => by
              have hmu : m ≤ u := by simp only [Finset.mem_range] at hu hu'; omega
              have hge := (multiTau_le_nat_iff s₀ alg K ω u).mp (by rw [hm]; exact_mod_cast hmu)
              simp [stepF, not_lt.mpr hge]

lemma integrable_multiStoppedSum (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A) (K : ℕ)
    (f : Fin S → Fin A → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ s a, |f s a| ≤ B) :
    Integrable (fun ω : EpEnv S A =>
      if multiTau M.s₀ alg K ω = ⊤ then 0 else
        ∑ u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat,
          f (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)) M.epEnvMeasure := by
  refine ((M.integrable_multiTau_toNat hreach hA alg K).const_mul B).mono'
    (measurable_multiStoppedSum M.s₀ alg K f).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_zero]; exact mul_nonneg hB (Nat.cast_nonneg _)
  · calc |∑ u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat,
          f (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)|
        ≤ ∑ u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat,
          |f (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat, B := Finset.sum_le_sum fun _ _ => hf _ _
      _ = B * ((multiTau M.s₀ alg K ω).toNat : ℝ) := by simp [mul_comm]

lemma abs_multiReturn_le (alg : DetLearner S A) (K : ℕ) (ω : EpEnv S A) :
    |multiReturn M alg K ω| ≤ ((multiTau M.s₀ alg K ω).toNat : ℝ) := by
  unfold multiReturn
  split_ifs
  · simp
  · unfold multiTruncReturn
    calc |∑ u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat,
          M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)|
        ≤ ∑ u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat,
          |M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => M.r_bound _ _
      _ = ((multiTau M.s₀ alg K ω).toNat : ℝ) := by simp

lemma integrable_multiReturn (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A) (K : ℕ) :
    Integrable (fun ω => multiReturn M alg K ω) M.epEnvMeasure :=
  M.integrable_multiStoppedSum hreach hA alg K M.r 1 zero_le_one M.r_bound

-- Multi-episode potential telescoping

noncomputable def multiPotential (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A)
    (K : ℕ) (ω : EpEnv S A) (u : ℕ) : ℝ :=
  if multiEpDone M.s₀ alg ω u < K then
    M.bellmanFixedPoint hreach hA (multiState M.s₀ alg ω u) +
      ((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ) * M.bellmanFixedPoint hreach hA M.s₀
  else 0

lemma multiPotential_diff (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A)
    (K : ℕ) (ω : EpEnv S A) (u : ℕ) :
    M.multiPotential hreach hA alg K ω u - M.multiPotential hreach hA alg K ω (u + 1) =
      if multiEpDone M.s₀ alg ω u < K then
        M.bellmanFixedPoint hreach hA (multiState M.s₀ alg ω u) -
          AugState.extZero (M.bellmanFixedPoint hreach hA) (multiNext M.s₀ alg ω u)
      else 0 := by
  unfold multiPotential
  by_cases hlt : multiEpDone M.s₀ alg ω u < K
  · rw [if_pos hlt, if_pos hlt]
    have hst : multiState M.s₀ alg ω (u + 1) =
        match multiNext M.s₀ alg ω u with | .goal => M.s₀ | .state s' => s' := by
      unfold multiState; rw [multiTrace_succ]; cases multiNext M.s₀ alg ω u <;> rfl
    have hep := multiEpDone_succ M.s₀ alg ω u
    cases hnx : multiNext M.s₀ alg ω u with
    | goal =>
      rw [hnx] at hst hep
      dsimp only at hst hep
      rw [hst, hep, AugState.extZero_goal, sub_zero]
      by_cases hlt1 : multiEpDone M.s₀ alg ω u + 1 < K
      · rw [if_pos hlt1]
        have hnat : ((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ) =
            1 + ((K - 1 - (multiEpDone M.s₀ alg ω u + 1) : ℕ) : ℝ) := by
          have : K - 1 - multiEpDone M.s₀ alg ω u = 1 + (K - 1 - (multiEpDone M.s₀ alg ω u + 1)) := by
            omega
          exact_mod_cast this
        rw [hnat]; ring
      · rw [if_neg hlt1]
        have hzero : K - 1 - multiEpDone M.s₀ alg ω u = 0 := by omega
        rw [hzero]; simp
    | state s' =>
      rw [hnx] at hst hep
      dsimp only at hst hep
      rw [hst, hep, if_pos hlt, AugState.extZero_state]
      ring
  · have hge : K ≤ multiEpDone M.s₀ alg ω (u + 1) :=
      le_trans (not_lt.mp hlt) (multiEpDone_mono M.s₀ alg ω (Nat.le_succ u))
    rw [if_neg hlt, if_neg (not_lt.mpr hge), if_neg hlt, sub_self]

lemma multiPotential_bound (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A)
    {K : ℕ} (hK : 1 ≤ K) (u : ℕ) (ω : EpEnv S A) :
    let Mv := Finset.univ.sup' ⟨M.s₀, Finset.mem_univ _⟩ (fun s => |M.bellmanFixedPoint hreach hA s|)
    |M.multiPotential hreach hA alg K ω u| ≤ (K : ℝ) * Mv := by
  intro Mv
  let V := M.bellmanFixedPoint hreach hA
  have hMv : 0 ≤ Mv := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun s => |V s|) (Finset.mem_univ M.s₀))
  unfold multiPotential
  split_ifs with hlt
  · have h1 : |V (multiState M.s₀ alg ω u)| ≤ Mv :=
      Finset.le_sup' (fun s => |V s|) (Finset.mem_univ _)
    have h2 : |V M.s₀| ≤ Mv := Finset.le_sup' (fun s => |V s|) (Finset.mem_univ _)
    have h3 : ((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ) ≤ (K : ℝ) - 1 := by
      have : K - 1 - multiEpDone M.s₀ alg ω u + 1 ≤ K := by omega
      have h' : ((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    calc |V (multiState M.s₀ alg ω u) + ((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ) * V M.s₀|
        ≤ |V (multiState M.s₀ alg ω u)| +
          |((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ) * V M.s₀| := abs_add_le _ _
      _ = |V (multiState M.s₀ alg ω u)| +
          ((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ) * |V M.s₀| := by
          have hab : |((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ)| =
              ((K - 1 - multiEpDone M.s₀ alg ω u : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, hab]
      _ ≤ Mv + ((K : ℝ) - 1) * Mv := add_le_add h1 (mul_le_mul h3 h2 (abs_nonneg _) (by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          linarith))
      _ = (K : ℝ) * Mv := by ring
  · rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg K) hMv

lemma multiPotential_step_integral (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A)
    (K u : ℕ) :
    ∫ ω, (M.multiPotential hreach hA alg K ω u - M.multiPotential hreach hA alg K ω (u + 1) -
      (if multiEpDone M.s₀ alg ω u < K then M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)
        else 0)) ∂M.epEnvMeasure =
    ∫ ω, (if multiEpDone M.s₀ alg ω u < K then
      M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0)
      ∂M.epEnvMeasure := by
  let V := M.bellmanFixedPoint hreach hA
  let Mv := Finset.univ.sup' ⟨M.s₀, Finset.mem_univ _⟩ (fun s => |V s|)
  have hMv : 0 ≤ Mv := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun s => |V s|) (Finset.mem_univ M.s₀))
  let g : (Fin u → StepTable S A) → (Fin 1 → StepTable S A) → ℝ := fun w x =>
    let tr := multiTracePrefix M.s₀ alg u w
    if tr.2.1 < K then
      let a := alg u tr.2.2 tr.1
      V tr.1 - M.r tr.1 a - AugState.extZero V (x 0 (tr.1, a))
    else 0
  have hcongr : ∀ ω : EpEnv S A,
      M.multiPotential hreach hA alg K ω u - M.multiPotential hreach hA alg K ω (u + 1) -
        (if multiEpDone M.s₀ alg ω u < K then
          M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0) =
      g (prefixEnv u ω) (prefixEnv 1 (shiftEnv u ω)) := by
    intro ω
    rw [M.multiPotential_diff hreach hA alg K ω u]
    dsimp only [g, multiEpDone, multiState, multiAction, multiHist, multiNext,
      multiTrace, prefixEnv, shiftEnv]
    split_ifs
    · simp only [Fin.val_zero, Nat.zero_add]; ring
    · ring
  have hmeas_g : Measurable (fun p : (Fin u → StepTable S A) × EpEnv S A =>
      g p.1 (prefixEnv 1 p.2)) :=
    (Measurable.of_discrete (f := Function.uncurry g)).comp
      (measurable_fst.prodMk ((measurePreserving_prefixEnv M.stepMeasure 1).measurable.comp measurable_snd))
  have hint_g : Integrable (fun p : (Fin u → StepTable S A) × EpEnv S A =>
      g p.1 (prefixEnv 1 p.2))
      ((Measure.pi (fun _ : Fin u => M.stepMeasure)).prod (infMeasure M.stepMeasure)) := by
    refine Integrable.of_bound hmeas_g.aestronglyMeasurable (2 * Mv + 1) (ae_of_all _ fun ⟨w, ω'⟩ => ?_)
    rw [Real.norm_eq_abs]; dsimp only [g]
    split_ifs
    · have h1 : |V (multiTracePrefix M.s₀ alg u w).1| ≤ Mv :=
        Finset.le_sup' (fun s => |V s|) (Finset.mem_univ (multiTracePrefix M.s₀ alg u w).1)
      have h2 : |M.r (multiTracePrefix M.s₀ alg u w).1
          (alg u (multiTracePrefix M.s₀ alg u w).2.2 (multiTracePrefix M.s₀ alg u w).1)| ≤ 1 :=
        M.r_bound _ _
      have h3 : |AugState.extZero V (prefixEnv 1 ω' 0 ((multiTracePrefix M.s₀ alg u w).1,
          alg u (multiTracePrefix M.s₀ alg u w).2.2 (multiTracePrefix M.s₀ alg u w).1))| ≤ Mv := by
        cases prefixEnv 1 ω' 0 ((multiTracePrefix M.s₀ alg u w).1,
          alg u (multiTracePrefix M.s₀ alg u w).2.2 (multiTracePrefix M.s₀ alg u w).1) with
        | goal => simpa using hMv
        | state s' => exact Finset.le_sup' (fun s => |V s|) (Finset.mem_univ s')
      have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c =>
        le_trans (abs_sub _ _) (add_le_add_right (abs_sub _ _) _)
      linarith [htri (V (multiTracePrefix M.s₀ alg u w).1)
        (M.r (multiTracePrefix M.s₀ alg u w).1
          (alg u (multiTracePrefix M.s₀ alg u w).2.2 (multiTracePrefix M.s₀ alg u w).1))
        (AugState.extZero V (prefixEnv 1 ω' 0 ((multiTracePrefix M.s₀ alg u w).1,
          alg u (multiTracePrefix M.s₀ alg u w).2.2 (multiTracePrefix M.s₀ alg u w).1)))]
    · rw [abs_zero]; linarith
  simp_rw [hcongr]
  change ∫ ω, g (prefixEnv u ω) (prefixEnv 1 (shiftEnv u ω)) ∂infMeasure M.stepMeasure = _
  rw [integral_infMeasure_split M.stepMeasure u (fun w ω' => g w (prefixEnv 1 ω')) hint_g]
  have hinner : ∀ w : Fin u → StepTable S A,
      ∫ ω', g w (prefixEnv 1 ω') ∂infMeasure M.stepMeasure =
      if (multiTracePrefix M.s₀ alg u w).2.1 < K then
        M.bellmanGap hreach hA (multiTracePrefix M.s₀ alg u w).1
          (alg u (multiTracePrefix M.s₀ alg u w).2.2 (multiTracePrefix M.s₀ alg u w).1)
      else 0 := by
    intro w
    rw [integral_infMeasure_prefix M.stepMeasure 1 (fun x => g w x)]
    dsimp only [g]
    split_ifs
    · let s := (multiTracePrefix M.s₀ alg u w).1
      let a := alg u (multiTracePrefix M.s₀ alg u w).2.2 s
      rw [M.sum_pi_one_step_real (fun x => V s - M.r s a - AugState.extZero V (x (s, a))),
        M.sum_stepMeasure_eval_real s a (fun y => V s - M.r s a - AugState.extZero V y),
        dot_sub, dot_const (M.P_isDist s a)]
      rfl
    · simp
  simp_rw [hinner]
  symm
  exact integral_infMeasure_prefix M.stepMeasure u
    (fun w => if (multiTracePrefix M.s₀ alg u w).2.1 < K then
      M.bellmanGap hreach hA (multiTracePrefix M.s₀ alg u w).1
        (alg u (multiTracePrefix M.s₀ alg u w).2.2 (multiTracePrefix M.s₀ alg u w).1)
      else 0)

lemma multiPotential_telescoping (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A)
    {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    (K : ℝ) * M.bellmanFixedPoint hreach hA M.s₀ -
      ∫ ω, ((∑ u ∈ Finset.range N,
          if multiEpDone M.s₀ alg ω u < K then M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)
          else 0) + M.multiPotential hreach hA alg K ω N) ∂M.epEnvMeasure =
    ∫ ω, (∑ u ∈ Finset.range N,
      if multiEpDone M.s₀ alg ω u < K then
        M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0)
      ∂M.epEnvMeasure := by
  let V := M.bellmanFixedPoint hreach hA
  let Mv := Finset.univ.sup' ⟨M.s₀, Finset.mem_univ _⟩ (fun s => |V s|)
  let Mg := Finset.univ.sup' ⟨(M.s₀, ⟨0, hA⟩), Finset.mem_univ _⟩
    (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
  have hMg : 0 ≤ Mg := le_trans (M.bellmanGap_nonneg hreach hA M.s₀ ⟨0, hA⟩)
    (Finset.le_sup' (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
      (Finset.mem_univ (M.s₀, ⟨0, hA⟩)))
  have hint_Phi : ∀ u, Integrable (fun ω => M.multiPotential hreach hA alg K ω u) M.epEnvMeasure :=
    fun u => Integrable.of_bound
      ((Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A u =>
        if p.2.1 < K then V p.1 + ((K - 1 - p.2.1 : ℕ) : ℝ) * V M.s₀ else 0)).comp
        (measurable_multiTrace M.s₀ alg u)).aestronglyMeasurable
      ((K : ℝ) * Mv) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact M.multiPotential_bound hreach hA alg hK u ω)
  have hint_R : ∀ u, Integrable (fun ω => if multiEpDone M.s₀ alg ω u < K then
      M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0) M.epEnvMeasure := fun u =>
    Integrable.of_bound
      ((Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A u =>
        if p.2.1 < K then M.r p.1 (alg u p.2.2 p.1) else 0)).comp
        (measurable_multiTrace M.s₀ alg u)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; split_ifs; exact M.r_bound _ _; simp)
  have hint_G : ∀ u, Integrable (fun ω => if multiEpDone M.s₀ alg ω u < K then
      M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0) M.epEnvMeasure := fun u =>
    Integrable.of_bound
      ((Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A u =>
        if p.2.1 < K then M.bellmanGap hreach hA p.1 (alg u p.2.2 p.1) else 0)).comp
        (measurable_multiTrace M.s₀ alg u)).aestronglyMeasurable Mg
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; split_ifs
        · rw [abs_of_nonneg (M.bellmanGap_nonneg hreach hA _ _)]
          exact Finset.le_sup' (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
            (Finset.mem_univ (multiState M.s₀ alg ω u, multiAction M.s₀ alg ω u))
        · simpa using hMg)
  induction N with
  | zero =>
    have hPhi0 : ∀ ω, M.multiPotential hreach hA alg K ω 0 = (K : ℝ) * V M.s₀ := by
      intro ω
      unfold multiPotential
      rw [multiEpDone_zero, if_pos (by omega)]
      change V M.s₀ + ((K - 1 : ℕ) : ℝ) * V M.s₀ = (K : ℝ) * V M.s₀
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        have : K - 1 + 1 = K := Nat.sub_add_cancel hK
        have h' : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast this
        linarith
      rw [hK1]; ring
    simp [hPhi0, V]
  | succ N ih =>
    have hs := M.multiPotential_step_integral hreach hA alg K N
    have hdiff_Phi : Integrable (fun ω => M.multiPotential hreach hA alg K ω N -
        M.multiPotential hreach hA alg K ω (N + 1)) M.epEnvMeasure :=
      (hint_Phi N).sub (hint_Phi (N + 1))
    rw [integral_sub hdiff_Phi (hint_R N),
      integral_sub (hint_Phi N) (hint_Phi (N + 1))] at hs
    have hint_sumR := integrable_finset_sum (Finset.range N) fun u _ => hint_R u
    have hint_sumG := integrable_finset_sum (Finset.range N) fun u _ => hint_G u
    have hsumR_add : Integrable (fun ω => (∑ u ∈ Finset.range N,
        if multiEpDone M.s₀ alg ω u < K then M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0) +
        (if multiEpDone M.s₀ alg ω N < K then M.r (multiState M.s₀ alg ω N) (multiAction M.s₀ alg ω N) else 0))
        M.epEnvMeasure := hint_sumR.add (hint_R N)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hsumR_add (hint_Phi (N + 1)),
      integral_add hint_sumR (hint_R N), integral_add hint_sumG (hint_G N)]
    rw [integral_add hint_sumR (hint_Phi N)] at ih
    linarith

lemma multiRegret_eq_gap_integral (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A)
    {K : ℕ} (hK : 1 ≤ K) :
    expRegretDet M alg K =
      ∫ ω, (if multiTau M.s₀ alg K ω = ⊤ then 0 else
        ∑ u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat,
          M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u))
        ∂M.epEnvMeasure := by
  obtain ⟨_, _, hVstar, _⟩ := M.prop11_exists_optimal hreach hA
  let V := M.bellmanFixedPoint hreach hA
  let Mv := Finset.univ.sup' ⟨M.s₀, Finset.mem_univ _⟩ (fun s => |V s|)
  let Mg := Finset.univ.sup' ⟨(M.s₀, ⟨0, hA⟩), Finset.mem_univ _⟩
    (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
  have hMg : 0 ≤ Mg := le_trans (M.bellmanGap_nonneg hreach hA M.s₀ ⟨0, hA⟩)
    (Finset.le_sup' (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
      (Finset.mem_univ (M.s₀, ⟨0, hA⟩)))
  have hae := M.multiTau_ae_ne_top hreach hA alg K
  have htrunc_eq : ∀ (f : Fin S → Fin A → ℝ) (ω : EpEnv S A) (N m : ℕ),
      multiTau M.s₀ alg K ω = m →
      ∑ u ∈ Finset.range N, (if multiEpDone M.s₀ alg ω u < K then
          f (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0) =
        ∑ u ∈ Finset.range (min N m), f (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) := by
    intro f ω N m hm
    have h1 : ∑ u ∈ Finset.range N, (if multiEpDone M.s₀ alg ω u < K then
          f (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0) =
        ∑ u ∈ Finset.range (min N m), (if multiEpDone M.s₀ alg ω u < K then
          f (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (min_le_left N m)) fun u hu hu' => ?_
      have hmu : m ≤ u := by simp only [Finset.mem_range, lt_min_iff] at hu hu'; omega
      have hge := (multiTau_le_nat_iff M.s₀ alg K ω u).mp (by rw [hm]; exact_mod_cast hmu)
      simp [not_lt.mpr hge]
    rw [h1]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u < m := lt_of_lt_of_le (Finset.mem_range.mp hu) (min_le_right N m)
    have hlt := (nat_lt_multiTau_iff M.s₀ alg K ω u).mp (by rw [hm]; exact_mod_cast hum)
    simp [hlt]
  have hlim_lhs : Tendsto (fun N : ℕ =>
      ∫ ω, ((∑ u ∈ Finset.range N,
          if multiEpDone M.s₀ alg ω u < K then M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)
          else 0) + M.multiPotential hreach hA alg K ω N) ∂M.epEnvMeasure)
      atTop (nhds (∫ ω, multiReturn M alg K ω ∂M.epEnvMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun ω => ((multiTau M.s₀ alg K ω).toNat : ℝ) + (K : ℝ) * Mv) ?_ ?_ ?_ ?_
    · intro N
      have hm1 : Measurable (fun ω => ∑ u ∈ Finset.range N,
          if multiEpDone M.s₀ alg ω u < K then M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)
          else 0) := Finset.measurable_sum _ fun u _ =>
        (Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A u =>
          if p.2.1 < K then M.r p.1 (alg u p.2.2 p.1) else 0)).comp (measurable_multiTrace M.s₀ alg u)
      have hm2 : Measurable (fun ω => M.multiPotential hreach hA alg K ω N) :=
        (Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A N =>
          if p.2.1 < K then V p.1 + ((K - 1 - p.2.1 : ℕ) : ℝ) * V M.s₀ else 0)).comp
          (measurable_multiTrace M.s₀ alg N)
      exact (hm1.add hm2).aestronglyMeasurable
    · exact (M.integrable_multiTau_toNat hreach hA alg K).add (integrable_const _)
    · intro N
      filter_upwards [hae] with ω hfin
      rw [Real.norm_eq_abs]
      cases hm : multiTau M.s₀ alg K ω with
      | top => exact (hfin hm).elim
      | coe m =>
        rw [htrunc_eq M.r ω N m hm, ENat.toNat_coe]
        have hR : |∑ u ∈ Finset.range (min N m), M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)| ≤
            (m : ℝ) := by
          calc |∑ u ∈ Finset.range (min N m), M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)|
              ≤ ∑ u ∈ Finset.range (min N m), |M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ Finset.range (min N m), (1 : ℝ) := Finset.sum_le_sum fun _ _ => M.r_bound _ _
            _ = ((min N m : ℕ) : ℝ) := by simp
            _ ≤ (m : ℝ) := by exact_mod_cast min_le_right N m
        exact le_trans (abs_add_le _ _) (add_le_add hR (M.multiPotential_bound hreach hA alg hK N ω))
    · filter_upwards [hae] with ω hfin
      cases hm : multiTau M.s₀ alg K ω with
      | top => exact (hfin hm).elim
      | coe m =>
        refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
        have hgeN : K ≤ multiEpDone M.s₀ alg ω N :=
          (multiTau_le_nat_iff M.s₀ alg K ω N).mp (by rw [hm]; exact_mod_cast hN)
        have hPhiN : M.multiPotential hreach hA alg K ω N = 0 := by
          unfold multiPotential; rw [if_neg (not_lt.mpr hgeN)]
        rw [htrunc_eq M.r ω N m hm, Nat.min_eq_right hN, hPhiN, add_zero,
          multiReturn, if_neg hfin, hm, ENat.toNat_coe, multiTruncReturn]
  have hlim_gap : Tendsto (fun N : ℕ =>
      ∫ ω, (∑ u ∈ Finset.range N,
        if multiEpDone M.s₀ alg ω u < K then
          M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0)
        ∂M.epEnvMeasure)
      atTop (nhds (∫ ω, (if multiTau M.s₀ alg K ω = ⊤ then 0 else
        ∑ u ∈ Finset.range (multiTau M.s₀ alg K ω).toNat,
          M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u))
        ∂M.epEnvMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (bound := fun ω => Mg * ((multiTau M.s₀ alg K ω).toNat : ℝ)) ?_ ?_ ?_ ?_
    · intro N
      exact (Finset.measurable_sum _ fun u _ =>
        (Measurable.of_discrete (f := fun p : Fin S × ℕ × MultiHist S A u =>
          if p.2.1 < K then M.bellmanGap hreach hA p.1 (alg u p.2.2 p.1) else 0)).comp
          (measurable_multiTrace M.s₀ alg u)).aestronglyMeasurable
    · exact (M.integrable_multiTau_toNat hreach hA alg K).const_mul Mg
    · intro N
      filter_upwards [hae] with ω hfin
      cases hm : multiTau M.s₀ alg K ω with
      | top => exact (hfin hm).elim
      | coe m =>
        rw [Real.norm_eq_abs, htrunc_eq (M.bellmanGap hreach hA) ω N m hm, ENat.toNat_coe,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => M.bellmanGap_nonneg hreach hA _ _)]
        calc ∑ u ∈ Finset.range (min N m),
              M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)
            ≤ ∑ _u ∈ Finset.range (min N m), Mg := Finset.sum_le_sum fun u _ =>
              Finset.le_sup' (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
                (Finset.mem_univ (multiState M.s₀ alg ω u, multiAction M.s₀ alg ω u))
          _ = ((min N m : ℕ) : ℝ) * Mg := by simp
          _ ≤ (m : ℝ) * Mg := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N m) hMg
          _ = Mg * (m : ℝ) := mul_comm _ _
    · filter_upwards [hae] with ω hfin
      cases hm : multiTau M.s₀ alg K ω with
      | top => exact (hfin hm).elim
      | coe m =>
        refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
        rw [htrunc_eq (M.bellmanGap hreach hA) ω N m hm, Nat.min_eq_right hN]
        simp only [ENat.coe_ne_top, ↓reduceIte, ENat.toNat_coe]
  have hexp_eq : expRegretDet M alg K = (K : ℝ) * V M.s₀ - ∫ ω, multiReturn M alg K ω ∂M.epEnvMeasure := by
    unfold expRegretDet multiRegret
    rw [integral_sub (integrable_const _) (M.integrable_multiReturn hreach hA alg K),
      integral_const, hVstar M.s₀]
    simp [V]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      ∫ ω, (∑ u ∈ Finset.range N,
        if multiEpDone M.s₀ alg ω u < K then
          M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0)
        ∂M.epEnvMeasure)
      atTop (nhds (expRegretDet M alg K)) := by
    rw [hexp_eq]
    have heq : (fun N => ∫ ω, (∑ u ∈ Finset.range N,
          if multiEpDone M.s₀ alg ω u < K then
            M.bellmanGap hreach hA (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) else 0)
          ∂M.epEnvMeasure) =
        fun N => (K : ℝ) * V M.s₀ - ∫ ω, ((∑ u ∈ Finset.range N,
          if multiEpDone M.s₀ alg ω u < K then M.r (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)
          else 0) + M.multiPotential hreach hA alg K ω N) ∂M.epEnvMeasure :=
      funext fun N => (M.multiPotential_telescoping hreach hA alg hK N).symm
    rw [heq]
    exact tendsto_const_nhds.sub hlim_lhs
  exact tendsto_nhds_unique hlim_rhs hlim_gap

lemma expRegretDet_mono_K (hreach : M.AllReach) (hA : 0 < A) (alg : DetLearner S A)
    {K₁ K₂ : ℕ} (h1 : 1 ≤ K₁) (h12 : K₁ ≤ K₂) :
    expRegretDet M alg K₁ ≤ expRegretDet M alg K₂ := by
  rw [M.multiRegret_eq_gap_integral hreach hA alg h1,
    M.multiRegret_eq_gap_integral hreach hA alg (le_trans h1 h12)]
  let Mg := Finset.univ.sup' ⟨(M.s₀, ⟨0, hA⟩), Finset.mem_univ _⟩
    (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
  have hMg : 0 ≤ Mg := le_trans (M.bellmanGap_nonneg hreach hA M.s₀ ⟨0, hA⟩)
    (Finset.le_sup' (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
      (Finset.mem_univ (M.s₀, ⟨0, hA⟩)))
  have hgb : ∀ s a, |M.bellmanGap hreach hA s a| ≤ Mg := fun s a => by
    rw [abs_of_nonneg (M.bellmanGap_nonneg hreach hA s a)]
    exact Finset.le_sup' (fun p : Fin S × Fin A => M.bellmanGap hreach hA p.1 p.2)
      (Finset.mem_univ (s, a))
  refine integral_mono_ae
    (M.integrable_multiStoppedSum hreach hA alg K₁ (M.bellmanGap hreach hA) Mg hMg hgb)
    (M.integrable_multiStoppedSum hreach hA alg K₂ (M.bellmanGap hreach hA) Mg hMg hgb) ?_
  filter_upwards [M.multiTau_ae_ne_top hreach hA alg K₁, M.multiTau_ae_ne_top hreach hA alg K₂]
    with ω h1f h2f
  rw [if_neg h1f, if_neg h2f]
  have hle : multiTau M.s₀ alg K₁ ω ≤ multiTau M.s₀ alg K₂ ω := by
    unfold multiTau
    refine le_sInf ?_
    rintro t ⟨m, rfl, hm⟩
    exact sInf_le ⟨m, rfl, le_trans h12 hm⟩
  have hleN : (multiTau M.s₀ alg K₁ ω).toNat ≤ (multiTau M.s₀ alg K₂ ω).toNat := by
    cases h1e : multiTau M.s₀ alg K₁ ω with
    | top => exact (h1f h1e).elim
    | coe m₁ =>
      cases h2e : multiTau M.s₀ alg K₂ ω with
      | top => exact (h2f h2e).elim
      | coe m₂ => rw [h1e, h2e] at hle; exact_mod_cast hle
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hleN)
    (fun _ _ _ => M.bellmanGap_nonneg hreach hA _ _)

-- Randomized learner measurability and Fubini reduction

lemma measurable_rand_multiTrace.{u} (s₀ : Fin S) (alg : RandLearner.{u} S A) (t : ℕ) :
    Measurable (fun p : alg.Ω₀ × EpEnv S A => multiTrace s₀ (alg.act p.1) p.2 t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hact_m : Measurable (fun p : alg.Ω₀ × EpEnv S A =>
        multiAction s₀ (alg.act p.1) p.2 t) := by
      refine measurable_to_countable' fun a => ?_
      have hpre : (fun p : alg.Ω₀ × EpEnv S A => multiAction s₀ (alg.act p.1) p.2 t) ⁻¹' {a} =
          ⋃ x : Fin S × ℕ × MultiHist S A t,
            {p | multiTrace s₀ (alg.act p.1) p.2 t = x} ∩
            {p | alg.act p.1 t x.2.2 x.1 = a} := by
        ext p; simp [multiAction, multiState, multiHist]
      rw [hpre]
      exact MeasurableSet.iUnion fun x =>
        MeasurableSet.inter (ih (MeasurableSet.of_discrete (s := {x})))
          (((alg.meas t x.2.2 x.1).comp measurable_fst) (MeasurableSet.of_discrete (s := {a})))
    have hm_w : Measurable (fun p : alg.Ω₀ × EpEnv S A => p.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have hstep : (fun p : alg.Ω₀ × EpEnv S A => multiTrace s₀ (alg.act p.1) p.2 (t + 1)) =
        (fun q : (Fin S × ℕ × MultiHist S A t) × Fin A × StepTable S A =>
          match q.2.2 (q.1.1, q.2.1) with
          | .goal => (s₀, q.1.2.1 + 1, snocVec q.1.2.2 (q.1.1, q.2.1, .goal))
          | .state s' => (s', q.1.2.1, snocVec q.1.2.2 (q.1.1, q.2.1, .state s'))) ∘
        (fun p => (multiTrace s₀ (alg.act p.1) p.2 t,
          multiAction s₀ (alg.act p.1) p.2 t, p.2 t)) := by
      funext p; rw [Function.comp_apply, multiTrace_succ]; rfl
    rw [hstep]
    exact (Measurable.of_discrete).comp (ih.prodMk (hact_m.prodMk hm_w))

lemma integrable_rand_multiRegret.{u} (hreach : M.AllReach) (hA : 0 < A)
    (alg : RandLearner.{u} S A) (K : ℕ) :
    Integrable (fun p : alg.Ω₀ × EpEnv S A => multiRegret M (alg.act p.1) K p.2)
      (alg.ν₀.prod M.epEnvMeasure) := by
  have hmeas_tr := measurable_rand_multiTrace M.s₀ alg
  let stepR : ℕ → alg.Ω₀ × EpEnv S A → ℝ := fun t p =>
    if multiEpDone M.s₀ (alg.act p.1) p.2 t < K then
      M.r (multiState M.s₀ (alg.act p.1) p.2 t) (multiAction M.s₀ (alg.act p.1) p.2 t)
    else 0
  have hm_stepR : ∀ t, Measurable (stepR t) := fun t => by
    have hact_m : Measurable (fun p : alg.Ω₀ × EpEnv S A =>
        multiAction M.s₀ (alg.act p.1) p.2 t) := by
      refine measurable_to_countable' fun a => ?_
      have hpre : (fun p : alg.Ω₀ × EpEnv S A => multiAction M.s₀ (alg.act p.1) p.2 t) ⁻¹' {a} =
          ⋃ x : Fin S × ℕ × MultiHist S A t,
            {p | multiTrace M.s₀ (alg.act p.1) p.2 t = x} ∩
            {p | alg.act p.1 t x.2.2 x.1 = a} := by
        ext p; simp [multiAction, multiState, multiHist]
      rw [hpre]
      exact MeasurableSet.iUnion fun x =>
        MeasurableSet.inter (hmeas_tr t (MeasurableSet.of_discrete (s := {x})))
          (((alg.meas t x.2.2 x.1).comp measurable_fst) (MeasurableSet.of_discrete (s := {a})))
    exact (Measurable.of_discrete (f := fun q : (Fin S × ℕ × MultiHist S A t) × Fin A =>
      if q.1.2.1 < K then M.r q.1.1 q.2 else 0)).comp ((hmeas_tr t).prodMk hact_m)
  have hmeas_ret : Measurable (fun p : alg.Ω₀ × EpEnv S A =>
      multiReturn M (alg.act p.1) K p.2) := by
    refine measurable_of_tendsto_metrizable
      (f := fun N p => Set.indicator {q : alg.Ω₀ × EpEnv S A |
        K ≤ multiEpDone M.s₀ (alg.act q.1) q.2 N}
        (fun q => ∑ u ∈ Finset.range N, stepR u q) p)
      (fun N => (Finset.measurable_sum _ fun u _ => hm_stepR u).indicator
        ((Measurable.of_discrete (f := fun x : Fin S × ℕ × MultiHist S A N => x.2.1)).comp
          (hmeas_tr N) (MeasurableSet.of_discrete (s := {n | K ≤ n})))) ?_
    rw [tendsto_pi_nhds]; rintro ⟨ω₀, ω⟩
    by_cases htop : multiTau M.s₀ (alg.act ω₀) K ω = ⊤
    · have h0 : ∀ N, Set.indicator {q : alg.Ω₀ × EpEnv S A |
          K ≤ multiEpDone M.s₀ (alg.act q.1) q.2 N}
          (fun q => ∑ u ∈ Finset.range N, stepR u q) (ω₀, ω) = 0 := fun N => by
        have hlt : multiEpDone M.s₀ (alg.act ω₀) ω N < K :=
          (nat_lt_multiTau_iff M.s₀ (alg.act ω₀) K ω N).mp (by rw [htop]; simp)
        simp only [Set.indicator, Set.mem_setOf_eq, if_neg (not_le.mpr hlt)]
      simp_rw [h0]; rw [multiReturn, if_pos htop]; exact tendsto_const_nhds
    · cases hm : multiTau M.s₀ (alg.act ω₀) K ω with
      | top => exact (htop hm).elim
      | coe m =>
        refine tendsto_atTop_of_eventually_const (i₀ := m) fun N hN => ?_
        have hgeN : K ≤ multiEpDone M.s₀ (alg.act ω₀) ω N :=
          (multiTau_le_nat_iff M.s₀ (alg.act ω₀) K ω N).mp (by rw [hm]; exact_mod_cast hN)
        simp only [Set.indicator, Set.mem_setOf_eq, if_pos hgeN]
        rw [multiReturn, if_neg htop, hm, ENat.toNat_coe, multiTruncReturn]
        symm
        calc ∑ u ∈ Finset.range m, M.r (multiState M.s₀ (alg.act ω₀) ω u) (multiAction M.s₀ (alg.act ω₀) ω u)
            = ∑ u ∈ Finset.range m, stepR u (ω₀, ω) := Finset.sum_congr rfl fun u hu => by
                have hlt := (nat_lt_multiTau_iff M.s₀ (alg.act ω₀) K ω u).mp
                  (by rw [hm]; exact_mod_cast Finset.mem_range.mp hu)
                simp [stepR, hlt]
          _ = ∑ u ∈ Finset.range N, stepR u (ω₀, ω) :=
              Finset.sum_subset (Finset.range_mono hN) fun u hu hu' => by
                have hmu : m ≤ u := by simp only [Finset.mem_range] at hu hu'; omega
                have hge := (multiTau_le_nat_iff M.s₀ (alg.act ω₀) K ω u).mp (by rw [hm]; exact_mod_cast hmu)
                simp [stepR, not_lt.mpr hge]
  have hmeas_tau : Measurable (fun p : alg.Ω₀ × EpEnv S A =>
      (multiTau M.s₀ (alg.act p.1) K p.2 : ℝ≥0∞)) := by
    have heq : (fun p : alg.Ω₀ × EpEnv S A => (multiTau M.s₀ (alg.act p.1) K p.2 : ℝ≥0∞)) =
        fun p => ∑' n : ℕ, Set.indicator {q : alg.Ω₀ × EpEnv S A |
          multiEpDone M.s₀ (alg.act q.1) q.2 n < K} (fun _ => (1 : ℝ≥0∞)) p := by
      funext ⟨ω₀, ω⟩; simpa using multiTau_ennreal_eq_tsum M.s₀ (alg.act ω₀) K ω
    rw [heq]
    refine Measurable.ennreal_tsum fun n => measurable_const.indicator ?_
    exact (Measurable.of_discrete (f := fun x : Fin S × ℕ × MultiHist S A n => x.2.1)).comp
      (hmeas_tr n) (MeasurableSet.of_discrete (s := {m | m < K}))
  refine ⟨(measurable_const.sub hmeas_ret).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ p, ‖multiRegret M (alg.act p.1) K p.2‖ₑ ∂(alg.ν₀.prod M.epEnvMeasure) ≤
      ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀|) + ENNReal.ofReal ((K : ℝ) * M.Tmax) := by
    have hpt : ∀ p : alg.Ω₀ × EpEnv S A,
        ‖multiRegret M (alg.act p.1) K p.2‖ₑ ≤
          ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀|) + (multiTau M.s₀ (alg.act p.1) K p.2 : ℝ≥0∞) := by
      intro ⟨ω₀, ω⟩
      rw [Real.enorm_eq_ofReal_abs]
      have hab : |multiRegret M (alg.act ω₀) K ω| ≤
          (K : ℝ) * |M.Vstar M.s₀| + ((multiTau M.s₀ (alg.act ω₀) K ω).toNat : ℝ) := by
        unfold multiRegret
        calc |(K : ℝ) * M.Vstar M.s₀ - multiReturn M (alg.act ω₀) K ω|
            ≤ |(K : ℝ) * M.Vstar M.s₀| + |multiReturn M (alg.act ω₀) K ω| := abs_sub _ _
          _ ≤ (K : ℝ) * |M.Vstar M.s₀| + ((multiTau M.s₀ (alg.act ω₀) K ω).toNat : ℝ) := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg K)]
              exact add_le_add_left (M.abs_multiReturn_le (alg.act ω₀) K ω) _
      calc ENNReal.ofReal |multiRegret M (alg.act ω₀) K ω|
          ≤ ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀| + ((multiTau M.s₀ (alg.act ω₀) K ω).toNat : ℝ)) :=
            ENNReal.ofReal_le_ofReal hab
        _ = ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀|) +
            ENNReal.ofReal ((multiTau M.s₀ (alg.act ω₀) K ω).toNat : ℝ) :=
            ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _)
        _ ≤ ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀|) + (multiTau M.s₀ (alg.act ω₀) K ω : ℝ≥0∞) := by
            refine add_le_add_left ?_ _
            rw [ENNReal.ofReal_natCast]; cases multiTau M.s₀ (alg.act ω₀) K ω <;> simp
    calc ∫⁻ p, ‖multiRegret M (alg.act p.1) K p.2‖ₑ ∂(alg.ν₀.prod M.epEnvMeasure)
        ≤ ∫⁻ p, (ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀|) +
            (multiTau M.s₀ (alg.act p.1) K p.2 : ℝ≥0∞)) ∂(alg.ν₀.prod M.epEnvMeasure) := lintegral_mono hpt
      _ = ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀|) +
          ∫⁻ ω₀, (∫⁻ ω, (multiTau M.s₀ (alg.act ω₀) K ω : ℝ≥0∞) ∂M.epEnvMeasure) ∂alg.ν₀ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_prod _ hmeas_tau.aemeasurable]
      _ ≤ ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀|) +
          ∫⁻ _ω₀, ENNReal.ofReal ((K : ℝ) * M.Tmax) ∂alg.ν₀ :=
          add_le_add_left (lintegral_mono fun ω₀ => M.multiTau_exp_le hreach hA (alg.act ω₀) K) _
      _ = ENNReal.ofReal ((K : ℝ) * |M.Vstar M.s₀|) + ENNReal.ofReal ((K : ℝ) * M.Tmax) := by simp
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)

lemma expRegret_eq_integral_det.{u} (hreach : M.AllReach) (hA : 0 < A)
    (alg : RandLearner.{u} S A) (K : ℕ) :
    expRegret M alg K = ∫ ω₀, expRegretDet M (alg.act ω₀) K ∂alg.ν₀ := by
  unfold expRegret
  rw [integral_prod _ (M.integrable_rand_multiRegret hreach hA alg K)]
  rfl

lemma expRegret_mono_K.{u} (hreach : M.AllReach) (hA : 0 < A)
    (alg : RandLearner.{u} S A) {K₁ K₂ : ℕ} (h1 : 1 ≤ K₁) (h12 : K₁ ≤ K₂) :
    expRegret M alg K₁ ≤ expRegret M alg K₂ := by
  rw [M.expRegret_eq_integral_det hreach hA alg K₁,
    M.expRegret_eq_integral_det hreach hA alg K₂]
  exact integral_mono
    (M.integrable_rand_multiRegret hreach hA alg K₁).integral_prod_left
    (M.integrable_rand_multiRegret hreach hA alg K₂).integral_prod_left
    (fun ω₀ => M.expRegretDet_mono_K hreach hA (alg.act ω₀) h1 h12)

end SignedSSP

end FrontierRL.SignedSSP387

-- ===== Stage2_LowerBounds.lean =====
namespace FrontierRL.SignedSSP387

-- Section 9: Elementary Algebraic and Analytic Helpers for Part I Lower Bounds

lemma bernoulli_one_sub_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have hquad : 1 - ((n : ℝ) + 1) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by
      have : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
      nlinarith
    linarith

lemma one_sub_ge_exp_neg_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-(2 * p)) ≤ 1 - p := by
  let g : ℝ → ℝ := fun x => (1 - x) * Real.exp (2 * x)
  have hderiv : ∀ x : ℝ, HasDerivAt g ((1 - 2 * x) * Real.exp (2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t => Real.exp (2 * t)) (Real.exp (2 * x) * 2) x := by
      have hlin : HasDerivAt (fun t => 2 * t) 2 x := by
        simpa only [mul_one] using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact (Real.hasDerivAt_exp (2 * x)).comp x hlin
    convert h1.mul h2 using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact ((continuous_const.sub continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · intro x _
      exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x).deriv]
      rw [interior_Icc] at hx
      exact mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le
  have hge : g 0 ≤ g p := hmono ⟨le_rfl, by norm_num⟩ ⟨hp0, hp1⟩ hp0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hge
  have hexp_pos : 0 < Real.exp (2 * p) := Real.exp_pos _
  calc Real.exp (-(2 * p)) = 1 * (Real.exp (2 * p))⁻¹ := by rw [Real.exp_neg, one_mul]
    _ ≤ ((1 - p) * Real.exp (2 * p)) * (Real.exp (2 * p))⁻¹ :=
        mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr hexp_pos.le)
    _ = 1 - p := by field_simp [hexp_pos.ne']

lemma sum_odd_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 * (n : ℝ) + 1) * q ^ n ≤ (1 + q) / (1 - q) ^ 2 := by
  let f : ℕ → ℝ := fun n => (((2 * (n : ℝ) + 1) * (1 - q) + 2 * q) / (1 - q) ^ 2) * q ^ n
  have h1q : 1 - q ≠ 0 := by linarith
  have hdiff : ∀ n : ℕ, (2 * (n : ℝ) + 1) * q ^ n = f n - f (n + 1) := by
    intro n
    dsimp only [f]
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [h1q]
    ring
  simp_rw [hdiff]
  have htel : ∑ n ∈ Finset.range N, (f n - f (n + 1)) = f 0 - f N := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel]
  have hf0 : f 0 = (1 + q) / (1 - q) ^ 2 := by
    dsimp only [f]; simp; field_simp [h1q]; ring
  have hfN : 0 ≤ f N := by
    dsimp only [f]
    have : 0 ≤ 1 - q := by linarith
    positivity
  linarith

lemma sum_odd_range (m : ℕ) : ∑ n ∈ Finset.range m, (2 * n + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

lemma lintegral_sq_eq_tsum_odd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (τ : α → ℕ∞) (hmeas : ∀ n : ℕ, MeasurableSet {x | (n : ℕ∞) < τ x})
    (hae : ∀ᵐ x ∂μ, τ x ≠ ⊤) :
    ∫⁻ x, (τ x : ℝ≥0∞) ^ 2 ∂μ = ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞) * μ {x | (n : ℕ∞) < τ x} := by
  have hpt : ∀ᵐ x ∂μ, (τ x : ℝ≥0∞) ^ 2 =
      ∑' n : ℕ, Set.indicator {y | (n : ℕ∞) < τ y} (fun _ => ((2 * n + 1 : ℕ) : ℝ≥0∞)) x := by
    filter_upwards [hae] with x hfin
    cases hm : τ x with
    | top => exact (hfin hm).elim
    | coe m =>
      have h1 : ∀ n : ℕ, Set.indicator {y | (n : ℕ∞) < τ y} (fun _ => ((2 * n + 1 : ℕ) : ℝ≥0∞)) x =
          if n < m then ((2 * n + 1 : ℕ) : ℝ≥0∞) else 0 := by
        intro n
        by_cases hnm : n < m
        · have hmem : (n : ℕ∞) < τ x := by rw [hm]; exact_mod_cast hnm
          simp only [Set.indicator, Set.mem_setOf_eq, if_pos hmem, if_pos hnm]
        · have hnot : ¬ (n : ℕ∞) < τ x := by rw [hm]; exact_mod_cast hnm
          simp only [Set.indicator, Set.mem_setOf_eq, if_neg hnot, if_neg hnm]
      simp_rw [h1]
      rw [tsum_eq_sum (s := Finset.range m) (fun n hn => by simp [Finset.mem_range.not.mp hn])]
      have hsum : ∑ n ∈ Finset.range m, (if n < m then ((2 * n + 1 : ℕ) : ℝ≥0∞) else 0) =
          ∑ n ∈ Finset.range m, ((2 * n + 1 : ℕ) : ℝ≥0∞) :=
        Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_range.mp hn)]
      rw [hsum, ← Nat.cast_sum, sum_odd_range m, Nat.cast_pow]
      rfl
  rw [lintegral_congr_ae hpt, lintegral_tsum]
  · refine tsum_congr fun n => ?_
    rw [lintegral_indicator (hmeas n), lintegral_const, Measure.restrict_apply_univ]
  · intro n
    exact (measurable_const.indicator (hmeas n)).aemeasurable

-- Section 10: Theorem 1A (Single-State Burn-In Lower Bound, S = 1)

noncomputable def geomParam (Rstar : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 8 * Rstar ^ 2)) / (2 * Rstar ^ 2)

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
    have := Real.add_one_le_exp (-1 / 6 : ℝ)
    linarith
  have h6 : ((5 / 6 : ℝ) ^ 6) ≤ Real.exp (-1 : ℝ) := by
    have hpow : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) h1 6
    have hexp : (Real.exp (-1 / 6 : ℝ)) ^ 6 = Real.exp (-1 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hgt : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6 := by norm_num
  have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]; linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [one_div, inv_lt_inv₀ (by norm_num) hexp_pos] at hinv
  exact hinv

lemma geomParam_spec {Rstar : ℝ} (hR : 1 ≤ Rstar) :
    let p := geomParam Rstar
    0 < p ∧ p ≤ 1 ∧ (2 - p) / p ^ 2 = Rstar ^ 2 ∧
    Rstar⁻¹ ≤ p ∧ p ≤ Real.sqrt 2 * Rstar⁻¹ := by
  intro p
  have hRpos : 0 < Rstar := by linarith
  have hR2 : 1 ≤ Rstar ^ 2 := by nlinarith
  have hsqrt_ge : 3 ≤ Real.sqrt (1 + 8 * Rstar ^ 2) := by
    calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 + 8 * Rstar ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_le : Real.sqrt (1 + 8 * Rstar ^ 2) ≤ 2 * Rstar ^ 2 + 1 := by
    have hsq : 1 + 8 * Rstar ^ 2 ≤ (2 * Rstar ^ 2 + 1) ^ 2 := by nlinarith
    calc Real.sqrt (1 + 8 * Rstar ^ 2) ≤ Real.sqrt ((2 * Rstar ^ 2 + 1) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * Rstar ^ 2 + 1 := Real.sqrt_sq (by positivity)
  have hp_pos : 0 < p := by
    dsimp only [p, geomParam]
    exact div_pos (by linarith) (by positivity)
  have hp_le1 : p ≤ 1 := by
    dsimp only [p, geomParam]
    rw [div_le_one (by positivity)]
    linarith
  have hquad : Rstar ^ 2 * p ^ 2 + p = 2 := by
    dsimp only [p, geomParam]
    have hsq : (Real.sqrt (1 + 8 * Rstar ^ 2)) ^ 2 = 1 + 8 * Rstar ^ 2 :=
      Real.sq_sqrt (by positivity)
    field_simp [hRpos.ne']
    ring_nf at hsq ⊢
    nlinarith [hsq]
  have hdiv : (2 - p) / p ^ 2 = Rstar ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 hp_pos.ne')]
    linarith
  have hlow : Rstar⁻¹ ≤ p := by
    have h1 : 1 ≤ 2 - p := by linarith
    have h2 : 1 ≤ Rstar ^ 2 * p ^ 2 := by linarith
    have h3 : 1 ≤ Rstar * p := by nlinarith [mul_pos hRpos hp_pos]
    rw [inv_le_iff_one_le_mul₀ hRpos]
    linarith
  have hhigh : p ≤ Real.sqrt 2 * Rstar⁻¹ := by
    have h1 : 2 - p ≤ 2 := by linarith
    have h2 : Rstar ^ 2 * p ^ 2 ≤ 2 := by linarith
    have h3 : (Rstar * p) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; nlinarith
    have h4 : Rstar * p ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, mul_pos hRpos hp_pos]
    rw [le_mul_inv_iff₀ hRpos, mul_comm]
    exact h4
  exact ⟨hp_pos, hp_le1, hdiv, hlow, hhigh⟩

lemma geomParam_one : geomParam 1 = 1 := by
  unfold geomParam
  have h9 : Real.sqrt (1 + 8 * (1 : ℝ) ^ 2) = 3 := by
    have : (1 + 8 * (1 : ℝ) ^ 2) = 3 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  rw [h9]; norm_num

lemma geomParam_le_half {Rstar : ℝ} (hR : Real.sqrt 6 ≤ Rstar) :
    geomParam Rstar ≤ 1 / 2 := by
  have hR6 : 6 ≤ Rstar ^ 2 := by
    have h1 : (Real.sqrt 6) ^ 2 ≤ Rstar ^ 2 := by nlinarith [Real.sqrt_nonneg 6]
    rwa [Real.sq_sqrt (by norm_num)] at h1
  have hR1 : 1 ≤ Rstar := by nlinarith [Real.sqrt_nonneg 6]
  have hspec := geomParam_spec hR1
  have hq : Rstar ^ 2 * (geomParam Rstar) ^ 2 + geomParam Rstar = 2 := by
    have := hspec.2.2.1
    rw [div_eq_iff (pow_ne_zero 2 hspec.1.ne')] at this
    linarith
  by_contra hgt
  push_neg at hgt
  have : 6 * (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) < Rstar ^ 2 * (geomParam Rstar) ^ 2 + geomParam Rstar := by
    nlinarith
  linarith

noncomputable def singleStateMDP (A : ℕ) (hA : 2 ≤ A) (Rstar : ℝ) (hR : 1 ≤ Rstar)
    (a_star : Fin A) : SignedSSP 1 A where
  s₀ := ⟨0, Nat.one_pos⟩
  r := fun _ _ => -1
  r_bound := fun _ _ => by norm_num
  P := fun _ a y =>
    let p := geomParam Rstar
    let eps := p / (2 * (A : ℝ))
    match y with
    | .goal => if a = a_star then p else eps
    | .state _ => if a = a_star then 1 - p else 1 - eps
  P_nonneg := fun _ a y => by
    have hspec := geomParam_spec hR
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    have heps0 : 0 ≤ geomParam Rstar / (2 * (A : ℝ)) :=
      div_nonneg hspec.1.le (by positivity)
    have heps1 : geomParam Rstar / (2 * (A : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      linarith [hspec.2.1]
    cases y <;> dsimp only <;> split_ifs <;> linarith [hspec.1, hspec.2.1]
  P_sum := fun _ a => by
    rw [AugState.sum_eq, Fin.sum_univ_one]
    dsimp only
    split_ifs <;> ring

-- Open-loop action sequence for S = 1 (independent of a_star)

def openLoopHist {A : ℕ} (alg : DetLearner 1 A) : (t : ℕ) → MultiHist 1 A t
  | 0 => Fin.elim0
  | t + 1 =>
    let h := openLoopHist alg t
    let a := alg t h ⟨0, Nat.one_pos⟩
    snocVec h (⟨0, Nat.one_pos⟩, a, .state ⟨0, Nat.one_pos⟩)

def openLoopAct {A : ℕ} (alg : DetLearner 1 A) (t : ℕ) : Fin A :=
  alg t (openLoopHist alg t) ⟨0, Nat.one_pos⟩

lemma singleState_policy_trace_eq {A : ℕ} (alg : DetLearner 1 A) (ω : SignedSSP.EpEnv 1 A) :
    ∀ t : ℕ, epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t ≠ .goal →
      epHistToMultiHist t (epTrace alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t).2 ⟨0, Nat.one_pos⟩ =
        openLoopHist alg t ∧
      alg.toFirstEpPolicy t (epTrace alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t).2 ⟨0, Nat.one_pos⟩ =
        openLoopAct alg t := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · funext i; exact i.elim0
    · exact congrArg (fun h => alg 0 h ⟨0, Nat.one_pos⟩) (Subsingleton.elim _ _)
  | succ t ih =>
    intro hne
    have hne_t : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t ≠ .goal := fun hg =>
      hne (epState_goal_succ _ _ _ hg)
    rcases ih hne_t with ⟨ihh, iha⟩
    have hst_t : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t = .state ⟨0, Nat.one_pos⟩ := by
      cases h : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t with
      | goal => exact (hne_t h).elim
      | state s => fin_cases s; rfl
    have hhist_eq : epHistToMultiHist (t + 1)
        (epTrace alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω (t + 1)).2 ⟨0, Nat.one_pos⟩ =
        openLoopHist alg (t + 1) := by
      have htr : (epTrace alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω (t + 1)).2 =
          snocVec (epTrace alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t).2
            (⟨0, Nat.one_pos⟩, openLoopAct alg t) := by
        rw [epTrace_succ]
        cases htr_t : epTrace alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t with
        | mk st h =>
          have hst_eq : st = .state ⟨0, Nat.one_pos⟩ := by
            unfold epState at hst_t; rw [htr_t] at hst_t; exact hst_t
          subst hst_eq
          dsimp only
          rw [htr_t] at iha; dsimp only at iha; rw [iha]
      rw [htr]
      funext i
      by_cases hit : i.1 < t
      · rw [openLoopHist, snocVec_lt _ _ i hit, ← ihh]
        cases t with
        | zero => omega
        | succ t' =>
          simp only [epHistToMultiHist, snocVec_lt _ _ i hit]
          have hlt1 : i.1 + 1 < t' + 2 := by omega
          rw [dif_pos hlt1]
          by_cases hlt2 : i.1 + 1 < t' + 1
          · rw [dif_pos hlt2]
            refine Prod.ext rfl (Prod.ext rfl (congrArg AugState.state (Subsingleton.elim _ _)))
          · rw [dif_neg hlt2]
            refine Prod.ext rfl (Prod.ext rfl (congrArg AugState.state (Subsingleton.elim _ _)))
      · have heq : i.1 = t := by omega
        have hnot : ¬ i.1 + 1 < t + 1 := by omega
        simp only [openLoopHist, openLoopAct, epHistToMultiHist, snocVec_last _ _ i heq, dif_neg hnot]
    refine ⟨hhist_eq, ?_⟩
    simp only [DetLearner.toFirstEpPolicy, hhist_eq, openLoopAct]

lemma singleState_tail_exact {A : ℕ} (hA : 2 ≤ A) {Rstar : ℝ} (hR : 1 ≤ Rstar)
    (a_star : Fin A) (alg : DetLearner 1 A) (m : ℕ) :
    let M := singleStateMDP A hA Rstar hR a_star
    let p := geomParam Rstar
    let eps := p / (2 * (A : ℝ))
    let c := ((Finset.range m).filter (fun t => openLoopAct alg t = a_star)).card
    M.epEnvMeasure {ω | (m : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω} =
      ENNReal.ofReal ((1 - p) ^ c * (1 - eps) ^ (m - c)) := by
  intro M p eps
  have hspec := geomParam_spec hR
  have h1p : 0 ≤ 1 - p := by linarith [hspec.2.1]
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have h1e : 0 ≤ 1 - eps := by
    have : eps ≤ 1 := by
      dsimp only [eps]; rw [div_le_one (by positivity)]; linarith [hspec.2.1]
    linarith
  induction m with
  | zero =>
    have hset : {ω : SignedSSP.EpEnv 1 A | ((0 : ℕ) : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω} =
        Set.univ := by
      ext ω
      rw [Set.mem_setOf_eq, nat_lt_epTau_iff, epState_zero]
      simp
    rw [hset, measure_univ]; simp
  | succ m ih =>
    have hset : {ω : SignedSSP.EpEnv 1 A | ((m + 1 : ℕ) : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω} =
        {ω | epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m ≠ .goal ∧
             ω m (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩} := by
      ext ω
      simp only [Set.mem_setOf_eq, nat_lt_epTau_iff]
      constructor
      · intro hne
        have hne_m : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m ≠ .goal := fun hg =>
          hne (epState_goal_succ _ _ _ hg)
        refine ⟨hne_m, ?_⟩
        have hst_m : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m = .state ⟨0, Nat.one_pos⟩ := by
          cases h : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m with
          | goal => exact (hne_m h).elim
          | state s => fin_cases s; rfl
        have hact_m := (singleState_policy_trace_eq alg ω m hne_m).2
        have hst1 : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω (m + 1) =
            ω m (⟨0, Nat.one_pos⟩, openLoopAct alg m) := by
          unfold epState; rw [epTrace_succ]
          cases htr_m : epTrace alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m with
          | mk st h =>
            have hst_eq : st = .state ⟨0, Nat.one_pos⟩ := by
              unfold epState at hst_m; rw [htr_m] at hst_m; exact hst_m
            subst hst_eq; dsimp only; rw [htr_m] at hact_m; dsimp only at hact_m; rw [hact_m]
        cases hnx : ω m (⟨0, Nat.one_pos⟩, openLoopAct alg m) with
        | goal => exact (hne (by rw [hst1, hnx])).elim
        | state s => fin_cases s; rfl
      · rintro ⟨hne_m, hnx⟩
        have hst_m : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m = .state ⟨0, Nat.one_pos⟩ := by
          cases h : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m with
          | goal => exact (hne_m h).elim
          | state s => fin_cases s; rfl
        have hact_m := (singleState_policy_trace_eq alg ω m hne_m).2
        have hst1 : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω (m + 1) =
            ω m (⟨0, Nat.one_pos⟩, openLoopAct alg m) := by
          unfold epState; rw [epTrace_succ]
          cases htr_m : epTrace alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m with
          | mk st h =>
            have hst_eq : st = .state ⟨0, Nat.one_pos⟩ := by
              unfold epState at hst_m; rw [htr_m] at hst_m; exact hst_m
            subst hst_eq; dsimp only; rw [htr_m] at hact_m; dsimp only at hact_m; rw [hact_m]
        rw [hst1, hnx]; simp
    have hsplit_eq : M.epEnvMeasure {ω | ((m + 1 : ℕ) : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω} =
        M.epEnvMeasure {ω | (m : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω} *
          ENNReal.ofReal (if openLoopAct alg m = a_star then 1 - p else 1 - eps) := by
      rw [hset]
      let f : (Fin m → SignedSSP.StepTable 1 A) → SignedSSP.EpEnv 1 A → ℝ≥0∞ := fun w ω' =>
        if (epTracePrefix alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ m w).1 ≠ .goal then
          if ω' 0 (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩ then 1 else 0
        else 0
      have hm_f : Measurable (Function.uncurry f) := by
        have hcomp : Function.uncurry f =
            (fun q : (Fin m → SignedSSP.StepTable 1 A) × SignedSSP.StepTable 1 A =>
              if (epTracePrefix alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ m q.1).1 ≠ .goal then
                if q.2 (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩ then 1 else 0
              else 0) ∘
            (fun q : (Fin m → SignedSSP.StepTable 1 A) × SignedSSP.EpEnv 1 A => (q.1, q.2 0)) := rfl
        rw [hcomp]
        exact (Measurable.of_discrete).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
      have hcongr : ∀ ω : SignedSSP.EpEnv 1 A,
          Set.indicator {ω' | epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω' m ≠ .goal ∧
            ω' m (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩}
            (fun _ => (1 : ℝ≥0∞)) ω = f (prefixEnv m ω) (shiftEnv m ω) := by
        intro ω
        dsimp only [f, shiftEnv]
        change Set.indicator _ _ ω = if epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m ≠ .goal then
          if ω (0 + m) (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩ then 1 else 0 else 0
        rw [Nat.zero_add]
        simp only [Set.indicator, Set.mem_setOf_eq]
        by_cases h1 : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m ≠ .goal
        · by_cases h2 : ω m (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩
          · rw [if_pos (And.intro h1 h2), if_pos h1, if_pos h2]
          · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]
        · rw [if_neg (fun h => h1 h.1), if_neg h1]
      have hm_set : MeasurableSet {ω : SignedSSP.EpEnv 1 A |
          epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m ≠ .goal ∧
          ω m (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩} := by
        refine (measurableSet_epState_ne_goal _ _ m).inter ?_
        change MeasurableSet ((fun ω : SignedSSP.EpEnv 1 A => ω m) ⁻¹'
          {x : SignedSSP.StepTable 1 A | x (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩})
        exact measurable_pi_apply m MeasurableSet.of_discrete
      have hlhs : M.epEnvMeasure {ω | epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m ≠ .goal ∧
          ω m (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩} =
          ∫⁻ ω, f (prefixEnv m ω) (shiftEnv m ω) ∂M.epEnvMeasure := by
        simp_rw [← hcongr]
        rw [lintegral_indicator hm_set]; simp
      rw [hlhs, SignedSSP.epEnvMeasure, lintegral_infMeasure_split M.stepMeasure m f hm_f]
      have hinner : ∀ w : Fin m → SignedSSP.StepTable 1 A,
          ∫⁻ ω', f w ω' ∂infMeasure M.stepMeasure =
            (if (epTracePrefix alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ m w).1 ≠ .goal then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (if openLoopAct alg m = a_star then 1 - p else 1 - eps) := by
        intro w
        dsimp only [f]
        by_cases hne : (epTracePrefix alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ m w).1 ≠ .goal
        · simp_rw [if_pos hne]
          rw [one_mul]
          have heq1 : (fun ω' : SignedSSP.EpEnv 1 A =>
              if ω' 0 (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩ then (1 : ℝ≥0∞) else 0) =
              fun ω' => (fun u : Fin 1 → SignedSSP.StepTable 1 A =>
                if u 0 (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩ then (1 : ℝ≥0∞) else 0)
                (prefixEnv 1 ω') := rfl
          rw [heq1, lintegral_infMeasure_prefix M.stepMeasure 1
              (fun u : Fin 1 → SignedSSP.StepTable 1 A =>
                if u 0 (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩ then (1 : ℝ≥0∞) else 0),
            M.sum_pi_one_step_ennreal (fun x =>
              if x (⟨0, Nat.one_pos⟩, openLoopAct alg m) = .state ⟨0, Nat.one_pos⟩ then 1 else 0),
            M.sum_stepMeasure_eval_ennreal ⟨0, Nat.one_pos⟩ (openLoopAct alg m)
              (fun y => if y = .state ⟨0, Nat.one_pos⟩ then 1 else 0),
            AugState.sum_eq, Fin.sum_univ_one]
          simp [M, singleStateMDP, p, eps]
        · simp_rw [if_neg hne]; simp
      simp_rw [hinner]
      have hsum_out : ∑ w : Fin m → SignedSSP.StepTable 1 A,
          (Measure.pi (fun _ : Fin m => M.stepMeasure) {w}) *
            ((if (epTracePrefix alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ m w).1 ≠ .goal then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (if openLoopAct alg m = a_star then 1 - p else 1 - eps)) =
          (∑ w : Fin m → SignedSSP.StepTable 1 A,
            (Measure.pi (fun _ : Fin m => M.stepMeasure) {w}) *
              (if (epTracePrefix alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ m w).1 ≠ .goal then (1 : ℝ≥0∞) else 0)) *
          ENNReal.ofReal (if openLoopAct alg m = a_star then 1 - p else 1 - eps) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]
      rw [hsum_out, ← lintegral_infMeasure_prefix M.stepMeasure m]
      congr 1
      have hcongr2 : ∀ ω : SignedSSP.EpEnv 1 A,
          (if (epTracePrefix alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ m (prefixEnv m ω)).1 ≠ .goal then (1 : ℝ≥0∞) else 0) =
          Set.indicator {ω' | (m : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω'} (fun _ => (1 : ℝ≥0∞)) ω := by
        intro ω
        change (if epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m ≠ .goal then (1 : ℝ≥0∞) else 0) = _
        by_cases h1 : epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω m ≠ .goal
        · have h2 : (m : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω :=
            (nat_lt_epTau_iff _ _ _ m).mpr h1
          simp only [Set.indicator, Set.mem_setOf_eq, if_pos h1, if_pos h2]
        · have h2 : ¬ (m : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω := by
            rwa [nat_lt_epTau_iff]
          simp only [Set.indicator, Set.mem_setOf_eq, if_neg h1, if_neg h2]
      simp_rw [hcongr2]
      have hm_lt : MeasurableSet {ω' : SignedSSP.EpEnv 1 A |
          (m : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω'} := by
        have heq : {ω' : SignedSSP.EpEnv 1 A | (m : ℕ∞) < epTau alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω'} =
            {ω' | epState alg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω' m ≠ .goal} := by
          ext ω'; exact nat_lt_epTau_iff _ _ _ m
        rw [heq]; exact measurableSet_epState_ne_goal _ _ m
      rw [lintegral_indicator hm_lt]; simp
    rw [hsplit_eq, ih]
    let c := ((Finset.range m).filter (fun t => openLoopAct alg t = a_star)).card
    have hc_le : c ≤ m := by
      calc c ≤ (Finset.range m).card := Finset.card_filter_le _ _
        _ = m := Finset.card_range m
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hact
    · have hnot : m ∉ (Finset.range m).filter (fun t => openLoopAct alg t = a_star) := by simp
      rw [Finset.card_insert_of_notMem hnot]
      change ENNReal.ofReal ((1 - p) ^ c * (1 - eps) ^ (m - c)) * ENNReal.ofReal (1 - p) =
        ENNReal.ofReal ((1 - p) ^ (c + 1) * (1 - eps) ^ (m + 1 - (c + 1)))
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg h1p c) (pow_nonneg h1e (m - c))),
        Nat.add_sub_add_right, pow_succ]
      congr 1; ring
    · change ENNReal.ofReal ((1 - p) ^ c * (1 - eps) ^ (m - c)) * ENNReal.ofReal (1 - eps) =
        ENNReal.ofReal ((1 - p) ^ c * (1 - eps) ^ (m + 1 - c))
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg h1p c) (pow_nonneg h1e (m - c))),
        Nat.sub_add_comm hc_le, pow_succ]
      congr 1; ring

lemma singleStateMDP_properties (A : ℕ) (hA : 2 ≤ A) (Rstar : ℝ) (hR : 1 ≤ Rstar)
    (a_star : Fin A) :
    let M := singleStateMDP A hA Rstar hR a_star
    let π_star : StatDetPolicy 1 A := fun _ => a_star
    M.Admissible ∧ M.IsOptimalPolicy π_star ∧
    M.Vstar ⟨0, Nat.one_pos⟩ = -(geomParam Rstar)⁻¹ ∧
    M.Rstar π_star = Rstar ∧
    M.Tmax ≤ 2 * (A : ℝ) * Rstar ∧
    M.Rmax ≤ 2 * Real.sqrt 2 * (A : ℝ) * Rstar := by
  intro M π_star
  have hApos : 0 < A := by omega
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hspec := geomParam_spec hR
  let p := geomParam Rstar
  let eps := p / (2 * (A : ℝ))
  have heps_pos : 0 < eps := div_pos hspec.1 (by positivity)
  have heps_le_p : eps ≤ p := by
    dsimp only [eps]
    have : p / (2 * (A : ℝ)) ≤ p / 1 := div_le_div_of_nonneg_left hspec.1.le zero_lt_one (by linarith)
    simpa using this
  have h1e_nonneg : 0 ≤ 1 - eps := by linarith [hspec.2.1]
  have h1e_lt1 : 1 - eps < 1 := by linarith
  -- Uniform (1 - eps)^n tail for every DetPolicy
  have htail_eps : ∀ (π : DetPolicy 1 A) (s : Fin 1) (n : ℕ),
      M.epEnvMeasure {ω | (n : ℕ∞) < epTau π s ω} ≤ ENNReal.ofReal ((1 - eps) ^ n) := by
    have h1 : ∀ (π : DetPolicy 1 A) (s : Fin 1),
        M.epEnvMeasure {ω | ((1 : ℕ) : ℕ∞) < epTau π s ω} ≤ ENNReal.ofReal (1 - eps) := by
      intro π s
      fin_cases s
      let a := π 0 Fin.elim0 ⟨0, Nat.one_pos⟩
      have hset : {ω : SignedSSP.EpEnv 1 A | ((1 : ℕ) : ℕ∞) < epTau π ⟨0, Nat.one_pos⟩ ω} =
          {ω | ω 0 (⟨0, Nat.one_pos⟩, a) ≠ .goal} := by
        ext ω
        rw [Set.mem_setOf_eq, Set.mem_setOf_eq, nat_lt_epTau_iff]
        unfold epState
        rw [epTrace_succ, epTrace_zero]
      rw [hset]
      have hlhs : M.epEnvMeasure {ω | ω 0 (⟨0, Nat.one_pos⟩, a) ≠ .goal} =
          ∫⁻ ω, (fun w : Fin 1 → SignedSSP.StepTable 1 A =>
            if w 0 (⟨0, Nat.one_pos⟩, a) ≠ .goal then (1 : ℝ≥0∞) else 0) (prefixEnv 1 ω)
            ∂infMeasure M.stepMeasure := by
        have hm : MeasurableSet {ω : SignedSSP.EpEnv 1 A | ω 0 (⟨0, Nat.one_pos⟩, a) ≠ .goal} := by
          change MeasurableSet ((fun ω : SignedSSP.EpEnv 1 A => ω 0) ⁻¹'
            {x : SignedSSP.StepTable 1 A | x (⟨0, Nat.one_pos⟩, a) ≠ .goal})
          exact measurable_pi_apply 0 MeasurableSet.of_discrete
        rw [← lintegral_indicator_one hm]
        congr 1; funext ω; simp [Set.indicator, prefixEnv]
      rw [hlhs, lintegral_infMeasure_prefix M.stepMeasure 1
          (fun w : Fin 1 → SignedSSP.StepTable 1 A =>
            if w 0 (⟨0, Nat.one_pos⟩, a) ≠ .goal then (1 : ℝ≥0∞) else 0),
        M.sum_pi_one_step_ennreal (fun x => if x (⟨0, Nat.one_pos⟩, a) ≠ .goal then 1 else 0),
        M.sum_stepMeasure_eval_ennreal ⟨0, Nat.one_pos⟩ a (fun y => if y ≠ .goal then 1 else 0),
        AugState.sum_eq, Fin.sum_univ_one]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add, reduceCtorEq,
        not_false_eq_true, mul_one, M, singleStateMDP]
      apply ENNReal.ofReal_le_ofReal
      split_ifs <;> linarith
    intro π s n
    simpa [mul_one] using M.tail_block_iter h1e_nonneg h1 n π s
  have hreach : M.AllReach := by
    intro π s
    have htau_le : epExpTau M π s ≤ ENNReal.ofReal (1 / eps) := by
      have h1 := M.epExpTau_le_of_geom_tail Nat.one_pos h1e_nonneg h1e_lt1 π s
        (fun m => by simpa [mul_one] using htail_eps π s m)
      simpa using h1
    have hfin : ∫⁻ ω, (epTau π s ω : ℝ≥0∞) ∂M.epEnvMeasure ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top htau_le
    filter_upwards [ae_lt_top (measurable_epTau_ennreal π s) hfin] with ω hlt
    intro htop; rw [htop] at hlt; exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt
  have hTmax_le : M.Tmax ≤ 2 * (A : ℝ) * Rstar := by
    have hT_eps : M.Tmax ≤ 1 / eps := by
      let π₀ : DetPolicy 1 A := fun _ _ _ => ⟨0, hApos⟩
      refine csSup_le ⟨(epExpTau M π₀ M.s₀).toReal, π₀, M.s₀, rfl⟩ ?_
      rintro t ⟨π, s, rfl⟩
      have h1 := M.epExpTau_le_of_geom_tail Nat.one_pos h1e_nonneg h1e_lt1 π s
        (fun m => by simpa [mul_one] using htail_eps π s m)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      push_cast at h2
      have hnn : 0 ≤ (1 : ℝ) / (1 - (1 - eps)) := by rw [sub_sub_cancel]; positivity
      rw [ENNReal.toReal_ofReal hnn] at h2
      simpa [sub_sub_cancel] using h2
    have hinv : 1 / eps = 2 * (A : ℝ) / p := by dsimp only [eps]; field_simp [hspec.1.ne']
    have hleR : 2 * (A : ℝ) / p ≤ 2 * (A : ℝ) * Rstar := by
      rw [div_eq_mul_inv]
      have hpinv : p⁻¹ ≤ Rstar := by
        rw [inv_le_iff_one_le_mul₀ hspec.1]
        have := hspec.2.2.2.1
        rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < Rstar)] at this
        linarith
      exact mul_le_mul_of_nonneg_left hpinv (by positivity)
    linarith
  have hRmax_le : M.Rmax ≤ 2 * Real.sqrt 2 * (A : ℝ) * Rstar := by
    let π₀ : DetPolicy 1 A := fun _ _ _ => ⟨0, hApos⟩
    refine csSup_le ⟨Real.sqrt (epSecondMoment M π₀ M.s₀), π₀, M.s₀, rfl⟩ ?_
    rintro r ⟨π, s, rfl⟩
    have hsq_le : epSecondMoment M π s ≤ (2 - eps) / eps ^ 2 := by
      have hint := M.integrable_epReturn_sq hreach hApos π s
      rw [epSecondMoment, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        hint.aestronglyMeasurable]
      have hle_lint : ∫⁻ ω, ENNReal.ofReal ((epReturn M π s ω) ^ 2) ∂M.epEnvMeasure ≤
          ENNReal.ofReal ((2 - eps) / eps ^ 2) := by
        have h1 : ∫⁻ ω, ENNReal.ofReal ((epReturn M π s ω) ^ 2) ∂M.epEnvMeasure ≤
            ∫⁻ ω, (epTau π s ω : ℝ≥0∞) ^ 2 ∂M.epEnvMeasure := by
          refine lintegral_mono fun ω => ?_
          have hab := abs_epReturn_le_tau M π s ω
          have hsq : (epReturn M π s ω) ^ 2 ≤ ((epTau π s ω).toNat : ℝ) ^ 2 := by
            nlinarith [abs_nonneg (epReturn M π s ω), sq_abs (epReturn M π s ω)]
          calc ENNReal.ofReal ((epReturn M π s ω) ^ 2)
              ≤ ENNReal.ofReal (((epTau π s ω).toNat : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal hsq
            _ = ((epTau π s ω).toNat : ℝ≥0∞) ^ 2 := by
                rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ (epTau π s ω : ℝ≥0∞) ^ 2 := by cases epTau π s ω <;> simp
        refine le_trans h1 ?_
        rw [lintegral_sq_eq_tsum_odd (epTau π s) (fun n => by
          have : {ω : SignedSSP.EpEnv 1 A | (n : ℕ∞) < epTau π s ω} = {ω | epState π s ω n ≠ .goal} := by
            ext ω; exact nat_lt_epTau_iff π s ω n
          rw [this]; exact measurableSet_epState_ne_goal π s n) (hreach π s)]
        calc ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞) * M.epEnvMeasure {ω | (n : ℕ∞) < epTau π s ω}
            ≤ ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - eps) ^ n) :=
              ENNReal.tsum_le_tsum fun n => mul_le_mul_left' (htail_eps π s n) _
          _ ≤ ENNReal.ofReal ((2 - eps) / eps ^ 2) := by
              rw [ENNReal.tsum_eq_iSup_nat]
              refine iSup_le fun N => ?_
              have hrew : ∀ n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - eps) ^ n) =
                  ENNReal.ofReal ((2 * (n : ℝ) + 1) * (1 - eps) ^ n) := by
                intro n
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
                  ENNReal.ofReal_one]
                push_cast; rfl
              simp_rw [hrew]
              rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hsum := sum_odd_geom_le h1e_nonneg h1e_lt1 N
              have heq : (1 + (1 - eps)) / (1 - (1 - eps)) ^ 2 = (2 - eps) / eps ^ 2 := by ring
              rwa [heq] at hsum
      have hres := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_lint
      rwa [ENNReal.toReal_ofReal (div_nonneg (by linarith [hspec.2.1]) (sq_nonneg _))] at hres
    have h2e : (2 - eps) / eps ^ 2 ≤ (2 * Real.sqrt 2 * (A : ℝ) * Rstar) ^ 2 := by
      have hpinv : p⁻¹ ≤ Rstar := by
        rw [inv_le_iff_one_le_mul₀ hspec.1]
        have := hspec.2.2.2.1
        rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < Rstar)] at this
        linarith
      have h1 : (2 - eps) / eps ^ 2 ≤ 2 / eps ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have h2 : 2 / eps ^ 2 = 8 * (A : ℝ) ^ 2 * (p⁻¹) ^ 2 := by
        dsimp only [eps]; field_simp [hspec.1.ne']; ring
      have h3 : (2 * Real.sqrt 2 * (A : ℝ) * Rstar) ^ 2 = 8 * (A : ℝ) ^ 2 * Rstar ^ 2 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [h2] at h1
      rw [h3]
      have hp2 : (p⁻¹) ^ 2 ≤ Rstar ^ 2 := by nlinarith [inv_nonneg.mpr hspec.1.le]
      nlinarith
    calc Real.sqrt (epSecondMoment M π s)
        ≤ Real.sqrt ((2 * Real.sqrt 2 * (A : ℝ) * Rstar) ^ 2) :=
          Real.sqrt_le_sqrt (le_trans hsq_le h2e)
      _ = 2 * Real.sqrt 2 * (A : ℝ) * Rstar := Real.sqrt_sq (by positivity)
  -- Exact V_star = -1/p and R_star = Rstar using Bellman equations
  have hbell := M.prop11_bellman_stationary hreach hApos π_star
  have hMr : ∀ s a, M.r s a = -1 := fun _ _ => rfl
  have hMP_state : ∀ s a s', M.P s a (.state s') = if a = a_star then 1 - p else 1 - eps :=
    fun _ _ _ => rfl
  have hV_pi : epValue M π_star.toDet ⟨0, Nat.one_pos⟩ = -p⁻¹ := by
    have h1 := hbell.2.1 ⟨0, Nat.one_pos⟩
    dsimp only at h1
    rw [dot, AugState.sum_eq, Fin.sum_univ_one] at h1
    simp only [AugState.extZero_goal, mul_zero, zero_add, AugState.extZero_state,
      hMr, hMP_state, π_star, ↓reduceIte] at h1
    change epValue M π_star.toDet ⟨0, Nat.one_pos⟩ =
      -1 + (1 - p) * epValue M π_star.toDet ⟨0, Nat.one_pos⟩ at h1
    have hp0 : p ≠ 0 := hspec.1.ne'
    have hmul : p * epValue M π_star.toDet ⟨0, Nat.one_pos⟩ = -1 := by linarith
    field_simp [hp0] at hmul ⊢
    linarith
  have hW_pi : epSecondMoment M π_star.toDet ⟨0, Nat.one_pos⟩ = Rstar ^ 2 := by
    have h1 := hbell.2.2.1 ⟨0, Nat.one_pos⟩
    dsimp only at h1
    rw [dot, AugState.sum_eq, Fin.sum_univ_one, dot, AugState.sum_eq, Fin.sum_univ_one] at h1
    simp only [AugState.extZero_goal, mul_zero, zero_add, AugState.extZero_state,
      hMr, hMP_state, π_star, ↓reduceIte] at h1
    change epSecondMoment M π_star.toDet ⟨0, Nat.one_pos⟩ =
      (-1) ^ 2 + 2 * -1 * ((1 - p) * epValue M π_star.toDet ⟨0, Nat.one_pos⟩) +
      (1 - p) * epSecondMoment M π_star.toDet ⟨0, Nat.one_pos⟩ at h1
    rw [hV_pi] at h1
    have hp0 : p ≠ 0 := hspec.1.ne'
    have hmul : p * epSecondMoment M π_star.toDet ⟨0, Nat.one_pos⟩ = 1 + 2 * (1 - p) * p⁻¹ := by
      linarith
    have hW_eq : epSecondMoment M π_star.toDet ⟨0, Nat.one_pos⟩ = (2 - p) / p ^ 2 := by
      field_simp [hp0] at hmul ⊢
      linarith
    rw [hW_eq, hspec.2.2.1]
  have hV_fix : M.bellmanOp hApos (fun _ => -p⁻¹) = fun _ => -p⁻¹ := by
    have hp0 : p ≠ 0 := hspec.1.ne'
    funext s; fin_cases s
    unfold SignedSSP.bellmanOp
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro a _
      rw [dot, AugState.sum_eq, Fin.sum_univ_one]
      simp only [AugState.extZero_goal, mul_zero, zero_add, AugState.extZero_state,
        hMr, hMP_state]
      have hpinv : 0 < p⁻¹ := inv_pos.mpr hspec.1
      split_ifs
      · have heq : -1 + (1 - p) * -p⁻¹ = -p⁻¹ := by field_simp [hp0]; ring
        linarith
      · have : -1 + (1 - eps) * -p⁻¹ ≤ -1 + (1 - p) * -p⁻¹ := by nlinarith
        have heq : -1 + (1 - p) * -p⁻¹ = -p⁻¹ := by field_simp [hp0]; ring
        linarith
    · refine le_trans ?_ (Finset.le_sup'
        (fun a => M.r ⟨0, Nat.one_pos⟩ a + dot (M.P ⟨0, Nat.one_pos⟩ a) (AugState.extZero (fun _ => -p⁻¹)))
        (Finset.mem_univ a_star))
      rw [dot, AugState.sum_eq, Fin.sum_univ_one]
      simp only [AugState.extZero_goal, mul_zero, zero_add, AugState.extZero_state,
        hMr, hMP_state, ↓reduceIte]
      have heq : -1 + (1 - p) * -p⁻¹ = -p⁻¹ := by field_simp [hp0]; ring
      linarith
  have hV_eq : M.bellmanFixedPoint hreach hApos = fun _ => -p⁻¹ := by
    have hc := M.contracting_bellmanOp_pow_S hreach hApos
    have hfix1 : ((M.bellmanOp hApos)^[1]) (fun _ => -p⁻¹) = fun _ => -p⁻¹ := by
      simpa using hV_fix
    exact (hc.fixedPoint_unique hfix1).symm
  obtain ⟨_, _, hVstar, _⟩ := M.prop11_exists_optimal hreach hApos
  have hVstar0 : M.Vstar ⟨0, Nat.one_pos⟩ = -p⁻¹ := by
    rw [hVstar, hV_eq]
  have hadm : M.Admissible := by
    refine ⟨hreach, ?_⟩
    change 1 ≤ |M.Vstar ⟨0, Nat.one_pos⟩|
    rw [hVstar0, abs_neg, abs_of_pos (inv_pos.mpr hspec.1), one_le_inv₀ hspec.1]
    exact hspec.2.1
  have hopt : M.IsOptimalPolicy π_star := fun s => by
    fin_cases s; rw [hV_pi, hVstar0]
  have hRstar_eq : M.Rstar π_star = Rstar := by
    unfold SignedSSP.Rstar
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro s _; fin_cases s; change Real.sqrt (epSecondMoment M π_star.toDet ⟨0, Nat.one_pos⟩) ≤ Rstar
      rw [hW_pi, Real.sqrt_sq (by linarith)]
    · refine le_trans ?_ (Finset.le_sup'
        (fun s => Real.sqrt (epSecondMoment M π_star.toDet s)) (Finset.mem_univ ⟨0, Nat.one_pos⟩))
      rw [hW_pi, Real.sqrt_sq (by linarith)]
  exact ⟨hadm, hopt, hVstar0, hRstar_eq, hTmax_le, hRmax_le⟩

-- Helper lemmas for Theorem 1A (factored for fast typechecking)

lemma singleState_det_reg1_ge {A : ℕ} (hA : 2 ≤ A) {Rstar : ℝ} (hR : 1 ≤ Rstar)
    (dalg : DetLearner 1 A) (a_star : Fin A) (m : ℕ) :
    let M := singleStateMDP A hA Rstar hR a_star
    let p := geomParam Rstar
    let eps := p / (2 * (A : ℝ))
    let c := ((Finset.range m).filter (fun t => openLoopAct dalg t = a_star)).card
    ((m : ℝ) + 1) * ((1 - p) ^ c * (1 - eps) ^ (m - c)) - 1 / p ≤ expRegretDet M dalg 1 ∧
    1 + (m : ℝ) * ((1 - p) ^ c * (1 - eps) ^ (m - c)) - 1 / p ≤ expRegretDet M dalg 1 := by
  intro M p eps c
  have hApos : 0 < A := by omega
  have hspec := geomParam_spec hR
  have hpr := singleStateMDP_properties A hA Rstar hR a_star
  have hs0 : M.s₀ = ⟨0, Nat.one_pos⟩ := rfl
  have hret1 : ∀ ω : SignedSSP.EpEnv 1 A,
      multiReturn M dalg 1 ω = -((epTau dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω).toNat : ℝ) := by
    intro ω
    rw [multiReturn_one_eq_epReturn, hs0, epReturn]
    split_ifs with htop
    · rw [htop]; simp
    · unfold epTruncReturn
      have hstep : ∀ t ∈ Finset.range (epTau dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω).toNat,
          epStepReward M dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t = -1 := by
        intro t ht
        have hlt : (t : ℕ∞) < epTau dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω := by
          cases hm : epTau dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω with
          | top => exact (htop hm).elim
          | coe k => rw [hm, ENat.toNat_coe] at ht; exact_mod_cast Finset.mem_range.mp ht
        have hne := (nat_lt_epTau_iff _ _ _ t).mp hlt
        unfold epStepReward
        cases htr : epTrace dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t with
        | mk st h =>
          cases st with
          | goal =>
            have hst : epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω t = .goal := by
              unfold epState; rw [htr]
            exact (hne hst).elim
          | state s => rfl
      rw [Finset.sum_congr rfl hstep]; simp
  have hreg_eq : expRegretDet M dalg 1 =
      (epExpTau M dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩).toReal - 1 / p := by
    unfold expRegretDet multiRegret
    have hVs0 : M.Vstar ⟨0, Nat.one_pos⟩ = -p⁻¹ := hpr.2.2.1
    simp_rw [hret1, hs0, hVs0]
    have hint_tau := M.integrable_epTau_toNat hpr.1.1 hApos dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩
    have hfun : (fun ω => ((1 : ℕ) : ℝ) * -p⁻¹ - -((epTau dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω).toNat : ℝ)) =
        fun ω => ((epTau dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω).toNat : ℝ) - 1 / p := by
      funext ω; push_cast; ring
    rw [hfun, integral_sub hint_tau (integrable_const _), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_left_inj]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _)
      hint_tau.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hpr.1.1 dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩] with ω hfin
    cases hm : epTau dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω with
    | top => exact (hfin hm).elim
    | coe k => rw [ENat.toNat_coe, ENNReal.ofReal_natCast]; rfl
  have hfin_tau : epExpTau M dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((M.Tmax_bounds hpr.1.1 hApos).2.2 _ _)
  have htail_eq := singleState_tail_exact hA hR a_star dalg m
  have h1p : 0 ≤ 1 - p := by linarith [hspec.2.1]
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have h1e : 0 ≤ 1 - eps := by
    have : eps ≤ 1 := by dsimp only [eps]; rw [div_le_one (by positivity)]; linarith [hspec.2.1]
    linarith
  have hsurv_nn : 0 ≤ (1 - p) ^ c * (1 - eps) ^ (m - c) := by positivity
  have htau_ge1 : ((m : ℝ) + 1) * ((1 - p) ^ c * (1 - eps) ^ (m - c)) ≤
      (epExpTau M dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩).toReal := by
    have hle : ENNReal.ofReal (((m : ℝ) + 1) * ((1 - p) ^ c * (1 - eps) ^ (m - c))) ≤
        epExpTau M dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ := by
      rw [epExpTau, lintegral_epTau_eq_tsum]
      calc ENNReal.ofReal (((m : ℝ) + 1) * ((1 - p) ^ c * (1 - eps) ^ (m - c)))
          = ∑ _n ∈ Finset.range (m + 1), ENNReal.ofReal ((1 - p) ^ c * (1 - eps) ^ (m - c)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (by positivity), ← Nat.cast_add_one, ENNReal.ofReal_natCast]
        _ ≤ ∑ n ∈ Finset.range (m + 1),
              M.epEnvMeasure {ω | epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω n ≠ .goal} := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            rw [← htail_eq]
            refine measure_mono fun ω hω => ?_
            rw [Set.mem_setOf_eq, nat_lt_epTau_iff] at hω
            intro hg; exact hω (epState_goal_mono _ _ _ hnm hg)
        _ ≤ ∑' n : ℕ, M.epEnvMeasure {ω | epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω n ≠ .goal} :=
            ENNReal.sum_le_tsum _
    have hres := ENNReal.toReal_mono hfin_tau hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) hsurv_nn)] at hres
  have htau_ge2 : 1 + (m : ℝ) * ((1 - p) ^ c * (1 - eps) ^ (m - c)) ≤
      (epExpTau M dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩).toReal := by
    have hle : ENNReal.ofReal (1 + (m : ℝ) * ((1 - p) ^ c * (1 - eps) ^ (m - c))) ≤
        epExpTau M dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ := by
      rw [epExpTau, lintegral_epTau_eq_tsum]
      have h0 : M.epEnvMeasure {ω | epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω 0 ≠ .goal} = 1 := by
        have : {ω : SignedSSP.EpEnv 1 A | epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω 0 ≠ .goal} = Set.univ := by
          ext ω; simp [epState_zero]
        rw [this, measure_univ]
      calc ENNReal.ofReal (1 + (m : ℝ) * ((1 - p) ^ c * (1 - eps) ^ (m - c)))
          = 1 + ∑ _n ∈ Finset.range m, ENNReal.ofReal ((1 - p) ^ c * (1 - eps) ^ (m - c)) := by
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
        _ ≤ M.epEnvMeasure {ω | epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω 0 ≠ .goal} +
            ∑ n ∈ Finset.range m,
              M.epEnvMeasure {ω | epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω (n + 1) ≠ .goal} := by
            rw [h0]
            refine add_le_add_left (Finset.sum_le_sum fun n hn => ?_) _
            have hnm : n + 1 ≤ m := Finset.mem_range.mp hn
            rw [← htail_eq]
            refine measure_mono fun ω hω => ?_
            rw [Set.mem_setOf_eq, nat_lt_epTau_iff] at hω
            intro hg; exact hω (epState_goal_mono _ _ _ hnm hg)
        _ = ∑ n ∈ Finset.range (m + 1),
              M.epEnvMeasure {ω | epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω n ≠ .goal} := by
            rw [Finset.sum_range_succ', add_comm]
        _ ≤ ∑' n : ℕ, M.epEnvMeasure {ω | epState dalg.toFirstEpPolicy ⟨0, Nat.one_pos⟩ ω n ≠ .goal} :=
            ENNReal.sum_le_tsum _
    have hres := ENNReal.toReal_mono hfin_tau hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at hres
  rw [hreg_eq]
  exact ⟨by linarith, by linarith⟩

lemma singleState_case1_avg {A : ℕ} (hA : 2 ≤ A) {Rstar : ℝ} (hR : 1 ≤ Rstar)
    (dalg : DetLearner 1 A) :
    let p := geomParam Rstar
    1 + (3 / 8 : ℝ) * ((A / 2 : ℕ) : ℝ) - 1 / p ≤
      ((A : ℝ)⁻¹) * ∑ a_star : Fin A, expRegretDet (singleStateMDP A hA Rstar hR a_star) dalg 1 := by
  intro p
  have hApos : 0 < A := by omega
  have hAposR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
  have hspec := geomParam_spec hR
  let eps := p / (2 * (A : ℝ))
  let m := A / 2
  let c : Fin A → ℕ := fun a => ((Finset.range m).filter (fun t => openLoopAct dalg t = a)).card
  have hsum_c : ∑ a : Fin A, c a = m := by
    simp only [c]
    rw [← Finset.card_eq_sum_card_fiberwise (f := openLoopAct dalg) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.card_range]
  let Z := Finset.univ.filter (fun a : Fin A => c a = 0)
  have hZ_card : A - m ≤ Z.card := by
    let NZ := Finset.univ.filter (fun a : Fin A => c a ≠ 0)
    have hNZ_le : NZ.card ≤ m := by
      calc NZ.card = ∑ _a ∈ NZ, 1 := by simp
        _ ≤ ∑ a ∈ NZ, c a := Finset.sum_le_sum fun a ha => by
            have hne : c a ≠ 0 := (Finset.mem_filter.mp ha).2; omega
        _ ≤ ∑ a : Fin A, c a := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = m := hsum_c
    have hpart : Z.card + NZ.card = A := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      have hun : Z ∪ NZ = Finset.univ := by
        ext a; simp only [Z, NZ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, em]
      rw [hun, Finset.card_univ, Fintype.card_fin]
    omega
  have heps_nn : 0 ≤ eps := div_nonneg hspec.1.le (by positivity)
  have heps_le1 : eps ≤ 1 := by
    dsimp only [eps]; rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith [hspec.2.1]
  have hbern : (3 / 4 : ℝ) ≤ (1 - eps) ^ m := by
    have hm_le : (m : ℝ) ≤ (A : ℝ) / 2 := by
      have : 2 * m ≤ A := Nat.mul_div_le A 2
      have h' : 2 * (m : ℝ) ≤ (A : ℝ) := by exact_mod_cast this
      linarith
    have hme : (m : ℝ) * eps ≤ 1 / 4 := by
      dsimp only [eps]
      calc (m : ℝ) * (p / (2 * (A : ℝ))) ≤ ((A : ℝ) / 2) * (p / (2 * (A : ℝ))) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = p / 4 := by field_simp [hAposR.ne']; ring
        _ ≤ 1 / 4 := by linarith [hspec.2.1]
    linarith [bernoulli_one_sub_pow heps_nn heps_le1 m]
  have hsurv_avg : (3 / 8 : ℝ) ≤ ((A : ℝ)⁻¹) * ∑ a : Fin A, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a) := by
    have h1 : (A : ℝ) / 2 ≤ (Z.card : ℝ) := by
      have : A ≤ 2 * (A - m) := by omega
      have h' : (A : ℝ) ≤ 2 * ((A - m : ℕ) : ℝ) := by exact_mod_cast this
      have hZ' : ((A - m : ℕ) : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hZ_card
      linarith
    have hsum_Z : (Z.card : ℝ) * (3 / 4 : ℝ) ≤
        ∑ a : Fin A, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a) := by
      calc (Z.card : ℝ) * (3 / 4 : ℝ)
          = ∑ _a ∈ Z, (3 / 4 : ℝ) := by simp
        _ ≤ ∑ a ∈ Z, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hc0 : c a = 0 := (Finset.mem_filter.mp ha).2
            simpa [hc0] using hbern
        _ ≤ ∑ a : Fin A, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
              (fun a _ _ => mul_nonneg (pow_nonneg (by linarith [hspec.2.1]) _)
                (pow_nonneg (by linarith) _))
    rw [le_inv_mul_iff₀ hAposR]
    linarith
  calc 1 + (3 / 8 : ℝ) * (m : ℝ) - 1 / p
      ≤ 1 + (m : ℝ) * (((A : ℝ)⁻¹) * ∑ a : Fin A, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a)) - 1 / p := by
        have : (3 / 8 : ℝ) * (m : ℝ) ≤ (m : ℝ) * (((A : ℝ)⁻¹) * ∑ a : Fin A, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a)) := by
          rw [mul_comm (3 / 8 : ℝ) (m : ℝ)]
          exact mul_le_mul_of_nonneg_left hsurv_avg (Nat.cast_nonneg m)
        linarith
    _ = ((A : ℝ)⁻¹) * ∑ a : Fin A, (1 + (m : ℝ) * ((1 - p) ^ (c a) * (1 - eps) ^ (m - c a)) - 1 / p) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hAposR.ne']
    _ ≤ ((A : ℝ)⁻¹) * ∑ a : Fin A, expRegretDet (singleStateMDP A hA Rstar hR a) dalg 1 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (singleState_det_reg1_ge hA hR dalg a m).2)
          (inv_nonneg.mpr hAposR.le)

lemma singleState_case2_avg {A : ℕ} (hA : 2 ≤ A) {Rstar : ℝ} (hR : 1 ≤ Rstar)
    (hR6 : Real.sqrt 6 ≤ Rstar) (dalg : DetLearner 1 A) :
    let p := geomParam Rstar
    let m : ℕ := Nat.floor ((A : ℝ) / (2 * p))
    (3 / (4 * Real.exp 1)) * ((m : ℝ) + 1) - 1 / p ≤
      ((A : ℝ)⁻¹) * ∑ a_star : Fin A, expRegretDet (singleStateMDP A hA Rstar hR a_star) dalg 1 := by
  intro p m
  have hApos : 0 < A := by omega
  have hAposR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
  have hspec := geomParam_spec hR
  have hp_half : p ≤ 1 / 2 := geomParam_le_half hR6
  let eps := p / (2 * (A : ℝ))
  have hm_le : (m : ℝ) ≤ (A : ℝ) / (2 * p) :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg A) (by linarith [hspec.1]))
  let c : Fin A → ℕ := fun a => ((Finset.range m).filter (fun t => openLoopAct dalg t = a)).card
  have hsum_c : ∑ a : Fin A, c a = m := by
    simp only [c]
    rw [← Finset.card_eq_sum_card_fiberwise (f := openLoopAct dalg) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.card_range]
  have h1p_pos : 0 < 1 - p := by linarith
  have heps_nn : 0 ≤ eps := div_nonneg hspec.1.le (by positivity)
  have heps_le : eps ≤ p / 4 := by
    dsimp only [eps]
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    exact div_le_div_of_nonneg_left hspec.1.le (by norm_num) (by linarith)
  have h1e_pos : 0 < 1 - eps := by linarith
  let ratio := (1 - p) / (1 - eps)
  have hratio_pos : 0 < ratio := div_pos h1p_pos h1e_pos
  have hjensen : ratio ^ ((m : ℝ) / (A : ℝ)) ≤
      ((A : ℝ)⁻¹) * ∑ a : Fin A, ratio ^ (c a) := by
    have hconv := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin A => (A : ℝ)⁻¹)
      (p := fun a : Fin A => (c a : ℝ) * Real.log ratio)
      (fun _ _ => inv_nonneg.mpr hAposR.le)
      (by simp [hAposR.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    have hlhs : Real.exp (∑ a : Fin A, (A : ℝ)⁻¹ * ((c a : ℝ) * Real.log ratio)) =
        ratio ^ ((m : ℝ) / (A : ℝ)) := by
      rw [Real.rpow_def_of_pos hratio_pos]
      congr 1
      have hsumR : ∑ a : Fin A, (c a : ℝ) = (m : ℝ) := by exact_mod_cast hsum_c
      calc ∑ a : Fin A, (A : ℝ)⁻¹ * ((c a : ℝ) * Real.log ratio)
          = (A : ℝ)⁻¹ * Real.log ratio * ∑ a : Fin A, (c a : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = Real.log ratio * ((m : ℝ) / (A : ℝ)) := by rw [hsumR]; ring
    have hrhs : ∑ a : Fin A, (A : ℝ)⁻¹ * Real.exp ((c a : ℝ) * Real.log ratio) =
        ((A : ℝ)⁻¹) * ∑ a : Fin A, ratio ^ (c a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [mul_comm, ← Real.rpow_def_of_pos hratio_pos, Real.rpow_natCast]
    rw [hlhs, hrhs] at hconv
    exact hconv
  have hrew_prod : ∀ a : Fin A, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a) =
      (1 - eps) ^ m * ratio ^ (c a) := by
    intro a
    have hc_le : c a ≤ m := by
      calc c a ≤ (Finset.range m).card := Finset.card_filter_le _ _
        _ = m := Finset.card_range m
    dsimp only [ratio]
    rw [div_pow]
    have hpow : (1 - eps) ^ m = (1 - eps) ^ (c a) * (1 - eps) ^ (m - c a) := by
      rw [← pow_add, Nat.add_sub_of_le hc_le]
    rw [hpow]
    field_simp [(pow_pos h1e_pos (c a)).ne']
  have hsurv_avg : 3 / (4 * Real.exp 1) ≤
      ((A : ℝ)⁻¹) * ∑ a : Fin A, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a) := by
    simp_rw [hrew_prod, ← Finset.mul_sum]
    have hstep1 : (1 - eps) ^ m * ratio ^ ((m : ℝ) / (A : ℝ)) ≤
        ((A : ℝ)⁻¹) * ((1 - eps) ^ m * ∑ a : Fin A, ratio ^ (c a)) := by
      have := mul_le_mul_of_nonneg_left hjensen (pow_nonneg h1e_pos.le m)
      linarith
    have hpow_split : (1 - eps) ^ m * ratio ^ ((m : ℝ) / (A : ℝ)) =
        (1 - p) ^ ((m : ℝ) / (A : ℝ)) * (1 - eps) ^ ((m : ℝ) * (1 - (A : ℝ)⁻¹)) := by
      dsimp only [ratio]
      rw [Real.div_rpow h1p_pos.le h1e_pos.le, ← Real.rpow_natCast (1 - eps) m]
      have hsub : (m : ℝ) * (1 - (A : ℝ)⁻¹) = (m : ℝ) - (m : ℝ) / (A : ℝ) := by ring
      rw [hsub, Real.rpow_sub h1e_pos]
      ring
    have h1p_bound : Real.exp (-1) ≤ (1 - p) ^ ((m : ℝ) / (A : ℝ)) := by
      have h1 := one_sub_ge_exp_neg_two hspec.1.le hp_half
      have hma : (m : ℝ) / (A : ℝ) ≤ 1 / (2 * p) := by
        rw [div_le_iff₀ hAposR]
        calc (m : ℝ) ≤ (A : ℝ) / (2 * p) := hm_le
          _ = 1 / (2 * p) * (A : ℝ) := by ring
      have hp0 : p ≠ 0 := hspec.1.ne'
      calc Real.exp (-1) = Real.exp (-(2 * p) * (1 / (2 * p))) := by
            congr 1; field_simp [hp0]
        _ ≤ Real.exp (-(2 * p) * ((m : ℝ) / (A : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have : 0 ≤ 2 * p := by linarith [hspec.1]
            nlinarith
        _ = (Real.exp (-(2 * p))) ^ ((m : ℝ) / (A : ℝ)) := by
            rw [Real.exp_mul]
        _ ≤ (1 - p) ^ ((m : ℝ) / (A : ℝ)) :=
            Real.rpow_le_rpow (Real.exp_pos _).le h1 (by positivity)
    have h1e_bound : (3 / 4 : ℝ) ≤ (1 - eps) ^ ((m : ℝ) * (1 - (A : ℝ)⁻¹)) := by
      have hle_m : (m : ℝ) * (1 - (A : ℝ)⁻¹) ≤ (m : ℝ) := by
        have : (A : ℝ)⁻¹ ≥ 0 := inv_nonneg.mpr hAposR.le
        nlinarith
      have h1e_le1 : 1 - eps ≤ 1 := by linarith
      have hge_pow : (1 - eps) ^ m ≤ (1 - eps) ^ ((m : ℝ) * (1 - (A : ℝ)⁻¹)) := by
        rw [← Real.rpow_natCast (1 - eps) m]
        exact Real.rpow_le_rpow_of_exponent_ge h1e_pos h1e_le1 hle_m
      have hp0 : p ≠ 0 := hspec.1.ne'
      have hme : (m : ℝ) * eps ≤ 1 / 4 := by
        dsimp only [eps]
        calc (m : ℝ) * (p / (2 * (A : ℝ))) ≤ ((A : ℝ) / (2 * p)) * (p / (2 * (A : ℝ))) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = 1 / 4 := by field_simp [hAposR.ne', hp0]; ring
      have hbern := bernoulli_one_sub_pow heps_nn (by linarith) m
      linarith
    have hprod : 3 / (4 * Real.exp 1) ≤ (1 - eps) ^ m * ratio ^ ((m : ℝ) / (A : ℝ)) := by
      rw [hpow_split]
      calc 3 / (4 * Real.exp 1) = Real.exp (-1) * (3 / 4) := by
            rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
        _ ≤ (1 - p) ^ ((m : ℝ) / (A : ℝ)) * (1 - eps) ^ ((m : ℝ) * (1 - (A : ℝ)⁻¹)) :=
            mul_le_mul h1p_bound h1e_bound (by norm_num) (Real.rpow_nonneg h1p_pos.le _)
    linarith
  calc (3 / (4 * Real.exp 1)) * ((m : ℝ) + 1) - 1 / p
      ≤ ((m : ℝ) + 1) * (((A : ℝ)⁻¹) * ∑ a : Fin A, (1 - p) ^ (c a) * (1 - eps) ^ (m - c a)) - 1 / p := by
        have := mul_le_mul_of_nonneg_left hsurv_avg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
        linarith
    _ = ((A : ℝ)⁻¹) * ∑ a : Fin A, (((m : ℝ) + 1) * ((1 - p) ^ (c a) * (1 - eps) ^ (m - c a)) - 1 / p) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hAposR.ne']
    _ ≤ ((A : ℝ)⁻¹) * ∑ a : Fin A, expRegretDet (singleStateMDP A hA Rstar hR a) dalg 1 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (singleState_det_reg1_ge hA hR dalg a m).1)
          (inv_nonneg.mpr hAposR.le)

-- Theorem 1A main statement (arbitrary randomized learner)

theorem theorem_1A.{u} (A : ℕ) (hA : 2 ≤ A) (Rstar : ℝ) (hR : 1 ≤ Rstar)
    (K : ℕ) (hK : 1 ≤ K) (alg : RandLearner.{u} 1 A) :
    (∀ a_star : Fin A,
      let M := singleStateMDP A hA Rstar hR a_star
      let π_star : StatDetPolicy 1 A := fun _ => a_star
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧ M.Rstar π_star = Rstar ∧
      M.Tmax ≤ 2 * (A : ℝ) * Rstar ∧ M.Rmax ≤ 2 * Real.sqrt 2 * (A : ℝ) * Rstar) ∧
    (Rstar = 1 → ∃ a_star : Fin A,
      (3 / 8 : ℝ) * ((A / 2 : ℕ) : ℝ) ≤
        expRegret (singleStateMDP A hA Rstar hR a_star) alg K) ∧
    (1 < Rstar → Rstar < Real.sqrt 6 → ∃ a_star : Fin A,
      (3 / 8 : ℝ) * ((A / 2 : ℕ) : ℝ) - 1 ≤
        expRegret (singleStateMDP A hA Rstar hR a_star) alg K) ∧
    (Real.sqrt 6 ≤ Rstar → 8 ≤ A → ∃ a_star : Fin A,
      let p := geomParam Rstar
      (3 / (4 * Real.exp 1)) * ((Nat.floor ((A : ℝ) / (2 * p)) : ℝ) + 1) - 1 / p ≤
        expRegret (singleStateMDP A hA Rstar hR a_star) alg K ∧
      (3 * (A : ℝ) / (8 * Real.exp 1) - 1) * (Rstar / Real.sqrt 2) ≤
        (3 / (4 * Real.exp 1)) * ((Nat.floor ((A : ℝ) / (2 * p)) : ℝ) + 1) - 1 / p) := by
  have hApos : 0 < A := by omega
  have hAposR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
  have hspec := geomParam_spec hR
  let p := geomParam Rstar
  have hprops := fun a_star => singleStateMDP_properties A hA Rstar hR a_star
  have hlift : ∀ B : ℝ,
      (∀ dalg : DetLearner 1 A,
        B ≤ ((A : ℝ)⁻¹) * ∑ a_star : Fin A, expRegretDet (singleStateMDP A hA Rstar hR a_star) dalg 1) →
      ∃ a_star : Fin A, B ≤ expRegret (singleStateMDP A hA Rstar hR a_star) alg K := by
    intro B havg
    have hint_a : ∀ a_star : Fin A,
        Integrable (fun ω₀ => expRegretDet (singleStateMDP A hA Rstar hR a_star) (alg.act ω₀) 1) alg.ν₀ :=
      fun a_star => ((singleStateMDP A hA Rstar hR a_star).integrable_rand_multiRegret
        (hprops a_star).1.1 hApos alg 1).integral_prod_left
    have hsum_ge : (A : ℝ) * B ≤ ∑ a_star : Fin A, expRegret (singleStateMDP A hA Rstar hR a_star) alg 1 := by
      have h1 : B ≤ ∫ ω₀, (((A : ℝ)⁻¹) * ∑ a_star : Fin A,
          expRegretDet (singleStateMDP A hA Rstar hR a_star) (alg.act ω₀) 1) ∂alg.ν₀ := by
        calc B = ∫ _ω₀, B ∂alg.ν₀ := by simp
          _ ≤ ∫ ω₀, (((A : ℝ)⁻¹) * ∑ a_star : Fin A,
                expRegretDet (singleStateMDP A hA Rstar hR a_star) (alg.act ω₀) 1) ∂alg.ν₀ :=
              integral_mono (integrable_const B) ((integrable_finset_sum _ fun a _ => hint_a a).const_mul _)
                (fun ω₀ => havg (alg.act ω₀))
      rw [integral_const_mul, integral_finset_sum _ fun a _ => hint_a a] at h1
      have heq_sum : ∑ a_star : Fin A, ∫ ω₀, expRegretDet (singleStateMDP A hA Rstar hR a_star) (alg.act ω₀) 1 ∂alg.ν₀ =
          ∑ a_star : Fin A, expRegret (singleStateMDP A hA Rstar hR a_star) alg 1 :=
        Finset.sum_congr rfl fun a _ => ((singleStateMDP A hA Rstar hR a).expRegret_eq_integral_det
          (hprops a).1.1 hApos alg 1).symm
      rw [heq_sum] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hAposR.le
      rw [← mul_assoc, mul_inv_cancel₀ hAposR.ne', one_mul] at hmul
      exact hmul
    by_contra hall
    push_neg at hall
    have hlt : ∑ a_star : Fin A, expRegret (singleStateMDP A hA Rstar hR a_star) alg 1 < (A : ℝ) * B := by
      calc ∑ a_star : Fin A, expRegret (singleStateMDP A hA Rstar hR a_star) alg 1
          ≤ ∑ a_star : Fin A, expRegret (singleStateMDP A hA Rstar hR a_star) alg K :=
            Finset.sum_le_sum fun a _ => (singleStateMDP A hA Rstar hR a).expRegret_mono_K
              (hprops a).1.1 hApos alg le_rfl hK
        _ < ∑ _a_star : Fin A, B :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hApos⟩, Finset.mem_univ _⟩ (fun a _ => hall a)
        _ = (A : ℝ) * B := by simp
    linarith
  refine ⟨fun a_star => ?_, fun hR1 => ?_, fun _hRgt hRlt => ?_, fun hR6 hA8 => ?_⟩
  · have h := hprops a_star
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · refine hlift _ fun dalg => ?_
    have hp1 : p = 1 := by dsimp only [p]; rw [hR1, geomParam_one]
    have h1 := singleState_case1_avg hA hR dalg
    change 1 + (3 / 8 : ℝ) * ((A / 2 : ℕ) : ℝ) - 1 / p ≤ _ at h1
    rw [hp1] at h1
    linarith
  · refine hlift _ fun dalg => ?_
    have hp_gt : 1 / 2 < p := by
      have hq : Rstar ^ 2 * p ^ 2 + p = 2 := by
        have := hspec.2.2.1; rw [div_eq_iff (pow_ne_zero 2 hspec.1.ne')] at this; linarith
      have hRsq : Rstar ^ 2 < 6 := by
        have : Rstar ^ 2 < (Real.sqrt 6) ^ 2 := by nlinarith [Real.sqrt_nonneg 6]
        rwa [Real.sq_sqrt (by norm_num)] at this
      by_contra hle; push_neg at hle
      have hp2 : p ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hspec.1]
      have hmul : Rstar ^ 2 * p ^ 2 < 6 * (1 / 2 : ℝ) ^ 2 := by
        calc Rstar ^ 2 * p ^ 2 ≤ Rstar ^ 2 * (1 / 2 : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hp2 (by positivity)
          _ < 6 * (1 / 2 : ℝ) ^ 2 := by nlinarith
      linarith
    have hinv_lt2 : 1 / p < 2 := by rw [div_lt_iff₀ hspec.1]; linarith
    have h1 := singleState_case1_avg hA hR dalg
    change 1 + (3 / 8 : ℝ) * ((A / 2 : ℕ) : ℝ) - 1 / p ≤ _ at h1
    linarith
  · let m : ℕ := Nat.floor ((A : ℝ) / (2 * p))
    have hm_gt : (A : ℝ) / (2 * p) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hA8R : (8 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA8
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hcoeff_pos : 0 < 3 * (A : ℝ) / (8 * Real.exp 1) - 1 := by
      rw [sub_pos, lt_div_iff₀ (by positivity)]
      linarith [exp_one_lt_three]
    have hpinv_ge : Rstar / Real.sqrt 2 ≤ 1 / p := by
      have hhigh := hspec.2.2.2.2
      have hRpos : 0 < Rstar := by linarith
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_div_iff₀ hsq2 hspec.1]
      have h1 : Rstar * p ≤ Real.sqrt 2 := by
        have := mul_le_mul_of_nonneg_left hhigh hRpos.le
        rw [← mul_assoc, mul_comm Rstar (Real.sqrt 2), mul_assoc,
          mul_inv_cancel₀ hRpos.ne', mul_one] at this
        exact this
      linarith
    have hchain : (3 * (A : ℝ) / (8 * Real.exp 1) - 1) * (Rstar / Real.sqrt 2) ≤
        (3 / (4 * Real.exp 1)) * ((m : ℝ) + 1) - 1 / p := by
      calc (3 * (A : ℝ) / (8 * Real.exp 1) - 1) * (Rstar / Real.sqrt 2)
          ≤ (3 * (A : ℝ) / (8 * Real.exp 1) - 1) * (1 / p) :=
            mul_le_mul_of_nonneg_left hpinv_ge hcoeff_pos.le
        _ = (3 / (4 * Real.exp 1)) * ((A : ℝ) / (2 * p)) - 1 / p := by
            field_simp [hexp_pos.ne', hspec.1.ne']; ring
        _ ≤ (3 / (4 * Real.exp 1)) * ((m : ℝ) + 1) - 1 / p := by
            have hc : (0 : ℝ) ≤ 3 / (4 * Real.exp 1) := div_nonneg (by norm_num) (mul_pos (by norm_num) hexp_pos).le
            have := mul_le_mul_of_nonneg_left hm_gt.le hc
            linarith
    obtain ⟨a_star, ha_star⟩ := hlift _ (singleState_case2_avg hA hR hR6)
    exact ⟨a_star, ha_star, hchain⟩

-- Section 11: Theorem 1B (Signed-Reward Alternating Lock Chain, Omega(SA) at Rstar = 1)

def lockL (S : ℕ) : ℕ := (S - 1) / 2

def lockM (S A : ℕ) : ℕ := lockL S * A + 2 * lockL S + 1

def lockStateU (S : ℕ) (hS : 3 ≤ S) (i : Fin (lockL S)) : Fin S :=
  ⟨2 * i.1 + 1, by have := i.2; unfold lockL at this; omega⟩

def lockStateV (S : ℕ) (hS : 3 ≤ S) (i : Fin (lockL S)) : Fin S :=
  ⟨2 * i.1 + 2, by have := i.2; unfold lockL at this; omega⟩

def lockReward (S A : ℕ) (s : Fin S) (_a : Fin A) : ℝ :=
  if s.1 = 0 then 1
  else if s.1 ≤ 2 * lockL S then
    if s.1 % 2 = 1 then -1 else 1
  else 0

noncomputable def lockMDP (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (_hA : 2 ≤ A)
    (a_star : Fin (lockL S) → Fin A) : SignedSSP S A where
  s₀ := ⟨0, by omega⟩
  r := lockReward S A
  r_bound := fun s a => by unfold lockReward; split_ifs <;> norm_num
  P := fun s a y =>
    let L := lockL S
    let eps : ℝ := 1 / (4 * (lockM S A : ℝ))
    if h0 : s.1 = 0 then
      if y = .state ⟨1, by omega⟩ then 1 else 0
    else if hle : s.1 ≤ 2 * L then
      if hodd : s.1 % 2 = 1 then
        let i : Fin L := ⟨(s.1 - 1) / 2, by omega⟩
        if a = a_star i then
          if y = .state ⟨s.1 + 1, by unfold L lockL at hle; omega⟩ then 1 else 0
        else
          if y = .state s then 1 - eps
          else if y = .goal then eps
          else 0
      else
        if hlast : s.1 = 2 * L then
          if y = .goal then 1 else 0
        else
          if y = .state ⟨s.1 + 1, by have : 2 * L < S := (by unfold L lockL; omega); omega⟩ then 1 else 0
    else
      if y = .goal then 1 else 0
  P_nonneg := fun s a y => by
    have hL1 : 1 ≤ lockL S := by unfold lockL; omega
    have hm1 : 1 ≤ lockM S A := by unfold lockM; have := Nat.zero_le (lockL S * A); omega
    have heps0 : 0 ≤ 1 / (4 * (lockM S A : ℝ)) := by positivity
    have heps1 : 1 / (4 * (lockM S A : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (lockM S A : ℝ) := by exact_mod_cast hm1
      linarith
    dsimp only
    split_ifs <;> linarith
  P_sum := fun s a => by
    have hL1 : 1 ≤ lockL S := by unfold lockL; omega
    have hsum_single : ∀ x : AugState S, (∑ y : AugState S, if y = x then (1 : ℝ) else 0) = 1 := by
      intro x; rw [Finset.sum_ite_eq']; simp
    dsimp only
    split_ifs with h0 hle hodd ha hlast
    · exact hsum_single _
    · exact hsum_single _
    · rw [AugState.sum_eq]
      have hne : (AugState.goal : AugState S) ≠ AugState.state s := by simp
      simp only [hne, ↓reduceIte]
      have hsum_s : (∑ s' : Fin S, if AugState.state s' = AugState.state s then
          1 - 1 / (4 * (lockM S A : ℝ)) else if (AugState.state s' : AugState S) = .goal then
          1 / (4 * (lockM S A : ℝ)) else 0) = 1 - 1 / (4 * (lockM S A : ℝ)) := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'
          have hne1 : AugState.state s' ≠ AugState.state s := fun h => hs' (by cases h; rfl)
          have hne2 : (AugState.state s' : AugState S) ≠ .goal := by simp
          simp [hne1, hne2]
        · intro h; exact (h (Finset.mem_univ s)).elim
      rw [hsum_s]; ring
    · exact hsum_single _
    · exact hsum_single _
    · exact hsum_single _

def lockIsWrong (S : ℕ) {A : ℕ} (a_star : Fin (lockL S) → Fin A) (s : Fin S) (a : Fin A) : Prop :=
  ∃ (h1 : 0 < s.1) (h2 : s.1 ≤ 2 * lockL S) (h3 : s.1 % 2 = 1),
    a ≠ a_star ⟨(s.1 - 1) / 2, by omega⟩

instance (S A : ℕ) (a_star : Fin (lockL S) → Fin A) (s : Fin S) (a : Fin A) :
    Decidable (lockIsWrong S a_star s a) := by
  unfold lockIsWrong
  by_cases h1 : 0 < s.1
  · by_cases h2 : s.1 ≤ 2 * lockL S
    · by_cases h3 : s.1 % 2 = 1
      · by_cases ha : a ≠ a_star ⟨(s.1 - 1) / 2, by omega⟩
        · exact isTrue ⟨h1, h2, h3, ha⟩
        · exact isFalse (by rintro ⟨_, _, _, h⟩; exact ha h)
      · exact isFalse (by rintro ⟨_, _, h, _⟩; exact h3 h)
    · exact isFalse (by rintro ⟨_, h, _, _⟩; exact h2 h)
  · exact isFalse (by rintro ⟨h, _, _, _⟩; exact h1 h)

def lockVopt (S : ℕ) (s : Fin S) : ℝ :=
  if s.1 = 0 then 1
  else if s.1 ≤ 2 * lockL S then
    if s.1 % 2 = 1 then 0 else 1
  else 0

def lockOptPol (S : ℕ) (A : ℕ) (hA : 2 ≤ A) (a_star : Fin (lockL S) → Fin A) :
    StatDetPolicy S A := fun s =>
  if h : 0 < s.1 ∧ s.1 ≤ 2 * lockL S ∧ s.1 % 2 = 1 then
    a_star ⟨(s.1 - 1) / 2, by omega⟩
  else ⟨0, by omega⟩

-- Expected hitting time upper bound potential for lockMDP

noncomputable def lockHitPot (S A : ℕ) (s : Fin S) : ℝ :=
  let L := lockL S
  let invEps : ℝ := 4 * (lockM S A : ℝ)
  if s.1 = 0 then 1 + (L : ℝ) * (invEps + 2)
  else if s.1 ≤ 2 * L then
    if s.1 % 2 = 1 then ((L - (s.1 - 1) / 2 : ℕ) : ℝ) * (invEps + 2)
    else 1 + ((L - s.1 / 2 : ℕ) : ℝ) * (invEps + 2)
  else 1

lemma lockHitPot_superharmonic (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (hA : 2 ≤ A)
    (a_star : Fin (lockL S) → Fin A) :
    let M := lockMDP S hS A hA a_star
    let L := lockL S
    (∀ s : Fin S, 0 ≤ lockHitPot S A s) ∧
    (∀ s : Fin S, lockHitPot S A s ≤ 4 * (L : ℝ) * (lockM S A : ℝ) + 2 * (L : ℝ) + 1) ∧
    (∀ (s : Fin S) (a : Fin A),
      1 + dot (M.P s a) (AugState.extZero (lockHitPot S A)) ≤ lockHitPot S A s) := by
  intro M L
  have hL1 : 1 ≤ lockL S := by unfold lockL; omega
  have hm1 : 1 ≤ lockM S A := by unfold lockM; have := Nat.zero_le (lockL S * A); omega
  let invEps : ℝ := 4 * (lockM S A : ℝ)
  have hinv_pos : 0 < invEps := by dsimp only [invEps]; positivity
  have hpot_nn : ∀ s : Fin S, 0 ≤ lockHitPot S A s := by
    intro s; unfold lockHitPot; dsimp only; split_ifs <;> positivity
  have hpot_le_top : ∀ s : Fin S, lockHitPot S A s ≤ 4 * (L : ℝ) * (lockM S A : ℝ) + 2 * (L : ℝ) + 1 := by
    intro s
    unfold lockHitPot
    dsimp only
    have htop_eq : 1 + (L : ℝ) * (invEps + 2) = 4 * (L : ℝ) * (lockM S A : ℝ) + 2 * (L : ℝ) + 1 := by
      dsimp only [invEps]; ring
    by_cases h0 : s.1 = 0
    · simp only [h0, ↓reduceIte]; linarith
    · simp only [h0, ↓reduceIte]
      by_cases hle : s.1 ≤ 2 * lockL S
      · simp only [hle, ↓reduceIte]
        by_cases hodd : s.1 % 2 = 1
        · simp only [hodd, ↓reduceIte]
          have hsub : ((lockL S - (s.1 - 1) / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
            dsimp only [L]; exact_mod_cast Nat.sub_le (lockL S) _
          have h1 : 0 ≤ (4 * (lockM S A : ℝ) + 2) := by positivity
          nlinarith
        · simp only [hodd, ↓reduceIte]
          have hsub : ((lockL S - s.1 / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
            dsimp only [L]; exact_mod_cast Nat.sub_le (lockL S) _
          have h1 : 0 ≤ (4 * (lockM S A : ℝ) + 2) := by positivity
          nlinarith
      · simp only [hle, ↓reduceIte]
        have hL1R : (1 : ℝ) ≤ (L : ℝ) := by dsimp only [L]; exact_mod_cast hL1
        nlinarith
  have hpot_super : ∀ (s : Fin S) (a : Fin A),
      1 + dot (M.P s a) (AugState.extZero (lockHitPot S A)) ≤ lockHitPot S A s := by
    intro s a
    have hdot_single : ∀ s' : Fin S,
        dot (fun y : AugState S => if y = .state s' then (1 : ℝ) else 0)
          (AugState.extZero (lockHitPot S A)) = lockHitPot S A s' := by
      intro s'
      unfold dot
      rw [Finset.sum_eq_single (.state s')]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdot_goal : dot (fun y : AugState S => if y = .goal then (1 : ℝ) else 0)
        (AugState.extZero (lockHitPot S A)) = 0 := by
      unfold dot
      refine Finset.sum_eq_zero fun y _ => ?_
      cases y <;> simp
    change 1 + dot _ (AugState.extZero (lockHitPot S A)) ≤ _
    dsimp only [M, lockMDP]
    split_ifs with h0 hle hodd ha hlast
    · rw [hdot_single]
      unfold lockHitPot
      have h1le : 1 ≤ 2 * lockL S := by omega
      simp [h0, h1le]
    · rw [hdot_single]
      unfold lockHitPot
      have hnot0 : s.1 + 1 ≠ 0 := by omega
      have hle1 : s.1 + 1 ≤ 2 * lockL S := by omega
      have heven : (s.1 + 1) % 2 ≠ 1 := by omega
      simp only [h0, ↓reduceIte, hle, hodd, hnot0, hle1, heven]
      have hnat : ((lockL S - (s.1 - 1) / 2 : ℕ) : ℝ) =
          1 + ((lockL S - (s.1 + 1) / 2 : ℕ) : ℝ) := by
        have : lockL S - (s.1 - 1) / 2 = 1 + (lockL S - (s.1 + 1) / 2) := by omega
        exact_mod_cast this
      rw [hnat]; linarith
    · have hdot_loop : dot (fun y : AugState S =>
          if y = .state s then 1 - 1 / (4 * (lockM S A : ℝ))
          else if y = .goal then 1 / (4 * (lockM S A : ℝ)) else 0)
          (AugState.extZero (lockHitPot S A)) =
          (1 - 1 / (4 * (lockM S A : ℝ))) * lockHitPot S A s := by
        unfold dot
        rw [Finset.sum_eq_single (.state s)]
        · simp
        · intro y _ hy
          cases y with
          | goal => simp
          | state s' =>
            have : AugState.state s' ≠ AugState.state s := hy
            simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hdot_loop]
      have hge_inv : invEps ≤ lockHitPot S A s := by
        unfold lockHitPot
        simp only [h0, ↓reduceIte, hle, hodd]
        have h1le : 1 ≤ lockL S - (s.1 - 1) / 2 := by omega
        have h1R : (1 : ℝ) ≤ ((lockL S - (s.1 - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1le
        dsimp only [invEps] at hinv_pos ⊢
        nlinarith
      have heps_mul : 1 ≤ (1 / invEps) * lockHitPot S A s := by
        rw [one_div_mul_eq_div, one_le_div hinv_pos]; exact hge_inv
      dsimp only [invEps] at heps_mul
      linarith
    · rw [hdot_goal]
      unfold lockHitPot
      have hdiv : s.1 / 2 = lockL S := by omega
      simp [h0, hle, hodd, hdiv]
    · rw [hdot_single]
      unfold lockHitPot
      have hle1 : s.1 + 1 ≤ 2 * lockL S := by omega
      have hodd1 : (s.1 + 1) % 2 = 1 := by omega
      simp [h0, hle, hodd, hle1, hodd1]
    · rw [hdot_goal]
      unfold lockHitPot
      simp [h0, hle]
  exact ⟨hpot_nn, hpot_le_top, hpot_super⟩

lemma lockMDP_expTau_le_hitPot (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (hA : 2 ≤ A)
    (a_star : Fin (lockL S) → Fin A) :
    let M := lockMDP S hS A hA a_star
    (∀ (π : DetPolicy S A) (s₁ : Fin S), epExpTau M π s₁ ≤ ENNReal.ofReal (lockHitPot S A s₁)) ∧
    M.AllReach ∧
    M.Tmax ≤ 4 * (lockL S : ℝ) * (lockM S A : ℝ) + 2 * (lockL S : ℝ) + 1 := by
  intro M
  have hApos : 0 < A := by omega
  let L := lockL S
  rcases lockHitPot_superharmonic S hS A hA a_star with ⟨hpot_nn, hpot_le_top, hpot_super⟩
  have hexp_le_pot : ∀ (π : DetPolicy S A) (s₁ : Fin S),
      epExpTau M π s₁ ≤ ENNReal.ofReal (lockHitPot S A s₁) := by
    intro π s₁
    have htrunc : ∀ N : ℕ,
        ∑ t ∈ Finset.range N, (M.epEnvMeasure {ω | epState π s₁ ω t ≠ .goal}).toReal +
          ∫ ω, AugState.extZero (lockHitPot S A) (epState π s₁ ω N) ∂M.epEnvMeasure ≤
          lockHitPot S A s₁ := by
      intro N
      induction N with
      | zero => simp [epState_zero]
      | succ N ih =>
        have hstep : (M.epEnvMeasure {ω | epState π s₁ ω N ≠ .goal}).toReal +
            ∫ ω, AugState.extZero (lockHitPot S A) (epState π s₁ ω (N + 1)) ∂M.epEnvMeasure ≤
            ∫ ω, AugState.extZero (lockHitPot S A) (epState π s₁ ω N) ∂M.epEnvMeasure := by
          let g : (Fin N → SignedSSP.StepTable S A) → (Fin 1 → SignedSSP.StepTable S A) → ℝ := fun w x =>
            match (epTracePrefix π s₁ N w).1 with
            | .goal => 0
            | .state s => 1 + AugState.extZero (lockHitPot S A) (x 0 (s, π N (epTracePrefix π s₁ N w).2 s))
          have hm_g : Measurable (fun p : (Fin N → SignedSSP.StepTable S A) × SignedSSP.EpEnv S A =>
              g p.1 (prefixEnv 1 p.2)) :=
            (Measurable.of_discrete (f := Function.uncurry g)).comp
              (measurable_fst.prodMk ((measurePreserving_prefixEnv M.stepMeasure 1).measurable.comp measurable_snd))
          have hb_g : Integrable (fun p : (Fin N → SignedSSP.StepTable S A) × SignedSSP.EpEnv S A =>
              g p.1 (prefixEnv 1 p.2))
              ((Measure.pi (fun _ : Fin N => M.stepMeasure)).prod (infMeasure M.stepMeasure)) := by
            let B := 1 + (4 * (L : ℝ) * (lockM S A : ℝ) + 2 * (L : ℝ) + 1)
            refine Integrable.of_bound hm_g.aestronglyMeasurable B (ae_of_all _ fun ⟨w, ω'⟩ => ?_)
            rw [Real.norm_eq_abs]; dsimp only [g]
            cases (epTracePrefix π s₁ N w).1 with
            | goal => rw [abs_zero]; positivity
            | state s =>
              have hnn : 0 ≤ AugState.extZero (lockHitPot S A)
                  (prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s)) := by
                cases prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s) with
                | goal => exact le_refl 0
                | state s' => exact hpot_nn s'
              rw [abs_of_nonneg (by linarith)]
              have hle' : AugState.extZero (lockHitPot S A)
                  (prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s)) ≤
                  4 * (L : ℝ) * (lockM S A : ℝ) + 2 * (L : ℝ) + 1 := by
                cases prefixEnv 1 ω' 0 (s, π N (epTracePrefix π s₁ N w).2 s) with
                | goal => positivity
                | state s' => exact hpot_le_top s'
              linarith
          have hcongr : ∀ ω : SignedSSP.EpEnv S A,
              Set.indicator {ω' | epState π s₁ ω' N ≠ .goal} (fun _ => (1 : ℝ)) ω +
                AugState.extZero (lockHitPot S A) (epState π s₁ ω (N + 1)) =
              g (prefixEnv N ω) (prefixEnv 1 (shiftEnv N ω)) := by
            intro ω
            have hsucc : epState π s₁ ω (N + 1) =
                match (epTrace π s₁ ω N).1 with
                | .goal => .goal
                | .state s => ω N (s, π N (epTrace π s₁ ω N).2 s) := by
              unfold epState; rw [epTrace_succ]; cases (epTrace π s₁ ω N).1 <;> rfl
            rw [hsucc]
            dsimp only [g, epState, epTrace, prefixEnv, shiftEnv]
            cases htr : epTracePrefix π s₁ N (prefixEnv N ω) with
            | mk st h =>
              cases st with
              | goal => simp [Set.indicator, htr]
              | state s => simp [Set.indicator, htr]
          have hint_ind : Integrable (Set.indicator {ω' | epState π s₁ ω' N ≠ .goal} (fun _ => (1 : ℝ)))
              M.epEnvMeasure :=
            (integrable_const (1 : ℝ)).indicator (measurableSet_epState_ne_goal π s₁ N)
          have hint_pot : ∀ k, Integrable (fun ω => AugState.extZero (lockHitPot S A) (epState π s₁ ω k))
              M.epEnvMeasure := fun k =>
            Integrable.of_bound
              ((Measurable.of_discrete (f := AugState.extZero (lockHitPot S A))).comp
                (measurable_epState π s₁ k)).aestronglyMeasurable
              (4 * (L : ℝ) * (lockM S A : ℝ) + 2 * (L : ℝ) + 1)
              (ae_of_all _ fun ω => by
                rw [Real.norm_eq_abs]
                cases epState π s₁ ω k with
                | goal => rw [AugState.extZero_goal, abs_zero]; positivity
                | state s' => rw [AugState.extZero_state, abs_of_nonneg (hpot_nn s')]; exact hpot_le_top s')
          have hlhs_eq : (M.epEnvMeasure {ω | epState π s₁ ω N ≠ .goal}).toReal +
              ∫ ω, AugState.extZero (lockHitPot S A) (epState π s₁ ω (N + 1)) ∂M.epEnvMeasure =
              ∫ ω, g (prefixEnv N ω) (prefixEnv 1 (shiftEnv N ω)) ∂infMeasure M.stepMeasure := by
            have h1 : (M.epEnvMeasure {ω | epState π s₁ ω N ≠ .goal}).toReal =
                ∫ ω, Set.indicator {ω' | epState π s₁ ω' N ≠ .goal} (fun _ => (1 : ℝ)) ω ∂M.epEnvMeasure := by
              have h' := integral_indicator_one (μ := M.epEnvMeasure) (measurableSet_epState_ne_goal π s₁ N)
              simpa [Measure.real] using h'.symm
            rw [h1, ← integral_add hint_ind (hint_pot (N + 1))]
            simp_rw [hcongr]; rfl
          rw [hlhs_eq, integral_infMeasure_split M.stepMeasure N (fun w ω' => g w (prefixEnv 1 ω')) hb_g]
          have hinner : ∀ w : Fin N → SignedSSP.StepTable S A,
              ∫ ω', g w (prefixEnv 1 ω') ∂infMeasure M.stepMeasure ≤
                AugState.extZero (lockHitPot S A) (epTracePrefix π s₁ N w).1 := by
            intro w
            rw [integral_infMeasure_prefix M.stepMeasure 1 (fun x => g w x)]
            dsimp only [g]
            cases (epTracePrefix π s₁ N w).1 with
            | goal => simp
            | state s =>
              let a := π N (epTracePrefix π s₁ N w).2 s
              rw [M.sum_pi_one_step_real (fun x => 1 + AugState.extZero (lockHitPot S A) (x (s, a))),
                M.sum_stepMeasure_eval_real s a (fun y => 1 + AugState.extZero (lockHitPot S A) y),
                dot_add, dot_const (M.P_isDist s a)]
              exact hpot_super s a
          calc ∑ w : Fin N → SignedSSP.StepTable S A,
                (Measure.pi (fun _ : Fin N => M.stepMeasure)).real {w} *
                  ∫ ω', g w (prefixEnv 1 ω') ∂infMeasure M.stepMeasure
              ≤ ∑ w : Fin N → SignedSSP.StepTable S A,
                (Measure.pi (fun _ : Fin N => M.stepMeasure)).real {w} *
                  AugState.extZero (lockHitPot S A) (epTracePrefix π s₁ N w).1 :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hinner w) ENNReal.toReal_nonneg
            _ = ∫ ω, AugState.extZero (lockHitPot S A) (epState π s₁ ω N) ∂M.epEnvMeasure :=
                (integral_infMeasure_prefix M.stepMeasure N
                  (fun w => AugState.extZero (lockHitPot S A) (epTracePrefix π s₁ N w).1)).symm
        rw [Finset.sum_range_succ]
        linarith
    rw [epExpTau, lintegral_epTau_eq_tsum, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have hnn_int : 0 ≤ ∫ ω, AugState.extZero (lockHitPot S A) (epState π s₁ ω N) ∂M.epEnvMeasure :=
      integral_nonneg fun ω => by
        cases epState π s₁ ω N with
        | goal => exact le_refl 0
        | state s' => exact hpot_nn s'
    have hsumR : ∑ t ∈ Finset.range N, (M.epEnvMeasure {ω | epState π s₁ ω t ≠ .goal}).toReal ≤
        lockHitPot S A s₁ := by linarith [htrunc N]
    calc ∑ t ∈ Finset.range N, M.epEnvMeasure {ω | epState π s₁ ω t ≠ .goal}
        = ∑ t ∈ Finset.range N, ENNReal.ofReal (M.epEnvMeasure {ω | epState π s₁ ω t ≠ .goal}).toReal :=
          Finset.sum_congr rfl fun t _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal (∑ t ∈ Finset.range N, (M.epEnvMeasure {ω | epState π s₁ ω t ≠ .goal}).toReal) :=
          (ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).symm
      _ ≤ ENNReal.ofReal (lockHitPot S A s₁) := ENNReal.ofReal_le_ofReal hsumR
  have hreach : M.AllReach := by
    intro π s
    have hfin : epExpTau M π s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hexp_le_pot π s)
    filter_upwards [ae_lt_top (measurable_epTau_ennreal π s) hfin] with ω hlt
    intro htop; rw [htop] at hlt; exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt
  have hTmax_le : M.Tmax ≤ 4 * (L : ℝ) * (lockM S A : ℝ) + 2 * (L : ℝ) + 1 := by
    let π₀ : DetPolicy S A := fun _ _ _ => ⟨0, hApos⟩
    refine csSup_le ⟨(epExpTau M π₀ M.s₀).toReal, π₀, M.s₀, rfl⟩ ?_
    rintro t ⟨π, s, rfl⟩
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hexp_le_pot π s)
    rw [ENNReal.toReal_ofReal (hpot_nn s)] at h1
    exact le_trans h1 (hpot_le_top s)
  exact ⟨hexp_le_pot, hreach, hTmax_le⟩

lemma lockMDP_gap_Vopt (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (hA : 2 ≤ A)
    (a_star : Fin (lockL S) → Fin A) (s : Fin S) (a : Fin A) :
    let M := lockMDP S hS A hA a_star
    lockVopt S s - M.r s a - dot (M.P s a) (AugState.extZero (lockVopt S)) =
      if lockIsWrong S a_star s a then 1 else 0 := by
  intro M
  have hL1 : 1 ≤ lockL S := by unfold lockL; omega
  have hdot_single : ∀ s' : Fin S,
      dot (fun y : AugState S => if y = .state s' then (1 : ℝ) else 0)
        (AugState.extZero (lockVopt S)) = lockVopt S s' := by
    intro s'; unfold dot; rw [Finset.sum_eq_single (.state s')]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdot_goal : dot (fun y : AugState S => if y = .goal then (1 : ℝ) else 0)
      (AugState.extZero (lockVopt S)) = 0 := by
    unfold dot; refine Finset.sum_eq_zero fun y _ => by cases y <;> simp
  have hMr : M.r s a = lockReward S A s a := rfl
  rw [hMr]
  by_cases h0 : s.1 = 0
  · have hP : M.P s a = fun y => if y = .state ⟨1, by omega⟩ then 1 else 0 := by
      funext y; dsimp only [M, lockMDP]; simp [h0]
    rw [hP, hdot_single]
    have hnotw : ¬ lockIsWrong S a_star s a := by rintro ⟨hpos, _⟩; omega
    have h1le : 1 ≤ 2 * lockL S := by omega
    rw [if_neg hnotw]; simp [lockVopt, lockReward, h0, h1le]
  · by_cases hle : s.1 ≤ 2 * lockL S
    · by_cases hodd : s.1 % 2 = 1
      · by_cases ha : a = a_star ⟨(s.1 - 1) / 2, by omega⟩
        · have hP : M.P s a = fun y => if y = .state ⟨s.1 + 1, by have : 2 * lockL S < S := (by unfold lockL; omega); omega⟩ then 1 else 0 := by
            funext y; dsimp only [M, lockMDP]; simp [h0, hle, hodd, ha]
          rw [hP, hdot_single]
          have hnotw : ¬ lockIsWrong S a_star s a := by rintro ⟨_, _, _, hne⟩; exact hne ha
          have hle1 : s.1 + 1 ≤ 2 * lockL S := by omega
          have heven : (s.1 + 1) % 2 ≠ 1 := by omega
          rw [if_neg hnotw]; simp [lockVopt, lockReward, h0, hle, hodd, hle1, heven]
        · have hP : M.P s a = fun y =>
              if y = .state s then 1 - 1 / (4 * (lockM S A : ℝ))
              else if y = .goal then 1 / (4 * (lockM S A : ℝ)) else 0 := by
            funext y; dsimp only [M, lockMDP]; simp [h0, hle, hodd, ha]
          have hw : lockIsWrong S a_star s a := ⟨by omega, hle, hodd, ha⟩
          have hVs : lockVopt S s = 0 := by simp [lockVopt, h0, hle, hodd]
          have hdot0 : dot (M.P s a) (AugState.extZero (lockVopt S)) = 0 := by
            rw [hP]; unfold dot
            refine Finset.sum_eq_zero fun y _ => ?_
            cases y with
            | goal => simp
            | state s' =>
              by_cases hss : s' = s
              · subst hss; simp [hVs]
              · have hne : AugState.state s' ≠ AugState.state s := fun h => hss (by cases h; rfl)
                simp [hne]
          rw [hdot0, hVs, if_pos hw]
          simp [lockReward, h0, hle, hodd]
      · by_cases hlast : s.1 = 2 * lockL S
        · have hP : M.P s a = fun y => if y = .goal then 1 else 0 := by
            funext y; dsimp only [M, lockMDP]
            rw [dif_neg h0, dif_pos hle, dif_neg hodd, dif_pos hlast]
          rw [hP, hdot_goal]
          have hnotw : ¬ lockIsWrong S a_star s a := by rintro ⟨_, _, h1, _⟩; exact hodd h1
          rw [if_neg hnotw]; simp [lockVopt, lockReward, h0, hle, hodd]
        · have hP : M.P s a = fun y => if y = .state ⟨s.1 + 1, by have : 2 * lockL S < S := (by unfold lockL; omega); omega⟩ then 1 else 0 := by
            funext y; dsimp only [M, lockMDP]; simp [h0, hle, hodd, hlast]
          rw [hP, hdot_single]
          have hnotw : ¬ lockIsWrong S a_star s a := by rintro ⟨_, _, h1, _⟩; exact hodd h1
          have hle1 : s.1 + 1 ≤ 2 * lockL S := by omega
          have hodd1 : (s.1 + 1) % 2 = 1 := by omega
          rw [if_neg hnotw]; simp [lockVopt, lockReward, h0, hle, hodd, hle1, hodd1]
    · have hP : M.P s a = fun y => if y = .goal then 1 else 0 := by
        funext y; dsimp only [M, lockMDP]; simp [h0, hle]
      rw [hP, hdot_goal]
      have hnotw : ¬ lockIsWrong S a_star s a := by rintro ⟨_, h1, _, _⟩; exact hle h1
      rw [if_neg hnotw]; simp [lockVopt, lockReward, h0, hle]

lemma lockMDP_properties (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (hA : 2 ≤ A)
    (a_star : Fin (lockL S) → Fin A) :
    let M := lockMDP S hS A hA a_star
    let π_star := lockOptPol S A hA a_star
    M.Admissible ∧ M.IsOptimalPolicy π_star ∧
    M.Vstar M.s₀ = 1 ∧ M.Rstar π_star = 1 ∧
    M.Tmax ≤ 4 * (lockL S : ℝ) * (lockM S A : ℝ) + 2 * (lockL S : ℝ) + 1 ∧
    M.Rmax ≤ Real.sqrt 108 * M.Tmax ∧
    ∀ (hreach : M.AllReach) (s : Fin S) (a : Fin A),
      M.bellmanGap hreach (by omega) s a = if lockIsWrong S a_star s a then 1 else 0 := by
  intro M π_star
  have hApos : 0 < A := by omega
  let L := lockL S
  have h2L : 2 * L < S := by dsimp only [L]; unfold lockL; omega
  rcases lockMDP_expTau_le_hitPot S hS A hA a_star with ⟨_, hreach, hTmax_le⟩
  have hgap_Vopt := lockMDP_gap_Vopt S hS A hA a_star
  have hpi_not_wrong : ∀ s : Fin S, ¬ lockIsWrong S a_star s (π_star s) := by
    rintro s ⟨h1, h2, h3, hne⟩
    have : π_star s = a_star ⟨(s.1 - 1) / 2, by omega⟩ := by
      simp [π_star, lockOptPol, h1, h2, h3]
    exact hne this
  have hbell_fix : M.bellmanOp hApos (lockVopt S) = lockVopt S := by
    funext s
    unfold SignedSSP.bellmanOp
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro a _
      have hg := hgap_Vopt s a
      split_ifs at hg <;> linarith
    · refine le_trans ?_ (Finset.le_sup'
        (fun a => M.r s a + dot (M.P s a) (AugState.extZero (lockVopt S)))
        (Finset.mem_univ (π_star s)))
      have hg := hgap_Vopt s (π_star s)
      rw [if_neg (hpi_not_wrong s)] at hg
      linarith
  have hfix_eq : M.bellmanFixedPoint hreach hApos = lockVopt S := by
    have hc := M.contracting_bellmanOp_pow_S hreach hApos
    have hiter : ∀ k : ℕ, (M.bellmanOp hApos)^[k] (lockVopt S) = lockVopt S := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hbell_fix]
    exact (hc.fixedPoint_unique (hiter S)).symm
  obtain ⟨_, _, hVstar, _⟩ := M.prop11_exists_optimal hreach hApos
  have hVstar_eq : ∀ s : Fin S, M.Vstar s = lockVopt S s := fun s => by rw [hVstar, hfix_eq]
  have hVs0 : M.Vstar M.s₀ = 1 := by
    rw [hVstar_eq]; change lockVopt S ⟨0, by omega⟩ = 1; simp [lockVopt]
  have hadm : M.Admissible := ⟨hreach, by rw [hVs0]; norm_num⟩
  have hopt : M.IsOptimalPolicy π_star := by
    intro s
    have hid := (M.prop11_gap_identity hreach hApos π_star.toDet s).1
    have hzero : ∀ ω, M.epGapSum hreach hApos π_star.toDet s ω = 0 := by
      intro ω
      unfold SignedSSP.epGapSum
      split_ifs
      · rfl
      · refine Finset.sum_eq_zero fun t _ => ?_
        unfold SignedSSP.epStepGap
        cases epTrace π_star.toDet s ω t with
        | mk st h =>
          cases st with
          | goal => rfl
          | state s' =>
            dsimp only
            unfold SignedSSP.bellmanGap StatDetPolicy.toDet
            rw [hfix_eq, hgap_Vopt, if_neg (hpi_not_wrong s')]
    simp_rw [hzero] at hid
    simp only [integral_zero] at hid
    rw [hVstar s]; linarith
  -- Exact Rstar = 1: under π_star every transition is deterministic, so Sig = 0
  have hSig_zero : ∀ s : Fin S,
      epSecondMoment M π_star.toDet s - (epValue M π_star.toDet s) ^ 2 = 0 := by
    have hbell := M.prop11_bellman_stationary hreach hApos π_star
    let Sig : Fin S → ℝ := fun s => epSecondMoment M π_star.toDet s - (epValue M π_star.toDet s) ^ 2
    have hvar_point : ∀ (x : AugState S) (f : AugState S → ℝ),
        varDist (fun y : AugState S => if y = x then (1 : ℝ) else 0) f = 0 := by
      intro x f
      have hdot : dot (fun y : AugState S => if y = x then (1 : ℝ) else 0) f = f x := by
        unfold dot; rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      unfold varDist
      rw [hdot]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    have hdot_single : ∀ s' : Fin S,
        dot (fun y : AugState S => if y = .state s' then (1 : ℝ) else 0) (AugState.extZero Sig) = Sig s' := by
      intro s'; unfold dot; rw [Finset.sum_eq_single (.state s')]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdot_goal : dot (fun y : AugState S => if y = .goal then (1 : ℝ) else 0) (AugState.extZero Sig) = 0 := by
      unfold dot; refine Finset.sum_eq_zero fun y _ => by cases y <;> simp
    have hL1 : 1 ≤ L := by dsimp only [L]; unfold lockL; omega
    have hSig_step : ∀ s : Fin S,
        Sig s = if s.1 = 0 then Sig ⟨1, by omega⟩
                else if hle : s.1 ≤ 2 * L then
                  if hlast : s.1 = 2 * L then 0 else Sig ⟨s.1 + 1, by omega⟩
                else 0 := by
      intro s
      have h1 := hbell.2.2.2 s
      change Sig s = varDist (M.P s (π_star s)) _ + dot (M.P s (π_star s)) (AugState.extZero Sig) at h1
      have hnotw := hpi_not_wrong s
      by_cases h0 : s.1 = 0
      · have hP : M.P s (π_star s) = fun y => if y = .state ⟨1, by omega⟩ then 1 else 0 := by
          funext y; dsimp only [M, lockMDP]; simp [h0]
        rw [hP, hvar_point, zero_add, hdot_single] at h1
        simpa [h0] using h1
      · by_cases hle : s.1 ≤ 2 * L
        · by_cases hlast : s.1 = 2 * L
          · have hP : M.P s (π_star s) = fun y => if y = .goal then 1 else 0 := by
              funext y; dsimp only [M, lockMDP]
              have heven : s.1 % 2 ≠ 1 := by omega
              dsimp only [L] at hle hlast
              rw [dif_neg h0, dif_pos hle, dif_neg heven, dif_pos hlast]
            rw [hP, hvar_point, zero_add, hdot_goal] at h1
            rw [if_neg h0, dif_pos hle, dif_pos hlast]
            exact h1
          · have hP : M.P s (π_star s) = fun y => if y = .state ⟨s.1 + 1, by omega⟩ then 1 else 0 := by
              funext y; dsimp only [M, lockMDP]
              by_cases hodd : s.1 % 2 = 1
              · have ha : π_star s = a_star ⟨(s.1 - 1) / 2, by dsimp only [L] at hle; omega⟩ := by
                  by_contra hne; exact hnotw ⟨by omega, hle, hodd, hne⟩
                simp [h0, hle, hodd, ha, L]
              · simp [h0, hle, hodd, hlast, L]
            rw [hP, hvar_point, zero_add, hdot_single] at h1
            simpa [h0, hle, hlast] using h1
        · have hP : M.P s (π_star s) = fun y => if y = .goal then 1 else 0 := by
            funext y; dsimp only [M, lockMDP]; simp [h0, hle, L]
          rw [hP, hvar_point, zero_add, hdot_goal] at h1
          simpa [h0, hle] using h1
    have hdown : ∀ d : ℕ, ∀ s : Fin S, 2 * L - s.1 ≤ d → Sig s = 0 := by
      intro d
      induction d with
      | zero =>
        intro s hd
        have hstep := hSig_step s
        have hge : 2 * L ≤ s.1 := by omega
        split_ifs at hstep with h0 hle hlast
        · omega
        · exact hstep
        · omega
        · exact hstep
      | succ d ih =>
        intro s hd
        have hstep := hSig_step s
        split_ifs at hstep with h0 hle hlast
        · rw [hstep]; exact ih ⟨1, by omega⟩ (by dsimp only; omega)
        · exact hstep
        · rw [hstep]; exact ih ⟨s.1 + 1, by omega⟩ (by dsimp only; omega)
        · exact hstep
    intro s
    exact hdown (2 * L) s (by omega)
  have hRstar_eq : M.Rstar π_star = 1 := by
    unfold SignedSSP.Rstar
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro s _
      have hW : epSecondMoment M π_star.toDet s = (lockVopt S s) ^ 2 := by
        have hs0 := hSig_zero s
        rw [hopt s, hVstar_eq s] at hs0
        linarith
      rw [hW, Real.sqrt_sq_eq_abs]
      unfold lockVopt; split_ifs <;> norm_num
    · refine le_trans ?_ (Finset.le_sup'
        (fun s => Real.sqrt (epSecondMoment M π_star.toDet s)) (Finset.mem_univ M.s₀))
      have hW : epSecondMoment M π_star.toDet M.s₀ = 1 := by
        have hs0 := hSig_zero M.s₀
        rw [hopt M.s₀, hVs0] at hs0
        linarith
      rw [hW]; norm_num
  refine ⟨hadm, hopt, hVs0, hRstar_eq, hTmax_le, M.Rmax_le_sqrt108_Tmax hreach hApos, ?_⟩
  intro hreach' s a
  unfold SignedSSP.bellmanGap
  have hfix' : M.bellmanFixedPoint hreach' hApos = lockVopt S := hfix_eq
  rw [hfix']
  exact hgap_Vopt s a

-- Deterministic no-exit m-step simulation and counterfactual permutation sigma_i

def lockNoExitStep (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (a_star : Fin (lockL S) → Fin A)
    (s : Fin S) (a : Fin A) : AugState S :=
  let L := lockL S
  if h0 : s.1 = 0 then .state ⟨1, by omega⟩
  else if hle : s.1 ≤ 2 * L then
    if hodd : s.1 % 2 = 1 then
      let i : Fin L := ⟨(s.1 - 1) / 2, by omega⟩
      if a = a_star i then .state ⟨s.1 + 1, by unfold L lockL at hle; omega⟩
      else .state s
    else
      if hlast : s.1 = 2 * L then .goal
      else .state ⟨s.1 + 1, by have : 2 * L < S := (by unfold L lockL; omega); omega⟩
  else .goal

def lockSimTrace (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (a_star : Fin (lockL S) → Fin A)
    (alg : DetLearner S A) : (t : ℕ) → AugState S × MultiHist S A t
  | 0 => (.state ⟨0, by omega⟩, Fin.elim0)
  | t + 1 =>
    let prev := lockSimTrace S hS a_star alg t
    match prev.1 with
    | .goal => (.goal, snocVec prev.2 (⟨0, by omega⟩, alg 0 Fin.elim0 ⟨0, by omega⟩, .goal))
    | .state s =>
      let a := alg t prev.2 s
      let nx := lockNoExitStep S hS a_star s a
      (nx, snocVec prev.2 (s, a, nx))

open Classical in
noncomputable def lockSimWrongCount (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (a_star : Fin (lockL S) → Fin A)
    (alg : DetLearner S A) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun t =>
    match (lockSimTrace S hS a_star alg t).1 with
    | .goal => False
    | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)).card

-- Probability of following lockSimTrace for m steps is >= 3/4, giving E[Reg_1] >= (3/4) * W0

lemma lockMDP_expRegret_ge_three_fourths_W0 (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (hA : 2 ≤ A)
    (a_star : Fin (lockL S) → Fin A) (alg : DetLearner S A) :
    (3 / 4 : ℝ) * (lockSimWrongCount S hS a_star alg (lockM S A) : ℝ) ≤
      expRegretDet (lockMDP S hS A hA a_star) alg 1 := by
  classical
  let M := lockMDP S hS A hA a_star
  let m := lockM S A
  have hApos : 0 < A := by omega
  have hprops := lockMDP_properties S hS A hA a_star
  have hreach : M.AllReach := hprops.1.1
  rw [M.multiRegret_eq_gap_integral hreach hApos alg le_rfl]
  let eps : ℝ := 1 / (4 * (m : ℝ))
  have hm1 : 1 ≤ m := by dsimp only [m]; unfold lockM lockL; omega
  have heps_nn : 0 ≤ eps := by dsimp only [eps]; positivity
  have heps_le1 : eps ≤ 1 := by
    dsimp only [eps]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  -- Match event E_k: up to step k, episode 1 trajectory coincides with lockSimTrace
  let matchEv : ℕ → Set (SignedSSP.EpEnv S A) := fun k =>
    {ω | ∀ t < k,
      match (lockSimTrace S hS a_star alg t).1 with
      | .goal => True
      | .state s =>
        ω t (s, alg t (lockSimTrace S hS a_star alg t).2 s) =
          lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)}
  have hmatch_meas : ∀ k : ℕ, MeasurableSet (matchEv k) := fun k => by
    have heq : matchEv k = ⋂ t ∈ Finset.range k,
        {ω : SignedSSP.EpEnv S A |
          match (lockSimTrace S hS a_star alg t).1 with
          | .goal => True
          | .state s =>
            ω t (s, alg t (lockSimTrace S hS a_star alg t).2 s) =
              lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)} := by
      ext ω; simp [matchEv]
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun t _ => ?_
    cases (lockSimTrace S hS a_star alg t).1 with
    | goal => exact MeasurableSet.univ
    | state s =>
      change MeasurableSet ((fun ω : SignedSSP.EpEnv S A => ω t) ⁻¹' {x : SignedSSP.StepTable S A |
        x (s, alg t (lockSimTrace S hS a_star alg t).2 s) =
          lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)})
      exact measurable_pi_apply t MeasurableSet.of_discrete
  -- Exact probability of matchEv k by induction on k
  have hmatch_prob : ∀ k : ℕ,
      M.epEnvMeasure (matchEv k) = ENNReal.ofReal ((1 - eps) ^ (lockSimWrongCount S hS a_star alg k)) := by
    intro k
    induction k with
    | zero =>
      have h0 : matchEv 0 = Set.univ := by ext ω; simp [matchEv]
      simp [h0, lockSimWrongCount]
    | succ k ih =>
      have hset_eq : matchEv (k + 1) = matchEv k ∩
          {ω : SignedSSP.EpEnv S A |
            match (lockSimTrace S hS a_star alg k).1 with
            | .goal => True
            | .state s =>
              ω k (s, alg k (lockSimTrace S hS a_star alg k).2 s) =
                lockNoExitStep S hS a_star s (alg k (lockSimTrace S hS a_star alg k).2 s)} := by
        ext ω
        simp only [matchEv, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · intro h; exact ⟨fun t ht => h t (Nat.lt_succ_of_lt ht), h k (Nat.lt_succ_self k)⟩
        · rintro ⟨h1, h2⟩ t ht
          by_cases htk : t < k
          · exact h1 t htk
          · have : t = k := by omega
            subst this; exact h2
      rw [hset_eq]
      let P_pref : (Fin k → SignedSSP.StepTable S A) → Prop := fun w =>
        ∀ t (ht : t < k),
          match (lockSimTrace S hS a_star alg t).1 with
          | .goal => True
          | .state s =>
            w ⟨t, ht⟩ (s, alg t (lockSimTrace S hS a_star alg t).2 s) =
              lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)
      let P_step : SignedSSP.StepTable S A → Prop := fun x =>
        match (lockSimTrace S hS a_star alg k).1 with
        | .goal => True
        | .state s =>
          x (s, alg k (lockSimTrace S hS a_star alg k).2 s) =
            lockNoExitStep S hS a_star s (alg k (lockSimTrace S hS a_star alg k).2 s)
      let f : (Fin k → SignedSSP.StepTable S A) → SignedSSP.EpEnv S A → ℝ≥0∞ := fun w ω' =>
        if P_pref w then if P_step (ω' 0) then 1 else 0 else 0
      have hm_f : Measurable (Function.uncurry f) := by
        have hcomp : Function.uncurry f =
            (fun q : (Fin k → SignedSSP.StepTable S A) × SignedSSP.StepTable S A =>
              if P_pref q.1 then if P_step q.2 then 1 else 0 else 0) ∘
            (fun q : (Fin k → SignedSSP.StepTable S A) × SignedSSP.EpEnv S A => (q.1, q.2 0)) := rfl
        rw [hcomp]
        exact (Measurable.of_discrete).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
      have hcongr : ∀ ω : SignedSSP.EpEnv S A,
          Set.indicator (matchEv k ∩ {ω' | P_step (ω' k)}) (fun _ => (1 : ℝ≥0∞)) ω =
          f (prefixEnv k ω) (shiftEnv k ω) := by
        intro ω
        dsimp only [f, prefixEnv, shiftEnv]
        rw [Nat.zero_add]
        have hp_iff : ω ∈ matchEv k ↔ P_pref (prefixEnv k ω) := by
          simp only [matchEv, P_pref, Set.mem_setOf_eq, prefixEnv]
        simp only [Set.indicator, Set.mem_inter_iff, Set.mem_setOf_eq]
        by_cases h1 : ω ∈ matchEv k
        · by_cases h2 : P_step (ω k)
          · rw [if_pos (And.intro h1 h2), if_pos (hp_iff.mp h1), if_pos h2]
          · rw [if_neg (fun h => h2 h.2), if_pos (hp_iff.mp h1), if_neg h2]
        · rw [if_neg (fun h => h1 h.1), if_neg (fun hp => h1 (hp_iff.mpr hp))]
      have hm_step : MeasurableSet {ω' : SignedSSP.EpEnv S A | P_step (ω' k)} := by
        change MeasurableSet ((fun ω' : SignedSSP.EpEnv S A => ω' k) ⁻¹' {x : SignedSSP.StepTable S A | P_step x})
        exact measurable_pi_apply k MeasurableSet.of_discrete
      have hstep_prob : ∫⁻ ω', (if P_step (ω' 0) then (1 : ℝ≥0∞) else 0) ∂infMeasure M.stepMeasure =
          match (lockSimTrace S hS a_star alg k).1 with
          | .goal => 1
          | .state s =>
            if lockIsWrong S a_star s (alg k (lockSimTrace S hS a_star alg k).2 s) then
              ENNReal.ofReal (1 - eps)
            else 1 := by
        have heq1 : (fun ω' : SignedSSP.EpEnv S A => if P_step (ω' 0) then (1 : ℝ≥0∞) else 0) =
            fun ω' => (fun u : Fin 1 → SignedSSP.StepTable S A => if P_step (u 0) then 1 else 0)
              (prefixEnv 1 ω') := rfl
        rw [heq1, lintegral_infMeasure_prefix M.stepMeasure 1
            (fun u : Fin 1 → SignedSSP.StepTable S A => if P_step (u 0) then (1 : ℝ≥0∞) else 0),
          M.sum_pi_one_step_ennreal (fun x => if P_step x then 1 else 0)]
        dsimp only [P_step]
        cases hst : (lockSimTrace S hS a_star alg k).1 with
        | goal =>
          simp only [↓reduceIte, mul_one]
          have : ∑ x : SignedSSP.StepTable S A, M.stepMeasure {x} = M.stepMeasure Set.univ := by
            rw [← lintegral_one, lintegral_fintype]; simp
          rw [this, measure_univ]
        | state s =>
          dsimp only
          set a := alg k (lockSimTrace S hS a_star alg k).2 s
          trans (∑ y : AugState S,
            ENNReal.ofReal (M.P s a y) * (if y = lockNoExitStep S hS a_star s a then (1 : ℝ≥0∞) else 0))
          · convert M.sum_stepMeasure_eval_ennreal s a
              (fun y => if y = lockNoExitStep S hS a_star s a then (1 : ℝ≥0∞) else 0)
          rw [Finset.sum_eq_single (lockNoExitStep S hS a_star s a)]
          · simp only [↓reduceIte, mul_one]
            by_cases h0 : s.1 = 0
            · have hw : ¬ lockIsWrong S a_star s a := by rintro ⟨h1, _⟩; omega
              simp [M, lockMDP, lockNoExitStep, h0, hw]
            · by_cases hle : s.1 ≤ 2 * lockL S
              · by_cases hodd : s.1 % 2 = 1
                · by_cases ha : a = a_star ⟨(s.1 - 1) / 2, by omega⟩
                  · have hw : ¬ lockIsWrong S a_star s a := by rintro ⟨_, _, _, hne⟩; exact hne ha
                    rw [if_neg hw]; simp [M, lockMDP, lockNoExitStep, h0, hle, hodd, ha]
                  · have hw : lockIsWrong S a_star s a := ⟨by omega, hle, hodd, ha⟩
                    simp [M, lockMDP, lockNoExitStep, h0, hle, hodd, ha, hw, eps, m]
                · have hw : ¬ lockIsWrong S a_star s a := by rintro ⟨_, _, h1, _⟩; exact hodd h1
                  by_cases hlast : s.1 = 2 * lockL S
                  · have hLpos : lockL S ≠ 0 := by unfold lockL; omega
                    rw [if_neg hw]; simp [M, lockMDP, lockNoExitStep, hlast, hLpos]
                  · simp [M, lockMDP, lockNoExitStep, h0, hle, hodd, hlast, hw]
              · have hw : ¬ lockIsWrong S a_star s a := by rintro ⟨_, h1, _, _⟩; exact hle h1
                simp [M, lockMDP, lockNoExitStep, h0, hle, hw]
          · intro y _ hy; simp [hy]
          · intro h; exact (h (Finset.mem_univ _)).elim
      have hlhs : M.epEnvMeasure (matchEv k ∩ {ω' | P_step (ω' k)}) =
          M.epEnvMeasure (matchEv k) *
            (∫⁻ ω', (if P_step (ω' 0) then (1 : ℝ≥0∞) else 0) ∂infMeasure M.stepMeasure) := by
        rw [← lintegral_indicator_one ((hmatch_meas k).inter hm_step)]
        have hcongr_fn : (matchEv k ∩ {ω' | P_step (ω' k)}).indicator (1 : SignedSSP.EpEnv S A → ℝ≥0∞) =
            fun ω => f (prefixEnv k ω) (shiftEnv k ω) := funext hcongr
        rw [hcongr_fn]
        change ∫⁻ ω, f (prefixEnv k ω) (shiftEnv k ω) ∂infMeasure M.stepMeasure = _
        rw [lintegral_infMeasure_split M.stepMeasure k f hm_f]
        have hinner : ∀ w : Fin k → SignedSSP.StepTable S A,
            ∫⁻ ω', f w ω' ∂infMeasure M.stepMeasure =
              (if P_pref w then (1 : ℝ≥0∞) else 0) *
                ∫⁻ ω', (if P_step (ω' 0) then (1 : ℝ≥0∞) else 0) ∂infMeasure M.stepMeasure := by
          intro w; dsimp only [f]
          by_cases hp : P_pref w
          · simp [hp]
          · simp [hp]
        simp_rw [hinner]
        have hsum_out : ∑ w : Fin k → SignedSSP.StepTable S A,
            (Measure.pi (fun _ : Fin k => M.stepMeasure) {w}) *
              ((if P_pref w then (1 : ℝ≥0∞) else 0) *
                ∫⁻ ω', (if P_step (ω' 0) then (1 : ℝ≥0∞) else 0) ∂infMeasure M.stepMeasure) =
            (∑ w : Fin k → SignedSSP.StepTable S A,
              (Measure.pi (fun _ : Fin k => M.stepMeasure) {w}) * (if P_pref w then (1 : ℝ≥0∞) else 0)) *
            ∫⁻ ω', (if P_step (ω' 0) then (1 : ℝ≥0∞) else 0) ∂infMeasure M.stepMeasure := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]
        rw [hsum_out, ← lintegral_infMeasure_prefix M.stepMeasure k]
        congr 1
        have hcongr2 : ∀ ω : SignedSSP.EpEnv S A,
            (if P_pref (prefixEnv k ω) then (1 : ℝ≥0∞) else 0) =
            Set.indicator (matchEv k) (fun _ => (1 : ℝ≥0∞)) ω := by
          intro ω
          have hp_iff : ω ∈ matchEv k ↔ P_pref (prefixEnv k ω) := by
            simp only [matchEv, P_pref, Set.mem_setOf_eq, prefixEnv]
          by_cases h1 : ω ∈ matchEv k
          · simp only [Set.indicator, if_pos h1, if_pos (hp_iff.mp h1)]
          · simp only [Set.indicator, if_neg h1, if_neg (fun hp => h1 (hp_iff.mpr hp))]
        simp_rw [hcongr2]
        rw [lintegral_indicator (hmatch_meas k), lintegral_one, Measure.restrict_apply_univ]
        rfl
      change M.epEnvMeasure (matchEv k ∩ {ω' | P_step (ω' k)}) = _
      rw [hlhs, ih, hstep_prob]
      unfold lockSimWrongCount
      rw [Finset.range_add_one, Finset.filter_insert]
      cases hst : (lockSimTrace S hS a_star alg k).1 with
      | goal => simp
      | state s =>
        dsimp only
        by_cases hw : lockIsWrong S a_star s (alg k (lockSimTrace S hS a_star alg k).2 s)
        · have hnot : k ∉ (Finset.range k).filter (fun t =>
              match (lockSimTrace S hS a_star alg t).1 with
              | .goal => False
              | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)) := by simp
          rw [if_pos hw, if_pos hw, Finset.card_insert_of_notMem hnot,
            ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _), pow_succ]
        · rw [if_neg hw, if_neg hw, mul_one]
  -- On matchEv m, realized trajectory matches lockSimTrace through min(tau_1, m)
  have hmatch_trace : ∀ ω ∈ matchEv m, ∀ t ≤ m,
      (match (lockSimTrace S hS a_star alg t).1 with
        | .goal => 1 ≤ multiEpDone M.s₀ alg ω t
        | .state s =>
          multiEpDone M.s₀ alg ω t = 0 ∧
          multiState M.s₀ alg ω t = s ∧
          multiHist M.s₀ alg ω t = (lockSimTrace S hS a_star alg t).2) := by
    intro ω hω t ht
    induction t with
    | zero =>
      simp [lockSimTrace, multiEpDone_zero, multiState, multiHist, multiTrace, multiTracePrefix, M, lockMDP]
    | succ t ih =>
      have iht := ih (Nat.le_of_succ_le ht)
      have hmt := hω t (Nat.lt_of_succ_le ht)
      cases hst : (lockSimTrace S hS a_star alg t).1 with
      | goal =>
        rw [hst] at iht
        have hst1 : (lockSimTrace S hS a_star alg (t + 1)).1 = .goal := by
          simp [lockSimTrace, hst]
        rw [hst1]
        exact le_trans iht (multiEpDone_mono M.s₀ alg ω (Nat.le_succ t))
      | state s =>
        rw [hst] at iht hmt
        rcases iht with ⟨hep, hms, hmh⟩
        have hact : multiAction M.s₀ alg ω t = alg t (lockSimTrace S hS a_star alg t).2 s := by
          simp [multiAction, hms, hmh]
        have hnx : multiNext M.s₀ alg ω t =
            lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s) := by
          simp [multiNext, hms, hact, hmt]
        have hsim1 : lockSimTrace S hS a_star alg (t + 1) =
            (lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s),
             snocVec (lockSimTrace S hS a_star alg t).2
               (s, alg t (lockSimTrace S hS a_star alg t).2 s,
                lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s))) := by
          simp [lockSimTrace, hst]
        rw [hsim1]
        cases hstep : lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s) with
        | goal =>
          dsimp only
          have hep1 := multiEpDone_succ M.s₀ alg ω t
          simp only [hnx, hstep] at hep1
          rw [hep1]
          exact Nat.succ_pos _
        | state s' =>
          have htr1 := multiTrace_succ M.s₀ alg ω t
          rw [hnx, hstep] at htr1
          refine ⟨?_, ?_, ?_⟩
          · unfold multiEpDone; rw [htr1]; exact hep
          · unfold multiState; rw [htr1]
          · unfold multiHist; rw [htr1]; dsimp only; rw [hms, hact, hmh]
  -- Pointwise lower bound on the gap sum on matchEv m
  have hpointwise : ∀ ω ∈ matchEv m, multiTau M.s₀ alg 1 ω ≠ ⊤ →
      (lockSimWrongCount S hS a_star alg m : ℝ) ≤
        ∑ u ∈ Finset.range (multiTau M.s₀ alg 1 ω).toNat,
          M.bellmanGap hreach hApos (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) := by
    intro ω hω hfin
    let Wset := (Finset.range m).filter fun t =>
      match (lockSimTrace S hS a_star alg t).1 with
      | .goal => False
      | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)
    have hsub : Wset ⊆ Finset.range (multiTau M.s₀ alg 1 ω).toNat := by
      intro t ht
      simp only [Wset, Finset.mem_filter, Finset.mem_range] at ht
      rcases ht with ⟨htm, hmatch_t⟩
      cases hst : (lockSimTrace S hS a_star alg t).1 with
      | goal => rw [hst] at hmatch_t; exact hmatch_t.elim
      | state s =>
        have htr := hmatch_trace ω hω t (Nat.le_of_lt htm)
        rw [hst] at htr
        have hlt : (t : ℕ∞) < multiTau M.s₀ alg 1 ω := (nat_lt_multiTau_iff M.s₀ alg 1 ω t).mpr (by omega)
        rw [Finset.mem_range]
        cases hτ : multiTau M.s₀ alg 1 ω with
        | top => exact (hfin hτ).elim
        | coe k => rw [hτ] at hlt; exact_mod_cast hlt
    calc (lockSimWrongCount S hS a_star alg m : ℝ)
        = ∑ _t ∈ Wset, (1 : ℝ) := by simp [lockSimWrongCount, Wset]
      _ = ∑ t ∈ Wset, M.bellmanGap hreach hApos (multiState M.s₀ alg ω t) (multiAction M.s₀ alg ω t) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          simp only [Wset, Finset.mem_filter, Finset.mem_range] at ht
          rcases ht with ⟨htm, hw⟩
          cases hst : (lockSimTrace S hS a_star alg t).1 with
          | goal => rw [hst] at hw; exact hw.elim
          | state s =>
            rw [hst] at hw
            have htr := hmatch_trace ω hω t (Nat.le_of_lt htm)
            rw [hst] at htr
            rcases htr with ⟨_, hms, hmh⟩
            have hact : multiAction M.s₀ alg ω t = alg t (lockSimTrace S hS a_star alg t).2 s := by
              simp [multiAction, hms, hmh]
            rw [hprops.2.2.2.2.2.2 hreach, hms, hact, if_pos hw]
      _ ≤ ∑ u ∈ Finset.range (multiTau M.s₀ alg 1 ω).toNat,
            M.bellmanGap hreach hApos (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => M.bellmanGap_nonneg hreach hApos _ _)
  -- Integrate the pointwise lower bound over matchEv m
  have hprob_ge : (3 / 4 : ℝ) ≤ (M.epEnvMeasure (matchEv m)).toReal := by
    rw [hmatch_prob m, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
    have hWle : lockSimWrongCount S hS a_star alg m ≤ m := by
      calc lockSimWrongCount S hS a_star alg m ≤ (Finset.range m).card := Finset.card_filter_le _ _
        _ = m := Finset.card_range m
    have h1 : (1 - eps) ^ m ≤ (1 - eps) ^ (lockSimWrongCount S hS a_star alg m) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hWle
    have h2 : 1 - (m : ℝ) * eps ≤ (1 - eps) ^ m := bernoulli_one_sub_pow heps_nn heps_le1 m
    have hme : (m : ℝ) * eps = 1 / 4 := by
      dsimp only [eps]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      field_simp [hmpos.ne']
    linarith
  have hint_gap : Integrable (fun ω => if multiTau M.s₀ alg 1 ω = ⊤ then 0 else
      ∑ u ∈ Finset.range (multiTau M.s₀ alg 1 ω).toNat,
        M.bellmanGap hreach hApos (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)) M.epEnvMeasure := by
    refine M.integrable_multiStoppedSum hreach hApos alg 1 (M.bellmanGap hreach hApos) 1 zero_le_one ?_
    intro s a; rw [hprops.2.2.2.2.2.2 hreach]; split_ifs <;> norm_num
  have hint_ind : Integrable (Set.indicator (matchEv m)
      (fun _ => (lockSimWrongCount S hS a_star alg m : ℝ))) M.epEnvMeasure :=
    (integrable_const _).indicator (hmatch_meas m)
  calc (3 / 4 : ℝ) * (lockSimWrongCount S hS a_star alg m : ℝ)
      ≤ (M.epEnvMeasure (matchEv m)).toReal * (lockSimWrongCount S hS a_star alg m : ℝ) :=
        mul_le_mul_of_nonneg_right hprob_ge (Nat.cast_nonneg _)
    _ = ∫ ω, Set.indicator (matchEv m) (fun _ => (lockSimWrongCount S hS a_star alg m : ℝ)) ω ∂M.epEnvMeasure := by
        rw [integral_indicator_const _ (hmatch_meas m)]; rfl
    _ ≤ ∫ ω, (if multiTau M.s₀ alg 1 ω = ⊤ then 0 else
          ∑ u ∈ Finset.range (multiTau M.s₀ alg 1 ω).toNat,
            M.bellmanGap hreach hApos (multiState M.s₀ alg ω u) (multiAction M.s₀ alg ω u)) ∂M.epEnvMeasure := by
        refine integral_mono_ae hint_ind hint_gap ?_
        filter_upwards [M.multiTau_ae_ne_top hreach hApos alg 1] with ω hfin
        rw [if_neg hfin]
        by_cases hmem : ω ∈ matchEv m
        · rw [Set.indicator_of_mem hmem]; exact hpointwise ω hmem hfin
        · rw [Set.indicator_of_notMem hmem]
          exact Finset.sum_nonneg fun _ _ => M.bellmanGap_nonneg hreach hApos _ _

-- Counterfactual permutation sigma_i and combinatorial lower bound on average W0

-- Build a complete Nodup list of all Fin A elements extending a Nodup prefix
def completePerm {A : ℕ} (pref : List (Fin A)) : List (Fin A) :=
  pref ++ (List.finRange A).filter (fun a => a ∉ pref)

lemma completePerm_nodup {A : ℕ} {pref : List (Fin A)} (hnd : pref.Nodup) :
    (completePerm pref).Nodup := by
  unfold completePerm
  rw [List.nodup_append]
  refine ⟨hnd, (List.nodup_finRange A).filter _, fun a ha b hb => ?_⟩
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hb
  intro hab; subst hab; exact hb ha

lemma completePerm_mem {A : ℕ} (pref : List (Fin A)) (a : Fin A) :
    a ∈ completePerm pref := by
  unfold completePerm
  rw [List.mem_append]
  by_cases h : a ∈ pref
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange a, by simp [h]⟩)

lemma completePerm_length {A : ℕ} {pref : List (Fin A)} (hnd : pref.Nodup) :
    (completePerm pref).length = A := by
  have h1 : (completePerm pref).toFinset = Finset.univ := by
    ext a; simp [completePerm_mem]
  have h2 := List.toFinset_card_of_nodup (completePerm_nodup hnd)
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2.symm

lemma sum_idxOf_completePerm {A : ℕ} {pref : List (Fin A)} (hnd : pref.Nodup) :
    ∑ a : Fin A, (completePerm pref).idxOf a = A * (A - 1) / 2 := by
  let σ := completePerm pref
  have hndσ : σ.Nodup := completePerm_nodup hnd
  have hlenσ : σ.length = A := completePerm_length hnd
  have hbij : ∑ a : Fin A, σ.idxOf a = ∑ k ∈ Finset.range A, k := by
    refine Finset.sum_bij (fun a _ => σ.idxOf a) ?_ ?_ ?_ ?_
    · intro a _
      rw [Finset.mem_range]
      change σ.idxOf a < A
      have hlt : σ.idxOf a < σ.length := List.idxOf_lt_length_iff.mpr (completePerm_mem pref a)
      omega
    · intro a₁ _ a₂ _ h
      have hlt₁ : σ.idxOf a₁ < σ.length := List.idxOf_lt_length_iff.mpr (completePerm_mem pref a₁)
      have hlt₂ : σ.idxOf a₂ < σ.length := List.idxOf_lt_length_iff.mpr (completePerm_mem pref a₂)
      have h1 : σ[σ.idxOf a₁]'hlt₁ = a₁ := List.getElem_idxOf hlt₁
      have h2 : σ[σ.idxOf a₂]'hlt₂ = a₂ := List.getElem_idxOf hlt₂
      rw [← h1, ← h2]
      congr 1
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt : k < σ.length := by omega
      refine ⟨σ[k]'hlt, Finset.mem_univ _, ?_⟩
      exact List.idxOf_getElem hndσ k hlt
    · intro _ _; rfl
  rw [hbij, Finset.sum_range_id]

-- Clean forward helper outside lockCounterfactualActions for easy induction

def lockFwdLoop (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (alg : DetLearner S A) (i : Fin (lockL S))
    (t₀ : ℕ) (h₀ : MultiHist S A t₀) : (k : ℕ) → MultiHist S A (t₀ + k) × List (Fin A)
  | 0 => (h₀, [])
  | k + 1 =>
    let p := lockFwdLoop S hS alg i t₀ h₀ k
    let u_i := lockStateU S hS i
    let a := alg (t₀ + k) p.1 u_i
    let h' : MultiHist S A (t₀ + (k + 1)) := snocVec p.1 (u_i, a, .state u_i)
    let acc' := if a ∈ p.2 then p.2 else p.2 ++ [a]
    (h', acc')

lemma lockFwdLoop_nodup (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (alg : DetLearner S A) (i : Fin (lockL S))
    (t₀ : ℕ) (h₀ : MultiHist S A t₀) (k : ℕ) :
    (lockFwdLoop S hS alg i t₀ h₀ k).2.Nodup := by
  induction k with
  | zero => simp [lockFwdLoop]
  | succ k ih =>
    simp only [lockFwdLoop]
    split_ifs with hmem
    · exact ih
    · rw [List.nodup_append]
      exact ⟨ih, List.nodup_singleton _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hmem (heq ▸ hx)⟩

lemma lockFwdLoop_prefix (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (alg : DetLearner S A) (i : Fin (lockL S))
    (t₀ : ℕ) (h₀ : MultiHist S A t₀) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (lockFwdLoop S hS alg i t₀ h₀ k₁).2 <+: (lockFwdLoop S hS alg i t₀ h₀ k₂).2 := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    refine List.IsPrefix.trans ih ?_
    simp only [lockFwdLoop]
    split_ifs
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

def lockSigmaPref (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (a_star : Fin (lockL S) → Fin A)
    (alg : DetLearner S A) (i : Fin (lockL S)) : List (Fin A) :=
  let m := lockM S A
  let u_i := lockStateU S hS i
  match (List.range m).find? (fun t => (lockSimTrace S hS a_star alg t).1 == .state u_i) with
  | none => []
  | some t₀ => (lockFwdLoop S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 m).2

lemma lockSigmaPref_nodup (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (a_star : Fin (lockL S) → Fin A)
    (alg : DetLearner S A) (i : Fin (lockL S)) :
    (lockSigmaPref S hS a_star alg i).Nodup := by
  unfold lockSigmaPref
  dsimp only
  cases (List.range (lockM S A)).find? _ with
  | none => exact List.nodup_nil
  | some t₀ => exact lockFwdLoop_nodup S hS alg i t₀ _ (lockM S A)

-- Monotonicity of state index in lockSimTrace (never decreases!)
lemma lockSimTrace_state_mono (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (a_star : Fin (lockL S) → Fin A)
    (alg : DetLearner S A) :
    ∀ t : ℕ, match (lockSimTrace S hS a_star alg t).1, (lockSimTrace S hS a_star alg (t + 1)).1 with
      | .goal, .goal => True
      | .goal, .state _ => False
      | .state _, .goal => True
      | .state s₁, .state s₂ => s₁.1 ≤ s₂.1 ∧ s₂.1 ≤ s₁.1 + 1 ∧
          (s₁.1 = s₂.1 ↔ lockIsWrong S a_star s₁ (alg t (lockSimTrace S hS a_star alg t).2 s₁)) := by
  intro t
  have htr1 : (lockSimTrace S hS a_star alg (t + 1)).1 =
      match (lockSimTrace S hS a_star alg t).1 with
      | .goal => .goal
      | .state s => lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s) := by
    simp [lockSimTrace]; cases (lockSimTrace S hS a_star alg t).1 <;> rfl
  rw [htr1]
  cases hst : (lockSimTrace S hS a_star alg t).1 with
  | goal => trivial
  | state s =>
    dsimp only [lockNoExitStep]
    split_ifs with h0 hle hodd ha hlast
    · dsimp only
      refine ⟨by omega, by omega, ⟨fun h => by omega, fun hw => by rcases hw with ⟨h1, _⟩; omega⟩⟩
    · dsimp only
      refine ⟨by omega, by omega, ⟨fun h => by omega, fun hw => by rcases hw with ⟨_, _, _, hne⟩; exact (hne ha).elim⟩⟩
    · dsimp only
      refine ⟨le_rfl, by omega, ⟨fun _ => ⟨by omega, hle, hodd, ha⟩, fun _ => rfl⟩⟩
    · trivial
    · dsimp only
      refine ⟨by omega, by omega, ⟨fun h => by omega, fun hw => by rcases hw with ⟨_, _, h1, _⟩; exact (hodd h1).elim⟩⟩
    · trivial

-- Independence: lockSigmaPref i depends only on a_star j for j < i!
lemma lockSimTrace_indep_of_lt (S : ℕ) (hS : 3 ≤ S) {A : ℕ}
    (a_star b_star : Fin (lockL S) → Fin A) (alg : DetLearner S A) (i : Fin (lockL S))
    (hagree : ∀ j : Fin (lockL S), j.1 < i.1 → a_star j = b_star j) :
    ∀ t : ℕ, (∀ k < t, match (lockSimTrace S hS a_star alg k).1 with
        | .goal => False
        | .state s => s.1 < 2 * i.1 + 1) →
      lockSimTrace S hS a_star alg t = lockSimTrace S hS b_star alg t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hlt
    have iht := ih (fun k hk => hlt k (Nat.lt_succ_of_lt hk))
    have ht := hlt t (Nat.lt_succ_self t)
    simp only [lockSimTrace, ← iht]
    cases hst : (lockSimTrace S hS a_star alg t).1 with
    | goal => rfl
    | state s =>
      rw [hst] at ht
      have hstep_eq : lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s) =
          lockNoExitStep S hS b_star s (alg t (lockSimTrace S hS a_star alg t).2 s) := by
        unfold lockNoExitStep
        dsimp only
        by_cases h0 : s.1 = 0
        · simp [h0]
        · by_cases hle : s.1 ≤ 2 * lockL S
          · by_cases hodd : s.1 % 2 = 1
            · rw [dif_neg h0, dif_neg h0, dif_pos hle, dif_pos hle, dif_pos hodd, dif_pos hodd]
              have hj : (s.1 - 1) / 2 < i.1 := by omega
              rw [hagree ⟨(s.1 - 1) / 2, by omega⟩ hj]
            · simp [h0, hle, hodd]
          · simp [h0, hle]
      dsimp only
      rw [hstep_eq]

lemma lockSigmaPref_indep (S : ℕ) (hS : 3 ≤ S) {A : ℕ}
    (a_star b_star : Fin (lockL S) → Fin A) (alg : DetLearner S A) (i : Fin (lockL S))
    (hagree : ∀ j : Fin (lockL S), j.1 < i.1 → a_star j = b_star j) :
    lockSigmaPref S hS a_star alg i = lockSigmaPref S hS b_star alg i := by
  have hless_before : ∀ (x_star : Fin (lockL S) → Fin A) (t : ℕ),
      (∀ k < t, (lockSimTrace S hS x_star alg k).1 ≠ .state (lockStateU S hS i)) →
      ∀ k < t, match (lockSimTrace S hS x_star alg k).1 with
        | .goal => False
        | .state s => s.1 < 2 * i.1 + 1 := by
    intro x_star t hno k hk
    induction k with
    | zero => simp [lockSimTrace]
    | succ k ihk =>
      have hprev := ihk (Nat.lt_of_succ_lt hk)
      have hmono := lockSimTrace_state_mono S hS x_star alg k
      cases hst : (lockSimTrace S hS x_star alg k).1 with
      | goal => rw [hst] at hprev; exact hprev.elim
      | state s =>
        rw [hst] at hprev hmono
        cases hst1 : (lockSimTrace S hS x_star alg (k + 1)).1 with
        | goal =>
          -- Cannot reach goal from s.1 < 2*i.1 + 1 <= 2*L - 1!
          have h1 : (lockSimTrace S hS x_star alg (k + 1)).1 =
              lockNoExitStep S hS x_star s (alg k (lockSimTrace S hS x_star alg k).2 s) := by
            simp [lockSimTrace, hst]
          rw [hst1] at h1
          have hleL : s.1 < 2 * lockL S := by have := i.2; omega
          unfold lockNoExitStep at h1
          dsimp only at h1
          split_ifs at h1 <;> omega
        | state s' =>
          rw [hst1] at hmono
          have hne : s' ≠ lockStateU S hS i := fun heq => hno (k + 1) hk (by rw [hst1, heq])
          have hne_val : s'.1 ≠ 2 * i.1 + 1 := fun hv => hne (Fin.ext hv)
          omega
  -- Show the find? predicate agrees at the first hitting time (and if neither hits, both return none)
  have hfind_eq : (List.range (lockM S A)).find?
      (fun t => (lockSimTrace S hS a_star alg t).1 == .state (lockStateU S hS i)) =
      (List.range (lockM S A)).find?
      (fun t => (lockSimTrace S hS b_star alg t).1 == .state (lockStateU S hS i)) := by
    have hagree_upto : ∀ t : ℕ,
        ((∀ k < t, (lockSimTrace S hS a_star alg k).1 ≠ .state (lockStateU S hS i)) →
          lockSimTrace S hS a_star alg t = lockSimTrace S hS b_star alg t) ∧
        ((∀ k < t, (lockSimTrace S hS b_star alg k).1 ≠ .state (lockStateU S hS i)) →
          lockSimTrace S hS b_star alg t = lockSimTrace S hS a_star alg t) := by
      intro t
      exact ⟨fun h => lockSimTrace_indep_of_lt S hS a_star b_star alg i hagree t
          (hless_before a_star t h),
        fun h => lockSimTrace_indep_of_lt S hS b_star a_star alg i (fun j hj => (hagree j hj).symm) t
          (hless_before b_star t h)⟩
    -- Prove inductively over prefix lists (List.range N)
    have hrec : ∀ N : ℕ,
        (List.range N).find? (fun t => (lockSimTrace S hS a_star alg t).1 == .state (lockStateU S hS i)) =
        (List.range N).find? (fun t => (lockSimTrace S hS b_star alg t).1 == .state (lockStateU S hS i)) := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [List.range_succ, List.find?_append, List.find?_append, ih]
        cases hf : (List.range N).find?
            (fun t => (lockSimTrace S hS b_star alg t).1 == .state (lockStateU S hS i)) with
        | some t₀ => rfl
        | none =>
          have hnoB : ∀ k < N, (lockSimTrace S hS b_star alg k).1 ≠ .state (lockStateU S hS i) := by
            intro k hk heq
            have hmem : k ∈ List.range N := List.mem_range.mpr hk
            have := List.find?_eq_none.mp hf k hmem
            simp [heq] at this
          have heqN := (hagree_upto N).2 hnoB
          simp [heqN]
    exact hrec (lockM S A)
  unfold lockSigmaPref
  dsimp only
  rw [hfind_eq]
  cases hf : (List.range (lockM S A)).find?
      (fun t => (lockSimTrace S hS b_star alg t).1 == .state (lockStateU S hS i)) with
  | none => rfl
  | some t₀ =>
    have hnoB : ∀ k < t₀, (lockSimTrace S hS b_star alg k).1 ≠ .state (lockStateU S hS i) := by
      intro k hk heq
      have hmin := List.find?_some hf
      have hidx := List.find?_eq_some_iff_append.mp hf
      rcases hidx with ⟨_, l₁, l₂, hrange, hnone⟩
      have hmem_l1 : k ∈ l₁ := by
        have hmem : k ∈ l₁ ++ t₀ :: l₂ := hrange ▸ List.mem_range.mpr (lt_trans hk (List.mem_range.mp (by
          rw [hrange]; simp)))
        rcases List.mem_append.mp hmem with h1 | h2
        · exact h1
        · rcases List.mem_cons.mp h2 with rfl | htail
          · omega
          · -- Elements of List.range are strictly increasing, so k < t₀ cannot be in l₂
            have hnodup : (l₁ ++ t₀ :: l₂).Pairwise (· < ·) := by
              rw [← hrange]; exact List.pairwise_lt_range
            rw [List.pairwise_append] at hnodup
            have hlt_tail := (List.pairwise_cons.mp hnodup.2.1).1 k htail
            omega
      have := hnone k hmem_l1
      simp [heq] at this
    have heq_t0 : lockSimTrace S hS a_star alg t₀ = lockSimTrace S hS b_star alg t₀ :=
      (lockSimTrace_indep_of_lt S hS b_star a_star alg i (fun j hj => (hagree j hj).symm) t₀
        (hless_before b_star t₀ hnoB)).symm
    dsimp only
    rw [heq_t0]

-- Pointwise combinatorial bound: W0(a_star) >= sum_{i < L} idxOf (completePerm (lockSigmaPref i)) (a_star i)

lemma lockSimWrongCount_ge_sum_idx (S : ℕ) (hS : 3 ≤ S) {A : ℕ} (_hA : 2 ≤ A)
    (a_star : Fin (lockL S) → Fin A) (alg : DetLearner S A) :
    ∑ i : Fin (lockL S), (completePerm (lockSigmaPref S hS a_star alg i)).idxOf (a_star i) ≤
      lockSimWrongCount S hS a_star alg (lockM S A) := by
  classical
  let L := lockL S
  let m := lockM S A
  -- Case split on whether lockSimTrace reaches goal by step m
  by_cases hgoal_m : (lockSimTrace S hS a_star alg m).1 = .goal
  · -- Case 1: reaches goal within m steps; every u_i is visited at some t_i < m and exited at some e_i < m
    have hreach_every : ∀ i : Fin L, ∃ t < m, (lockSimTrace S hS a_star alg t).1 = .state (lockStateU S hS i) := by
      intro i
      -- Intermediate value on state index from 0 to goal (passing through 2*L >= 2*i+1)
      have hex_ge : ∃ t ≤ m, match (lockSimTrace S hS a_star alg t).1 with
          | .goal => True | .state s => 2 * i.1 + 1 ≤ s.1 := ⟨m, le_rfl, by rw [hgoal_m]; trivial⟩
      set t₀ := Nat.find hex_ge
      have ht₀_spec : t₀ ≤ m ∧ match (lockSimTrace S hS a_star alg t₀).1 with
          | .goal => True | .state s => 2 * i.1 + 1 ≤ s.1 := Nat.find_spec hex_ge
      have ht₀_pos : 0 < t₀ := by
        by_contra h0
        have heq0 : t₀ = 0 := by omega
        have h2 := ht₀_spec.2
        rw [heq0] at h2
        simp only [lockSimTrace] at h2
        omega
      have hprev := Nat.find_min hex_ge (Nat.sub_lt ht₀_pos Nat.one_pos)
      have hmono := lockSimTrace_state_mono S hS a_star alg (t₀ - 1)
      rw [Nat.sub_add_cancel ht₀_pos] at hmono
      cases hst_prev : (lockSimTrace S hS a_star alg (t₀ - 1)).1 with
      | goal => exact (hprev ⟨Nat.le_trans (Nat.sub_le t₀ 1) ht₀_spec.1, by rw [hst_prev]; trivial⟩).elim
      | state s_prev =>
        have hs_lt : s_prev.1 < 2 * i.1 + 1 := by
          by_contra hge
          exact hprev ⟨Nat.le_trans (Nat.sub_le t₀ 1) ht₀_spec.1, by rw [hst_prev]; exact Nat.le_of_not_lt hge⟩
        rw [hst_prev] at hmono
        cases hst_cur : (lockSimTrace S hS a_star alg t₀).1 with
        | goal =>
          have h1 : (lockSimTrace S hS a_star alg t₀).1 =
              lockNoExitStep S hS a_star s_prev
                (alg (t₀ - 1) (lockSimTrace S hS a_star alg (t₀ - 1)).2 s_prev) := by
            have := Nat.sub_add_cancel ht₀_pos
            rw [← this]; simp [lockSimTrace, hst_prev]
          rw [hst_cur] at h1
          have hlt2L : s_prev.1 < 2 * lockL S := by have := i.2; omega
          unfold lockNoExitStep at h1
          dsimp only at h1
          split_ifs at h1 <;> omega
        | state s_cur =>
          rw [hst_cur] at hmono ht₀_spec
          have heq_val : s_cur.1 = 2 * i.1 + 1 := by omega
          have ht₀_lt : t₀ < m := by
            by_contra hge
            have : t₀ = m := by omega
            rw [this, hgoal_m] at hst_cur; cases hst_cur
          exact ⟨t₀, ht₀_lt, by rw [hst_cur]; congr 1; exact Fin.ext heq_val⟩
    -- Partition wrong steps by lock index i
    let W_i : Fin L → Finset ℕ := fun i =>
      (Finset.range m).filter fun t =>
        (lockSimTrace S hS a_star alg t).1 = .state (lockStateU S hS i) ∧
        alg t (lockSimTrace S hS a_star alg t).2 (lockStateU S hS i) ≠ a_star i
    have hdisj : Pairwise (Function.onFun Disjoint W_i) := by
      intro i₁ i₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2
      have hs1 := (Finset.mem_filter.mp h1).2.1
      have hs2 := (Finset.mem_filter.mp h2).2.1
      have hu_eq : lockStateU S hS i₁ = lockStateU S hS i₂ := AugState.state.inj (hs1.symm.trans hs2)
      have hval : 2 * i₁.1 + 1 = 2 * i₂.1 + 1 := congrArg Fin.val hu_eq
      exact hne (Fin.ext (by omega))
    have hsub_W : Finset.univ.biUnion W_i ⊆ (Finset.range m).filter fun t =>
        match (lockSimTrace S hS a_star alg t).1 with
        | .goal => False
        | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s) := by
      intro t ht
      rw [Finset.mem_biUnion] at ht
      rcases ht with ⟨i, _, hti⟩
      rcases Finset.mem_filter.mp hti with ⟨htm, hst, hne⟩
      refine Finset.mem_filter.mpr ⟨htm, ?_⟩
      rw [hst]
      refine ⟨by simp [lockStateU], by have := i.2; simp [lockStateU]; omega,
        by simp [lockStateU], ?_⟩
      have hi : (⟨((lockStateU S hS i).1 - 1) / 2, by have := i.2; simp [lockStateU]; omega⟩ : Fin L) = i := by
        ext; simp [lockStateU]
      simpa [hi] using hne
    have hcard_each : ∀ i : Fin L,
        (completePerm (lockSigmaPref S hS a_star alg i)).idxOf (a_star i) ≤ (W_i i).card := by
      intro i
      obtain ⟨t_hit, ht_hit, hst_hit⟩ := hreach_every i
      -- Let t₀ be the first visit to u_i (what find? returns)
      have hfind_ne : (List.range m).find?
          (fun t => (lockSimTrace S hS a_star alg t).1 == .state (lockStateU S hS i)) ≠ none := by
        intro hnone
        have := List.find?_eq_none.mp hnone t_hit (List.mem_range.mpr ht_hit)
        simp [hst_hit] at this
      cases hfind : (List.range m).find?
          (fun t => (lockSimTrace S hS a_star alg t).1 == .state (lockStateU S hS i)) with
      | none => exact (hfind_ne hfind).elim
      | some t₀ =>
        have ht₀_mem : t₀ ∈ List.range m := List.mem_of_find?_eq_some hfind
        have ht₀_lt : t₀ < m := List.mem_range.mp ht₀_mem
        have hst₀ : (lockSimTrace S hS a_star alg t₀).1 = .state (lockStateU S hS i) := by
          have := List.find?_some hfind; simpa using this
        -- Find first k <= m - t₀ where lockSimTrace (t₀ + k) leaves u_i (exists since at m it is goal)
        have hex_leave : ∃ k ≤ m - t₀,
            (lockSimTrace S hS a_star alg (t₀ + k)).1 ≠ .state (lockStateU S hS i) :=
          ⟨m - t₀, le_rfl, by rw [Nat.add_sub_of_le (Nat.le_of_lt ht₀_lt), hgoal_m]; simp⟩
        set k_ex := Nat.find hex_leave
        have hk_spec : k_ex ≤ m - t₀ ∧
            (lockSimTrace S hS a_star alg (t₀ + k_ex)).1 ≠ .state (lockStateU S hS i) :=
          Nat.find_spec hex_leave
        have hk_pos : 0 < k_ex := by
          by_contra h0
          have heq0 : k_ex = 0 := by omega
          have h2 := hk_spec.2
          rw [heq0, Nat.add_zero] at h2
          exact h2 hst₀
        have hu_succ_lt : (lockStateU S hS i).1 + 1 < S := by
          have := i.2; dsimp only [L] at this; change 2 * i.1 + 1 + 1 < S; unfold lockL at this; omega
        have hstep_at_u : ∀ a : Fin A,
            lockNoExitStep S hS a_star (lockStateU S hS i) a =
              if a = a_star i then
                .state ⟨(lockStateU S hS i).1 + 1, hu_succ_lt⟩
              else .state (lockStateU S hS i) := by
          intro a
          unfold lockNoExitStep
          dsimp only
          have h0 : (lockStateU S hS i).1 ≠ 0 := by simp [lockStateU]
          have hle : (lockStateU S hS i).1 ≤ 2 * lockL S := by have := i.2; simp [lockStateU]; omega
          have hodd : (lockStateU S hS i).1 % 2 = 1 := by simp [lockStateU]
          have hi : (⟨((lockStateU S hS i).1 - 1) / 2, by omega⟩ : Fin (lockL S)) = i := by
            ext; simp [lockStateU]
          rw [dif_neg h0, dif_pos hle, dif_pos hodd, hi]
        -- For every k < k_ex, lockSimTrace (t₀ + k) is at u_i and matches lockFwdLoop!
        have hmatch_loop : ∀ k < k_ex,
            (lockSimTrace S hS a_star alg (t₀ + k)).1 = .state (lockStateU S hS i) ∧
            (lockSimTrace S hS a_star alg (t₀ + k)).2 =
              (lockFwdLoop S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 k).1 ∧
            (k < k_ex - 1 → alg (t₀ + k) (lockSimTrace S hS a_star alg (t₀ + k)).2 (lockStateU S hS i) ≠ a_star i) := by
          intro k hk
          induction k with
          | zero =>
            refine ⟨hst₀, rfl, fun hlt => ?_⟩
            intro ha_eq
            have hst1 : (lockSimTrace S hS a_star alg (t₀ + 1)).1 =
                .state ⟨(lockStateU S hS i).1 + 1, hu_succ_lt⟩ := by
              have h1 : (lockSimTrace S hS a_star alg (t₀ + 1)).1 =
                  lockNoExitStep S hS a_star (lockStateU S hS i)
                    (alg t₀ (lockSimTrace S hS a_star alg t₀).2 (lockStateU S hS i)) := by
                simp only [lockSimTrace, hst₀]
              rw [Nat.add_zero] at ha_eq
              rw [h1, hstep_at_u, if_pos ha_eq]
            have hne1 : (lockSimTrace S hS a_star alg (t₀ + 1)).1 ≠ .state (lockStateU S hS i) := by
              rw [hst1]; intro h; injection h with h'; have := congrArg Fin.val h'; simp at this
            have hmin := Nat.find_min hex_leave (show 1 < k_ex by omega)
            exact hmin ⟨by omega, hne1⟩
          | succ k ihk =>
            rcases ihk (Nat.lt_of_succ_lt hk) with ⟨ihst, ihhist, ihwrong⟩
            have hne_prev := ihwrong (by omega)
            have hstep_stay : lockNoExitStep S hS a_star (lockStateU S hS i)
                (alg (t₀ + k) (lockSimTrace S hS a_star alg (t₀ + k)).2 (lockStateU S hS i)) =
                .state (lockStateU S hS i) := by
              rw [hstep_at_u, if_neg hne_prev]
            have htr_succ : lockSimTrace S hS a_star alg (t₀ + (k + 1)) =
                (.state (lockStateU S hS i),
                 snocVec (lockSimTrace S hS a_star alg (t₀ + k)).2
                   (lockStateU S hS i,
                    alg (t₀ + k) (lockSimTrace S hS a_star alg (t₀ + k)).2 (lockStateU S hS i),
                    .state (lockStateU S hS i))) := by
              change lockSimTrace S hS a_star alg ((t₀ + k) + 1) = _
              simp [lockSimTrace, ihst, hstep_stay]
            refine ⟨by rw [htr_succ], ?_, fun hlt => ?_⟩
            · rw [htr_succ]; simp [lockFwdLoop, ihhist]
            · intro ha_eq
              have hst1 : (lockSimTrace S hS a_star alg (t₀ + (k + 2))).1 =
                  .state ⟨(lockStateU S hS i).1 + 1, hu_succ_lt⟩ := by
                have hst_cur : (lockSimTrace S hS a_star alg (t₀ + (k + 1))).1 = .state (lockStateU S hS i) := by
                  rw [htr_succ]
                have h1 : (lockSimTrace S hS a_star alg ((t₀ + (k + 1)) + 1)).1 =
                    lockNoExitStep S hS a_star (lockStateU S hS i)
                      (alg (t₀ + (k + 1)) (lockSimTrace S hS a_star alg (t₀ + (k + 1))).2 (lockStateU S hS i)) := by
                  rw [lockSimTrace, hst_cur]
                change (lockSimTrace S hS a_star alg ((t₀ + (k + 1)) + 1)).1 = _
                rw [h1, hstep_at_u, if_pos ha_eq]
              have hne1 : (lockSimTrace S hS a_star alg (t₀ + (k + 2))).1 ≠ .state (lockStateU S hS i) := by
                rw [hst1]; intro h; injection h with h'; have := congrArg Fin.val h'; simp at this
              have hmin := Nat.find_min hex_leave (show k + 2 < k_ex by omega)
              exact hmin ⟨by omega, hne1⟩
        -- At k_ex - 1, the action MUST be a_star i (otherwise it stays at u_i!)
        have hlast_act : alg (t₀ + (k_ex - 1))
            (lockFwdLoop S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 (k_ex - 1)).1
            (lockStateU S hS i) = a_star i := by
          rcases hmatch_loop (k_ex - 1) (by omega) with ⟨hst_l, hhist_l, _⟩
          rw [← hhist_l]
          by_contra hne
          have hstep_stay : lockNoExitStep S hS a_star (lockStateU S hS i)
              (alg (t₀ + (k_ex - 1)) (lockSimTrace S hS a_star alg (t₀ + (k_ex - 1))).2 (lockStateU S hS i)) =
              .state (lockStateU S hS i) := by
            rw [hstep_at_u, if_neg hne]
          have hst_ex : (lockSimTrace S hS a_star alg (t₀ + k_ex)).1 = .state (lockStateU S hS i) := by
            have : t₀ + k_ex = (t₀ + (k_ex - 1)) + 1 := by omega
            rw [this]; simp [lockSimTrace, hst_l, hstep_stay]
          exact hk_spec.2 hst_ex
        -- Every element of lockFwdLoop at k_ex - 1 is distinct from a_star i and was played in W_i i
        let pref_before := (lockFwdLoop S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 (k_ex - 1)).2
        have ha_not_before : a_star i ∉ pref_before := by
          have hall : ∀ k < k_ex, ∀ a ∈ (lockFwdLoop S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 k).2,
              ∃ j < k, a = alg (t₀ + j) (lockSimTrace S hS a_star alg (t₀ + j)).2 (lockStateU S hS i) := by
            intro k hk
            induction k with
            | zero => intro a ha; simp [lockFwdLoop] at ha
            | succ k ihk =>
              intro a ha
              simp only [lockFwdLoop] at ha
              split_ifs at ha with hmem
              · obtain ⟨j, hjk, hj⟩ := ihk (Nat.lt_of_succ_lt hk) a ha
                exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
              · rcases List.mem_append.mp ha with h1 | h2
                · obtain ⟨j, hjk, hj⟩ := ihk (Nat.lt_of_succ_lt hk) a h1
                  exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩
                · simp only [List.mem_singleton] at h2
                  exact ⟨k, Nat.lt_succ_self k, by rw [h2, (hmatch_loop k (Nat.lt_of_succ_lt hk)).2.1]⟩
          intro hmem
          obtain ⟨j, hjk, hj⟩ := hall (k_ex - 1) (by omega) (a_star i) hmem
          exact (hmatch_loop j (by omega)).2.2 hjk hj.symm
        have hpref_kex : (lockFwdLoop S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 k_ex).2 =
            pref_before ++ [a_star i] := by
          have : k_ex = (k_ex - 1) + 1 := by omega
          conv_lhs => rw [this]
          simp only [lockFwdLoop, hlast_act]
          rw [if_neg ha_not_before]
        have hpref_full : pref_before ++ [a_star i] <+: completePerm (lockSigmaPref S hS a_star alg i) := by
          have h1 : lockSigmaPref S hS a_star alg i =
              (lockFwdLoop S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 m).2 := by
            unfold lockSigmaPref; dsimp only; rw [hfind]
          rw [h1, ← hpref_kex]
          exact List.IsPrefix.trans
            (lockFwdLoop_prefix S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 (by omega : k_ex ≤ m))
            (List.prefix_append _ _)
        have hidx_eq : (completePerm (lockSigmaPref S hS a_star alg i)).idxOf (a_star i) = pref_before.length := by
          obtain ⟨tail, htail⟩ := hpref_full
          have heq_list : completePerm (lockSigmaPref S hS a_star alg i) = pref_before ++ (a_star i :: tail) := by
            simpa [List.append_assoc] using htail.symm
          rw [heq_list]
          have hnd : (pref_before ++ (a_star i :: tail)).Nodup := by
            rw [← heq_list]; exact completePerm_nodup (lockSigmaPref_nodup S hS a_star alg i)
          have hlt : pref_before.length < (pref_before ++ (a_star i :: tail)).length := by simp
          have hget : (pref_before ++ (a_star i :: tail))[pref_before.length]'hlt = a_star i := by simp
          have hidx := List.idxOf_getElem hnd pref_before.length hlt
          rwa [hget] at hidx
        rw [hidx_eq]
        -- Each step k < k_ex - 1 adds at most 1 element to pref_before, so pref_before.length <= k_ex - 1 <= (W_i i).card
        have hlen_le : ∀ k : ℕ, (lockFwdLoop S hS alg i t₀ (lockSimTrace S hS a_star alg t₀).2 k).2.length ≤ k := by
          intro k
          induction k with
          | zero => simp [lockFwdLoop]
          | succ k ihk =>
            simp only [lockFwdLoop]
            split_ifs
            · omega
            · simp; omega
        have hk_le_Wi : k_ex - 1 ≤ (W_i i).card := by
          have hsub_range : (Finset.range (k_ex - 1)).image (fun k => t₀ + k) ⊆ W_i i := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
            have hkl : k < k_ex - 1 := Finset.mem_range.mp hk
            rcases hmatch_loop k (by omega) with ⟨hst_k, _, hw_k⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hst_k, hw_k hkl⟩
          calc k_ex - 1 = (Finset.range (k_ex - 1)).card := (Finset.card_range _).symm
            _ = ((Finset.range (k_ex - 1)).image (fun k => t₀ + k)).card :=
                (Finset.card_image_of_injective _ (fun _ _ h => by omega)).symm
            _ ≤ (W_i i).card := Finset.card_le_card hsub_range
        exact le_trans (hlen_le (k_ex - 1)) hk_le_Wi
    calc ∑ i : Fin L, (completePerm (lockSigmaPref S hS a_star alg i)).idxOf (a_star i)
        ≤ ∑ i : Fin L, (W_i i).card := Finset.sum_le_sum fun i _ => hcard_each i
      _ = (Finset.univ.biUnion W_i).card := (Finset.card_biUnion (fun i _ j _ h => hdisj h)).symm
      _ ≤ lockSimWrongCount S hS a_star alg m := Finset.card_le_card hsub_W
  · -- Case 2: does not reach goal within m steps => at most 2*L + 1 non-wrong steps, so W0 >= L*A
    have hidx_le : ∀ i : Fin L, (completePerm (lockSigmaPref S hS a_star alg i)).idxOf (a_star i) ≤ A := by
      intro i
      have hlen := completePerm_length (lockSigmaPref_nodup S hS a_star alg i)
      have hlt := List.idxOf_lt_length_iff.mpr (completePerm_mem (lockSigmaPref S hS a_star alg i) (a_star i))
      omega
    have hsum_le_LA : ∑ i : Fin L, (completePerm (lockSigmaPref S hS a_star alg i)).idxOf (a_star i) ≤ L * A := by
      calc ∑ i : Fin L, (completePerm (lockSigmaPref S hS a_star alg i)).idxOf (a_star i)
          ≤ ∑ _i : Fin L, A := Finset.sum_le_sum fun i _ => hidx_le i
        _ = L * A := by simp
    -- Non-wrong steps strictly increase state index s.1 (which stays <= 2*L), so at most 2*L non-wrong steps!
    have hnot_goal_all : ∀ t ≤ m, (lockSimTrace S hS a_star alg t).1 ≠ .goal := by
      intro t ht hg
      have hstay : ∀ k, (lockSimTrace S hS a_star alg (t + k)).1 = .goal := by
        intro k; induction k with
        | zero => exact hg
        | succ k ihk =>
          change (lockSimTrace S hS a_star alg ((t + k) + 1)).1 = .goal
          simp [lockSimTrace, ihk]
      have := hstay (m - t)
      rw [Nat.add_sub_of_le ht] at this
      exact hgoal_m this
    have hstate_val_le : ∀ t ≤ m, ∃ s : Fin S,
        (lockSimTrace S hS a_star alg t).1 = .state s ∧ s.1 ≤ 2 * L := by
      intro t ht
      induction t with
      | zero => exact ⟨⟨0, by omega⟩, rfl, Nat.zero_le _⟩
      | succ t ih =>
        obtain ⟨s, hs, hs_le⟩ := ih (Nat.le_of_succ_le ht)
        have hne := hnot_goal_all (t + 1) ht
        have htr1 : (lockSimTrace S hS a_star alg (t + 1)).1 =
            lockNoExitStep S hS a_star s (alg t (lockSimTrace S hS a_star alg t).2 s) := by
          simp [lockSimTrace, hs]
        cases hnx : (lockSimTrace S hS a_star alg (t + 1)).1 with
        | goal => exact (hne hnx).elim
        | state s' =>
          refine ⟨s', rfl, ?_⟩
          rw [hnx] at htr1
          unfold lockNoExitStep at htr1
          dsimp only at htr1
          have hL1 : 1 ≤ L := by dsimp only [L]; unfold lockL; omega
          by_cases h0 : s.1 = 0
          · rw [dif_pos h0] at htr1
            have hv := congrArg Fin.val (AugState.state.inj htr1); dsimp only at hv; omega
          · have hle : s.1 ≤ 2 * lockL S := hs_le
            rw [dif_neg h0, dif_pos hle] at htr1
            by_cases hodd : s.1 % 2 = 1
            · rw [dif_pos hodd] at htr1
              split_ifs at htr1
              · have hv := congrArg Fin.val (AugState.state.inj htr1); dsimp only at hv; omega
              · have heq := AugState.state.inj htr1; subst heq; exact hs_le
            · rw [dif_neg hodd] at htr1
              by_cases hlast : s.1 = 2 * lockL S
              · rw [dif_pos hlast] at htr1; exact absurd htr1 (by simp)
              · rw [dif_neg hlast] at htr1
                have hv := congrArg Fin.val (AugState.state.inj htr1); dsimp only at hv; omega
    -- Count non-wrong steps in range m: each non-wrong step increases s.1 by 1
    let NW := (Finset.range m).filter fun t =>
      ¬ match (lockSimTrace S hS a_star alg t).1 with
        | .goal => False
        | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)
    have hNW_le : ∀ k ≤ m,
        ((Finset.range k).filter fun t =>
          ¬ match (lockSimTrace S hS a_star alg t).1 with
            | .goal => False
            | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)).card ≤
          match (lockSimTrace S hS a_star alg k).1 with | .goal => 2 * L | .state s => s.1 := by
      intro k hk
      induction k with
      | zero => simp [lockSimTrace]
      | succ k ih =>
        have ihk := ih (Nat.le_of_succ_le hk)
        obtain ⟨s, hs, _⟩ := hstate_val_le k (Nat.le_of_succ_le hk)
        obtain ⟨s', hs', _⟩ := hstate_val_le (k + 1) hk
        have hmono := lockSimTrace_state_mono S hS a_star alg k
        rw [hs, hs'] at hmono
        rw [hs] at ihk
        rw [hs']
        dsimp only at ihk ⊢
        let Pnw : ℕ → Prop := fun t => ¬ match (lockSimTrace S hS a_star alg t).1 with
          | .goal => False
          | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)
        change ((Finset.range (k + 1)).filter Pnw).card ≤ _
        change ((Finset.range k).filter Pnw).card ≤ _ at ihk
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hnw
        · have hnot : k ∉ (Finset.range k).filter Pnw := by simp
          rw [Finset.card_insert_of_notMem hnot]
          have hne_val : s.1 ≠ s'.1 := fun heq => hnw (by rw [hs]; exact hmono.2.2.mp heq)
          omega
        · omega
    have hNW_bound : NW.card ≤ 2 * L := by
      obtain ⟨s, hs, hs_le⟩ := hstate_val_le m le_rfl
      have h1 := hNW_le m le_rfl
      rw [hs] at h1
      exact le_trans h1 hs_le
    have hW_ge : L * A ≤ lockSimWrongCount S hS a_star alg m := by
      have hpart : lockSimWrongCount S hS a_star alg m + NW.card = m := by
        unfold lockSimWrongCount
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hun : ((Finset.range m).filter fun t =>
            match (lockSimTrace S hS a_star alg t).1 with
            | .goal => False
            | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)) ∪ NW =
            Finset.range m := by
          ext t; simp only [NW, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hp : match (lockSimTrace S hS a_star alg t).1 with
              | .goal => False
              | .state s => lockIsWrong S a_star s (alg t (lockSimTrace S hS a_star alg t).2 s)
            · exact Or.inl ⟨h, hp⟩
            · exact Or.inr ⟨h, hp⟩
        rw [hun, Finset.card_range]
      have hm_def : m = L * A + 2 * L + 1 := rfl
      omega
    exact le_trans hsum_le_LA hW_ge

-- Exact average of idxOf (completePerm (lockSigmaPref i)) (a_star i) over all a_star : Fin L → Fin A

lemma sum_lockIdx_over_tuples (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (hA : 2 ≤ A)
    (alg : DetLearner S A) (i : Fin (lockL S)) :
    ∑ a_star : Fin (lockL S) → Fin A,
      ((completePerm (lockSigmaPref S hS a_star alg i)).idxOf (a_star i) : ℝ) =
      ((A : ℝ) ^ (lockL S)) * (((A : ℝ) - 1) / 2) := by
  let L := lockL S
  have hApos : 0 < A := by omega
  have hAposR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
  -- Bijection (Fin L → Fin A) ≃ ({j : Fin L // j ≠ i} → Fin A) × Fin A
  let e : (Fin L → Fin A) ≃ (({j : Fin L // j ≠ i} → Fin A) × Fin A) :=
    { toFun := fun f => (fun j => f j.1, f i)
      invFun := fun p j => if h : j = i then p.2 else p.1 ⟨j, h⟩
      left_inv := fun f => funext fun j => by by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨g, b⟩ => Prod.ext (funext fun j => by simp [j.2]) (by simp) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner : ∀ g : {j : Fin L // j ≠ i} → Fin A,
      ∑ b : Fin A, ((completePerm (lockSigmaPref S hS (e.symm (g, b)) alg i)).idxOf b : ℝ) =
        (A : ℝ) * (((A : ℝ) - 1) / 2) := by
    intro g
    let pref0 := lockSigmaPref S hS (e.symm (g, ⟨0, hApos⟩)) alg i
    have hpref_eq : ∀ b : Fin A, lockSigmaPref S hS (e.symm (g, b)) alg i = pref0 := by
      intro b
      refine lockSigmaPref_indep S hS (e.symm (g, b)) (e.symm (g, ⟨0, hApos⟩)) alg i fun j hj => ?_
      have hne : j ≠ i := fun heq => by rw [heq] at hj; omega
      simp [e, hne]
    simp_rw [hpref_eq]
    rw [← Nat.cast_sum, sum_idxOf_completePerm (lockSigmaPref_nodup S hS _ alg i)]
    have hdvd : 2 ∣ A * (A - 1) := by
      rcases Nat.even_or_odd A with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by have : 2 * k + 1 - 1 = 2 * k := (by omega); rw [this]; ring⟩
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
    ring
  have hsum_e : ∀ g : {j : Fin L // j ≠ i} → Fin A, ∀ b : Fin A,
      e.symm (g, b) i = b := fun g b => by simp [e]
  simp_rw [hsum_e, hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  have hcard_sub : Fintype.card {j : Fin L // j ≠ i} = L - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard_sub, Nat.cast_pow]
  have hL1 : 1 ≤ L := by unfold L lockL; omega
  have hpow : (A : ℝ) ^ (L - 1) * (A : ℝ) = (A : ℝ) ^ L := by
    rw [← pow_succ, Nat.sub_add_cancel hL1]
  rw [← mul_assoc, hpow]

-- Theorem 1B main statement

theorem theorem_1B.{u} (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (hA : 2 ≤ A) (K : ℕ) (hK : 1 ≤ K)
    (alg : RandLearner.{u} S A) :
    (∀ a_star : Fin (lockL S) → Fin A,
      let M := lockMDP S hS A hA a_star
      let π_star := lockOptPol S A hA a_star
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧
      M.Vstar M.s₀ = 1 ∧ M.Rstar π_star = 1 ∧
      M.Tmax ≤ 4 * (lockL S : ℝ) * (lockM S A : ℝ) + 2 * (lockL S : ℝ) + 1 ∧
      M.Rmax ≤ Real.sqrt 108 * M.Tmax) ∧
    (∃ a_star : Fin (lockL S) → Fin A,
      (3 / 8 : ℝ) * (lockL S : ℝ) * ((A : ℝ) - 1) ≤
        expRegret (lockMDP S hS A hA a_star) alg K) := by
  have hApos : 0 < A := by omega
  have hprops := fun a_star => lockMDP_properties S hS A hA a_star
  refine ⟨fun a_star => ?_, ?_⟩
  · have h := hprops a_star
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · let L := lockL S
    let N : ℝ := (A : ℝ) ^ L
    have hNpos : 0 < N := by dsimp only [N]; positivity
    have hdet_avg : ∀ dalg : DetLearner S A,
        N * ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1)) ≤
          ∑ a_star : Fin L → Fin A, expRegretDet (lockMDP S hS A hA a_star) dalg 1 := by
      intro dalg
      calc N * ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1))
          = (3 / 4 : ℝ) * ∑ _i : Fin L, (N * (((A : ℝ) - 1) / 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = (3 / 4 : ℝ) * ∑ i : Fin L, ∑ a_star : Fin L → Fin A,
              ((completePerm (lockSigmaPref S hS a_star dalg i)).idxOf (a_star i) : ℝ) := by
            congr 1; refine Finset.sum_congr rfl fun i _ => (sum_lockIdx_over_tuples S hS A hA dalg i).symm
        _ = ∑ a_star : Fin L → Fin A, (3 / 4 : ℝ) *
              ∑ i : Fin L, ((completePerm (lockSigmaPref S hS a_star dalg i)).idxOf (a_star i) : ℝ) := by
            rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ a_star : Fin L → Fin A, (3 / 4 : ℝ) * (lockSimWrongCount S hS a_star dalg (lockM S A) : ℝ) := by
            refine Finset.sum_le_sum fun a_star _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [← Nat.cast_sum]
            exact_mod_cast lockSimWrongCount_ge_sum_idx S hS hA a_star dalg
        _ ≤ ∑ a_star : Fin L → Fin A, expRegretDet (lockMDP S hS A hA a_star) dalg 1 :=
            Finset.sum_le_sum fun a_star _ => lockMDP_expRegret_ge_three_fourths_W0 S hS A hA a_star dalg
    have hint_a : ∀ a_star : Fin L → Fin A,
        Integrable (fun ω₀ => expRegretDet (lockMDP S hS A hA a_star) (alg.act ω₀) 1) alg.ν₀ :=
      fun a_star => ((lockMDP S hS A hA a_star).integrable_rand_multiRegret
        (hprops a_star).1.1 hApos alg 1).integral_prod_left
    have hsum_ge : N * ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1)) ≤
        ∑ a_star : Fin L → Fin A, expRegret (lockMDP S hS A hA a_star) alg 1 := by
      have h1 : N * ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1)) ≤
          ∫ ω₀, (∑ a_star : Fin L → Fin A,
            expRegretDet (lockMDP S hS A hA a_star) (alg.act ω₀) 1) ∂alg.ν₀ := by
        calc N * ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1))
            = ∫ _ω₀, (N * ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1))) ∂alg.ν₀ := by simp
          _ ≤ ∫ ω₀, (∑ a_star : Fin L → Fin A,
                expRegretDet (lockMDP S hS A hA a_star) (alg.act ω₀) 1) ∂alg.ν₀ :=
              integral_mono (integrable_const _) (integrable_finset_sum _ fun a _ => hint_a a)
                (fun ω₀ => hdet_avg (alg.act ω₀))
      rw [integral_finset_sum _ fun a _ => hint_a a] at h1
      have heq_sum : ∑ a_star : Fin L → Fin A,
            ∫ ω₀, expRegretDet (lockMDP S hS A hA a_star) (alg.act ω₀) 1 ∂alg.ν₀ =
          ∑ a_star : Fin L → Fin A, expRegret (lockMDP S hS A hA a_star) alg 1 :=
        Finset.sum_congr rfl fun a _ => ((lockMDP S hS A hA a).expRegret_eq_integral_det
          (hprops a).1.1 hApos alg 1).symm
      rwa [heq_sum] at h1
    by_contra hall
    push_neg at hall
    have hlt : ∑ a_star : Fin L → Fin A, expRegret (lockMDP S hS A hA a_star) alg 1 <
        N * ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1)) := by
      let a₀ : Fin L → Fin A := fun _ => ⟨0, hApos⟩
      calc ∑ a_star : Fin L → Fin A, expRegret (lockMDP S hS A hA a_star) alg 1
          ≤ ∑ a_star : Fin L → Fin A, expRegret (lockMDP S hS A hA a_star) alg K :=
            Finset.sum_le_sum fun a _ => (lockMDP S hS A hA a).expRegret_mono_K
              (hprops a).1.1 hApos alg le_rfl hK
        _ < ∑ _a_star : Fin L → Fin A, ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1)) :=
            Finset.sum_lt_sum_of_nonempty ⟨a₀, Finset.mem_univ _⟩ (fun a _ => hall a)
        _ = N * ((3 / 8 : ℝ) * (L : ℝ) * ((A : ℝ) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    linarith

-- Section 12: Corollary 1C (Disproof of the Verbatim Burn-In-Free All-K Bound)

lemma polylog_le_quarter_pow (C p c : ℝ) (hC : 0 < C) (hp : 0 < p) (hc : 1 ≤ c) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n →
      C * (1 + Real.log (c * (n : ℝ) ^ 5)) ^ p ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) := by
  let k : ℕ := Nat.ceil p
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr hp
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let M0 : ℝ := C * ((20 * (k : ℝ) + 1) ^ k) * c ^ (1 / 20 : ℝ)
  refine ⟨M0, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ c * (n : ℝ) ^ 5 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn1
    nlinarith
  have hxpos : 0 < c * (n : ℝ) ^ 5 := by linarith
  have hlog_le : Real.log (c * (n : ℝ) ^ 5) ≤ 20 * (k : ℝ) * (c * (n : ℝ) ^ 5) ^ (1 / (20 * (k : ℝ))) := by
    have h1 : Real.log ((c * (n : ℝ) ^ 5) ^ (1 / (20 * (k : ℝ)))) ≤ (c * (n : ℝ) ^ 5) ^ (1 / (20 * (k : ℝ))) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / (20 * (k : ℝ))))]
    rw [Real.log_rpow hxpos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 20 * (k : ℝ))
    have hsimp : 20 * (k : ℝ) * (1 / (20 * (k : ℝ)) * Real.log (c * (n : ℝ) ^ 5)) =
        Real.log (c * (n : ℝ) ^ 5) := by field_simp [hkpos.ne']
    linarith
  have hrpow_ge1 : 1 ≤ (c * (n : ℝ) ^ 5) ^ (1 / (20 * (k : ℝ))) := Real.one_le_rpow hx (by positivity)
  have h1log_le : 1 + Real.log (c * (n : ℝ) ^ 5) ≤
      (20 * (k : ℝ) + 1) * (c * (n : ℝ) ^ 5) ^ (1 / (20 * (k : ℝ))) := by nlinarith
  have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log (c * (n : ℝ) ^ 5) := by linarith [Real.log_nonneg hx]
  have hpow_le : (1 + Real.log (c * (n : ℝ) ^ 5)) ^ p ≤ (1 + Real.log (c * (n : ℝ) ^ 5)) ^ k := by
    rw [← Real.rpow_natCast (1 + Real.log (c * (n : ℝ) ^ 5)) k]
    exact Real.rpow_le_rpow_of_exponent_le h1log_ge1 (Nat.le_ceil p)
  calc C * (1 + Real.log (c * (n : ℝ) ^ 5)) ^ p
      ≤ C * (1 + Real.log (c * (n : ℝ) ^ 5)) ^ k := mul_le_mul_of_nonneg_left hpow_le hC.le
    _ ≤ C * ((20 * (k : ℝ) + 1) * (c * (n : ℝ) ^ 5) ^ (1 / (20 * (k : ℝ)))) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1log_le k) hC.le
    _ = C * (((20 * (k : ℝ) + 1) ^ k) * ((c * (n : ℝ) ^ 5) ^ (1 / (20 * (k : ℝ)))) ^ k) := by
        rw [mul_pow]
    _ = C * (((20 * (k : ℝ) + 1) ^ k) * (c * (n : ℝ) ^ 5) ^ (1 / 20 : ℝ)) := by
        congr 2; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; field_simp [hkpos.ne']
    _ = M0 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast (n : ℝ) 5,
          ← Real.rpow_mul (by linarith)]
        dsimp only [M0]
        norm_num; ring

lemma admissible_Rmax_ge_one {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A)
    (hadm : M.Admissible) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star) :
    1 ≤ M.Rmax := by
  have hTmax1 : 1 ≤ M.Tmax := (M.Tmax_bounds hadm.1 hA).1
  have hbdd : BddAbove {r : ℝ | ∃ (π : DetPolicy S A) (s : Fin S), r = Real.sqrt (epSecondMoment M π s)} := by
    refine ⟨Real.sqrt 108 * M.Tmax, ?_⟩
    rintro r' ⟨π', s', rfl⟩
    calc Real.sqrt (epSecondMoment M π' s')
        ≤ Real.sqrt (108 * M.Tmax ^ 2) := Real.sqrt_le_sqrt (M.epSecondMoment_le_108 hadm.1 hA π' s')
      _ = Real.sqrt 108 * M.Tmax := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
  have hsq := M.epValue_sq_le_epSecondMoment hadm.1 hA π_star.toDet M.s₀
  rw [hopt M.s₀] at hsq
  have h2 : |M.Vstar M.s₀| ≤ Real.sqrt (epSecondMoment M π_star.toDet M.s₀) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  exact le_trans hadm.2 (le_trans h2 (le_csSup hbdd ⟨π_star.toDet, M.s₀, rfl⟩))

lemma corollary_1C_part1.{u} (alg : UniversalLearner.{u}) (C p : ℝ) (hC : 0 < C) (hp : 0 < p) :
    ∃ (A : ℕ) (_hA : 2 ≤ A) (M : SignedSSP 1 A) (π_star : StatDetPolicy 1 A),
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧ M.Rstar π_star = 1 ∧
      C * (1 + Real.log (1 * (A : ℝ) * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p *
        M.Rstar π_star * Real.sqrt (1 * (A : ℝ) * 1) <
      expRegret M (alg 1 A (by omega) M.s₀ M.r M.r_bound 1 le_rfl 1 le_rfl) 1 := by
  obtain ⟨B, hBpos, hB⟩ := polylog_le_quarter_pow C p 12 hC hp (by norm_num)
  let A : ℕ := max 8 (Nat.ceil ((8 * B) ^ (4 : ℕ)) + 1)
  have hA8 : 8 ≤ A := le_max_left _ _
  have hA2 : 2 ≤ A := by omega
  have hAR : (8 * B) ^ (4 : ℕ) < (A : ℝ) := by
    have h1 : (Nat.ceil ((8 * B) ^ (4 : ℕ)) : ℝ) + 1 ≤ (A : ℝ) := by
      exact_mod_cast le_max_right 8 (Nat.ceil ((8 * B) ^ (4 : ℕ)) + 1)
    linarith [Nat.le_ceil ((8 * B) ^ (4 : ℕ))]
  have hAposR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  let r_neg : Fin 1 → Fin A → ℝ := fun _ _ => -1
  have hr_neg : ∀ s a, |r_neg s a| ≤ 1 := fun _ _ => by norm_num [r_neg]
  let learner := alg 1 A (by omega) ⟨0, Nat.one_pos⟩ r_neg hr_neg 1 le_rfl 1 le_rfl
  have h1A := theorem_1A A hA2 1 le_rfl 1 le_rfl learner
  obtain ⟨a_star, ha_reg⟩ := h1A.2.1 rfl
  let M := singleStateMDP A hA2 1 le_rfl a_star
  let π_star : StatDetPolicy 1 A := fun _ => a_star
  have hpr := h1A.1 a_star
  refine ⟨A, hA2, M, π_star, hpr.1, hpr.2.1, hpr.2.2.1, ?_⟩
  have hTmax_ge1 : 1 ≤ M.Tmax := (M.Tmax_bounds hpr.1.1 (by omega)).1
  have hRmax1 : 1 ≤ M.Rmax := admissible_Rmax_ge_one M (by omega) hpr.1 hpr.2.1
  have harg_le : 1 * (A : ℝ) * 1 * M.Rstar π_star * M.Rmax * M.Tmax ≤ 12 * (A : ℝ) ^ 5 := by
    rw [hpr.2.2.1]
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
      calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    have hRm : M.Rmax ≤ 3 * (A : ℝ) := by have := hpr.2.2.2.2; nlinarith
    have hTm : M.Tmax ≤ 2 * (A : ℝ) := by linarith [hpr.2.2.2.1]
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hA3 : (A : ℝ) ^ 3 ≤ (A : ℝ) ^ 5 := by
      have : (A : ℝ) ^ 2 ≥ 1 := by nlinarith
      nlinarith [pow_nonneg hAposR.le 3]
    calc 1 * (A : ℝ) * 1 * 1 * M.Rmax * M.Tmax
        = (A : ℝ) * M.Rmax * M.Tmax := by ring
      _ ≤ (A : ℝ) * (3 * (A : ℝ)) * (2 * (A : ℝ)) := by
          have h1 : (A : ℝ) * M.Rmax ≤ (A : ℝ) * (3 * (A : ℝ)) := mul_le_mul_of_nonneg_left hRm hAposR.le
          exact mul_le_mul h1 hTm (by linarith) (by positivity)
      _ = 6 * (A : ℝ) ^ 3 := by ring
      _ ≤ 12 * (A : ℝ) ^ 5 := by nlinarith [pow_nonneg hAposR.le 3]
  have harg_ge1 : 1 ≤ 1 * (A : ℝ) * 1 * M.Rstar π_star * M.Rmax * M.Tmax := by
    rw [hpr.2.2.1]
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
    have h1 : 1 ≤ (A : ℝ) * M.Rmax := one_le_mul_of_one_le_of_one_le hA1 hRmax1
    have h2 : 1 ≤ (A : ℝ) * M.Rmax * M.Tmax := one_le_mul_of_one_le_of_one_le h1 hTmax_ge1
    linarith
  have hlog_mono : (1 + Real.log (1 * (A : ℝ) * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p ≤
      (1 + Real.log (12 * (A : ℝ) ^ 5)) ^ p :=
    Real.rpow_le_rpow (by linarith [Real.log_nonneg harg_ge1])
      (add_le_add_left (Real.log_le_log (by linarith) harg_le) 1) hp.le
  have hbound1 := hB A (by omega)
  have hupper : C * (1 + Real.log (1 * (A : ℝ) * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p *
      M.Rstar π_star * Real.sqrt (1 * (A : ℝ) * 1) ≤ B * (A : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hpr.2.2.1]
    have hsqrt_eq : Real.sqrt (1 * (A : ℝ) * 1) = (A : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_mul, mul_one, Real.sqrt_eq_rpow]
    rw [hsqrt_eq, mul_one]
    calc C * (1 + Real.log (1 * (A : ℝ) * 1 * 1 * M.Rmax * M.Tmax)) ^ p * (A : ℝ) ^ (1 / 2 : ℝ)
        ≤ (C * (1 + Real.log (12 * (A : ℝ) ^ 5)) ^ p) * (A : ℝ) ^ (1 / 2 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog_mono hC.le
          rw [hpr.2.2.1] at this
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hAposR.le _)
      _ ≤ (B * (A : ℝ) ^ (1 / 4 : ℝ)) * (A : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hbound1 (Real.rpow_nonneg hAposR.le _)
      _ = B * (A : ℝ) ^ (3 / 4 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hAposR]; norm_num
  have hlower : (1 / 8 : ℝ) * (A : ℝ) ≤ (3 / 8 : ℝ) * ((A / 2 : ℕ) : ℝ) := by
    have hdivR : (A : ℝ) - 1 ≤ 2 * ((A / 2 : ℕ) : ℝ) := by
      have : A ≤ 2 * (A / 2) + 1 := by omega
      have h' : (A : ℝ) ≤ 2 * ((A / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hA8R : (8 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA8
    linarith
  have hstrict : B * (A : ℝ) ^ (3 / 4 : ℝ) < (1 / 8 : ℝ) * (A : ℝ) := by
    have hA_quarter : 8 * B < (A : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((8 * B) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hAR (by norm_num)
      have h2 : ((8 * B) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 8 * B := by
        rw [← Real.rpow_natCast (8 * B) 4, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have hmul := mul_lt_mul_of_pos_right hA_quarter (Real.rpow_pos_of_pos hAposR (3 / 4 : ℝ))
    have hpow : (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) = (A : ℝ) := by
      rw [← Real.rpow_add hAposR]; norm_num
    rw [hpow] at hmul
    linarith
  exact lt_of_le_of_lt hupper (lt_of_lt_of_le hstrict (le_trans hlower ha_reg))

lemma corollary_1C_part2.{u} (alg : UniversalLearner.{u}) (C p : ℝ) (hC : 0 < C) (hp : 0 < p) :
    ∃ (S : ℕ) (_hS : 3 ≤ S) (M : SignedSSP S 2) (π_star : StatDetPolicy S 2),
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧ M.Rstar π_star = 1 ∧
      C * (1 + Real.log ((S : ℝ) * 2 * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p *
        M.Rstar π_star * Real.sqrt ((S : ℝ) * 2 * 1) <
      expRegret M (alg S 2 (by omega) M.s₀ M.r M.r_bound 1 le_rfl 1 le_rfl) 1 := by
  obtain ⟨B, hBpos, hB⟩ := polylog_le_quarter_pow C p 1000 hC hp (by norm_num)
  let S : ℕ := max 7 (Nat.ceil ((16 * B) ^ (4 : ℕ)) + 1)
  have hS7 : 7 ≤ S := le_max_left _ _
  have hS3 : 3 ≤ S := by omega
  have hSR : (16 * B) ^ (4 : ℕ) < (S : ℝ) := by
    have h1 : (Nat.ceil ((16 * B) ^ (4 : ℕ)) : ℝ) + 1 ≤ (S : ℝ) := by
      exact_mod_cast le_max_right 7 (Nat.ceil ((16 * B) ^ (4 : ℕ)) + 1)
    linarith [Nat.le_ceil ((16 * B) ^ (4 : ℕ))]
  have hSposR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hr_lock : ∀ s a, |lockReward S 2 s a| ≤ 1 := fun s a => by unfold lockReward; split_ifs <;> norm_num
  let learner := alg S 2 (by omega) ⟨0, by omega⟩ (lockReward S 2) hr_lock 1 le_rfl 1 le_rfl
  have h1B := theorem_1B S hS3 2 le_rfl 1 le_rfl learner
  obtain ⟨a_star, ha_reg⟩ := h1B.2
  let M := lockMDP S hS3 2 le_rfl a_star
  let π_star := lockOptPol S 2 le_rfl a_star
  have hpr := h1B.1 a_star
  refine ⟨S, hS3, M, π_star, hpr.1, hpr.2.1, hpr.2.2.2.1, ?_⟩
  have hTmax_ge1 : 1 ≤ M.Tmax := (M.Tmax_bounds hpr.1.1 (by omega)).1
  have hRmax1 : 1 ≤ M.Rmax := admissible_Rmax_ge_one M (by omega) hpr.1 hpr.2.1
  have hL_le : (lockL S : ℝ) ≤ (S : ℝ) / 2 := by
    have : 2 * lockL S ≤ S := by unfold lockL; omega
    have h' : 2 * (lockL S : ℝ) ≤ (S : ℝ) := by exact_mod_cast this
    linarith
  have hTmax_le : M.Tmax ≤ 5 * (S : ℝ) ^ 2 := by
    have hm_le : (lockM S 2 : ℝ) ≤ 2 * (S : ℝ) + 1 := by
      have : lockM S 2 = 4 * lockL S + 1 := by unfold lockM; omega
      have h1 : 2 * lockL S ≤ S := by unfold lockL; omega
      have h2 : lockM S 2 ≤ 2 * S + 1 := by omega
      exact_mod_cast h2
    have hS7R : (7 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS7
    have h1 := hpr.2.2.2.2.1
    have hmul : 4 * (lockL S : ℝ) * (lockM S 2 : ℝ) ≤ 2 * (S : ℝ) * (2 * (S : ℝ) + 1) := by
      have : 4 * (lockL S : ℝ) ≤ 2 * (S : ℝ) := by linarith
      nlinarith [(Nat.cast_nonneg (lockL S) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (lockM S 2) : (0 : ℝ) ≤ _)]
    nlinarith
  have hRmax_le : M.Rmax ≤ 55 * (S : ℝ) ^ 2 := by
    have hsq108 : Real.sqrt 108 ≤ 11 := by
      calc Real.sqrt 108 ≤ Real.sqrt (11 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 11 := Real.sqrt_sq (by norm_num)
    have h1 := hpr.2.2.2.2.2
    nlinarith
  have harg_le : (S : ℝ) * 2 * 1 * M.Rstar π_star * M.Rmax * M.Tmax ≤ 1000 * (S : ℝ) ^ 5 := by
    rw [hpr.2.2.2.1]
    calc (S : ℝ) * 2 * 1 * 1 * M.Rmax * M.Tmax
        = 2 * (S : ℝ) * M.Rmax * M.Tmax := by ring
      _ ≤ 2 * (S : ℝ) * (55 * (S : ℝ) ^ 2) * (5 * (S : ℝ) ^ 2) := by
          have h1 : 2 * (S : ℝ) * M.Rmax ≤ 2 * (S : ℝ) * (55 * (S : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hRmax_le (by positivity)
          exact mul_le_mul h1 hTmax_le (by linarith) (by positivity)
      _ = 550 * (S : ℝ) ^ 5 := by ring
      _ ≤ 1000 * (S : ℝ) ^ 5 := by nlinarith [pow_nonneg hSposR.le 5]
  have harg_ge1 : 1 ≤ (S : ℝ) * 2 * 1 * M.Rstar π_star * M.Rmax * M.Tmax := by
    rw [hpr.2.2.2.1]
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
    have h1 : 1 ≤ (S : ℝ) * M.Rmax := one_le_mul_of_one_le_of_one_le hS1 hRmax1
    have h2 : 1 ≤ (S : ℝ) * M.Rmax * M.Tmax := one_le_mul_of_one_le_of_one_le h1 hTmax_ge1
    linarith
  have hlog_mono : (1 + Real.log ((S : ℝ) * 2 * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p ≤
      (1 + Real.log (1000 * (S : ℝ) ^ 5)) ^ p :=
    Real.rpow_le_rpow (by linarith [Real.log_nonneg harg_ge1])
      (add_le_add_left (Real.log_le_log (by linarith) harg_le) 1) hp.le
  have hbound1 := hB S (by omega)
  have hupper : C * (1 + Real.log ((S : ℝ) * 2 * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p *
      M.Rstar π_star * Real.sqrt ((S : ℝ) * 2 * 1) ≤ 2 * B * (S : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hpr.2.2.2.1]
    simp only [mul_one]
    have hsqrt_le : Real.sqrt ((S : ℝ) * 2) ≤ 2 * (S : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hSposR.le, Real.sqrt_eq_rpow (S : ℝ)]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      nlinarith [Real.rpow_nonneg hSposR.le (1 / 2 : ℝ)]
    have hlog1000_nn : 0 ≤ 1 + Real.log (1000 * (S : ℝ) ^ 5) := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
      have h1000 : (1 : ℝ) ≤ 1000 * (S : ℝ) ^ 5 := by
        have : (1 : ℝ) ≤ (S : ℝ) ^ 5 := one_le_pow₀ hS1; linarith
      linarith [Real.log_nonneg h1000]
    calc C * (1 + Real.log ((S : ℝ) * 2 * M.Rmax * M.Tmax)) ^ p * Real.sqrt ((S : ℝ) * 2)
        ≤ (C * (1 + Real.log (1000 * (S : ℝ) ^ 5)) ^ p) * (2 * (S : ℝ) ^ (1 / 2 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hlog_mono hC.le
          rw [hpr.2.2.2.1] at h1
          simp only [mul_one] at h1
          exact mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg hlog1000_nn _))
      _ ≤ (B * (S : ℝ) ^ (1 / 4 : ℝ)) * (2 * (S : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hbound1 (by positivity)
      _ = 2 * B * ((S : ℝ) ^ (1 / 4 : ℝ) * (S : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * B * (S : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hSposR]; norm_num
  have hlower : (1 / 8 : ℝ) * (S : ℝ) ≤ (3 / 8 : ℝ) * (lockL S : ℝ) * ((2 : ℝ) - 1) := by
    have hSR_le : (S : ℝ) - 2 ≤ 2 * (lockL S : ℝ) := by
      have : S ≤ 2 * lockL S + 2 := by unfold lockL; omega
      have h' : (S : ℝ) ≤ 2 * (lockL S : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hS7R : (7 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS7
    linarith
  have hstrict : 2 * B * (S : ℝ) ^ (3 / 4 : ℝ) < (1 / 8 : ℝ) * (S : ℝ) := by
    have hS_quarter : 16 * B < (S : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((16 * B) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) < (S : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hSR (by norm_num)
      have h2 : ((16 * B) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 16 * B := by
        rw [← Real.rpow_natCast (16 * B) 4, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have hmul := mul_lt_mul_of_pos_right hS_quarter (Real.rpow_pos_of_pos hSposR (3 / 4 : ℝ))
    have hpow : (S : ℝ) ^ (1 / 4 : ℝ) * (S : ℝ) ^ (3 / 4 : ℝ) = (S : ℝ) := by
      rw [← Real.rpow_add hSposR]; norm_num
    rw [hpow] at hmul
    linarith
  exact lt_of_le_of_lt hupper (lt_of_lt_of_le hstrict (le_trans hlower ha_reg))

theorem corollary_1C.{u} (alg : UniversalLearner.{u}) (C p : ℝ) (hC : 0 < C) (hp : 0 < p) :
    (∃ (A : ℕ) (_hA : 2 ≤ A) (M : SignedSSP 1 A) (π_star : StatDetPolicy 1 A),
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧ M.Rstar π_star = 1 ∧
      C * (1 + Real.log (1 * (A : ℝ) * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p *
        M.Rstar π_star * Real.sqrt (1 * (A : ℝ) * 1) <
      expRegret M (alg 1 A (by omega) M.s₀ M.r M.r_bound 1 le_rfl 1 le_rfl) 1) ∧
    (∃ (S : ℕ) (_hS : 3 ≤ S) (M : SignedSSP S 2) (π_star : StatDetPolicy S 2),
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧ M.Rstar π_star = 1 ∧
      C * (1 + Real.log ((S : ℝ) * 2 * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p *
        M.Rstar π_star * Real.sqrt ((S : ℝ) * 2 * 1) <
      expRegret M (alg S 2 (by omega) M.s₀ M.r M.r_bound 1 le_rfl 1 le_rfl) 1) :=
  ⟨corollary_1C_part1 alg C p hC hp, corollary_1C_part2 alg C p hC hp⟩

end FrontierRL.SignedSSP387

-- ===== Stage3_Concentration.lean =====
namespace FrontierRL.SignedSSP387

-- Section 13: Elementary Bernstein MGF Bound and Optimal Parameter

lemma exp_le_bernstein {x B θ : ℝ} (hB : 0 < B) (hx : |x| ≤ B) (hθ0 : 0 < θ) (hθB : θ * B < 3) :
    Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * B / 3))) * x ^ 2 := by
  let u := θ * x
  let c := θ * B
  have hc_pos : 0 < c := mul_pos hθ0 hB
  have hc_lt3 : c < 3 := hθB
  have h1c_pos : 0 < 1 - c / 3 := by linarith
  have hu_le_c : |u| ≤ c := by
    dsimp only [u, c]; rw [abs_mul, abs_of_pos hθ0]
    exact mul_le_mul_of_nonneg_left hx hθ0.le
  have hquad_eq : (θ ^ 2 / (2 * (1 - θ * B / 3))) * x ^ 2 = u ^ 2 / (2 * (1 - c / 3)) := by
    dsimp only [u, c]; ring
  rw [hquad_eq]
  change Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - c / 3))
  by_cases hu0 : u ≤ 0
  · -- Case u <= 0: exp u <= 1 + u + u^2 / 2 <= 1 + u + u^2 / (2 * (1 - c/3))
    let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 - Real.exp t
    have hgd : ∀ t : ℝ, HasDerivAt g (1 + t - Real.exp t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          have hmul := (hasDerivAt_id t).mul (hasDerivAt_id t)
          convert hmul using 1
          · funext s; simp [sq]
          · simp; ring
        convert hp.div_const (2 : ℝ) using 1; ring
      have h3 := (h1.add h2).sub (Real.hasDerivAt_exp t)
      exact h3
    have hanti : AntitoneOn g (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
      · exact (((continuous_const.add continuous_id).add
          ((continuous_pow 2).div_const 2)).sub Real.continuous_exp).continuousOn
      · intro t _; exact (hgd t).differentiableAt.differentiableWithinAt
      · intro t _
        rw [(hgd t).deriv]
        linarith [Real.add_one_le_exp t]
    have hg0 : g 0 ≤ g u := hanti ⟨le_refl u, hu0⟩ ⟨hu0, le_refl 0⟩ hu0
    have hval0 : g 0 = 0 := by simp [g]
    have hexp_half : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      dsimp only [g] at hg0 hval0; linarith
    have hdiv_le : u ^ 2 / 2 ≤ u ^ 2 / (2 * (1 - c / 3)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
      have : 0 ≤ u ^ 2 * c := by positivity
      nlinarith
    linarith
  · -- Case u > 0: u <= c < 3, prove (1 - u/3)(exp u - 1 - u) - u^2 / 2 <= 0 via 3 derivatives
    push_neg at hu0
    have hu_le : u ≤ c := (abs_le.mp hu_le_c).2
    have h1u_pos : 0 < 1 - u / 3 := by linarith
    let h : ℝ → ℝ := fun t => (1 - t / 3) * Real.exp t - 1 - 2 / 3 * t - t ^ 2 / 6
    let h1 : ℝ → ℝ := fun t => (2 / 3 - t / 3) * Real.exp t - 2 / 3 - t / 3
    let h2 : ℝ → ℝ := fun t => (1 / 3 - t / 3) * Real.exp t - 1 / 3
    have hd_h : ∀ t : ℝ, HasDerivAt h (h1 t) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => 1 - s / 3) (-1 / 3) t := by
        have := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (3 : ℝ))
        convert this using 1; ring
      have hb := ha.mul (Real.hasDerivAt_exp t)
      have hc : HasDerivAt (fun s : ℝ => 2 / 3 * s) (2 / 3) t := by
        simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
      have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 6) (t / 3) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          have hmul := (hasDerivAt_id t).mul (hasDerivAt_id t)
          convert hmul using 1
          · funext s; simp [sq]
          · simp; ring
        convert hp.div_const (6 : ℝ) using 1; ring
      convert ((hb.sub (hasDerivAt_const t (1 : ℝ))).sub hc).sub hd using 1
      dsimp only [h1]; ring
    have hd_h1 : ∀ t : ℝ, HasDerivAt h1 (h2 t) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => 2 / 3 - s / 3) (-1 / 3) t := by
        have := (hasDerivAt_const t (2 / 3 : ℝ)).sub ((hasDerivAt_id t).div_const (3 : ℝ))
        convert this using 1; ring
      have hb := ha.mul (Real.hasDerivAt_exp t)
      have hc : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) t := by
        simpa using (hasDerivAt_id t).div_const (3 : ℝ)
      convert (hb.sub (hasDerivAt_const t (2 / 3 : ℝ))).sub hc using 1
      dsimp only [h2]; ring
    have hd_h2 : ∀ t : ℝ, HasDerivAt h2 (-(t / 3) * Real.exp t) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => 1 / 3 - s / 3) (-1 / 3) t := by
        have := (hasDerivAt_const t (1 / 3 : ℝ)).sub ((hasDerivAt_id t).div_const (3 : ℝ))
        convert this using 1; ring
      have hb := (ha.mul (Real.hasDerivAt_exp t)).sub (hasDerivAt_const t (1 / 3 : ℝ))
      convert hb using 1; ring
    have h2_le0 : ∀ t ∈ Set.Icc (0 : ℝ) u, h2 t ≤ 0 := by
      have hanti2 : AntitoneOn h2 (Set.Icc 0 u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
        · exact (((continuous_const.sub (continuous_id.div_const 3)).mul Real.continuous_exp).sub
            continuous_const).continuousOn
        · intro t _; exact (hd_h2 t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hd_h2 t).deriv]
          rw [interior_Icc] at ht
          have : 0 ≤ (t / 3) * Real.exp t := mul_nonneg (by linarith [ht.1]) (Real.exp_pos t).le
          linarith
      intro t ht
      have hle := hanti2 ⟨le_refl 0, hu0.le⟩ ht ht.1
      have h20 : h2 0 = 0 := by simp [h2]
      linarith
    have h1_le0 : ∀ t ∈ Set.Icc (0 : ℝ) u, h1 t ≤ 0 := by
      have hanti1 : AntitoneOn h1 (Set.Icc 0 u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
        · exact ((((continuous_const.sub (continuous_id.div_const 3)).mul Real.continuous_exp).sub
            continuous_const).sub (continuous_id.div_const 3)).continuousOn
        · intro t _; exact (hd_h1 t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hd_h1 t).deriv]
          exact h2_le0 t (interior_subset ht)
      intro t ht
      have hle := hanti1 ⟨le_refl 0, hu0.le⟩ ht ht.1
      have h10 : h1 0 = 0 := by simp [h1]
      linarith
    have h_le0 : h u ≤ 0 := by
      have hanti0 : AntitoneOn h (Set.Icc 0 u) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) ?_ ?_ ?_
        · exact (((((continuous_const.sub (continuous_id.div_const 3)).mul Real.continuous_exp).sub
            continuous_const).sub (continuous_const.mul continuous_id)).sub
            ((continuous_pow 2).div_const 6)).continuousOn
        · intro t _; exact (hd_h t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hd_h t).deriv]
          exact h1_le0 t (interior_subset ht)
      have hle := hanti0 ⟨le_refl 0, hu0.le⟩ ⟨hu0.le, le_refl u⟩ hu0.le
      have h00 : h 0 = 0 := by simp [h]
      linarith
    have hprod_le : (1 - u / 3) * (Real.exp u - 1 - u) ≤ u ^ 2 / 2 := by
      dsimp only [h] at h_le0; linarith
    have hexp_u : Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - u / 3)) := by
      have hdiv : Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - u / 3)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hdiv_le : u ^ 2 / (2 * (1 - u / 3)) ≤ u ^ 2 / (2 * (1 - c / 3)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ u ^ 2 * (c - u) := mul_nonneg (sq_nonneg u) (by linarith)
      nlinarith
    linarith

lemma mgf_dist_le_bernstein {S : ℕ} {q : AugState S → ℝ} (hq : IsDist q)
    {f : AugState S → ℝ} (hmean : dot q f = 0) {B v θ : ℝ}
    (hB : 0 < B) (hbound : ∀ y, |f y| ≤ B) (hvar : dot q (fun y => (f y) ^ 2) ≤ v)
    (hθ0 : 0 < θ) (hθB : θ * B < 3) :
    dot q (fun y => Real.exp (θ * f y)) ≤
      Real.exp ((θ ^ 2 / (2 * (1 - θ * B / 3))) * v) := by
  let ψ := θ ^ 2 / (2 * (1 - θ * B / 3))
  have hψ_nn : 0 ≤ ψ := by
    dsimp only [ψ]
    have hden : 0 < 1 - θ * B / 3 := by linarith
    exact div_nonneg (sq_nonneg θ) (by linarith)
  have hpt : ∀ y : AugState S,
      q y * Real.exp (θ * f y) ≤ q y * (1 + θ * f y + ψ * (f y) ^ 2) := fun y =>
    mul_le_mul_of_nonneg_left (exp_le_bernstein hB (hbound y) hθ0 hθB) (hq.1 y)
  have hsum : dot q (fun y => Real.exp (θ * f y)) ≤ 1 + ψ * v := by
    calc dot q (fun y => Real.exp (θ * f y))
        ≤ ∑ y : AugState S, q y * (1 + θ * f y + ψ * (f y) ^ 2) := Finset.sum_le_sum fun y _ => hpt y
      _ = ∑ y : AugState S, (q y * 1 + θ * (q y * f y) + ψ * (q y * (f y) ^ 2)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ y : AugState S, q y) + θ * dot q f + ψ * dot q (fun y => (f y) ^ 2) := by
          simp only [Finset.sum_add_distrib, mul_one, ← Finset.mul_sum, dot]
      _ = 1 + ψ * dot q (fun y => (f y) ^ 2) := by rw [hq.2, hmean]; ring
      _ ≤ 1 + ψ * v := by linarith [mul_le_mul_of_nonneg_left hvar hψ_nn]
  exact le_trans hsum (by linarith [Real.add_one_le_exp (ψ * v)])

lemma bernstein_opt_theta {B V ι : ℝ} (hB : 0 < B) (hV : 0 < V) (hι : 0 < ι) :
    let a := Real.sqrt (2 * V * ι)
    let D := V + B * a / 3
    let θ := a / D
    0 < θ ∧ θ * B < 3 ∧
    -θ * (a + B * ι / 3) + (θ ^ 2 / (2 * (1 - θ * B / 3))) * V = -ι := by
  intro a D θ
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * V * ι := Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hθ_pos : 0 < θ := div_pos ha_pos hD_pos
  have hθB_lt : θ * B < 3 := by
    dsimp only [θ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]
    dsimp only [D]
    linarith
  have h1sub : 1 - θ * B / 3 = V / D := by
    dsimp only [θ, D]
    field_simp [hD_pos.ne']
    ring
  have hval : -θ * (a + B * ι / 3) + (θ ^ 2 / (2 * (1 - θ * B / 3))) * V = -ι := by
    rw [h1sub]
    dsimp only [θ]
    field_simp [hD_pos.ne', hV.ne']
    have hD_def : D = V + B * a / 3 := rfl
    nlinarith [ha_sq, hD_def]
  exact ⟨hθ_pos, hθB_lt, hval⟩

-- Section 14: I.I.D. Bernstein Inequalities and Lemma 3.1

lemma bernstein_pi_one_sided {S : ℕ} {q : AugState S → ℝ} (hq : IsDist q)
    {f : AugState S → ℝ} (hmean : dot q f = 0) {B v ι : ℝ}
    (hB : 0 < B) (hbound : ∀ y, |f y| ≤ B) (hv_nn : 0 ≤ v)
    (hvar : dot q (fun y => (f y) ^ 2) ≤ v) (n : ℕ) (hn : 1 ≤ n) (hι : 0 < ι) :
    (Measure.pi (fun _ : Fin n => distMeasure q))
      {w : Fin n → AugState S | Real.sqrt (2 * (n : ℝ) * v * ι) + B * ι / 3 ≤ ∑ k : Fin n, f (w k)} ≤
      ENNReal.ofReal (Real.exp (-ι)) := by
  let μ := Measure.pi (fun _ : Fin n => distMeasure q)
  haveI : IsProbabilityMeasure (distMeasure q) := isProbabilityMeasure_distMeasure hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : ℝ := Real.sqrt (2 * (n : ℝ) * v * ι) + B * ι / 3
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  by_cases hv0 : v = 0
  · -- Zero-variance case: every y with q y > 0 has f y = 0, so sum = 0 < t a.s.
    have hf0 : ∀ y : AugState S, q y ≠ 0 → f y = 0 := by
      intro y hqy
      have hq_pos : 0 < q y := lt_of_le_of_ne (hq.1 y) (Ne.symm hqy)
      have hle0 : q y * (f y) ^ 2 ≤ 0 := by
        calc q y * (f y) ^ 2 ≤ ∑ z : AugState S, q z * (f z) ^ 2 :=
              Finset.single_le_sum (fun z _ => mul_nonneg (hq.1 z) (sq_nonneg _)) (Finset.mem_univ y)
          _ = dot q (fun z => (f z) ^ 2) := rfl
          _ ≤ 0 := by rwa [hv0] at hvar
      have hsq0 : (f y) ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle0 hq_pos) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hzero : μ {w : Fin n → AugState S | t ≤ ∑ k : Fin n, f (w k)} = 0 := by
      rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_fintype]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hmem : t ≤ ∑ k : Fin n, f (w k)
      · have hex : ∃ k : Fin n, q (w k) = 0 := by
          by_contra hall
          push_neg at hall
          have hsum0 : ∑ k : Fin n, f (w k) = 0 := Finset.sum_eq_zero fun k _ => hf0 (w k) (hall k)
          linarith
        rcases hex with ⟨k₀, hk₀⟩
        have hμw : μ {w} = 0 := by
          dsimp only [μ]
          rw [measure_pi_singleton]
          refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
          rw [distMeasure_singleton, hk₀, ENNReal.ofReal_zero]
        rw [hμw, mul_zero]
      · simp [Set.indicator, hmem]
    rw [hzero]; exact zero_le _
  · -- Positive-variance case: use optimal theta and Markov's inequality
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    have hV_pos : 0 < (n : ℝ) * v := mul_pos hn_pos hv_pos
    obtain ⟨hθ0, hθB, hopt⟩ := bernstein_opt_theta hB hV_pos hι
    let a := Real.sqrt (2 * ((n : ℝ) * v) * ι)
    let D := (n : ℝ) * v + B * a / 3
    let θ := a / D
    let ψ := θ ^ 2 / (2 * (1 - θ * B / 3))
    have hmgf_one := mgf_dist_le_bernstein hq hmean hB hbound hvar hθ0 hθB
    -- Factor product MGF over Fin n
    have hmgf_prod : ∑ w : Fin n → AugState S, (μ {w}).toReal * Real.exp (θ * ∑ k : Fin n, f (w k)) ≤
        Real.exp (ψ * ((n : ℝ) * v)) := by
      have hterm : ∀ w : Fin n → AugState S,
          (μ {w}).toReal * Real.exp (θ * ∑ k : Fin n, f (w k)) =
            ∏ k : Fin n, (q (w k) * Real.exp (θ * f (w k))) := by
        intro w
        have hμw : (μ {w}).toReal = ∏ k : Fin n, q (w k) := by
          dsimp only [μ]
          rw [measure_pi_singleton, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [distMeasure_singleton, ENNReal.toReal_ofReal (hq.1 _)]
        rw [hμw, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (y : AugState S) => q y * Real.exp (θ * f y))]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hdot_nn : 0 ≤ dot q (fun y => Real.exp (θ * f y)) :=
        Finset.sum_nonneg fun y _ => mul_nonneg (hq.1 y) (Real.exp_pos _).le
      calc (dot q (fun y => Real.exp (θ * f y))) ^ n
          ≤ (Real.exp (ψ * v)) ^ n := pow_le_pow_left₀ hdot_nn hmgf_one n
        _ = Real.exp (ψ * ((n : ℝ) * v)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    -- Markov's inequality on finite sum
    have hmarkov : (μ {w : Fin n → AugState S | t ≤ ∑ k : Fin n, f (w k)}).toReal ≤ Real.exp (-ι) := by
      have hmeas_sum : (μ {w : Fin n → AugState S | t ≤ ∑ k : Fin n, f (w k)}).toReal =
          ∑ w : Fin n → AugState S, if t ≤ ∑ k : Fin n, f (w k) then (μ {w}).toReal else 0 := by
        have h1 : μ {w : Fin n → AugState S | t ≤ ∑ k : Fin n, f (w k)} =
            ∑ w : Fin n → AugState S, if t ≤ ∑ k : Fin n, f (w k) then μ {w} else 0 := by
          rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_fintype]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hmem : t ≤ ∑ k : Fin n, f (w k) <;> simp [Set.indicator, hmem]
        rw [h1, ENNReal.toReal_sum (fun w _ => by split_ifs <;> [exact measure_ne_top _ _; exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
      rw [hmeas_sum]
      have hle_exp : ∑ w : Fin n → AugState S, (if t ≤ ∑ k : Fin n, f (w k) then (μ {w}).toReal else 0) ≤
          Real.exp (-θ * t) * ∑ w : Fin n → AugState S, (μ {w}).toReal * Real.exp (θ * ∑ k : Fin n, f (w k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hmem : t ≤ ∑ k : Fin n, f (w k)
        · rw [if_pos hmem]
          have h1 : 1 ≤ Real.exp (-θ * t) * Real.exp (θ * ∑ k : Fin n, f (w k)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
          have hmul := mul_le_mul_of_nonneg_left h1 (@ENNReal.toReal_nonneg (μ {w}))
          nlinarith
        · rw [if_neg hmem]
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      have hprod_le := le_trans hle_exp (mul_le_mul_of_nonneg_left hmgf_prod (Real.exp_pos _).le)
      rw [← Real.exp_add] at hprod_le
      have hexp_eq : -θ * t + ψ * ((n : ℝ) * v) = -ι := by
        have ht_eq : t = a + B * ι / 3 := by dsimp only [t, a]; ring_nf
        rw [ht_eq]; exact hopt
      rwa [hexp_eq] at hprod_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hmarkov

lemma bernstein_pi_two_sided {S : ℕ} {q : AugState S → ℝ} (hq : IsDist q)
    {f : AugState S → ℝ} (hmean : dot q f = 0) {B v ι : ℝ}
    (hB : 0 < B) (hbound : ∀ y, |f y| ≤ B) (hv_nn : 0 ≤ v)
    (hvar : dot q (fun y => (f y) ^ 2) ≤ v) (n : ℕ) (hn : 1 ≤ n) (hι : 0 < ι) :
    (Measure.pi (fun _ : Fin n => distMeasure q))
      {w : Fin n → AugState S | Real.sqrt (2 * (n : ℝ) * v * ι) + B * ι / 3 ≤ |∑ k : Fin n, f (w k)|} ≤
      ENNReal.ofReal (2 * Real.exp (-ι)) := by
  let t := Real.sqrt (2 * (n : ℝ) * v * ι) + B * ι / 3
  have hsub : {w : Fin n → AugState S | t ≤ |∑ k : Fin n, f (w k)|} ⊆
      {w | t ≤ ∑ k : Fin n, f (w k)} ∪ {w | t ≤ ∑ k : Fin n, (-f (w k))} := by
    intro w hw
    rw [Set.mem_setOf_eq, le_abs] at hw
    rcases hw with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by simpa [Finset.sum_neg_distrib] using hneg)
  have hpos_b := bernstein_pi_one_sided hq hmean hB hbound hv_nn hvar n hn hι
  have hneg_mean : dot q (fun y => -f y) = 0 := by
    unfold dot; simp_rw [mul_neg, Finset.sum_neg_distrib]; rw [← dot, hmean, neg_zero]
  have hneg_b := bernstein_pi_one_sided hq hneg_mean hB (fun y => by rw [abs_neg]; exact hbound y)
    hv_nn (by simpa using hvar) n hn hι
  calc (Measure.pi (fun _ : Fin n => distMeasure q)) {w | t ≤ |∑ k : Fin n, f (w k)|}
      ≤ (Measure.pi (fun _ : Fin n => distMeasure q))
          ({w | t ≤ ∑ k : Fin n, f (w k)} ∪ {w | t ≤ ∑ k : Fin n, (-f (w k))}) :=
        measure_mono hsub
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-ι)) + ENNReal.ofReal (Real.exp (-ι)) := add_le_add hpos_b hneg_b
    _ = ENNReal.ofReal (2 * Real.exp (-ι)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

-- Empirical transition distribution from a sequence of length n

noncomputable def empDist {S : ℕ} (n : ℕ) (seq : ℕ → AugState S) : AugState S → ℝ :=
  if n = 0 then fun y => if y = .goal then 1 else 0
  else fun y => (((Finset.range n).filter (fun k => seq k = y)).card : ℝ) / (n : ℝ)

lemma empDist_isDist {S : ℕ} (n : ℕ) (seq : ℕ → AugState S) : IsDist (empDist n seq) := by
  unfold empDist
  by_cases h0 : n = 0
  · rw [if_pos h0]
    refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_ite_eq']; simp
  · rw [if_neg h0]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine ⟨fun y => div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hcard : ∑ y : AugState S, ((Finset.range n).filter (fun k => seq k = y)).card = n := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := seq) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.card_range]
    rw [hcard, div_self hn_pos.ne']

lemma empDist_dot {S : ℕ} {n : ℕ} (hn : 1 ≤ n) (seq : ℕ → AugState S) (f : AugState S → ℝ) :
    dot (empDist n seq) f = (∑ k ∈ Finset.range n, f (seq k)) / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  unfold dot empDist
  rw [if_neg hn0]
  have h1 : ∀ y : AugState S,
      (((Finset.range n).filter (fun k => seq k = y)).card : ℝ) / (n : ℝ) * f y =
        (∑ k ∈ (Finset.range n).filter (fun k => seq k = y), f (seq k)) / (n : ℝ) := by
    intro y
    have hcongr : ∑ k ∈ (Finset.range n).filter (fun k => seq k = y), f (seq k) =
        ∑ _k ∈ (Finset.range n).filter (fun k => seq k = y), f y :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
  simp_rw [h1, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]

-- Good-event predicates (E1), (E2), (E3) of Lemma 3.1

def EventE1 {S : ℕ} (q qhat : AugState S → ℝ) (n : ℕ) (ι : ℝ) (s' : AugState S) : Prop :=
  |qhat s' - q s'| ≤ Real.sqrt (2 * q s' * ι / ((max n 1 : ℕ) : ℝ)) + ι / (3 * ((max n 1 : ℕ) : ℝ))

def EventE2 {S : ℕ} (q qhat : AugState S → ℝ) (n : ℕ) (ι Rstar : ℝ) (v : AugState S → ℝ) : Prop :=
  |dot qhat v - dot q v| ≤
    Real.sqrt (2 * varDist q v * ι / ((max n 1 : ℕ) : ℝ)) + 2 * Rstar * ι / (3 * ((max n 1 : ℕ) : ℝ))

def EventE3 {S : ℕ} (q qhat : AugState S → ℝ) (n : ℕ) (ι Rstar : ℝ) (v : AugState S → ℝ) : Prop :=
  varDist q v - dot qhat (fun y => (v y - dot q v) ^ 2) ≤
    Real.sqrt (8 * Rstar ^ 2 * varDist q v * ι / ((max n 1 : ℕ) : ℝ)) +
      4 * Rstar ^ 2 * ι / (3 * ((max n 1 : ℕ) : ℝ))

-- Helper: reduce infMeasure probability of a prefix event to Measure.pi

lemma infMeasure_prefix_set {S : ℕ} {q : AugState S → ℝ} [IsProbabilityMeasure (distMeasure q)] (n : ℕ)
    (P : (Fin n → AugState S) → Prop) :
    (infMeasure (distMeasure q)) {seq : ℕ → AugState S | P (prefixEnv n seq)} =
      (Measure.pi (fun _ : Fin n => distMeasure q)) {w : Fin n → AugState S | P w} := by
  have hmp := measurePreserving_prefixEnv (distMeasure q) n
  have hpre : {seq : ℕ → AugState S | P (prefixEnv n seq)} = prefixEnv n ⁻¹' {w | P w} := rfl
  rw [hpre]
  exact hmp.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet)

-- Lemma 3.1 Part 1: Entrywise Bernstein concentration (E1)

lemma lemma31_part1 {S : ℕ} {q : AugState S → ℝ} (hq : IsDist q) [IsProbabilityMeasure (distMeasure q)]
    {n : ℕ} (hn : 1 ≤ n) {ι : ℝ} (hι : 1 ≤ ι) (s' : AugState S) :
    (infMeasure (distMeasure q)) {seq : ℕ → AugState S | ¬ EventE1 q (empDist n seq) n ι s'} ≤
      ENNReal.ofReal (2 * Real.exp (-ι)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmax : ((max n 1 : ℕ) : ℝ) = (n : ℝ) := by rw [max_eq_left hn]
  let f : AugState S → ℝ := fun y => (if y = s' then (1 : ℝ) else 0) - q s'
  have hmean : dot q f = 0 := by
    unfold dot f
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
    rw [Finset.sum_eq_single s']
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hbound : ∀ y, |f y| ≤ 1 := by
    intro y; dsimp only [f]
    have hq0 := hq.1 s'
    have hq1 : q s' ≤ 1 := by
      calc q s' ≤ ∑ z : AugState S, q z := Finset.single_le_sum (fun z _ => hq.1 z) (Finset.mem_univ s')
        _ = 1 := hq.2
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hvar : dot q (fun y => (f y) ^ 2) ≤ q s' := by
    have hq0 := hq.1 s'
    have hq1 : q s' ≤ 1 := by
      calc q s' ≤ ∑ z : AugState S, q z := Finset.single_le_sum (fun z _ => hq.1 z) (Finset.mem_univ s')
        _ = 1 := hq.2
    have hdot_sq : dot q (fun y => (f y) ^ 2) = q s' * (1 - q s') := by
      have hexp : ∀ y : AugState S, (f y) ^ 2 = (if y = s' then (1 : ℝ) else 0) - 2 * q s' * (if y = s' then 1 else 0) + (q s') ^ 2 := by
        intro y; dsimp only [f]; split_ifs <;> ring
      unfold dot
      simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
      have hs1 : ∑ y : AugState S, q y * (if y = s' then (1 : ℝ) else 0) = q s' := by
        rw [Finset.sum_eq_single s']
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : ∑ y : AugState S, q y * (2 * q s' * if y = s' then (1 : ℝ) else 0) = 2 * (q s') ^ 2 := by
        rw [Finset.sum_eq_single s']
        · simp; ring
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs1, hs2]; ring
    rw [hdot_sq]; nlinarith
  -- Express ¬ EventE1 in terms of prefixEnv n seq
  let P : (Fin n → AugState S) → Prop := fun w =>
    Real.sqrt (2 * (n : ℝ) * q s' * ι) + 1 * ι / 3 ≤ |∑ k : Fin n, f (w k)|
  have hsub : {seq : ℕ → AugState S | ¬ EventE1 q (empDist n seq) n ι s'} ⊆
      {seq : ℕ → AugState S | P (prefixEnv n seq)} := by
    intro seq hnot
    rw [Set.mem_setOf_eq, EventE1, hmax, not_le] at hnot
    rw [Set.mem_setOf_eq]
    dsimp only [P]
    have hsum_eq : ∑ k : Fin n, f (prefixEnv n seq k) = (n : ℝ) * (empDist n seq s' - q s') := by
      have hdot := empDist_dot hn seq (fun y => if y = s' then (1 : ℝ) else 0)
      have hlhs : dot (empDist n seq) (fun y => if y = s' then (1 : ℝ) else 0) = empDist n seq s' := by
        unfold dot; rw [Finset.sum_eq_single s']
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hlhs] at hdot
      have hsum_ind : ∑ k : Fin n, (if seq k.1 = s' then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range n, (if seq k = s' then (1 : ℝ) else 0) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if seq k = s' then (1 : ℝ) else 0)]
      dsimp only [f, prefixEnv]
      rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hdot]; field_simp [hn_pos.ne']
    rw [hsum_eq, abs_mul, abs_of_pos hn_pos]
    have hmul := mul_lt_mul_of_pos_left hnot hn_pos
    have hrhs_eq : (n : ℝ) * (Real.sqrt (2 * q s' * ι / (n : ℝ)) + ι / (3 * (n : ℝ))) =
        Real.sqrt (2 * (n : ℝ) * q s' * ι) + 1 * ι / 3 := by
      rw [mul_add]
      congr 1
      · calc (n : ℝ) * Real.sqrt (2 * q s' * ι / (n : ℝ))
            = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (2 * q s' * ι / (n : ℝ)) := by rw [Real.sqrt_sq hn_pos.le]
          _ = Real.sqrt ((n : ℝ) ^ 2 * (2 * q s' * ι / (n : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (2 * (n : ℝ) * q s' * ι) := by congr 1; field_simp [hn_pos.ne']
      · field_simp [hn_pos.ne']
    linarith
  calc (infMeasure (distMeasure q)) {seq | ¬ EventE1 q (empDist n seq) n ι s'}
      ≤ (infMeasure (distMeasure q)) {seq | P (prefixEnv n seq)} := measure_mono hsub
    _ = (Measure.pi (fun _ : Fin n => distMeasure q)) {w | P w} := infMeasure_prefix_set n P
    _ ≤ ENNReal.ofReal (2 * Real.exp (-ι)) :=
        bernstein_pi_two_sided hq hmean zero_lt_one hbound (hq.1 s') hvar n hn (by linarith)

-- Lemma 3.1 Part 2: Deterministic algebraic consequences of (E1)

lemma lemma31_part2_entrywise {S : ℕ} {q qhat : AugState S → ℝ}
    (hq : IsDist q) (hqh : IsDist qhat) {n : ℕ} {ι : ℝ} (hι : 1 ≤ ι)
    (hE1 : n = 0 ∨ ∀ s' : AugState S, EventE1 q qhat n ι s') (s' : AugState S) :
    let nbar : ℝ := ((max n 1 : ℕ) : ℝ)
    qhat s' ≤ 2 * q s' + ι / nbar ∧
    q s' ≤ 2 * qhat s' + 3 * ι / nbar ∧
    |qhat s' - q s'| ≤ 2 * Real.sqrt (qhat s' * ι / nbar) + 3 * ι / nbar := by
  intro nbar
  have hnbar_pos : 0 < nbar := by
    dsimp only [nbar]; exact_mod_cast (show 0 < max n 1 by omega)
  have hq0 := hq.1 s'
  have hqh0 := hqh.1 s'
  have hq1 : q s' ≤ 1 := by
    calc q s' ≤ ∑ z : AugState S, q z := Finset.single_le_sum (fun z _ => hq.1 z) (Finset.mem_univ s')
      _ = 1 := hq.2
  have hqh1 : qhat s' ≤ 1 := by
    calc qhat s' ≤ ∑ z : AugState S, qhat z := Finset.single_le_sum (fun z _ => hqh.1 z) (Finset.mem_univ s')
      _ = 1 := hqh.2
  rcases hE1 with rfl | hE1
  · have hn1 : nbar = 1 := by dsimp only [nbar]; simp
    rw [hn1, div_one, div_one]
    refine ⟨by linarith, by linarith, ?_⟩
    have hsqrt_nn : 0 ≤ Real.sqrt (qhat s' * ι / 1) := Real.sqrt_nonneg _
    rw [abs_le]; constructor <;> linarith
  · have he := hE1 s'
    dsimp only [EventE1] at he
    change |qhat s' - q s'| ≤ Real.sqrt (2 * q s' * ι / nbar) + ι / (3 * nbar) at he
    have hdiff := abs_le.mp he
    -- AM-GM 1: sqrt(2 q ι / nbar) <= q + ι / (2 nbar)
    have ham1 : Real.sqrt (2 * q s' * ι / nbar) ≤ q s' + ι / (2 * nbar) := by
      have hsq : 2 * q s' * ι / nbar ≤ (q s' + ι / (2 * nbar)) ^ 2 := by
        have : 0 ≤ (q s' - ι / (2 * nbar)) ^ 2 := sq_nonneg _
        have heq : (q s' + ι / (2 * nbar)) ^ 2 - 2 * q s' * ι / nbar = (q s' - ι / (2 * nbar)) ^ 2 := by
          field_simp [hnbar_pos.ne']; ring
        linarith
      calc Real.sqrt (2 * q s' * ι / nbar) ≤ Real.sqrt ((q s' + ι / (2 * nbar)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = q s' + ι / (2 * nbar) := Real.sqrt_sq (by positivity)
    -- AM-GM 2: sqrt(2 q ι / nbar) <= q/2 + ι / nbar
    have ham2 : Real.sqrt (2 * q s' * ι / nbar) ≤ q s' / 2 + ι / nbar := by
      have hsq : 2 * q s' * ι / nbar ≤ (q s' / 2 + ι / nbar) ^ 2 := by
        have : 0 ≤ (q s' / 2 - ι / nbar) ^ 2 := sq_nonneg _
        have heq : (q s' / 2 + ι / nbar) ^ 2 - 2 * q s' * ι / nbar = (q s' / 2 - ι / nbar) ^ 2 := by
          field_simp [hnbar_pos.ne']; ring
        linarith
      calc Real.sqrt (2 * q s' * ι / nbar) ≤ Real.sqrt ((q s' / 2 + ι / nbar) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = q s' / 2 + ι / nbar := Real.sqrt_sq (by positivity)
    have h1 : qhat s' ≤ 2 * q s' + ι / nbar := by
      have : ι / (2 * nbar) + ι / (3 * nbar) ≤ ι / nbar := by
        have hpos : 0 < ι / nbar := div_pos (by linarith) hnbar_pos
        have heq : ι / (2 * nbar) + ι / (3 * nbar) = (5 / 6) * (ι / nbar) := by field_simp [hnbar_pos.ne']; ring
        linarith
      linarith [hdiff.2]
    have h2 : q s' ≤ 2 * qhat s' + 3 * ι / nbar := by
      have : 2 * (ι / nbar + ι / (3 * nbar)) ≤ 3 * ι / nbar := by
        have hpos : 0 < ι / nbar := div_pos (by linarith) hnbar_pos
        have heq : 2 * (ι / nbar + ι / (3 * nbar)) = (8 / 3) * (ι / nbar) := by field_simp [hnbar_pos.ne']; ring
        have heq2 : 3 * ι / nbar = 3 * (ι / nbar) := by ring
        linarith
      linarith [hdiff.1]
    have h3 : |qhat s' - q s'| ≤ 2 * Real.sqrt (qhat s' * ι / nbar) + 3 * ι / nbar := by
      have harg : 2 * q s' * ι / nbar ≤ 4 * (qhat s' * ι / nbar) + 6 * (ι / nbar) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right h2 (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * ι) hnbar_pos.le)
        have hl : q s' * (2 * ι / nbar) = 2 * q s' * ι / nbar := by ring
        have hr : (2 * qhat s' + 3 * ι / nbar) * (2 * ι / nbar) =
            4 * (qhat s' * ι / nbar) + 6 * (ι / nbar) ^ 2 := by field_simp [hnbar_pos.ne']; ring
        linarith
      have hsqrt_le : Real.sqrt (2 * q s' * ι / nbar) ≤
          2 * Real.sqrt (qhat s' * ι / nbar) + Real.sqrt 6 * (ι / nbar) := by
        have hsum_sq : 4 * (qhat s' * ι / nbar) + 6 * (ι / nbar) ^ 2 ≤
            (2 * Real.sqrt (qhat s' * ι / nbar) + Real.sqrt 6 * (ι / nbar)) ^ 2 := by
          have hsq1 : (Real.sqrt (qhat s' * ι / nbar)) ^ 2 = qhat s' * ι / nbar :=
            Real.sq_sqrt (by positivity)
          have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
          have hcross : 0 ≤ 4 * Real.sqrt (qhat s' * ι / nbar) * (Real.sqrt 6 * (ι / nbar)) := by positivity
          nlinarith
        calc Real.sqrt (2 * q s' * ι / nbar)
            ≤ Real.sqrt ((2 * Real.sqrt (qhat s' * ι / nbar) + Real.sqrt 6 * (ι / nbar)) ^ 2) :=
              Real.sqrt_le_sqrt (le_trans harg hsum_sq)
          _ = 2 * Real.sqrt (qhat s' * ι / nbar) + Real.sqrt 6 * (ι / nbar) := Real.sqrt_sq (by positivity)
      have hsq6_lt : Real.sqrt 6 + 1 / 3 ≤ 3 := by
        have : Real.sqrt 6 ≤ 8 / 3 := by
          calc Real.sqrt 6 ≤ Real.sqrt ((8 / 3 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 8 / 3 := Real.sqrt_sq (by norm_num)
        linarith
      have htail : Real.sqrt 6 * (ι / nbar) + ι / (3 * nbar) ≤ 3 * ι / nbar := by
        have heq1 : Real.sqrt 6 * (ι / nbar) + ι / (3 * nbar) = (Real.sqrt 6 + 1 / 3) * (ι / nbar) := by
          field_simp [hnbar_pos.ne']
        have heq2 : 3 * ι / nbar = 3 * (ι / nbar) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right hsq6_lt (div_nonneg (by linarith) hnbar_pos.le)
      linarith
    exact ⟨h1, h2, h3⟩

lemma lemma31_part2_var_dot {S : ℕ} {q qhat : AugState S → ℝ}
    (hq : IsDist q) (hqh : IsDist qhat) {n : ℕ} {ι B : ℝ} (hι : 1 ≤ ι) (hB : 0 ≤ B)
    (hE1 : n = 0 ∨ ∀ s' : AugState S, EventE1 q qhat n ι s')
    (f : AugState S → ℝ) (hf : ∀ y, |f y| ≤ B) :
    let nbar : ℝ := ((max n 1 : ℕ) : ℝ)
    let Splus : ℝ := (S + 1 : ℝ)
    varDist q f ≤ 2 * varDist qhat f + 12 * Splus * B ^ 2 * ι / nbar ∧
    varDist qhat f ≤ 2 * varDist q f + 4 * Splus * B ^ 2 * ι / nbar ∧
    |dot qhat f - dot q f| ≤
      Real.sqrt (2 * Splus * varDist q f * ι / nbar) + 6 * Splus * B * ι / nbar ∧
    |dot qhat f - dot q f| ≤
      2 * Real.sqrt (Splus * varDist qhat f * ι / nbar) + 6 * Splus * B * ι / nbar := by
  intro nbar Splus
  have hnbar_pos : 0 < nbar := by
    dsimp only [nbar]; exact_mod_cast (show 0 < max n 1 by omega)
  have hcard_R : ((Finset.univ : Finset (AugState S)).card : ℝ) = Splus := by
    rw [Finset.card_univ, AugState.card_eq]; dsimp only [Splus]; push_cast; rfl
  have hent := fun s' => lemma31_part2_entrywise hq hqh hι hE1 s'
  have hdot_le_B : ∀ {p : AugState S → ℝ}, IsDist p → |dot p f| ≤ B := by
    intro p hp
    calc |dot p f| ≤ ∑ y : AugState S, |p y * f y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : AugState S, p y * B := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hp.1 y)]; exact mul_le_mul_of_nonneg_left (hf y) (hp.1 y)
      _ = B := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hdiff_le : ∀ {p : AugState S → ℝ} (hp : IsDist p) (y : AugState S), |f y - dot p f| ≤ 2 * B := by
    intro p hp y
    calc |f y - dot p f| ≤ |f y| + |dot p f| := abs_sub _ _
      _ ≤ B + B := add_le_add (hf y) (hdot_le_B hp)
      _ = 2 * B := by ring
  have hsq_le : ∀ {p : AugState S → ℝ} (hp : IsDist p) (y : AugState S), (f y - dot p f) ^ 2 ≤ 4 * B ^ 2 := by
    intro p hp y
    have h1 := hdiff_le hp y
    nlinarith [sq_abs (f y - dot p f), abs_nonneg (f y - dot p f)]
  -- 1. varDist q f <= 2 varDist qhat f + 12 Splus B^2 ι / nbar
  have hvar1 : varDist q f ≤ 2 * varDist qhat f + 12 * Splus * B ^ 2 * ι / nbar := by
    calc varDist q f ≤ dot q (fun y => (f y - dot qhat f) ^ 2) := varDist_le_dot_sub_sq hq f (dot qhat f)
      _ ≤ ∑ y : AugState S, (2 * qhat y + 3 * ι / nbar) * (f y - dot qhat f) ^ 2 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hent y).2.1 (sq_nonneg _)
      _ = 2 * varDist qhat f + (3 * ι / nbar) * ∑ y : AugState S, (f y - dot qhat f) ^ 2 := by
          unfold varDist
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ 2 * varDist qhat f + (3 * ι / nbar) * (Splus * (4 * B ^ 2)) := by
          refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
          calc ∑ y : AugState S, (f y - dot qhat f) ^ 2
              ≤ ∑ _y : AugState S, (4 * B ^ 2) := Finset.sum_le_sum fun y _ => hsq_le hqh y
            _ = Splus * (4 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_R]
      _ = 2 * varDist qhat f + 12 * Splus * B ^ 2 * ι / nbar := by ring
  -- 2. varDist qhat f <= 2 varDist q f + 4 Splus B^2 ι / nbar
  have hvar2 : varDist qhat f ≤ 2 * varDist q f + 4 * Splus * B ^ 2 * ι / nbar := by
    calc varDist qhat f ≤ dot qhat (fun y => (f y - dot q f) ^ 2) := varDist_le_dot_sub_sq hqh f (dot q f)
      _ ≤ ∑ y : AugState S, (2 * q y + ι / nbar) * (f y - dot q f) ^ 2 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hent y).1 (sq_nonneg _)
      _ = 2 * varDist q f + (ι / nbar) * ∑ y : AugState S, (f y - dot q f) ^ 2 := by
          unfold varDist
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ 2 * varDist q f + (ι / nbar) * (Splus * (4 * B ^ 2)) := by
          refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
          calc ∑ y : AugState S, (f y - dot q f) ^ 2
              ≤ ∑ _y : AugState S, (4 * B ^ 2) := Finset.sum_le_sum fun y _ => hsq_le hq y
            _ = Splus * (4 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_R]
      _ = 2 * varDist q f + 4 * Splus * B ^ 2 * ι / nbar := by ring
  -- Helper: Cauchy-Schwarz across AugState S: sum_y sqrt(a y) * b y <= sqrt(Splus * sum_y a y * b y^2)
  have hcs_aug : ∀ (a b : AugState S → ℝ), (∀ y, 0 ≤ a y) → (∀ y, 0 ≤ b y) →
      ∑ y : AugState S, Real.sqrt (a y) * b y ≤
        Real.sqrt (Splus * ∑ y : AugState S, a y * (b y) ^ 2) := by
    intro a b ha hb
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (AugState S))
      (fun _ => (1 : ℝ)) (fun y => Real.sqrt (a y) * b y)
    have h1 : (∑ _y : AugState S, (1 : ℝ) ^ 2) = Splus := by
      rw [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, hcard_R]
    have h2 : ∑ y : AugState S, (Real.sqrt (a y) * b y) ^ 2 = ∑ y : AugState S, a y * (b y) ^ 2 :=
      Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (ha y)]
    rw [h1, h2] at hsq
    simp only [one_mul] at hsq
    have hnn : 0 ≤ ∑ y : AugState S, Real.sqrt (a y) * b y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (Real.sqrt_nonneg _) (hb y)
    calc ∑ y : AugState S, Real.sqrt (a y) * b y
        = Real.sqrt ((∑ y : AugState S, Real.sqrt (a y) * b y) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (Splus * ∑ y : AugState S, a y * (b y) ^ 2) := Real.sqrt_le_sqrt hsq
  -- 3. Inner product error in terms of varDist q f
  have hdot1 : |dot qhat f - dot q f| ≤
      Real.sqrt (2 * Splus * varDist q f * ι / nbar) + 6 * Splus * B * ι / nbar := by
    have hcent : dot qhat f - dot q f = ∑ y : AugState S, (qhat y - q y) * (f y - dot q f) := by
      unfold dot
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hqh.2, hq.2]
      ring
    have hent_q : ∀ y : AugState S, |qhat y - q y| ≤ Real.sqrt (2 * q y * ι / nbar) + 3 * ι / nbar := by
      intro y
      rcases hE1 with rfl | hE
      · have hn1 : nbar = 1 := by dsimp only [nbar]; simp
        rw [hn1, div_one, div_one]
        have hq0 := hq.1 y; have hqh0 := hqh.1 y
        have hq1 : q y ≤ 1 := by
          calc q y ≤ ∑ z : AugState S, q z := Finset.single_le_sum (fun z _ => hq.1 z) (Finset.mem_univ y)
            _ = 1 := hq.2
        have hqh1 : qhat y ≤ 1 := by
          calc qhat y ≤ ∑ z : AugState S, qhat z := Finset.single_le_sum (fun z _ => hqh.1 z) (Finset.mem_univ y)
            _ = 1 := hqh.2
        have : 0 ≤ Real.sqrt (2 * q y * ι) := Real.sqrt_nonneg _
        rw [abs_le]; constructor <;> linarith
      · have he := hE y
        dsimp only [EventE1] at he
        have h3 : ι / (3 * nbar) ≤ 3 * ι / nbar := by
          rw [div_le_div_iff₀ (by positivity) hnbar_pos]; nlinarith
        linarith
    rw [hcent]
    calc |∑ y : AugState S, (qhat y - q y) * (f y - dot q f)|
        ≤ ∑ y : AugState S, |qhat y - q y| * |f y - dot q f| := by
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun y : AugState S => (qhat y - q y) * (f y - dot q f)) Finset.univ
      _ ≤ ∑ y : AugState S, (Real.sqrt (2 * q y * ι / nbar) + 3 * ι / nbar) * |f y - dot q f| :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hent_q y) (abs_nonneg _)
      _ = (∑ y : AugState S, Real.sqrt (2 * q y * ι / nbar) * |f y - dot q f|) +
          (∑ y : AugState S, (3 * ι / nbar) * |f y - dot q f|) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
      _ ≤ Real.sqrt (Splus * ∑ y : AugState S, (2 * q y * ι / nbar) * |f y - dot q f| ^ 2) +
          ∑ _y : AugState S, (3 * ι / nbar) * (2 * B) := by
          refine add_le_add (hcs_aug _ _ (fun y => div_nonneg (by nlinarith [hq.1 y]) hnbar_pos.le)
            (fun y => abs_nonneg _)) ?_
          exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hdiff_le hq y) (by positivity)
      _ = Real.sqrt (2 * Splus * varDist q f * ι / nbar) + 6 * Splus * B * ι / nbar := by
          congr 1
          · congr 1
            have hsum_eq : ∑ y : AugState S, (2 * q y * ι / nbar) * |f y - dot q f| ^ 2 =
                (2 * ι / nbar) * varDist q f := by
              unfold varDist; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by rw [sq_abs]; ring
            rw [hsum_eq]; ring
          · rw [Finset.sum_const, nsmul_eq_mul, hcard_R]; ring
  -- 4. Inner product error in terms of varDist qhat f
  have hdot2 : |dot qhat f - dot q f| ≤
      2 * Real.sqrt (Splus * varDist qhat f * ι / nbar) + 6 * Splus * B * ι / nbar := by
    have hcent : dot qhat f - dot q f = ∑ y : AugState S, (qhat y - q y) * (f y - dot qhat f) := by
      unfold dot
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hqh.2, hq.2]
      ring
    rw [hcent]
    calc |∑ y : AugState S, (qhat y - q y) * (f y - dot qhat f)|
        ≤ ∑ y : AugState S, |qhat y - q y| * |f y - dot qhat f| := by
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun y : AugState S => (qhat y - q y) * (f y - dot qhat f)) Finset.univ
      _ ≤ ∑ y : AugState S, (2 * Real.sqrt (qhat y * ι / nbar) + 3 * ι / nbar) * |f y - dot qhat f| :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hent y).2.2 (abs_nonneg _)
      _ = 2 * (∑ y : AugState S, Real.sqrt (qhat y * ι / nbar) * |f y - dot qhat f|) +
          (∑ y : AugState S, (3 * ι / nbar) * |f y - dot qhat f|) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ 2 * Real.sqrt (Splus * ∑ y : AugState S, (qhat y * ι / nbar) * |f y - dot qhat f| ^ 2) +
          ∑ _y : AugState S, (3 * ι / nbar) * (2 * B) := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            (hcs_aug _ _ (fun y => div_nonneg (by nlinarith [hqh.1 y]) hnbar_pos.le)
              (fun y => abs_nonneg _)) (by norm_num)) ?_
          exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hdiff_le hqh y) (by positivity)
      _ = 2 * Real.sqrt (Splus * varDist qhat f * ι / nbar) + 6 * Splus * B * ι / nbar := by
          congr 1
          · congr 2
            have hsum_eq : ∑ y : AugState S, (qhat y * ι / nbar) * |f y - dot qhat f| ^ 2 =
                (ι / nbar) * varDist qhat f := by
              unfold varDist; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by rw [sq_abs]; ring
            rw [hsum_eq]; ring
          · rw [Finset.sum_const, nsmul_eq_mul, hcard_R]; ring
  exact ⟨hvar1, hvar2, hdot1, hdot2⟩

-- Lemma 3.1 Part 3: Fixed-vector empirical Bernstein (E2) & (E3) and deterministic consequences

lemma lemma31_part3_prob {S : ℕ} {q : AugState S → ℝ} (hq : IsDist q) [IsProbabilityMeasure (distMeasure q)]
    {n : ℕ} (hn : 1 ≤ n) {ι Rstar : ℝ} (hι : 1 ≤ ι) (hR : 0 < Rstar)
    (v : AugState S → ℝ) (hv : ∀ y, |v y| ≤ Rstar) :
    (infMeasure (distMeasure q))
      {seq : ℕ → AugState S | ¬ (EventE2 q (empDist n seq) n ι Rstar v ∧
        EventE3 q (empDist n seq) n ι Rstar v)} ≤
      ENNReal.ofReal (3 * Real.exp (-ι)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmax : ((max n 1 : ℕ) : ℝ) = (n : ℝ) := by rw [max_eq_left hn]
  have hdot_le : |dot q v| ≤ Rstar := by
    calc |dot q v| ≤ ∑ y : AugState S, |q y * v y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : AugState S, q y * Rstar := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hq.1 y)]; exact mul_le_mul_of_nonneg_left (hv y) (hq.1 y)
      _ = Rstar := by rw [← Finset.sum_mul, hq.2, one_mul]
  let X : AugState S → ℝ := fun y => v y - dot q v
  have hX_mean : dot q X = 0 := by
    unfold dot X
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
    change dot q v - dot q v = 0; ring
  have hX_bound : ∀ y, |X y| ≤ 2 * Rstar := fun y => by
    calc |v y - dot q v| ≤ |v y| + |dot q v| := abs_sub _ _
      _ ≤ Rstar + Rstar := add_le_add (hv y) hdot_le
      _ = 2 * Rstar := by ring
  have hX_var : dot q (fun y => (X y) ^ 2) ≤ varDist q v := le_rfl
  -- Bound failure of (E2) by 2 exp(-ι)
  have hprob_E2 : (infMeasure (distMeasure q)) {seq | ¬ EventE2 q (empDist n seq) n ι Rstar v} ≤
      ENNReal.ofReal (2 * Real.exp (-ι)) := by
    let P2 : (Fin n → AugState S) → Prop := fun w =>
      Real.sqrt (2 * (n : ℝ) * varDist q v * ι) + (2 * Rstar) * ι / 3 ≤ |∑ k : Fin n, X (w k)|
    have hsub2 : {seq : ℕ → AugState S | ¬ EventE2 q (empDist n seq) n ι Rstar v} ⊆
        {seq | P2 (prefixEnv n seq)} := by
      intro seq hnot
      rw [Set.mem_setOf_eq, EventE2, hmax, not_le] at hnot
      rw [Set.mem_setOf_eq]; dsimp only [P2]
      have hsum_eq : ∑ k : Fin n, X (prefixEnv n seq k) = (n : ℝ) * (dot (empDist n seq) v - dot q v) := by
        have hdot := empDist_dot hn seq v
        dsimp only [X, prefixEnv]
        rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k => v (seq k)),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdot]
        field_simp [hn_pos.ne']
      rw [hsum_eq, abs_mul, abs_of_pos hn_pos]
      have hmul := mul_lt_mul_of_pos_left hnot hn_pos
      have hrhs : (n : ℝ) * (Real.sqrt (2 * varDist q v * ι / (n : ℝ)) + 2 * Rstar * ι / (3 * (n : ℝ))) =
          Real.sqrt (2 * (n : ℝ) * varDist q v * ι) + (2 * Rstar) * ι / 3 := by
        rw [mul_add]; congr 1
        · calc (n : ℝ) * Real.sqrt (2 * varDist q v * ι / (n : ℝ))
              = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (2 * varDist q v * ι / (n : ℝ)) := by rw [Real.sqrt_sq hn_pos.le]
            _ = Real.sqrt ((n : ℝ) ^ 2 * (2 * varDist q v * ι / (n : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
            _ = Real.sqrt (2 * (n : ℝ) * varDist q v * ι) := by congr 1; field_simp [hn_pos.ne']
        · field_simp [hn_pos.ne']
      linarith
    calc (infMeasure (distMeasure q)) {seq | ¬ EventE2 q (empDist n seq) n ι Rstar v}
        ≤ (infMeasure (distMeasure q)) {seq | P2 (prefixEnv n seq)} := measure_mono hsub2
      _ = (Measure.pi (fun _ : Fin n => distMeasure q)) {w | P2 w} := infMeasure_prefix_set n P2
      _ ≤ ENNReal.ofReal (2 * Real.exp (-ι)) :=
          bernstein_pi_two_sided hq hX_mean (by positivity) hX_bound (varDist_nonneg hq v) hX_var n hn (by linarith)
  -- Bound failure of (E3) by exp(-ι) using Y = Var_q(v) - X^2
  have hprob_E3 : (infMeasure (distMeasure q)) {seq | ¬ EventE3 q (empDist n seq) n ι Rstar v} ≤
      ENNReal.ofReal (Real.exp (-ι)) := by
    let Y : AugState S → ℝ := fun y => varDist q v - (X y) ^ 2
    have hY_mean : dot q Y = 0 := by
      unfold dot Y
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
      change varDist q v - varDist q v = 0; ring
    have hXsq_le : ∀ y, (X y) ^ 2 ≤ 4 * Rstar ^ 2 := fun y => by
      have h := hX_bound y
      nlinarith [sq_abs (X y), abs_nonneg (X y)]
    have hvar_le : varDist q v ≤ 4 * Rstar ^ 2 := by
      calc varDist q v = ∑ y : AugState S, q y * (X y) ^ 2 := rfl
        _ ≤ ∑ y : AugState S, q y * (4 * Rstar ^ 2) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hXsq_le y) (hq.1 y)
        _ = 4 * Rstar ^ 2 := by rw [← Finset.sum_mul, hq.2, one_mul]
    have hY_bound : ∀ y, |Y y| ≤ 4 * Rstar ^ 2 := fun y => by
      dsimp only [Y]; rw [abs_le]
      constructor <;> linarith [varDist_nonneg hq v, sq_nonneg (X y), hXsq_le y]
    have hY_var : dot q (fun y => (Y y) ^ 2) ≤ 4 * Rstar ^ 2 * varDist q v := by
      have h1 : dot q (fun y => (Y y) ^ 2) = dot q (fun y => ((X y) ^ 2) ^ 2) - (varDist q v) ^ 2 := by
        unfold dot Y
        simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have s1 : ∑ y : AugState S, q y * varDist q v ^ 2 = varDist q v ^ 2 := by
          rw [← Finset.sum_mul, hq.2, one_mul]
        have s2 : ∑ y : AugState S, q y * (2 * varDist q v * X y ^ 2) = 2 * varDist q v ^ 2 := by
          calc ∑ y : AugState S, q y * (2 * varDist q v * X y ^ 2)
              = 2 * varDist q v * ∑ y : AugState S, q y * X y ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = 2 * varDist q v ^ 2 := by change 2 * varDist q v * varDist q v = _; ring
        rw [s1, s2]; ring
      rw [h1]
      have h2 : dot q (fun y => ((X y) ^ 2) ^ 2) ≤ 4 * Rstar ^ 2 * varDist q v := by
        unfold dot varDist; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have := mul_le_mul_of_nonneg_right (hXsq_le y) (sq_nonneg (X y))
        have := mul_le_mul_of_nonneg_left this (hq.1 y)
        linarith
      nlinarith [sq_nonneg (varDist q v)]
    let P3 : (Fin n → AugState S) → Prop := fun w =>
      Real.sqrt (2 * (n : ℝ) * (4 * Rstar ^ 2 * varDist q v) * ι) + (4 * Rstar ^ 2) * ι / 3 ≤
        ∑ k : Fin n, Y (w k)
    have hsub3 : {seq : ℕ → AugState S | ¬ EventE3 q (empDist n seq) n ι Rstar v} ⊆
        {seq | P3 (prefixEnv n seq)} := by
      intro seq hnot
      rw [Set.mem_setOf_eq, EventE3, hmax, not_le] at hnot
      rw [Set.mem_setOf_eq]; dsimp only [P3]
      have hsum_eq : ∑ k : Fin n, Y (prefixEnv n seq k) =
          (n : ℝ) * (varDist q v - dot (empDist n seq) (fun y => (v y - dot q v) ^ 2)) := by
        have hdot := empDist_dot hn seq (fun y => (X y) ^ 2)
        dsimp only [Y, prefixEnv]
        rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k => (X (seq k)) ^ 2),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdot]
        field_simp [hn_pos.ne']
      rw [hsum_eq]
      have hmul := mul_lt_mul_of_pos_left hnot hn_pos
      have hrhs : (n : ℝ) * (Real.sqrt (8 * Rstar ^ 2 * varDist q v * ι / (n : ℝ)) +
            4 * Rstar ^ 2 * ι / (3 * (n : ℝ))) =
          Real.sqrt (2 * (n : ℝ) * (4 * Rstar ^ 2 * varDist q v) * ι) + (4 * Rstar ^ 2) * ι / 3 := by
        rw [mul_add]; congr 1
        · calc (n : ℝ) * Real.sqrt (8 * Rstar ^ 2 * varDist q v * ι / (n : ℝ))
              = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (8 * Rstar ^ 2 * varDist q v * ι / (n : ℝ)) := by
                rw [Real.sqrt_sq hn_pos.le]
            _ = Real.sqrt ((n : ℝ) ^ 2 * (8 * Rstar ^ 2 * varDist q v * ι / (n : ℝ))) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
            _ = Real.sqrt (2 * (n : ℝ) * (4 * Rstar ^ 2 * varDist q v) * ι) := by
                congr 1; field_simp [hn_pos.ne']; ring
        · field_simp [hn_pos.ne']
      linarith
    calc (infMeasure (distMeasure q)) {seq | ¬ EventE3 q (empDist n seq) n ι Rstar v}
        ≤ (infMeasure (distMeasure q)) {seq | P3 (prefixEnv n seq)} := measure_mono hsub3
      _ = (Measure.pi (fun _ : Fin n => distMeasure q)) {w | P3 w} := infMeasure_prefix_set n P3
      _ ≤ ENNReal.ofReal (Real.exp (-ι)) :=
          bernstein_pi_one_sided hq hY_mean (by positivity) hY_bound
            (mul_nonneg (by positivity) (varDist_nonneg hq v)) hY_var n hn (by linarith)
  have hsub_union : {seq : ℕ → AugState S | ¬ (EventE2 q (empDist n seq) n ι Rstar v ∧
      EventE3 q (empDist n seq) n ι Rstar v)} ⊆
      {seq | ¬ EventE2 q (empDist n seq) n ι Rstar v} ∪ {seq | ¬ EventE3 q (empDist n seq) n ι Rstar v} := by
    intro seq h; rw [Set.mem_setOf_eq, not_and_or] at h; exact h
  calc (infMeasure (distMeasure q)) {seq | ¬ (EventE2 q (empDist n seq) n ι Rstar v ∧
          EventE3 q (empDist n seq) n ι Rstar v)}
      ≤ _ := measure_mono hsub_union
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-ι)) + ENNReal.ofReal (Real.exp (-ι)) := add_le_add hprob_E2 hprob_E3
    _ = ENNReal.ofReal (3 * Real.exp (-ι)) := by
        rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]; congr 1; ring

lemma lemma31_part3_det {S : ℕ} {q qhat : AugState S → ℝ}
    (hq : IsDist q) (hqh : IsDist qhat) {n : ℕ} {ι Rstar : ℝ} (hι : 1 ≤ ι) (hR : 0 ≤ Rstar)
    (v : AugState S → ℝ) (hv : ∀ y, |v y| ≤ Rstar)
    (hE : n = 0 ∨ (EventE2 q qhat n ι Rstar v ∧ EventE3 q qhat n ι Rstar v)) :
    let nbar : ℝ := ((max n 1 : ℕ) : ℝ)
    varDist q v ≤ 4 * varDist qhat v + 22 * Rstar ^ 2 * ι / nbar ∧
    |dot qhat v - dot q v| ≤
      2 * Real.sqrt 2 * Real.sqrt (varDist qhat v * ι / nbar) + 8 * Rstar * ι / nbar := by
  intro nbar
  have hnbar_pos : 0 < nbar := by
    dsimp only [nbar]; exact_mod_cast (show 0 < max n 1 by omega)
  have hvar_nn := varDist_nonneg hq v
  have hvarh_nn := varDist_nonneg hqh v
  have hvar_le_R2 : varDist q v ≤ Rstar ^ 2 := varDist_le_sq_bound hq hv
  have hvar_bound : varDist q v ≤ 4 * varDist qhat v + 22 * Rstar ^ 2 * ι / nbar := by
    by_cases hsmall : nbar < 16 * ι
    · have h1 : Rstar ^ 2 ≤ 16 * Rstar ^ 2 * ι / nbar := by
        rw [le_div_iff₀ hnbar_pos]; nlinarith [sq_nonneg Rstar]
      have h2 : 0 ≤ 6 * Rstar ^ 2 * ι / nbar := by positivity
      have h22 : 16 * Rstar ^ 2 * ι / nbar + 6 * Rstar ^ 2 * ι / nbar = 22 * Rstar ^ 2 * ι / nbar := by ring
      linarith
    · push_neg at hsmall
      have hn0 : n ≠ 0 := by
        intro h; have : nbar = 1 := by dsimp only [nbar]; simp [h]
        linarith
      rcases hE with h0 | ⟨hE2, hE3⟩
      · exact (hn0 h0).elim
      · dsimp only [EventE2, EventE3] at hE2 hE3
        change |dot qhat v - dot q v| ≤ Real.sqrt (2 * varDist q v * ι / nbar) + 2 * Rstar * ι / (3 * nbar) at hE2
        change varDist q v - dot qhat (fun y => (v y - dot q v) ^ 2) ≤
          Real.sqrt (8 * Rstar ^ 2 * varDist q v * ι / nbar) + 4 * Rstar ^ 2 * ι / (3 * nbar) at hE3
        -- Identity: dot qhat (v - dot q v)^2 = varDist qhat v + (dot qhat v - dot q v)^2
        have hdecomp : dot qhat (fun y => (v y - dot q v) ^ 2) =
            varDist qhat v + (dot qhat v - dot q v) ^ 2 := by
          change ∑ y : AugState S, qhat y * (v y - dot q v) ^ 2 =
            (∑ y : AugState S, qhat y * (v y - dot qhat v) ^ 2) + (dot qhat v - dot q v) ^ 2
          have h1 : ∀ y : AugState S, (v y - dot q v) ^ 2 =
              (v y - dot qhat v) ^ 2 + 2 * (v y - dot qhat v) * (dot qhat v - dot q v) +
              (dot qhat v - dot q v) ^ 2 := fun y => by ring
          simp_rw [h1, mul_add, Finset.sum_add_distrib]
          have hzero : ∑ y : AugState S, qhat y * (2 * (v y - dot qhat v) * (dot qhat v - dot q v)) = 0 := by
            have : ∑ y : AugState S, qhat y * (2 * (v y - dot qhat v) * (dot qhat v - dot q v)) =
                2 * (dot qhat v - dot q v) * ∑ y : AugState S, (qhat y * v y - qhat y * dot qhat v) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hqh.2, one_mul]
            change 2 * (dot qhat v - dot q v) * (dot qhat v - dot qhat v) = 0; ring
          have hlast : ∑ y : AugState S, qhat y * (dot qhat v - dot q v) ^ 2 = (dot qhat v - dot q v) ^ 2 := by
            rw [← Finset.sum_mul, hqh.2, one_mul]
          rw [hzero, hlast, add_zero]
        have hsq_diff : (dot qhat v - dot q v) ^ 2 ≤
            (1 / 4) * varDist q v + Rstar ^ 2 * ι / (18 * nbar) := by
          have h1 : (dot qhat v - dot q v) ^ 2 ≤
              2 * (2 * varDist q v * ι / nbar) + 2 * (2 * Rstar * ι / (3 * nbar)) ^ 2 := by
            have hab : (Real.sqrt (2 * varDist q v * ι / nbar) + 2 * Rstar * ι / (3 * nbar)) ^ 2 ≤
                2 * (Real.sqrt (2 * varDist q v * ι / nbar)) ^ 2 + 2 * (2 * Rstar * ι / (3 * nbar)) ^ 2 := by
              nlinarith [sq_nonneg (Real.sqrt (2 * varDist q v * ι / nbar) - 2 * Rstar * ι / (3 * nbar))]
            rw [Real.sq_sqrt (by positivity)] at hab
            have hle_sq : (dot qhat v - dot q v) ^ 2 ≤
                (Real.sqrt (2 * varDist q v * ι / nbar) + 2 * Rstar * ι / (3 * nbar)) ^ 2 := by
              nlinarith [sq_abs (dot qhat v - dot q v), abs_nonneg (dot qhat v - dot q v)]
            linarith
          have hterm1 : 2 * (2 * varDist q v * ι / nbar) ≤ (1 / 4) * varDist q v := by
            rw [show 2 * (2 * varDist q v * ι / nbar) = (4 * ι / nbar) * varDist q v by ring]
            have : 4 * ι / nbar ≤ 1 / 4 := by rw [div_le_iff₀ hnbar_pos]; linarith
            exact mul_le_mul_of_nonneg_right this hvar_nn
          have hterm2 : 2 * (2 * Rstar * ι / (3 * nbar)) ^ 2 ≤ Rstar ^ 2 * ι / (18 * nbar) := by
            have heq : 2 * (2 * Rstar * ι / (3 * nbar)) ^ 2 = (16 * ι / nbar) * (Rstar ^ 2 * ι / (18 * nbar)) := by
              field_simp [hnbar_pos.ne']; ring
            rw [heq]
            have hle1 : 16 * ι / nbar ≤ 1 := by rw [div_le_one hnbar_pos]; exact hsmall
            have := mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ Rstar ^ 2 * ι / (18 * nbar))
            linarith
          linarith
        have ham3 : Real.sqrt (8 * Rstar ^ 2 * varDist q v * ι / nbar) ≤
            (1 / 2) * varDist q v + 4 * Rstar ^ 2 * ι / nbar := by
          have hsq : 8 * Rstar ^ 2 * varDist q v * ι / nbar ≤
              ((1 / 2) * varDist q v + 4 * Rstar ^ 2 * ι / nbar) ^ 2 := by
            have : 0 ≤ ((1 / 2) * varDist q v - 4 * Rstar ^ 2 * ι / nbar) ^ 2 := sq_nonneg _
            have heq : ((1 / 2) * varDist q v + 4 * Rstar ^ 2 * ι / nbar) ^ 2 -
                8 * Rstar ^ 2 * varDist q v * ι / nbar =
                ((1 / 2) * varDist q v - 4 * Rstar ^ 2 * ι / nbar) ^ 2 := by
              field_simp [hnbar_pos.ne']; ring
            linarith
          calc Real.sqrt (8 * Rstar ^ 2 * varDist q v * ι / nbar)
              ≤ Real.sqrt (((1 / 2) * varDist q v + 4 * Rstar ^ 2 * ι / nbar) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = (1 / 2) * varDist q v + 4 * Rstar ^ 2 * ι / nbar := Real.sqrt_sq (by positivity)
        have hcomb : (1 / 4) * varDist q v ≤
            varDist qhat v + (97 / 18) * (Rstar ^ 2 * ι / nbar) := by
          have heq : Rstar ^ 2 * ι / (18 * nbar) + 4 * Rstar ^ 2 * ι / nbar + 4 * Rstar ^ 2 * ι / (3 * nbar) =
              (97 / 18) * (Rstar ^ 2 * ι / nbar) := by field_simp [hnbar_pos.ne']; ring
          linarith
        have hcoef : 4 * ((97 / 18) * (Rstar ^ 2 * ι / nbar)) ≤ 22 * Rstar ^ 2 * ι / nbar := by
          have hpos : 0 ≤ Rstar ^ 2 * ι / nbar := by positivity
          have : 22 * Rstar ^ 2 * ι / nbar = 22 * (Rstar ^ 2 * ι / nbar) := by ring
          linarith
        linarith
  refine ⟨hvar_bound, ?_⟩
  rcases hE with rfl | ⟨hE2, _⟩
  · have hn1 : nbar = 1 := by dsimp only [nbar]; simp
    rw [hn1, div_one, div_one]
    have hdot_le : ∀ {p : AugState S → ℝ}, IsDist p → |dot p v| ≤ Rstar := by
      intro p hp
      calc |dot p v| ≤ ∑ y : AugState S, |p y * v y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : AugState S, p y * Rstar := Finset.sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (hp.1 y)]; exact mul_le_mul_of_nonneg_left (hv y) (hp.1 y)
        _ = Rstar := by rw [← Finset.sum_mul, hp.2, one_mul]
    have hsub : |dot qhat v - dot q v| ≤ 2 * Rstar := by
      calc |dot qhat v - dot q v| ≤ |dot qhat v| + |dot q v| := abs_sub _ _
        _ ≤ Rstar + Rstar := add_le_add (hdot_le hqh) (hdot_le hq)
        _ = 2 * Rstar := by ring
    have hsqrt_nn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (varDist qhat v * ι) := by positivity
    nlinarith
  · dsimp only [EventE2] at hE2
    change |dot qhat v - dot q v| ≤ Real.sqrt (2 * varDist q v * ι / nbar) + 2 * Rstar * ι / (3 * nbar) at hE2
    have harg : 2 * varDist q v * ι / nbar ≤
        8 * (varDist qhat v * ι / nbar) + 44 * (Rstar * ι / nbar) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hvar_bound (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * ι) hnbar_pos.le)
      have hl : varDist q v * (2 * ι / nbar) = 2 * varDist q v * ι / nbar := by ring
      have hr : (4 * varDist qhat v + 22 * Rstar ^ 2 * ι / nbar) * (2 * ι / nbar) =
          8 * (varDist qhat v * ι / nbar) + 44 * (Rstar * ι / nbar) ^ 2 := by
        field_simp [hnbar_pos.ne']; ring
      linarith
    have hsqrt_le : Real.sqrt (2 * varDist q v * ι / nbar) ≤
        2 * Real.sqrt 2 * Real.sqrt (varDist qhat v * ι / nbar) + Real.sqrt 44 * (Rstar * ι / nbar) := by
      have hsum_sq : 8 * (varDist qhat v * ι / nbar) + 44 * (Rstar * ι / nbar) ^ 2 ≤
          (2 * Real.sqrt 2 * Real.sqrt (varDist qhat v * ι / nbar) + Real.sqrt 44 * (Rstar * ι / nbar)) ^ 2 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqv : (Real.sqrt (varDist qhat v * ι / nbar)) ^ 2 = varDist qhat v * ι / nbar :=
          Real.sq_sqrt (by positivity)
        have hsq44 : (Real.sqrt 44) ^ 2 = 44 := Real.sq_sqrt (by norm_num)
        have hcross : 0 ≤ 4 * Real.sqrt 2 * Real.sqrt (varDist qhat v * ι / nbar) *
            (Real.sqrt 44 * (Rstar * ι / nbar)) := by positivity
        nlinarith
      calc Real.sqrt (2 * varDist q v * ι / nbar)
          ≤ Real.sqrt ((2 * Real.sqrt 2 * Real.sqrt (varDist qhat v * ι / nbar) +
              Real.sqrt 44 * (Rstar * ι / nbar)) ^ 2) := Real.sqrt_le_sqrt (le_trans harg hsum_sq)
        _ = 2 * Real.sqrt 2 * Real.sqrt (varDist qhat v * ι / nbar) +
            Real.sqrt 44 * (Rstar * ι / nbar) := Real.sqrt_sq (by positivity)
    have hsq44 : Real.sqrt 44 + 2 / 3 ≤ 8 := by
      have : Real.sqrt 44 ≤ 7 := by
        calc Real.sqrt 44 ≤ Real.sqrt (7 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 7 := Real.sqrt_sq (by norm_num)
      linarith
    have htail : Real.sqrt 44 * (Rstar * ι / nbar) + 2 * Rstar * ι / (3 * nbar) ≤ 8 * Rstar * ι / nbar := by
      have heq1 : Real.sqrt 44 * (Rstar * ι / nbar) + 2 * Rstar * ι / (3 * nbar) =
          (Real.sqrt 44 + 2 / 3) * (Rstar * ι / nbar) := by field_simp [hnbar_pos.ne']
      have heq2 : 8 * Rstar * ι / nbar = 8 * (Rstar * ι / nbar) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hsq44 (by positivity)
    linarith

-- Section 15: Stack Space, Exact Stack Coupling, and Lemma 3.2 (Dyadic Freedman)

abbrev StackEnv (S A : ℕ) := (Fin S × Fin A × ℕ) → AugState S

noncomputable def SignedSSP.stackMeasure {S A : ℕ} (M : SignedSSP S A) : Measure (StackEnv S A) :=
  Measure.infinitePi (fun p : Fin S × Fin A × ℕ => M.transMeasure p.1 p.2.1)

instance SignedSSP.isProbabilityMeasure_stackMeasure {S A : ℕ} (M : SignedSSP S A) :
    IsProbabilityMeasure M.stackMeasure := by
  unfold SignedSSP.stackMeasure
  infer_instance

-- Coordinate slice for fixed (s, a) is measure-preserving to infMeasure (M.transMeasure s a)

def stackSlice {S A : ℕ} (s : Fin S) (a : Fin A) (ω : StackEnv S A) : ℕ → AugState S :=
  fun k => ω (s, a, k)

lemma measurePreserving_stackSlice {S A : ℕ} (M : SignedSSP S A) (s : Fin S) (a : Fin A) :
    MeasurePreserving (stackSlice s a) M.stackMeasure (infMeasure (M.transMeasure s a)) := by
  have hm : Measurable (stackSlice s a) := measurable_pi_lambda _ fun k => measurable_pi_apply (s, a, k)
  refine ⟨hm, ?_⟩
  unfold infMeasure
  refine Measure.eq_infinitePi (fun _ : ℕ => M.transMeasure s a) ?_
  intro I S_set hS
  rw [Measure.map_apply hm (MeasurableSet.pi I.countable_toSet fun i hi => hS i hi)]
  let J : Finset (Fin S × Fin A × ℕ) := I.image (fun k => (s, a, k))
  let T_set : (Fin S × Fin A × ℕ) → Set (AugState S) := fun p =>
    if p.1 = s ∧ p.2.1 = a then S_set p.2.2 else Set.univ
  have hpre : stackSlice s a ⁻¹' Set.pi (↑I) S_set = Set.pi (↑J) T_set := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, stackSlice, J, Finset.mem_image, T_set]
    constructor
    · rintro h p ⟨k, hk, rfl⟩; simp [h k hk]
    · intro h k hk
      have := h (s, a, k) ⟨k, hk, rfl⟩
      simpa using this
  rw [hpre]
  have hmT : ∀ p ∈ J, MeasurableSet (T_set p) := fun _ _ => MeasurableSet.of_discrete
  rw [SignedSSP.stackMeasure, Measure.infinitePi_pi _ hmT]
  rw [Finset.prod_image (fun k₁ _ k₂ _ h => by cases h; rfl)]
  refine Finset.prod_congr rfl fun k _ => by simp [T_set]

-- History-based visit count and used stack coordinates

def histVisitCount {S A t : ℕ} (h : MultiHist S A t) (s : Fin S) (a : Fin A) : ℕ :=
  ((Finset.univ : Finset (Fin t)).filter (fun i => (h i).1 = s ∧ (h i).2.1 = a)).card

lemma histVisitCount_le {S A t : ℕ} (h : MultiHist S A t) (s : Fin S) (a : Fin A) :
    histVisitCount h s a ≤ t := by
  calc histVisitCount h s a ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
    _ = t := by simp

lemma histVisitCount_snoc {S A t : ℕ} (h : MultiHist S A t) (s₀ : Fin S) (a₀ : Fin A) (nx : AugState S)
    (s : Fin S) (a : Fin A) :
    histVisitCount (snocVec h (s₀, a₀, nx)) s a =
      histVisitCount h s a + if s₀ = s ∧ a₀ = a then 1 else 0 := by
  unfold histVisitCount
  let f : Fin (t + 1) → Prop := fun i => (snocVec h (s₀, a₀, nx) i).1 = s ∧ (snocVec h (s₀, a₀, nx) i).2.1 = a
  have hpart : (Finset.univ : Finset (Fin (t + 1))).filter f =
      ((Finset.univ : Finset (Fin t)).filter (fun i => (h i).1 = s ∧ (h i).2.1 = a)).image Fin.castSucc ∪
      (if s₀ = s ∧ a₀ = a then {Fin.last t} else ∅) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    by_cases hilt : i.1 < t
    · have hi_eq : i = Fin.castSucc ⟨i.1, hilt⟩ := Fin.ext rfl
      have hne : i ≠ Fin.last t := fun heq => by have := congrArg Fin.val heq; simp at this; omega
      have hsnoc : snocVec h (s₀, a₀, nx) i = h ⟨i.1, hilt⟩ := snocVec_lt h _ i hilt
      constructor
      · intro hf
        refine Or.inl ⟨⟨i.1, hilt⟩, ?_, hi_eq.symm⟩
        dsimp only [f] at hf; rwa [hsnoc] at hf
      · rintro (⟨j, hj, hji⟩ | hlast)
        · have hj_eq : j = ⟨i.1, hilt⟩ := Fin.ext (by simpa using congrArg Fin.val hji)
          subst hj_eq; dsimp only [f]; rwa [hsnoc]
        · split_ifs at hlast
          · exact (hne (Finset.mem_singleton.mp hlast)).elim
          · exact (Finset.notMem_empty i hlast).elim
    · have hi_eq : i.1 = t := by omega
      have hi_last : i = Fin.last t := Fin.ext hi_eq
      have hsnoc : snocVec h (s₀, a₀, nx) i = (s₀, a₀, nx) := snocVec_last h _ i hi_eq
      constructor
      · intro hf
        refine Or.inr ?_
        dsimp only [f] at hf; rw [hsnoc] at hf
        rw [if_pos hf]; exact Finset.mem_singleton.mpr hi_last
      · rintro (⟨j, _, hji⟩ | hlast)
        · have := congrArg Fin.val hji; simp at this; omega
        · split_ifs at hlast with hcond
          · dsimp only [f]; rwa [hsnoc]
          · exact (Finset.notMem_empty i hlast).elim
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin t)).filter (fun i => (h i).1 = s ∧ (h i).2.1 = a)).image Fin.castSucc)
      (if s₀ = s ∧ a₀ = a then {Fin.last t} else ∅) := by
    rw [Finset.disjoint_left]
    intro i hi hlast
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    split_ifs at hlast
    · have := congrArg Fin.val (Finset.mem_singleton.mp hlast); simp at this; omega
    · exact Finset.notMem_empty _ hlast
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castSucc_injective t)]
  split_ifs <;> simp

def histUsedCoords {S A t : ℕ} (h : MultiHist S A t) : Finset (Fin S × Fin A × ℕ) :=
  Finset.univ.biUnion fun s : Fin S =>
    Finset.univ.biUnion fun a : Fin A =>
      (Finset.range (histVisitCount h s a)).image (fun k => (s, a, k))

lemma mem_histUsedCoords {S A t : ℕ} (h : MultiHist S A t) (p : Fin S × Fin A × ℕ) :
    p ∈ histUsedCoords h ↔ p.2.2 < histVisitCount h p.1 p.2.1 := by
  unfold histUsedCoords
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨s, a, k, hk, hp⟩; rw [← hp]; exact hk
  · intro hk; exact ⟨p.1, p.2.1, p.2.2, hk, by cases p with | mk s p2 => cases p2; rfl⟩

lemma nextCoord_notMem_histUsedCoords {S A t : ℕ} (h : MultiHist S A t) (s : Fin S) (a : Fin A) :
    (s, a, histVisitCount h s a) ∉ histUsedCoords h := by
  rw [mem_histUsedCoords]; exact lt_irrefl _

def stackBox (S A t : ℕ) : Finset (Fin S × Fin A × ℕ) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range t)

lemma mem_stackBox {S A t : ℕ} (p : Fin S × Fin A × ℕ) :
    p ∈ stackBox S A t ↔ p.2.2 < t := by
  unfold stackBox
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]

lemma histUsedCoords_subset_stackBox {S A t : ℕ} (h : MultiHist S A t) :
    histUsedCoords h ⊆ stackBox S A t := by
  intro p hp
  rw [mem_histUsedCoords] at hp
  rw [mem_stackBox]
  exact lt_of_lt_of_le hp (histVisitCount_le h p.1 p.2.1)

-- Multi-episode trajectory on StackEnv S A

def stackTrace {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) :
    (t : ℕ) → Fin S × ℕ × MultiHist S A t
  | 0 => (s₀, 0, Fin.elim0)
  | t + 1 =>
    let prev := stackTrace s₀ alg ω t
    let s := prev.1
    let ep := prev.2.1
    let h := prev.2.2
    let a := alg t h s
    let nx := ω (s, a, histVisitCount h s a)
    let h' := snocVec h (s, a, nx)
    match nx with
    | .goal => (s₀, ep + 1, h')
    | .state s' => (s', ep, h')

def stackState {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) : Fin S :=
  (stackTrace s₀ alg ω t).1

def stackEpDone {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) : ℕ :=
  (stackTrace s₀ alg ω t).2.1

def stackHist {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) : MultiHist S A t :=
  (stackTrace s₀ alg ω t).2.2

def stackAction {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) : Fin A :=
  alg t (stackHist s₀ alg ω t) (stackState s₀ alg ω t)

def stackNext {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) : AugState S :=
  ω (stackState s₀ alg ω t, stackAction s₀ alg ω t,
    histVisitCount (stackHist s₀ alg ω t) (stackState s₀ alg ω t) (stackAction s₀ alg ω t))

def traceSupport (S A t : ℕ) : Finset (Fin S × ℕ × MultiHist S A t) :=
  Finset.univ ×ˢ (Finset.range (t + 1) ×ˢ Finset.univ)

lemma stackTrace_succ {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) :
    stackTrace s₀ alg ω (t + 1) =
      match stackNext s₀ alg ω t with
      | .goal => (s₀, stackEpDone s₀ alg ω t + 1,
          snocVec (stackHist s₀ alg ω t) (stackState s₀ alg ω t, stackAction s₀ alg ω t, .goal))
      | .state s' => (s', stackEpDone s₀ alg ω t,
          snocVec (stackHist s₀ alg ω t) (stackState s₀ alg ω t, stackAction s₀ alg ω t, .state s')) := by
  simp only [stackNext, stackState, stackEpDone, stackHist, stackAction]
  conv_lhs => rw [stackTrace]
  cases ω ((stackTrace s₀ alg ω t).1, alg t (stackTrace s₀ alg ω t).2.2 (stackTrace s₀ alg ω t).1,
    histVisitCount (stackTrace s₀ alg ω t).2.2 (stackTrace s₀ alg ω t).1
      (alg t (stackTrace s₀ alg ω t).2.2 (stackTrace s₀ alg ω t).1)) <;> rfl

lemma stackHist_succ {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) :
    stackHist s₀ alg ω (t + 1) =
      snocVec (stackHist s₀ alg ω t) (stackState s₀ alg ω t, stackAction s₀ alg ω t, stackNext s₀ alg ω t) := by
  unfold stackHist; rw [stackTrace_succ]; cases stackNext s₀ alg ω t <;> rfl

lemma stackEpDone_succ {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) :
    stackEpDone s₀ alg ω (t + 1) =
      stackEpDone s₀ alg ω t + if stackNext s₀ alg ω t = .goal then 1 else 0 := by
  change (stackTrace s₀ alg ω (t + 1)).2.1 = _
  rw [stackTrace_succ]
  cases stackNext s₀ alg ω t <;> simp

lemma stackEpDone_le {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) :
    stackEpDone s₀ alg ω t ≤ t := by
  induction t with
  | zero => simp [stackEpDone, stackTrace]
  | succ t ih => rw [stackEpDone_succ]; split_ifs <;> omega

lemma multiEpDone_le {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) (t : ℕ) :
    multiEpDone s₀ alg ω t ≤ t := by
  induction t with
  | zero => simp [multiEpDone_zero]
  | succ t ih =>
    rw [multiEpDone_succ]
    cases multiNext s₀ alg ω t
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

lemma stackTrace_mem_traceSupport {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) (t : ℕ) :
    stackTrace s₀ alg ω t ∈ traceSupport S A t := by
  unfold traceSupport
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, and_true]
  exact Nat.lt_succ_of_le (stackEpDone_le s₀ alg ω t)

lemma multiTrace_mem_traceSupport {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A) (t : ℕ) :
    multiTrace s₀ alg ω t ∈ traceSupport S A t := by
  unfold traceSupport
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, and_true]
  exact Nat.lt_succ_of_le (multiEpDone_le s₀ alg ω t)

lemma multiTracePrefix_mem_traceSupport {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (t : ℕ)
    (w : Fin t → SignedSSP.StepTable S A) :
    multiTracePrefix s₀ alg t w ∈ traceSupport S A t := by
  let ω : SignedSSP.EpEnv S A := fun k => if hk : k < t then w ⟨k, hk⟩ else fun _ => .goal
  have hpre : prefixEnv t ω = w := funext fun i => by simp [prefixEnv, ω, i.2]
  have heq : multiTracePrefix s₀ alg t w = multiTrace s₀ alg ω t := by simp [multiTrace, hpre]
  rw [heq]; exact multiTrace_mem_traceSupport s₀ alg ω t

lemma stackTrace_depends_on_used {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) :
    ∀ (t : ℕ) (ω₁ ω₂ : StackEnv S A),
      (∀ p ∈ histUsedCoords (stackHist s₀ alg ω₁ t), ω₁ p = ω₂ p) →
      stackTrace s₀ alg ω₁ t = stackTrace s₀ alg ω₂ t := by
  intro t
  induction t with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    intro ω₁ ω₂ hagree
    have hhist1 := stackHist_succ s₀ alg ω₁ t
    have hsub : histUsedCoords (stackHist s₀ alg ω₁ t) ⊆ histUsedCoords (stackHist s₀ alg ω₁ (t + 1)) := by
      intro p hp
      rw [mem_histUsedCoords] at hp ⊢
      rw [hhist1, histVisitCount_snoc]; omega
    have ih_eq : stackTrace s₀ alg ω₁ t = stackTrace s₀ alg ω₂ t :=
      ih ω₁ ω₂ (fun p hp => hagree p (hsub hp))
    have hq_mem : (stackState s₀ alg ω₁ t, stackAction s₀ alg ω₁ t,
        histVisitCount (stackHist s₀ alg ω₁ t) (stackState s₀ alg ω₁ t) (stackAction s₀ alg ω₁ t)) ∈
        histUsedCoords (stackHist s₀ alg ω₁ (t + 1)) := by
      rw [mem_histUsedCoords, hhist1, histVisitCount_snoc]
      simp
    have hnx_eq : stackNext s₀ alg ω₁ t = stackNext s₀ alg ω₂ t := by
      have h1 := hagree _ hq_mem
      simp only [stackNext, stackState, stackAction, stackHist] at h1 ⊢
      rw [← ih_eq]; exact h1
    rw [stackTrace_succ, stackTrace_succ, hnx_eq]
    have hs_eq : stackState s₀ alg ω₁ t = stackState s₀ alg ω₂ t := congrArg (fun x => x.1) ih_eq
    have hep_eq : stackEpDone s₀ alg ω₁ t = stackEpDone s₀ alg ω₂ t := congrArg (fun x => x.2.1) ih_eq
    have hh_eq : stackHist s₀ alg ω₁ t = stackHist s₀ alg ω₂ t := congrArg (fun x => x.2.2) ih_eq
    have ha_eq : stackAction s₀ alg ω₁ t = stackAction s₀ alg ω₂ t := by
      unfold stackAction; rw [hs_eq, hh_eq]
    rw [hs_eq, hep_eq, hh_eq, ha_eq]

def extendBox {S A : ℕ} (B : Finset (Fin S × Fin A × ℕ)) (w : B → AugState S) : StackEnv S A :=
  fun p => if hp : p ∈ B then w ⟨p, hp⟩ else .goal

lemma stackTrace_eq_extendBox {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (t m : ℕ) (htm : t ≤ m) (ω : StackEnv S A) :
    stackTrace s₀ alg ω t = stackTrace s₀ alg (extendBox (stackBox S A m) ((stackBox S A m).restrict ω)) t := by
  refine stackTrace_depends_on_used s₀ alg t ω _ fun p hp => ?_
  have hpB : p ∈ stackBox S A m := by
    have h1 := histUsedCoords_subset_stackBox (stackHist s₀ alg ω t) hp
    rw [mem_stackBox] at h1 ⊢; omega
  simp [extendBox, hpB, Finset.restrict]

lemma stackNext_eq_extendBox {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (t : ℕ) (ω : StackEnv S A) :
    stackNext s₀ alg ω t =
      stackNext s₀ alg (extendBox (stackBox S A (t + 1)) ((stackBox S A (t + 1)).restrict ω)) t := by
  have htr := stackTrace_eq_extendBox s₀ alg t (t + 1) (Nat.le_succ t) ω
  simp only [stackNext, stackState, stackAction, stackHist]
  rw [← htr]
  have hpB : ((stackTrace s₀ alg ω t).1, alg t (stackTrace s₀ alg ω t).2.2 (stackTrace s₀ alg ω t).1,
      histVisitCount (stackTrace s₀ alg ω t).2.2 (stackTrace s₀ alg ω t).1
        (alg t (stackTrace s₀ alg ω t).2.2 (stackTrace s₀ alg ω t).1)) ∈ stackBox S A (t + 1) := by
    rw [mem_stackBox]
    exact Nat.lt_succ_of_le (histVisitCount_le _ _ _)
  dsimp only [extendBox]
  rw [dif_pos hpB]; rfl

lemma measurable_stackTrace {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (t : ℕ) :
    Measurable (fun ω : StackEnv S A => stackTrace s₀ alg ω t) := by
  have heq : (fun ω : StackEnv S A => stackTrace s₀ alg ω t) =
      (fun w : (stackBox S A t) → AugState S => stackTrace s₀ alg (extendBox (stackBox S A t) w) t) ∘
        (stackBox S A t).restrict := by
    funext ω; exact stackTrace_eq_extendBox s₀ alg t t le_rfl ω
  rw [heq]
  exact Measurable.of_discrete.comp (Finset.measurable_restrict _)

lemma measurable_stackNext {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (t : ℕ) :
    Measurable (fun ω : StackEnv S A => stackNext s₀ alg ω t) := by
  have heq : (fun ω : StackEnv S A => stackNext s₀ alg ω t) =
      (fun w : (stackBox S A (t + 1)) → AugState S => stackNext s₀ alg (extendBox (stackBox S A (t + 1)) w) t) ∘
        (stackBox S A (t + 1)).restrict := by
    funext ω; exact stackNext_eq_extendBox s₀ alg t ω
  rw [heq]
  exact Measurable.of_discrete.comp (Finset.measurable_restrict _)

-- Core finite-sum peeling theorem on StackEnv S A (powers BOTH Stack Coupling AND Lemma 3.2 Freedman!)

lemma stackTrace_fiber_factor {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (t : ℕ) (tr : Fin S × ℕ × MultiHist S A t) (H : AugState S → ℝ) :
    let B := stackBox S A (t + 1)
    let μB : Measure (B → AugState S) := Measure.pi (fun p : B => M.transMeasure p.1.1 p.1.2.1)
    let trBox : (B → AugState S) → Fin S × ℕ × MultiHist S A t := fun w => stackTrace s₀ alg (extendBox B w) t
    let nxBox : (B → AugState S) → AugState S := fun w => stackNext s₀ alg (extendBox B w) t
    ∑ w ∈ Finset.univ.filter (fun w => trBox w = tr), (μB {w}).toReal * H (nxBox w) =
      (μB {w | trBox w = tr}).toReal * dot (M.P tr.1 (alg t tr.2.2 tr.1)) H := by
  intro B μB trBox nxBox
  let s := tr.1
  let h := tr.2.2
  let a := alg t h s
  let q_val : Fin S × Fin A × ℕ := (s, a, histVisitCount h s a)
  have hq_mem : q_val ∈ B := by
    rw [mem_stackBox]; exact Nat.lt_succ_of_le (histVisitCount_le h s a)
  let q : B := ⟨q_val, hq_mem⟩
  let e : (B → AugState S) ≃ AugState S × ({p : B // p ≠ q} → AugState S) :=
    { toFun := fun w => (w q, fun p => w p.1)
      invFun := fun z p => if hp : p = q then z.1 else z.2 ⟨p, hp⟩
      left_inv := fun w => funext fun p => by by_cases hp : p = q <;> simp [hp]
      right_inv := fun ⟨y, w'⟩ => Prod.ext (by simp) (funext fun p => by simp [p.2]) }
  have hfiber_indep : ∀ (y₁ y₂ : AugState S) (w' : {p : B // p ≠ q} → AugState S),
      trBox (e.symm (y₁, w')) = tr ↔ trBox (e.symm (y₂, w')) = tr := by
    have hdir : ∀ (y₁ y₂ : AugState S) (w' : {p : B // p ≠ q} → AugState S),
        trBox (e.symm (y₁, w')) = tr → trBox (e.symm (y₂, w')) = tr := by
      intro y₁ y₂ w' h1
      have heq : stackTrace s₀ alg (extendBox B (e.symm (y₁, w'))) t =
          stackTrace s₀ alg (extendBox B (e.symm (y₂, w'))) t := by
        refine stackTrace_depends_on_used s₀ alg t _ _ fun p hp => ?_
        have hp_used : p ∈ histUsedCoords h := by
          have : stackHist s₀ alg (extendBox B (e.symm (y₁, w'))) t = h := congrArg (fun x => x.2.2) h1
          rwa [this] at hp
        have hp_ne : p ≠ q_val := fun heq =>
          nextCoord_notMem_histUsedCoords h s a (show q_val ∈ histUsedCoords h by rwa [← heq])
        have hpB : p ∈ B := by
          have := histUsedCoords_subset_stackBox h hp_used; rw [mem_stackBox] at this ⊢; omega
        have hp_ne_q : (⟨p, hpB⟩ : B) ≠ q := fun heq => hp_ne (congrArg Subtype.val heq)
        simp [extendBox, hpB, e, hp_ne_q]
      dsimp only [trBox] at h1 ⊢; rw [← heq, h1]
    intro y₁ y₂ w'; exact ⟨hdir y₁ y₂ w', hdir y₂ y₁ w'⟩
  have hweight : ∀ (y : AugState S) (w' : {p : B // p ≠ q} → AugState S),
      (μB {e.symm (y, w')}).toReal =
        M.P s a y * ∏ p : {p : B // p ≠ q}, M.P p.1.1.1 p.1.1.2.1 (w' p) := by
    intro y w'
    have hprod : (μB {e.symm (y, w')}).toReal = ∏ p : B, M.P p.1.1 p.1.2.1 (e.symm (y, w') p) := by
      dsimp only [μB]
      rw [measure_pi_singleton, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [SignedSSP.transMeasure, distMeasure_singleton, ENNReal.toReal_ofReal (M.P_nonneg _ _ _)]
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    congr 1
    · simp [e, q, q_val, s, a]
    · refine Finset.prod_bij (fun p hp => (⟨p, (Finset.mem_erase.mp hp).1⟩ : {p : B // p ≠ q}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, rfl⟩)
        (fun p hp => by simp [e, (Finset.mem_erase.mp hp).1])
  have hsum_fiber : ∀ H' : AugState S → ℝ,
      ∑ w ∈ Finset.univ.filter (fun w => trBox w = tr), (μB {w}).toReal * H' (nxBox w) =
        (∑ w' : {p : B // p ≠ q} → AugState S,
          if trBox (e.symm (.goal, w')) = tr then ∏ p : {p : B // p ≠ q}, M.P p.1.1.1 p.1.1.2.1 (w' p) else 0) *
        dot (M.P s a) H' := by
    intro H'
    rw [Finset.sum_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hrew : ∀ (y : AugState S) (w' : {p : B // p ≠ q} → AugState S),
        (if trBox (e.symm (y, w')) = tr then (μB {e.symm (y, w')}).toReal * H' (nxBox (e.symm (y, w'))) else 0) =
          (if trBox (e.symm (.goal, w')) = tr then ∏ p : {p : B // p ≠ q}, M.P p.1.1.1 p.1.1.2.1 (w' p) else 0) *
            (M.P s a y * H' y) := by
      intro y w'
      have hiff := hfiber_indep y .goal w'
      by_cases hm : trBox (e.symm (.goal, w')) = tr
      · have hmy : trBox (e.symm (y, w')) = tr := hiff.mpr hm
        have hnx : nxBox (e.symm (y, w')) = y := by
          dsimp only [nxBox, stackNext, stackState, stackAction, stackHist]
          change extendBox B (e.symm (y, w'))
            ((trBox (e.symm (y, w'))).1, alg t (trBox (e.symm (y, w'))).2.2 (trBox (e.symm (y, w'))).1,
              histVisitCount (trBox (e.symm (y, w'))).2.2 (trBox (e.symm (y, w'))).1
                (alg t (trBox (e.symm (y, w'))).2.2 (trBox (e.symm (y, w'))).1)) = y
          rw [hmy]
          change extendBox B (e.symm (y, w')) q_val = y
          simp [extendBox, hq_mem, q, e]
        rw [if_pos hmy, if_pos hm, hnx, hweight y w']; ring
      · rw [if_neg (fun h => hm (hiff.mp h)), if_neg hm, zero_mul]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    rfl
  rw [hsum_fiber H]
  congr 1
  have hone := hsum_fiber (fun _ => (1 : ℝ))
  rw [dot_const (M.P_isDist s a), mul_one] at hone
  rw [← hone]
  simp only [mul_one]
  have hμ_sum : μB {w | trBox w = tr} = ∑ w ∈ Finset.univ.filter (fun w => trBox w = tr), μB {w} := by
    rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_fintype, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => by by_cases h : trBox w = tr <;> simp [Set.indicator, h]
  rw [hμ_sum, ENNReal.toReal_sum (fun w _ => measure_ne_top μB {w})]

lemma stackTrace_step_integral {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (t : ℕ) (G : (Fin S × ℕ × MultiHist S A t) → AugState S → ℝ) :
    ∫ ω, G (stackTrace s₀ alg ω t) (stackNext s₀ alg ω t) ∂M.stackMeasure =
      ∑ tr ∈ traceSupport S A t,
        (M.stackMeasure {ω | stackTrace s₀ alg ω t = tr}).toReal *
          dot (M.P tr.1 (alg t tr.2.2 tr.1)) (G tr) := by
  let B := stackBox S A (t + 1)
  let μB : Measure (B → AugState S) := Measure.pi (fun p : B => M.transMeasure p.1.1 p.1.2.1)
  let trBox : (B → AugState S) → Fin S × ℕ × MultiHist S A t := fun w =>
    stackTrace s₀ alg (extendBox B w) t
  let nxBox : (B → AugState S) → AugState S := fun w =>
    stackNext s₀ alg (extendBox B w) t
  have hcongr_fn : (fun ω : StackEnv S A => G (stackTrace s₀ alg ω t) (stackNext s₀ alg ω t)) =
      fun ω => (fun w : B → AugState S => G (trBox w) (nxBox w)) (B.restrict ω) := by
    funext ω; dsimp only [trBox, nxBox]
    rw [← stackTrace_eq_extendBox s₀ alg t (t + 1) (Nat.le_succ t) ω,
      ← stackNext_eq_extendBox s₀ alg t ω]
  have hmap : Measure.map B.restrict M.stackMeasure = μB :=
    Measure.infinitePi_map_restrict (μ := fun p : Fin S × Fin A × ℕ => M.transMeasure p.1 p.2.1) (I := B)
  have hint_red : ∫ ω, (fun w : B → AugState S => G (trBox w) (nxBox w)) (B.restrict ω) ∂M.stackMeasure =
      ∫ w, G (trBox w) (nxBox w) ∂μB := by
    rw [← hmap, integral_map (Finset.measurable_restrict B).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hcongr_fn, hint_red, integral_fintype _ (Integrable.of_finite)]
  simp only [smul_eq_mul, Measure.real]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (B → AugState S)))
    (t := traceSupport S A t) (g := trBox) (fun w _ => stackTrace_mem_traceSupport s₀ alg _ t)]
  refine Finset.sum_congr rfl fun tr _ => ?_
  have hlhs_congr : ∑ w ∈ Finset.univ.filter (fun w => trBox w = tr), (μB {w}).toReal * G (trBox w) (nxBox w) =
      ∑ w ∈ Finset.univ.filter (fun w => trBox w = tr), (μB {w}).toReal * G tr (nxBox w) :=
    Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  rw [hlhs_congr, stackTrace_fiber_factor M s₀ alg t tr (G tr)]
  congr 2
  have hpre : {ω : StackEnv S A | stackTrace s₀ alg ω t = tr} = B.restrict ⁻¹' {w | trBox w = tr} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, trBox]
    rw [← stackTrace_eq_extendBox s₀ alg t (t + 1) (Nat.le_succ t) ω]
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict B) MeasurableSet.of_discrete, hmap]

-- Exact Stack Coupling: stackTrace law equals multiTrace law for every t!

lemma stackTrace_law_eq_multiTrace_law {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A) :
    ∀ (t : ℕ) (tr : Fin S × ℕ × MultiHist S A t),
      M.stackMeasure {ω | stackTrace s₀ alg ω t = tr} =
        M.epEnvMeasure {ω | multiTrace s₀ alg ω t = tr} := by
  intro t
  induction t with
  | zero =>
    intro tr
    by_cases h0 : tr = (s₀, 0, Fin.elim0)
    · subst h0
      have h1 : {ω : StackEnv S A | stackTrace s₀ alg ω 0 = (s₀, 0, Fin.elim0)} = Set.univ := by
        ext ω; simp [stackTrace]
      have h2 : {ω : SignedSSP.EpEnv S A | multiTrace s₀ alg ω 0 = (s₀, 0, Fin.elim0)} = Set.univ := by
        ext ω; simp [multiTrace, multiTracePrefix]
      rw [h1, h2, measure_univ, measure_univ]
    · have h1 : {ω : StackEnv S A | stackTrace s₀ alg ω 0 = tr} = ∅ := by
        ext ω; simp [stackTrace, Ne.symm h0]
      have h2 : {ω : SignedSSP.EpEnv S A | multiTrace s₀ alg ω 0 = tr} = ∅ := by
        ext ω; simp [multiTrace, multiTracePrefix, Ne.symm h0]
      rw [h1, h2, measure_empty, measure_empty]
  | succ t ih =>
    intro tr'
    -- Compare toReal via indicator integral on both spaces
    let stepTr : (Fin S × ℕ × MultiHist S A t) → AugState S → Fin S × ℕ × MultiHist S A (t + 1) :=
      fun tr nx =>
        let s := tr.1; let ep := tr.2.1; let h := tr.2.2; let a := alg t h s
        match nx with
        | .goal => (s₀, ep + 1, snocVec h (s, a, .goal))
        | .state s' => (s', ep, snocVec h (s, a, .state s'))
    let G : (Fin S × ℕ × MultiHist S A t) → AugState S → ℝ := fun tr nx =>
      if stepTr tr nx = tr' then 1 else 0
    have hstack_int : (M.stackMeasure {ω | stackTrace s₀ alg ω (t + 1) = tr'}).toReal =
        ∫ ω, G (stackTrace s₀ alg ω t) (stackNext s₀ alg ω t) ∂M.stackMeasure := by
      have hm : MeasurableSet {ω : StackEnv S A | stackTrace s₀ alg ω (t + 1) = tr'} :=
        measurable_stackTrace s₀ alg (t + 1) (MeasurableSet.singleton tr')
      have h1 := integral_indicator_one (μ := M.stackMeasure) hm
      change M.stackMeasure.real {ω | stackTrace s₀ alg ω (t + 1) = tr'} = _
      rw [← h1]
      congr 1; funext ω
      have hstep : stackTrace s₀ alg ω (t + 1) = stepTr (stackTrace s₀ alg ω t) (stackNext s₀ alg ω t) := by
        rw [stackTrace_succ]; unfold stepTr stackState stackEpDone stackHist stackAction
        cases stackNext s₀ alg ω t <;> rfl
      simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply, hstep, G]
    have hep_int : (M.epEnvMeasure {ω | multiTrace s₀ alg ω (t + 1) = tr'}).toReal =
        ∑ tr ∈ traceSupport S A t,
          (M.epEnvMeasure {ω | multiTrace s₀ alg ω t = tr}).toReal *
            dot (M.P tr.1 (alg t tr.2.2 tr.1)) (G tr) := by
      have hm : MeasurableSet {ω : SignedSSP.EpEnv S A | multiTrace s₀ alg ω (t + 1) = tr'} :=
        measurable_multiTrace s₀ alg (t + 1) (MeasurableSet.singleton tr')
      have h1 := integral_indicator_one (μ := M.epEnvMeasure) hm
      change M.epEnvMeasure.real {ω | multiTrace s₀ alg ω (t + 1) = tr'} = _
      rw [← h1]
      let f : (Fin t → SignedSSP.StepTable S A) → SignedSSP.EpEnv S A → ℝ := fun w ω' =>
        let tr := multiTracePrefix s₀ alg t w
        G tr (ω' 0 (tr.1, alg t tr.2.2 tr.1))
      have hb_f : Integrable (Function.uncurry f)
          ((Measure.pi (fun _ : Fin t => M.stepMeasure)).prod (infMeasure M.stepMeasure)) := by
        have hcomp : Function.uncurry f =
            (fun q : (Fin t → SignedSSP.StepTable S A) × SignedSSP.StepTable S A =>
              let tr := multiTracePrefix s₀ alg t q.1
              G tr (q.2 (tr.1, alg t tr.2.2 tr.1))) ∘
            (fun q : (Fin t → SignedSSP.StepTable S A) × SignedSSP.EpEnv S A => (q.1, q.2 0)) := rfl
        rw [hcomp]
        refine Integrable.of_bound
          ((Measurable.of_discrete.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).aestronglyMeasurable)
          1 (ae_of_all _ fun ⟨w, ω'⟩ => by
            rw [Real.norm_eq_abs]; dsimp only [Function.comp_apply, G]; split_ifs <;> norm_num)
      have hcongr_fn : Set.indicator {ω' : SignedSSP.EpEnv S A | multiTrace s₀ alg ω' (t + 1) = tr'} 1 =
          fun ω => f (prefixEnv t ω) (shiftEnv t ω) := by
        funext ω
        have hsucc : multiTrace s₀ alg ω (t + 1) = stepTr (multiTrace s₀ alg ω t) (multiNext s₀ alg ω t) := by
          rw [multiTrace_succ]; unfold stepTr multiState multiAction multiHist; cases multiNext s₀ alg ω t <;> rfl
        simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply, hsucc]
        dsimp only [f, shiftEnv, multiTrace, multiNext, multiState, multiAction, multiHist, G]
        rw [Nat.zero_add]
      rw [hcongr_fn]
      rw [SignedSSP.epEnvMeasure, integral_infMeasure_split M.stepMeasure t f hb_f]
      have hinner : ∀ w : Fin t → SignedSSP.StepTable S A,
          ∫ ω', f w ω' ∂infMeasure M.stepMeasure =
            dot (M.P (multiTracePrefix s₀ alg t w).1 (alg t (multiTracePrefix s₀ alg t w).2.2 (multiTracePrefix s₀ alg t w).1))
              (G (multiTracePrefix s₀ alg t w)) := by
        intro w
        let tr := multiTracePrefix s₀ alg t w
        have heq1 : (fun ω' : SignedSSP.EpEnv S A => f w ω') =
            fun ω' => (fun u : Fin 1 → SignedSSP.StepTable S A => G tr (u 0 (tr.1, alg t tr.2.2 tr.1)))
              (prefixEnv 1 ω') := rfl
        rw [heq1, integral_infMeasure_prefix M.stepMeasure 1
            (fun u : Fin 1 → SignedSSP.StepTable S A => G tr (u 0 (tr.1, alg t tr.2.2 tr.1))),
          M.sum_pi_one_step_real (fun x => G tr (x (tr.1, alg t tr.2.2 tr.1))),
          M.sum_stepMeasure_eval_real tr.1 (alg t tr.2.2 tr.1) (G tr)]
      simp_rw [hinner]
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin t → SignedSSP.StepTable S A)))
        (t := traceSupport S A t) (g := multiTracePrefix s₀ alg t)
        (fun w _ => multiTracePrefix_mem_traceSupport s₀ alg t w)]
      refine Finset.sum_congr rfl fun tr _ => ?_
      have hrew : ∑ w ∈ Finset.univ.filter (fun w => multiTracePrefix s₀ alg t w = tr),
            (Measure.pi (fun _ : Fin t => M.stepMeasure)).real {w} *
              dot (M.P (multiTracePrefix s₀ alg t w).1
                (alg t (multiTracePrefix s₀ alg t w).2.2 (multiTracePrefix s₀ alg t w).1))
                (G (multiTracePrefix s₀ alg t w)) =
          (∑ w ∈ Finset.univ.filter (fun w => multiTracePrefix s₀ alg t w = tr),
            (Measure.pi (fun _ : Fin t => M.stepMeasure)).real {w}) *
            dot (M.P tr.1 (alg t tr.2.2 tr.1)) (G tr) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      rw [hrew]
      congr 1
      have hmp := measurePreserving_prefixEnv M.stepMeasure t
      have hpre : {ω : SignedSSP.EpEnv S A | multiTrace s₀ alg ω t = tr} =
          prefixEnv t ⁻¹' {w | multiTracePrefix s₀ alg t w = tr} := rfl
      change _ = ((infMeasure M.stepMeasure) {ω : SignedSSP.EpEnv S A | multiTrace s₀ alg ω t = tr}).toReal
      rw [hpre, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
      have hμ_sum : Measure.pi (fun _ : Fin t => M.stepMeasure) {w | multiTracePrefix s₀ alg t w = tr} =
          ∑ w ∈ Finset.univ.filter (fun w => multiTracePrefix s₀ alg t w = tr),
            Measure.pi (fun _ : Fin t => M.stepMeasure) {w} := by
        rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_fintype, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by by_cases h : multiTracePrefix s₀ alg t w = tr <;> simp [Set.indicator, h]
      rw [hμ_sum, ENNReal.toReal_sum (fun w _ => measure_ne_top _ _)]
      rfl
    have htoReal : (M.stackMeasure {ω | stackTrace s₀ alg ω (t + 1) = tr'}).toReal =
        (M.epEnvMeasure {ω | multiTrace s₀ alg ω (t + 1) = tr'}).toReal := by
      rw [hstack_int, stackTrace_step_integral, hep_int]
      refine Finset.sum_congr rfl fun tr _ => by rw [ih tr]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp htoReal

-- Stack-space stopping time, total return, and regret, coupled to epEnvMeasure

noncomputable def stackTau {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (ω : StackEnv S A) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : K ≤ stackEpDone s₀ alg ω t), (t : ℕ∞)

lemma stackEpDone_mono {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A) :
    Monotone (stackEpDone s₀ alg ω) := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [stackEpDone_succ]; split_ifs <;> omega

lemma nat_lt_stackTau_iff {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (ω : StackEnv S A) (t : ℕ) :
    (t : ℕ∞) < stackTau s₀ alg K ω ↔ stackEpDone s₀ alg ω t < K := by
  unfold stackTau
  constructor
  · intro h
    by_contra hge; push_neg at hge
    have hle : (⨅ (u : ℕ) (_ : K ≤ stackEpDone s₀ alg ω u), (u : ℕ∞)) ≤ (t : ℕ∞) :=
      iInf₂_le t hge
    exact not_lt_of_ge hle h
  · intro hlt
    have hle : ((t + 1 : ℕ) : ℕ∞) ≤ ⨅ (u : ℕ) (_ : K ≤ stackEpDone s₀ alg ω u), (u : ℕ∞) := by
      refine le_iInf₂ fun u hu => ?_
      have htu : t + 1 ≤ u := by
        by_contra hlt'; push_neg at hlt'
        have := stackEpDone_mono s₀ alg ω (Nat.le_of_lt_succ hlt')
        omega
      exact_mod_cast htu
    have hlt1 : (t : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self t
    exact lt_of_lt_of_le hlt1 hle

lemma stackTau_eq_coe_iff {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (ω : StackEnv S A) (t : ℕ) :
    stackTau s₀ alg K ω = (t : ℕ∞) ↔
      K ≤ stackEpDone s₀ alg ω t ∧ ∀ u < t, stackEpDone s₀ alg ω u < K := by
  constructor
  · intro h
    refine ⟨?_, fun u hu => (nat_lt_stackTau_iff s₀ alg K ω u).mp (by rw [h]; exact_mod_cast hu)⟩
    by_contra hlt; push_neg at hlt
    have := (nat_lt_stackTau_iff s₀ alg K ω t).mpr hlt
    rw [h] at this; exact lt_irrefl _ this
  · rintro ⟨hge, hlt⟩
    apply le_antisymm
    · exact iInf₂_le t hge
    · refine le_iInf₂ fun u hu => ?_
      have htu : t ≤ u := by
        by_contra hlt'; push_neg at hlt'
        exact absurd hu (not_le.mpr (hlt u hlt'))
      exact_mod_cast htu

lemma stackTrace_law_set_eq {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (t : ℕ) (P : (Fin S × ℕ × MultiHist S A t) → Prop) :
    M.stackMeasure {ω | P (stackTrace s₀ alg ω t)} =
      M.epEnvMeasure {ω | P (multiTrace s₀ alg ω t)} := by
  classical
  have h1 : {ω : StackEnv S A | P (stackTrace s₀ alg ω t)} =
      ⋃ tr ∈ (traceSupport S A t).filter P, {ω | stackTrace s₀ alg ω t = tr} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter]
    constructor
    · intro h; exact ⟨stackTrace s₀ alg ω t, ⟨stackTrace_mem_traceSupport s₀ alg ω t, h⟩, rfl⟩
    · rintro ⟨tr, ⟨_, hp⟩, htr⟩; rwa [htr]
  have h2 : {ω : SignedSSP.EpEnv S A | P (multiTrace s₀ alg ω t)} =
      ⋃ tr ∈ (traceSupport S A t).filter P, {ω | multiTrace s₀ alg ω t = tr} := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter]
    constructor
    · intro h; exact ⟨multiTrace s₀ alg ω t, ⟨multiTrace_mem_traceSupport s₀ alg ω t, h⟩, rfl⟩
    · rintro ⟨tr, ⟨_, hp⟩, htr⟩; rwa [htr]
  rw [h1, h2, measure_biUnion_finset, measure_biUnion_finset]
  · exact Finset.sum_congr rfl fun tr _ => stackTrace_law_eq_multiTrace_law M s₀ alg t tr
  · intro x _ y _ hxy; change Disjoint _ _; rw [Set.disjoint_left]; intro ω hx hy; exact hxy (hx.symm.trans hy)
  · intro tr _; exact measurable_multiTrace s₀ alg t (MeasurableSet.singleton tr)
  · intro x _ y _ hxy; change Disjoint _ _; rw [Set.disjoint_left]; intro ω hx hy; exact hxy (hx.symm.trans hy)
  · intro tr _; exact measurable_stackTrace s₀ alg t (MeasurableSet.singleton tr)

lemma stackTau_law_lt_eq {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (K t : ℕ) :
    M.stackMeasure {ω | (t : ℕ∞) < stackTau s₀ alg K ω} =
      M.epEnvMeasure {ω | (t : ℕ∞) < multiTau s₀ alg K ω} := by
  have h1 : {ω : StackEnv S A | (t : ℕ∞) < stackTau s₀ alg K ω} =
      {ω | (stackTrace s₀ alg ω t).2.1 < K} := by
    ext ω; exact nat_lt_stackTau_iff s₀ alg K ω t
  have h2 : {ω : SignedSSP.EpEnv S A | (t : ℕ∞) < multiTau s₀ alg K ω} =
      {ω | (multiTrace s₀ alg ω t).2.1 < K} := by
    ext ω; exact nat_lt_multiTau_iff s₀ alg K ω t
  rw [h1, h2]
  exact stackTrace_law_set_eq M s₀ alg t (fun tr => tr.2.1 < K)

lemma stackTau_ae_ne_top {S A : ℕ} (M : SignedSSP S A) (hreach : M.AllReach) (hA : 0 < A)
    (alg : DetLearner S A) (K : ℕ) :
    ∀ᵐ ω ∂M.stackMeasure, stackTau M.s₀ alg K ω ≠ ⊤ := by
  have hmeas_lt : ∀ t : ℕ, MeasurableSet {ω : StackEnv S A | (t : ℕ∞) < stackTau M.s₀ alg K ω} := by
    intro t
    have heq : {ω : StackEnv S A | (t : ℕ∞) < stackTau M.s₀ alg K ω} =
        (fun ω => stackTrace M.s₀ alg ω t) ⁻¹' {tr | tr.2.1 < K} := by
      ext ω; exact nat_lt_stackTau_iff _ _ _ _ _
    rw [heq]; exact measurable_stackTrace M.s₀ alg t MeasurableSet.of_discrete
  have hmeas_tau : Measurable (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω : ℝ≥0∞)) := by
    refine measurable_of_Ioi fun a => ?_
    by_cases htop : a = ⊤
    · subst htop; simp
    · let n := Nat.floor a.toReal
      have heq : (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω : ℝ≥0∞)) ⁻¹' Set.Ioi a =
          {ω | ((if (n : ℝ≥0∞) ≤ a then n else n - 1 : ℕ) : ℕ∞) < stackTau M.s₀ alg K ω} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_setOf_eq]
        cases hτ : stackTau M.s₀ alg K ω with
        | top => simp [lt_top_iff_ne_top, htop]; split_ifs <;> simp
        | coe k =>
          split_ifs with hle
          · constructor
            · intro hlt
              have hk : n < k := by
                by_contra hle'; push_neg at hle'
                have : (k : ℝ≥0∞) ≤ a := le_trans (Nat.cast_le.mpr hle') hle
                exact not_lt_of_ge this hlt
              exact_mod_cast hk
            · intro hlt
              have hk : n < k := by exact_mod_cast hlt
              have ha_lt : a < ((n + 1 : ℕ) : ℝ≥0∞) := by
                have hfin := ENNReal.ofReal_toReal htop
                have hltR : a.toReal < (n : ℝ) + 1 := Nat.lt_floor_add_one a.toReal
                have hcast : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) := by
                  rw [Nat.cast_add, Nat.cast_one, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
                    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
                rw [← hfin, hcast]
                exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hltR
              exact lt_of_lt_of_le ha_lt (Nat.cast_le.mpr hk)
          · push_neg at hle
            have ha_lt_n : a < (n : ℝ≥0∞) := hle
            have hn_pos : 0 < n := by
              by_contra h0; have : n = 0 := by omega
              rw [this, Nat.cast_zero] at ha_lt_n; exact not_lt_zero' ha_lt_n
            have hle_pred : ((n - 1 : ℕ) : ℝ≥0∞) ≤ a := by
              have hfin := ENNReal.ofReal_toReal htop
              have hleR : ((n - 1 : ℕ) : ℝ) ≤ a.toReal := by
                have hfl : (n : ℝ) ≤ a.toReal := Nat.floor_le ENNReal.toReal_nonneg
                have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
                linarith
              rw [← hfin, ← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal hleR
            constructor
            · intro hlt
              have hk : n - 1 < k := by
                by_contra hle'; push_neg at hle'
                have : (k : ℝ≥0∞) ≤ a := le_trans (Nat.cast_le.mpr hle') hle_pred
                exact not_lt_of_ge this hlt
              exact_mod_cast hk
            · intro hlt
              have hk : n ≤ k := by
                have h1 : n - 1 < k := Nat.cast_lt.mp hlt
                omega
              exact lt_of_lt_of_le ha_lt_n (Nat.cast_le.mpr hk)
      rw [heq]; exact hmeas_lt _
  have hlint : ∫⁻ ω, (stackTau M.s₀ alg K ω : ℝ≥0∞) ∂M.stackMeasure ≤ ENNReal.ofReal ((K : ℝ) * M.Tmax) := by
    have htsum : ∫⁻ ω, (stackTau M.s₀ alg K ω : ℝ≥0∞) ∂M.stackMeasure =
        ∑' t : ℕ, M.stackMeasure {ω | (t : ℕ∞) < stackTau M.s₀ alg K ω} := by
      have hpt : ∀ ω : StackEnv S A, (stackTau M.s₀ alg K ω : ℝ≥0∞) =
          ∑' t : ℕ, Set.indicator {ω' | (t : ℕ∞) < stackTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω := by
        intro ω
        cases hτ : stackTau M.s₀ alg K ω with
        | top =>
          have hall : ∀ t : ℕ, Set.indicator {ω' | (t : ℕ∞) < stackTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
            fun t => by simp [Set.indicator, hτ]
          simp_rw [hall]; exact tsum_nat_one_ennreal.symm
        | coe k =>
          have h1 : ∀ t : ℕ, Set.indicator {ω' | (t : ℕ∞) < stackTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω =
              if t < k then 1 else 0 := fun t => by
            by_cases htk : t < k
            · have hmem : (t : ℕ∞) < stackTau M.s₀ alg K ω := by rw [hτ]; exact_mod_cast htk
              simp only [Set.indicator, Set.mem_setOf_eq, if_pos hmem, if_pos htk]
            · have hnot : ¬ (t : ℕ∞) < stackTau M.s₀ alg K ω := by rw [hτ]; exact_mod_cast htk
              simp only [Set.indicator, Set.mem_setOf_eq, if_neg hnot, if_neg htk]
          simp_rw [h1]
          rw [tsum_eq_sum (s := Finset.range k) (fun t ht => by simp [Finset.mem_range.not.mp ht])]
          have hsum : ∑ t ∈ Finset.range k, (if t < k then (1 : ℝ≥0∞) else 0) = ∑ _t ∈ Finset.range k, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun t ht => by rw [if_pos (Finset.mem_range.mp ht)]
          rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; rfl
      simp_rw [hpt]
      rw [lintegral_tsum (fun t => (measurable_const.indicator (hmeas_lt t)).aemeasurable)]
      refine tsum_congr fun t => by rw [lintegral_indicator (hmeas_lt t), lintegral_one, Measure.restrict_apply_univ]
    rw [htsum]
    simp_rw [stackTau_law_lt_eq M M.s₀ alg K]
    have hmulti := M.multiTau_exp_le hreach hA alg K
    have htsum_m : ∫⁻ ω, (multiTau M.s₀ alg K ω : ℝ≥0∞) ∂M.epEnvMeasure =
        ∑' t : ℕ, M.epEnvMeasure {ω | (t : ℕ∞) < multiTau M.s₀ alg K ω} := by
      have hpt : ∀ ω : SignedSSP.EpEnv S A, (multiTau M.s₀ alg K ω : ℝ≥0∞) =
          ∑' t : ℕ, Set.indicator {ω' | (t : ℕ∞) < multiTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω := by
        intro ω
        cases hτ : multiTau M.s₀ alg K ω with
        | top =>
          have hall : ∀ t : ℕ, Set.indicator {ω' | (t : ℕ∞) < multiTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
            fun t => by simp [Set.indicator, hτ]
          simp_rw [hall]; exact tsum_nat_one_ennreal.symm
        | coe k =>
          have h1 : ∀ t : ℕ, Set.indicator {ω' | (t : ℕ∞) < multiTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω =
              if t < k then 1 else 0 := fun t => by
            by_cases htk : t < k
            · have hmem : (t : ℕ∞) < multiTau M.s₀ alg K ω := by rw [hτ]; exact_mod_cast htk
              simp only [Set.indicator, Set.mem_setOf_eq, if_pos hmem, if_pos htk]
            · have hnot : ¬ (t : ℕ∞) < multiTau M.s₀ alg K ω := by rw [hτ]; exact_mod_cast htk
              simp only [Set.indicator, Set.mem_setOf_eq, if_neg hnot, if_neg htk]
          simp_rw [h1]
          rw [tsum_eq_sum (s := Finset.range k) (fun t ht => by simp [Finset.mem_range.not.mp ht])]
          have hsum : ∑ t ∈ Finset.range k, (if t < k then (1 : ℝ≥0∞) else 0) = ∑ _t ∈ Finset.range k, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun t ht => by rw [if_pos (Finset.mem_range.mp ht)]
          rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; rfl
      simp_rw [hpt]
      have hmeas_m : ∀ t : ℕ, MeasurableSet {ω : SignedSSP.EpEnv S A | (t : ℕ∞) < multiTau M.s₀ alg K ω} := fun t => by
        have heq : {ω : SignedSSP.EpEnv S A | (t : ℕ∞) < multiTau M.s₀ alg K ω} =
            (fun ω => multiTrace M.s₀ alg ω t) ⁻¹' {tr | tr.2.1 < K} := by ext ω; exact nat_lt_multiTau_iff _ _ _ _ _
        rw [heq]; exact measurable_multiTrace M.s₀ alg t MeasurableSet.of_discrete
      rw [lintegral_tsum (fun t => (measurable_const.indicator (hmeas_m t)).aemeasurable)]
      refine tsum_congr fun t => by rw [lintegral_indicator (hmeas_m t), lintegral_one, Measure.restrict_apply_univ]
    rwa [← htsum_m]
  have hfin : ∫⁻ ω, (stackTau M.s₀ alg K ω : ℝ≥0∞) ∂M.stackMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
  filter_upwards [ae_lt_top hmeas_tau hfin] with ω hlt
  intro htop; rw [htop] at hlt; exact lt_irrefl (⊤ : ℝ≥0∞) hlt

noncomputable def stackReturn {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A)
    (K : ℕ) (ω : StackEnv S A) : ℝ :=
  if stackTau M.s₀ alg K ω = ⊤ then 0
  else ∑ t ∈ Finset.range (stackTau M.s₀ alg K ω).toNat,
    M.r (stackState M.s₀ alg ω t) (stackAction M.s₀ alg ω t)

noncomputable def stackRegret {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A)
    (K : ℕ) (ω : StackEnv S A) : ℝ :=
  (K : ℝ) * M.Vstar M.s₀ - stackReturn M alg K ω

lemma histReturn_eq_sum {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A) :
    ∀ (t : ℕ) (ω : StackEnv S A),
      ∑ u ∈ Finset.range t, M.r (stackState s₀ alg ω u) (stackAction s₀ alg ω u) =
        ∑ i : Fin t, M.r ((stackHist s₀ alg ω t i).1) ((stackHist s₀ alg ω t i).2.1) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ω
    rw [Finset.sum_range_succ, ih ω, Fin.sum_univ_castSucc]
    have hhist1 := stackHist_succ s₀ alg ω t
    rw [hhist1]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [snocVec_lt _ _ i.castSucc i.2]; rfl
    · rw [snocVec_last _ _ (Fin.last t) rfl]

lemma multiHistReturn_eq_sum {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A) :
    ∀ (t : ℕ) (ω : SignedSSP.EpEnv S A),
      ∑ u ∈ Finset.range t, M.r (multiState s₀ alg ω u) (multiAction s₀ alg ω u) =
        ∑ i : Fin t, M.r ((multiHist s₀ alg ω t i).1) ((multiHist s₀ alg ω t i).2.1) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ω
    rw [Finset.sum_range_succ, ih ω, Fin.sum_univ_castSucc]
    have hhist1 : multiHist s₀ alg ω (t + 1) =
        snocVec (multiHist s₀ alg ω t) (multiState s₀ alg ω t, multiAction s₀ alg ω t, multiNext s₀ alg ω t) := by
      unfold multiHist; rw [multiTrace_succ]; cases multiNext s₀ alg ω t <;> rfl
    rw [hhist1]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [snocVec_lt _ _ i.castSucc i.2]; rfl
    · rw [snocVec_last _ _ (Fin.last t) rfl]

lemma integrable_stackTau_toNat {S A : ℕ} (M : SignedSSP S A) (hreach : M.AllReach) (hA : 0 < A)
    (alg : DetLearner S A) (K : ℕ) :
    Integrable (fun ω => ((stackTau M.s₀ alg K ω).toNat : ℝ)) M.stackMeasure ∧
    ∫ ω, ((stackTau M.s₀ alg K ω).toNat : ℝ) ∂M.stackMeasure ≤ (K : ℝ) * M.Tmax := by
  have hmeas_eq : ∀ k : ℕ, MeasurableSet {ω : StackEnv S A | stackTau M.s₀ alg K ω = (k : ℕ∞)} := by
    intro k
    have heq : {ω : StackEnv S A | stackTau M.s₀ alg K ω = (k : ℕ∞)} =
        ((fun ω => stackTrace M.s₀ alg ω k) ⁻¹' {tr | K ≤ tr.2.1}) ∩
          ⋂ u ∈ Finset.range k, ((fun ω => stackTrace M.s₀ alg ω u) ⁻¹' {tr | tr.2.1 < K}) := by
      ext ω; simp [stackTau_eq_coe_iff, stackEpDone]
    rw [heq]
    exact (measurable_stackTrace M.s₀ alg k MeasurableSet.of_discrete).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
        measurable_stackTrace M.s₀ alg u MeasurableSet.of_discrete)
  have hmeas_toNat : Measurable (fun ω : StackEnv S A => ((stackTau M.s₀ alg K ω).toNat : ℝ)) := by
    refine Measurable.comp Measurable.of_discrete ?_
    intro U _
    have hpre_eq : (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) ⁻¹' U =
        ⋃ k ∈ U, (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) ⁻¹' {k} := by
      ext ω; simp
    rw [hpre_eq]
    refine MeasurableSet.biUnion (Set.to_countable U) fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0
      have heq : (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) ⁻¹' {0} =
          {ω | stackTau M.s₀ alg K ω = (0 : ℕ∞)} ∪
            (⋃ t : ℕ, {ω | stackTau M.s₀ alg K ω = (t : ℕ∞)})ᶜ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_setOf_eq,
          Set.mem_compl_iff, Set.mem_iUnion]
        cases stackTau M.s₀ alg K ω with
        | top => simp
        | coe m => simp
      rw [heq]
      exact (hmeas_eq 0).union (MeasurableSet.iUnion hmeas_eq).compl
    · have heq : (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) ⁻¹' {k} =
          {ω | stackTau M.s₀ alg K ω = (k : ℕ∞)} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
        cases stackTau M.s₀ alg K ω with
        | top => simp [Ne.symm hk0]
        | coe m => simp
      rw [heq]; exact hmeas_eq k
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((stackTau M.s₀ alg K ω).toNat : ℝ) ∂M.stackMeasure ≤
      ENNReal.ofReal ((K : ℝ) * M.Tmax) := by
    have h1 : ∀ ω : StackEnv S A, ENNReal.ofReal ((stackTau M.s₀ alg K ω).toNat : ℝ) ≤
        (stackTau M.s₀ alg K ω : ℝ≥0∞) := fun ω => by
      rw [ENNReal.ofReal_natCast]; cases stackTau M.s₀ alg K ω <;> simp
    have htsum : ∫⁻ ω, (stackTau M.s₀ alg K ω : ℝ≥0∞) ∂M.stackMeasure ≤ ENNReal.ofReal ((K : ℝ) * M.Tmax) := by
      have hmeas_lt : ∀ t : ℕ, MeasurableSet {ω : StackEnv S A | (t : ℕ∞) < stackTau M.s₀ alg K ω} := fun t => by
        have : {ω : StackEnv S A | (t : ℕ∞) < stackTau M.s₀ alg K ω} =
            (fun ω => stackTrace M.s₀ alg ω t) ⁻¹' {tr | tr.2.1 < K} := by
          ext ω; exact nat_lt_stackTau_iff _ _ _ _ _
        rw [this]; exact measurable_stackTrace M.s₀ alg t MeasurableSet.of_discrete
      have hpt : ∀ ω : StackEnv S A, (stackTau M.s₀ alg K ω : ℝ≥0∞) =
          ∑' t : ℕ, Set.indicator {ω' | (t : ℕ∞) < stackTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
        cases hτ : stackTau M.s₀ alg K ω with
        | top =>
          have hall : ∀ t : ℕ, Set.indicator {ω' | (t : ℕ∞) < stackTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
            fun t => by simp [Set.indicator, hτ]
          simp_rw [hall]; exact tsum_nat_one_ennreal.symm
        | coe k =>
          have h1' : ∀ t : ℕ, Set.indicator {ω' | (t : ℕ∞) < stackTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω =
              if t < k then 1 else 0 := fun t => by
            by_cases htk : t < k
            · have hmem : (t : ℕ∞) < stackTau M.s₀ alg K ω := by rw [hτ]; exact_mod_cast htk
              simp only [Set.indicator, Set.mem_setOf_eq, if_pos hmem, if_pos htk]
            · have hnot : ¬ (t : ℕ∞) < stackTau M.s₀ alg K ω := by rw [hτ]; exact_mod_cast htk
              simp only [Set.indicator, Set.mem_setOf_eq, if_neg hnot, if_neg htk]
          simp_rw [h1']
          rw [tsum_eq_sum (s := Finset.range k) (fun t ht => by simp [Finset.mem_range.not.mp ht])]
          have hsum : ∑ t ∈ Finset.range k, (if t < k then (1 : ℝ≥0∞) else 0) = ∑ _t ∈ Finset.range k, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun t ht => by rw [if_pos (Finset.mem_range.mp ht)]
          rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; rfl
      simp_rw [hpt]
      rw [lintegral_tsum (fun t => (measurable_const.indicator (hmeas_lt t)).aemeasurable)]
      have heq1 : ∑' t : ℕ, ∫⁻ ω, Set.indicator {ω' | (t : ℕ∞) < stackTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω ∂M.stackMeasure =
          ∑' t : ℕ, M.epEnvMeasure {ω | (t : ℕ∞) < multiTau M.s₀ alg K ω} :=
        tsum_congr fun t => by
          rw [lintegral_indicator (hmeas_lt t), lintegral_one, Measure.restrict_apply_univ,
            stackTau_law_lt_eq]
      rw [heq1]
      have hmeas_m : ∀ t : ℕ, MeasurableSet {ω : SignedSSP.EpEnv S A | (t : ℕ∞) < multiTau M.s₀ alg K ω} := fun t => by
        have : {ω : SignedSSP.EpEnv S A | (t : ℕ∞) < multiTau M.s₀ alg K ω} =
            (fun ω => multiTrace M.s₀ alg ω t) ⁻¹' {tr | tr.2.1 < K} := by
          ext ω; exact nat_lt_multiTau_iff _ _ _ _ _
        rw [this]; exact measurable_multiTrace M.s₀ alg t MeasurableSet.of_discrete
      have htsum_m : ∑' t : ℕ, M.epEnvMeasure {ω | (t : ℕ∞) < multiTau M.s₀ alg K ω} =
          ∫⁻ ω, (multiTau M.s₀ alg K ω : ℝ≥0∞) ∂M.epEnvMeasure := by
        have hpt' : ∀ ω : SignedSSP.EpEnv S A, (multiTau M.s₀ alg K ω : ℝ≥0∞) =
            ∑' t : ℕ, Set.indicator {ω' | (t : ℕ∞) < multiTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
          cases hτ : multiTau M.s₀ alg K ω with
          | top =>
            have hall : ∀ t : ℕ, Set.indicator {ω' | (t : ℕ∞) < multiTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
              fun t => by simp [Set.indicator, hτ]
            simp_rw [hall]; exact tsum_nat_one_ennreal.symm
          | coe k =>
            have h1' : ∀ t : ℕ, Set.indicator {ω' | (t : ℕ∞) < multiTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω =
                if t < k then 1 else 0 := fun t => by
              by_cases htk : t < k
              · have hmem : (t : ℕ∞) < multiTau M.s₀ alg K ω := by rw [hτ]; exact_mod_cast htk
                simp only [Set.indicator, Set.mem_setOf_eq, if_pos hmem, if_pos htk]
              · have hnot : ¬ (t : ℕ∞) < multiTau M.s₀ alg K ω := by rw [hτ]; exact_mod_cast htk
                simp only [Set.indicator, Set.mem_setOf_eq, if_neg hnot, if_neg htk]
            simp_rw [h1']
            rw [tsum_eq_sum (s := Finset.range k) (fun t ht => by simp [Finset.mem_range.not.mp ht])]
            have hsum : ∑ t ∈ Finset.range k, (if t < k then (1 : ℝ≥0∞) else 0) = ∑ _t ∈ Finset.range k, (1 : ℝ≥0∞) :=
              Finset.sum_congr rfl fun t ht => by rw [if_pos (Finset.mem_range.mp ht)]
            rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; rfl
        have hfun_m : (fun ω : SignedSSP.EpEnv S A => (multiTau M.s₀ alg K ω : ℝ≥0∞)) =
            fun ω => ∑' t : ℕ, Set.indicator {ω' | (t : ℕ∞) < multiTau M.s₀ alg K ω'} (fun _ => (1 : ℝ≥0∞)) ω :=
          funext hpt'
        rw [hfun_m, lintegral_tsum (fun t => (measurable_const.indicator (hmeas_m t)).aemeasurable)]
        exact tsum_congr fun t => by rw [lintegral_indicator (hmeas_m t), lintegral_one, Measure.restrict_apply_univ]
      rw [htsum_m]
      exact M.multiTau_exp_le hreach hA alg K
    exact le_trans (lintegral_mono h1) htsum
  have hint : Integrable (fun ω => ((stackTau M.s₀ alg K ω).toNat : ℝ)) M.stackMeasure := by
    refine ⟨hmeas_toNat.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ ω, ‖((stackTau M.s₀ alg K ω).toNat : ℝ)‖ₑ = ENNReal.ofReal ((stackTau M.s₀ alg K ω).toNat : ℝ) :=
      fun ω => by rw [Real.enorm_eq_ofReal (Nat.cast_nonneg _)]
    simp_rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _) hint.aestronglyMeasurable]
  have hTmax_nn : 0 ≤ (K : ℝ) * M.Tmax := mul_nonneg (Nat.cast_nonneg K) (le_trans zero_le_one (M.Tmax_bounds hreach hA).1)
  have hres := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rwa [ENNReal.toReal_ofReal hTmax_nn] at hres

lemma stackEpDone_eq_card_goal {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (ω : StackEnv S A) (t : ℕ) :
    stackEpDone s₀ alg ω t =
      ((Finset.univ : Finset (Fin t)).filter (fun j => (stackHist s₀ alg ω t j).2.2 = .goal)).card := by
  induction t with
  | zero => simp [stackEpDone, stackTrace]
  | succ t iht =>
    rw [stackEpDone_succ, iht, stackHist_succ]
    let P : Fin (t + 1) → Prop := fun j =>
      (snocVec (stackHist s₀ alg ω t) (stackState s₀ alg ω t, stackAction s₀ alg ω t, stackNext s₀ alg ω t) j).2.2 = .goal
    have hpart : (Finset.univ : Finset (Fin (t + 1))).filter P =
        ((Finset.univ : Finset (Fin t)).filter (fun j => (stackHist s₀ alg ω t j).2.2 = .goal)).image Fin.castSucc ∪
        (if stackNext s₀ alg ω t = .goal then {Fin.last t} else ∅) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      by_cases hilt : i.1 < t
      · have hi_eq : i = Fin.castSucc ⟨i.1, hilt⟩ := Fin.ext rfl
        have hne : i ≠ Fin.last t := fun h => by have := congrArg Fin.val h; simp at this; omega
        have hsn : snocVec (stackHist s₀ alg ω t) (stackState s₀ alg ω t, stackAction s₀ alg ω t, stackNext s₀ alg ω t) i =
            stackHist s₀ alg ω t ⟨i.1, hilt⟩ := snocVec_lt _ _ i hilt
        constructor
        · intro hp; exact Or.inl ⟨⟨i.1, hilt⟩, by dsimp only [P] at hp; rwa [hsn] at hp, hi_eq.symm⟩
        · rintro (⟨j, hj, hji⟩ | hl)
          · have : j = ⟨i.1, hilt⟩ := Fin.ext (by simpa using congrArg Fin.val hji)
            subst this; dsimp only [P]; rwa [hsn]
          · split_ifs at hl
            · exact (hne (Finset.mem_singleton.mp hl)).elim
            · exact (Finset.notMem_empty _ hl).elim
      · have hi_eq : i.1 = t := by omega
        have hi_last : i = Fin.last t := Fin.ext hi_eq
        have hsn := snocVec_last (stackHist s₀ alg ω t)
          (stackState s₀ alg ω t, stackAction s₀ alg ω t, stackNext s₀ alg ω t) i hi_eq
        constructor
        · intro hp; dsimp only [P] at hp; rw [hsn] at hp
          exact Or.inr (by rw [if_pos hp]; exact Finset.mem_singleton.mpr hi_last)
        · rintro (⟨j, _, hji⟩ | hl)
          · have := congrArg Fin.val hji; simp at this; omega
          · split_ifs at hl with hc
            · dsimp only [P]; rwa [hsn]
            · exact (Finset.notMem_empty _ hl).elim
    have hdisj : Disjoint
        (((Finset.univ : Finset (Fin t)).filter (fun j => (stackHist s₀ alg ω t j).2.2 = .goal)).image Fin.castSucc)
        (if stackNext s₀ alg ω t = .goal then {Fin.last t} else ∅) := by
      rw [Finset.disjoint_left]; intro i hi hl
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      split_ifs at hl
      · have := congrArg Fin.val (Finset.mem_singleton.mp hl); simp at this; omega
      · exact Finset.notMem_empty _ hl
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Fin.castSucc_injective t)]
    split_ifs <;> simp

lemma multiEpDone_eq_card_goal {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (ω : SignedSSP.EpEnv S A) (t : ℕ) :
    multiEpDone s₀ alg ω t =
      ((Finset.univ : Finset (Fin t)).filter (fun j => (multiHist s₀ alg ω t j).2.2 = .goal)).card := by
  induction t with
  | zero => simp [multiEpDone_zero]
  | succ t iht =>
    have hhist1 : multiHist s₀ alg ω (t + 1) =
        snocVec (multiHist s₀ alg ω t) (multiState s₀ alg ω t, multiAction s₀ alg ω t, multiNext s₀ alg ω t) := by
      unfold multiHist; rw [multiTrace_succ]; cases multiNext s₀ alg ω t <;> rfl
    have hep1 : multiEpDone s₀ alg ω (t + 1) =
        multiEpDone s₀ alg ω t + if multiNext s₀ alg ω t = .goal then 1 else 0 := by
      rw [multiEpDone_succ]; cases multiNext s₀ alg ω t <;> simp
    rw [hep1, iht, hhist1]
    let P : Fin (t + 1) → Prop := fun j =>
      (snocVec (multiHist s₀ alg ω t) (multiState s₀ alg ω t, multiAction s₀ alg ω t, multiNext s₀ alg ω t) j).2.2 = .goal
    have hpart : (Finset.univ : Finset (Fin (t + 1))).filter P =
        ((Finset.univ : Finset (Fin t)).filter (fun j => (multiHist s₀ alg ω t j).2.2 = .goal)).image Fin.castSucc ∪
        (if multiNext s₀ alg ω t = .goal then {Fin.last t} else ∅) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      by_cases hilt : i.1 < t
      · have hi_eq : i = Fin.castSucc ⟨i.1, hilt⟩ := Fin.ext rfl
        have hne : i ≠ Fin.last t := fun h => by have := congrArg Fin.val h; simp at this; omega
        have hsn : snocVec (multiHist s₀ alg ω t) (multiState s₀ alg ω t, multiAction s₀ alg ω t, multiNext s₀ alg ω t) i =
            multiHist s₀ alg ω t ⟨i.1, hilt⟩ := snocVec_lt _ _ i hilt
        constructor
        · intro hp; exact Or.inl ⟨⟨i.1, hilt⟩, by dsimp only [P] at hp; rwa [hsn] at hp, hi_eq.symm⟩
        · rintro (⟨j, hj, hji⟩ | hl)
          · have : j = ⟨i.1, hilt⟩ := Fin.ext (by simpa using congrArg Fin.val hji)
            subst this; dsimp only [P]; rwa [hsn]
          · split_ifs at hl
            · exact (hne (Finset.mem_singleton.mp hl)).elim
            · exact (Finset.notMem_empty _ hl).elim
      · have hi_eq : i.1 = t := by omega
        have hi_last : i = Fin.last t := Fin.ext hi_eq
        have hsn := snocVec_last (multiHist s₀ alg ω t)
          (multiState s₀ alg ω t, multiAction s₀ alg ω t, multiNext s₀ alg ω t) i hi_eq
        constructor
        · intro hp; dsimp only [P] at hp; rw [hsn] at hp
          exact Or.inr (by rw [if_pos hp]; exact Finset.mem_singleton.mpr hi_last)
        · rintro (⟨j, _, hji⟩ | hl)
          · have := congrArg Fin.val hji; simp at this; omega
          · split_ifs at hl with hc
            · dsimp only [P]; rwa [hsn]
            · exact (Finset.notMem_empty _ hl).elim
    have hdisj : Disjoint
        (((Finset.univ : Finset (Fin t)).filter (fun j => (multiHist s₀ alg ω t j).2.2 = .goal)).image Fin.castSucc)
        (if multiNext s₀ alg ω t = .goal then {Fin.last t} else ∅) := by
      rw [Finset.disjoint_left]; intro i hi hl
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      split_ifs at hl
      · have := congrArg Fin.val (Finset.mem_singleton.mp hl); simp at this; omega
      · exact Finset.notMem_empty _ hl
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (Fin.castSucc_injective t)]
    split_ifs <;> simp

lemma stackHist_prefix {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A)
    {u k : ℕ} (huk : u ≤ k) (j : Fin u) :
    stackHist s₀ alg ω k ⟨j.1, lt_of_lt_of_le j.2 huk⟩ = stackHist s₀ alg ω u j := by
  induction huk with
  | refl => rfl
  | @step m hum ihm =>
    rw [stackHist_succ, snocVec_lt _ _ _ (lt_of_lt_of_le j.2 hum)]
    exact ihm

lemma multiHist_prefix {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : SignedSSP.EpEnv S A)
    {u k : ℕ} (huk : u ≤ k) (j : Fin u) :
    multiHist s₀ alg ω k ⟨j.1, lt_of_lt_of_le j.2 huk⟩ = multiHist s₀ alg ω u j := by
  induction huk with
  | refl => rfl
  | @step m hum ihm =>
    have hhist1 : multiHist s₀ alg ω (m + 1) =
        snocVec (multiHist s₀ alg ω m) (multiState s₀ alg ω m, multiAction s₀ alg ω m, multiNext s₀ alg ω m) := by
      unfold multiHist; rw [multiTrace_succ]; cases multiNext s₀ alg ω m <;> rfl
    rw [hhist1, snocVec_lt _ _ _ (lt_of_lt_of_le j.2 hum)]
    exact ihm

lemma multiTau_eq_coe_iff {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (K : ℕ)
    (ω : SignedSSP.EpEnv S A) (k : ℕ) :
    multiTau s₀ alg K ω = (k : ℕ∞) ↔
      K ≤ multiEpDone s₀ alg ω k ∧ ∀ u < k, multiEpDone s₀ alg ω u < K := by
  constructor
  · intro h
    refine ⟨?_, fun u hu => (nat_lt_multiTau_iff s₀ alg K ω u).mp (by rw [h]; exact_mod_cast hu)⟩
    by_contra hlt; push_neg at hlt
    have := (nat_lt_multiTau_iff s₀ alg K ω k).mpr hlt
    rw [h] at this; exact lt_irrefl _ this
  · rintro ⟨hge, hlt⟩
    apply le_antisymm
    · by_contra hgt; push_neg at hgt
      exact not_lt_of_ge hge ((nat_lt_multiTau_iff s₀ alg K ω k).mp hgt)
    · by_cases hk0 : k = 0
      · subst hk0; exact zero_le _
      · have hpred := (nat_lt_multiTau_iff s₀ alg K ω (k - 1)).mpr (hlt (k - 1) (by omega))
        cases hτ : multiTau s₀ alg K ω with
        | top => exact le_top
        | coe m =>
          rw [hτ] at hpred
          have hm : k - 1 < m := Nat.cast_lt.mp hpred
          exact_mod_cast (show k ≤ m by omega)

lemma stackReturn_each_integral_eq {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A)
    (K k : ℕ) :
    ∫ ω, Set.indicator {ω' : StackEnv S A | stackTau M.s₀ alg K ω' = (k : ℕ∞)}
        (fun ω' => ∑ i : Fin k, M.r ((stackHist M.s₀ alg ω' k i).1) ((stackHist M.s₀ alg ω' k i).2.1)) ω
        ∂M.stackMeasure =
    ∫ ω, Set.indicator {ω' : SignedSSP.EpEnv S A | multiTau M.s₀ alg K ω' = (k : ℕ∞)}
        (fun ω' => ∑ i : Fin k, M.r ((multiHist M.s₀ alg ω' k i).1) ((multiHist M.s₀ alg ω' k i).2.1)) ω
        ∂M.epEnvMeasure := by
  let goodTr : (Fin S × ℕ × MultiHist S A k) → Prop := fun tr =>
    K ≤ tr.2.1 ∧ ∀ u : Fin k,
      ((Finset.univ : Finset (Fin k)).filter (fun j => j.1 < u.1 ∧ (tr.2.2 j).2.2 = .goal)).card < K
  have hcard_pref_stack : ∀ (ω : StackEnv S A) {u : ℕ} (hu : u < k),
      ((Finset.univ : Finset (Fin k)).filter
        (fun j => j.1 < u ∧ (stackHist M.s₀ alg ω k j).2.2 = .goal)).card =
      ((Finset.univ : Finset (Fin u)).filter
        (fun j => (stackHist M.s₀ alg ω u j).2.2 = .goal)).card := by
    intro ω u hu
    refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2.1⟩ : Fin u)) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hju, hgl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp := stackHist_prefix M.s₀ alg ω (Nat.le_of_lt hu) ⟨j.1, hju⟩
      exact hp ▸ hgl
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin u → ℕ) h)
    · intro j hj
      refine ⟨⟨j.1, lt_trans j.2 hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, ?_⟩, rfl⟩
      rw [stackHist_prefix M.s₀ alg ω (Nat.le_of_lt hu) j]
      exact (Finset.mem_filter.mp hj).2
  have hcard_pref_multi : ∀ (ω : SignedSSP.EpEnv S A) {u : ℕ} (hu : u < k),
      ((Finset.univ : Finset (Fin k)).filter
        (fun j => j.1 < u ∧ (multiHist M.s₀ alg ω k j).2.2 = .goal)).card =
      ((Finset.univ : Finset (Fin u)).filter
        (fun j => (multiHist M.s₀ alg ω u j).2.2 = .goal)).card := by
    intro ω u hu
    refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2.1⟩ : Fin u)) ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hju, hgl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp := multiHist_prefix M.s₀ alg ω (Nat.le_of_lt hu) ⟨j.1, hju⟩
      exact hp ▸ hgl
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin u → ℕ) h)
    · intro j hj
      refine ⟨⟨j.1, lt_trans j.2 hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, ?_⟩, rfl⟩
      rw [multiHist_prefix M.s₀ alg ω (Nat.le_of_lt hu) j]
      exact (Finset.mem_filter.mp hj).2
  have hiff_stack : ∀ ω : StackEnv S A, stackTau M.s₀ alg K ω = (k : ℕ∞) ↔ goodTr (stackTrace M.s₀ alg ω k) := by
    intro ω
    rw [stackTau_eq_coe_iff]
    refine and_congr Iff.rfl ⟨fun hlt u => ?_, fun hlt u hu => ?_⟩
    · have hu := hlt u.1 u.2
      rw [stackEpDone_eq_card_goal, ← hcard_pref_stack ω u.2] at hu
      exact hu
    · have hu' := hlt ⟨u, hu⟩
      rw [stackEpDone_eq_card_goal, ← hcard_pref_stack ω hu]
      exact hu'
  have hiff_multi : ∀ ω : SignedSSP.EpEnv S A, multiTau M.s₀ alg K ω = (k : ℕ∞) ↔ goodTr (multiTrace M.s₀ alg ω k) := by
    intro ω
    rw [multiTau_eq_coe_iff]
    refine and_congr Iff.rfl ⟨fun hlt u => ?_, fun hlt u hu => ?_⟩
    · have hu := hlt u.1 u.2
      rw [multiEpDone_eq_card_goal, ← hcard_pref_multi ω u.2] at hu
      exact hu
    · have hu' := hlt ⟨u, hu⟩
      rw [multiEpDone_eq_card_goal, ← hcard_pref_multi ω hu]
      exact hu'
  let Fk : (Fin S × ℕ × MultiHist S A k) → ℝ := fun tr =>
    if goodTr tr then ∑ i : Fin k, M.r ((tr.2.2 i).1) ((tr.2.2 i).2.1) else 0
  have hfS_eq : ∀ ω : StackEnv S A,
      Set.indicator {ω' : StackEnv S A | stackTau M.s₀ alg K ω' = (k : ℕ∞)}
        (fun ω' => ∑ i : Fin k, M.r ((stackHist M.s₀ alg ω' k i).1) ((stackHist M.s₀ alg ω' k i).2.1)) ω =
        Fk (stackTrace M.s₀ alg ω k) := fun ω => by
    dsimp only [Fk]
    by_cases h : goodTr (stackTrace M.s₀ alg ω k)
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | stackTau M.s₀ alg K ω' = (k : ℕ∞)} from (hiff_stack ω).mpr h), if_pos h]
      rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | stackTau M.s₀ alg K ω' = (k : ℕ∞)} from fun hm => h ((hiff_stack ω).mp hm)), if_neg h]
  have hfE_eq : ∀ ω : SignedSSP.EpEnv S A,
      Set.indicator {ω' : SignedSSP.EpEnv S A | multiTau M.s₀ alg K ω' = (k : ℕ∞)}
        (fun ω' => ∑ i : Fin k, M.r ((multiHist M.s₀ alg ω' k i).1) ((multiHist M.s₀ alg ω' k i).2.1)) ω =
        Fk (multiTrace M.s₀ alg ω k) := fun ω => by
    dsimp only [Fk]
    by_cases h : goodTr (multiTrace M.s₀ alg ω k)
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | multiTau M.s₀ alg K ω' = (k : ℕ∞)} from (hiff_multi ω).mpr h), if_pos h]
      rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' | multiTau M.s₀ alg K ω' = (k : ℕ∞)} from fun hm => h ((hiff_multi ω).mp hm)), if_neg h]
  simp_rw [hfS_eq, hfE_eq]
  have hmS := measurable_stackTrace M.s₀ alg k
  have hmE := measurable_multiTrace M.s₀ alg k
  have hmap_eq : M.stackMeasure.map (fun ω => stackTrace M.s₀ alg ω k) =
      M.epEnvMeasure.map (fun ω => multiTrace M.s₀ alg ω k) := by
    refine Measure.ext fun U _ => ?_
    rw [Measure.map_apply hmS MeasurableSet.of_discrete, Measure.map_apply hmE MeasurableSet.of_discrete]
    exact stackTrace_law_set_eq M M.s₀ alg k (fun tr => tr ∈ U)
  rw [← integral_map hmS.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    ← integral_map hmE.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hmap_eq]

lemma stackReturn_eq_expRegretDet {S A : ℕ} (M : SignedSSP S A) (hreach : M.AllReach) (hA : 0 < A)
    (alg : DetLearner S A) (K : ℕ) :
    Integrable (stackRegret M alg K) M.stackMeasure ∧
    ∫ ω, stackRegret M alg K ω ∂M.stackMeasure = expRegretDet M alg K := by
  let histRet : (k : ℕ) → (Fin S × ℕ × MultiHist S A k) → ℝ := fun k tr =>
    ∑ i : Fin k, M.r ((tr.2.2 i).1) ((tr.2.2 i).2.1)
  have hmeas_stack_eq : ∀ k : ℕ, MeasurableSet {ω : StackEnv S A | stackTau M.s₀ alg K ω = (k : ℕ∞)} := fun k => by
    have heq : {ω : StackEnv S A | stackTau M.s₀ alg K ω = (k : ℕ∞)} =
        ((fun ω => stackTrace M.s₀ alg ω k) ⁻¹' {tr | K ≤ tr.2.1}) ∩
          ⋂ u ∈ Finset.range k, ((fun ω => stackTrace M.s₀ alg ω u) ⁻¹' {tr | tr.2.1 < K}) := by
      ext ω; simp [stackTau_eq_coe_iff, stackEpDone]
    rw [heq]
    exact (measurable_stackTrace M.s₀ alg k MeasurableSet.of_discrete).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
        measurable_stackTrace M.s₀ alg u MeasurableSet.of_discrete)
  have hmeas_multi_eq : ∀ k : ℕ, MeasurableSet {ω : SignedSSP.EpEnv S A | multiTau M.s₀ alg K ω = (k : ℕ∞)} := fun k => by
    have heq : {ω : SignedSSP.EpEnv S A | multiTau M.s₀ alg K ω = (k : ℕ∞)} =
        ((fun ω => multiTrace M.s₀ alg ω k) ⁻¹' {tr | K ≤ tr.2.1}) ∩
          ⋂ u ∈ Finset.range k, ((fun ω => multiTrace M.s₀ alg ω u) ⁻¹' {tr | tr.2.1 < K}) := by
      ext ω; simp [multiTau_eq_coe_iff, multiEpDone]
    rw [heq]
    exact (measurable_multiTrace M.s₀ alg k MeasurableSet.of_discrete).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
        measurable_multiTrace M.s₀ alg u MeasurableSet.of_discrete)
  let fS : ℕ → StackEnv S A → ℝ := fun k =>
    Set.indicator {ω' | stackTau M.s₀ alg K ω' = (k : ℕ∞)} (fun ω' => histRet k (stackTrace M.s₀ alg ω' k))
  let fE : ℕ → SignedSSP.EpEnv S A → ℝ := fun k =>
    Set.indicator {ω' | multiTau M.s₀ alg K ω' = (k : ℕ∞)} (fun ω' => histRet k (multiTrace M.s₀ alg ω' k))
  have hm_fS : ∀ k, Measurable (fS k) := fun k =>
    ((Measurable.of_discrete (f := histRet k)).comp (measurable_stackTrace M.s₀ alg k)).indicator (hmeas_stack_eq k)
  have hm_fE : ∀ k, Measurable (fE k) := fun k =>
    ((Measurable.of_discrete (f := histRet k)).comp (measurable_multiTrace M.s₀ alg k)).indicator (hmeas_multi_eq k)
  have hhistRet_abs : ∀ (k : ℕ) (tr : Fin S × ℕ × MultiHist S A k), |histRet k tr| ≤ (k : ℝ) := fun k tr => by
    calc |histRet k tr| ≤ ∑ i : Fin k, |M.r ((tr.2.2 i).1) ((tr.2.2 i).2.1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun _ _ => M.r_bound _ _
      _ = (k : ℝ) := by simp
  have htend_S_pt : ∀ ω : StackEnv S A,
      Tendsto (fun N => ∑ k ∈ Finset.range N, fS k ω) atTop (nhds (stackReturn M alg K ω)) := by
    intro ω
    cases hτ : stackTau M.s₀ alg K ω with
    | top =>
      have h0 : ∀ N, ∑ k ∈ Finset.range N, fS k ω = 0 := fun N =>
        Finset.sum_eq_zero fun k _ => by simp [fS, hτ]
      simp_rw [h0]; simp [stackReturn, hτ]
    | coe m =>
      refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN => ?_
      rw [Finset.sum_eq_single m (fun k _ hkm => by simp [fS, hτ, Ne.symm hkm])
        (fun h => (h (Finset.mem_range.mpr (by omega))).elim)]
      dsimp only [fS]
      rw [Set.indicator_of_mem (show ω ∈ {ω' | stackTau M.s₀ alg K ω' = (m : ℕ∞)} from hτ)]
      unfold stackReturn; rw [hτ]; simp only [ENat.coe_ne_top, ↓reduceIte, ENat.toNat_coe]
      exact (histReturn_eq_sum M M.s₀ alg m ω).symm
  have hmeas_ret : Measurable (stackReturn M alg K) :=
    measurable_of_tendsto_metrizable (f := fun N ω => ∑ k ∈ Finset.range N, fS k ω)
      (fun N => Finset.measurable_sum _ fun k _ => hm_fS k) (tendsto_pi_nhds.mpr htend_S_pt)
  have hint_tau := (integrable_stackTau_toNat M hreach hA alg K).1
  have hint_ret : Integrable (stackReturn M alg K) M.stackMeasure := by
    refine hint_tau.mono' hmeas_ret.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]; unfold stackReturn
    split_ifs
    · rw [abs_zero]; exact Nat.cast_nonneg _
    · calc |∑ t ∈ Finset.range (stackTau M.s₀ alg K ω).toNat, M.r (stackState M.s₀ alg ω t) (stackAction M.s₀ alg ω t)|
          ≤ ∑ t ∈ Finset.range (stackTau M.s₀ alg K ω).toNat, |M.r (stackState M.s₀ alg ω t) (stackAction M.s₀ alg ω t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range (stackTau M.s₀ alg K ω).toNat, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => M.r_bound _ _
        _ = ((stackTau M.s₀ alg K ω).toNat : ℝ) := by simp
  refine ⟨(integrable_const _).sub hint_ret, ?_⟩
  have hlimS : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ∫ ω, fS k ω ∂M.stackMeasure)
      atTop (nhds (∫ ω, stackReturn M alg K ω ∂M.stackMeasure)) := by
    have hsum_int : ∀ N, ∑ k ∈ Finset.range N, ∫ ω, fS k ω ∂M.stackMeasure =
        ∫ ω, (∑ k ∈ Finset.range N, fS k ω) ∂M.stackMeasure := fun N =>
      (integral_finset_sum _ fun k _ => Integrable.of_bound (hm_fS k).aestronglyMeasurable (k : ℝ)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]; dsimp only [fS]
          by_cases h : stackTau M.s₀ alg K ω = (k : ℕ∞)
          · rw [Set.indicator_of_mem (show ω ∈ {ω' | stackTau M.s₀ alg K ω' = (k : ℕ∞)} from h)]
            exact hhistRet_abs k _
          · rw [Set.indicator_of_notMem (show ω ∉ {ω' | stackTau M.s₀ alg K ω' = (k : ℕ∞)} from h), abs_zero]
            exact Nat.cast_nonneg k)).symm
    simp_rw [hsum_int]
    refine tendsto_integral_of_dominated_convergence (fun ω => ((stackTau M.s₀ alg K ω).toNat : ℝ))
      (fun N => (Finset.measurable_sum _ fun k _ => hm_fS k).aestronglyMeasurable) hint_tau
      (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ htend_S_pt)
    rw [Real.norm_eq_abs]
    cases hτ : stackTau M.s₀ alg K ω with
    | top =>
      have : ∑ k ∈ Finset.range N, fS k ω = 0 := Finset.sum_eq_zero fun k _ => by simp [fS, hτ]
      rw [this, abs_zero]; exact Nat.cast_nonneg _
    | coe m =>
      by_cases hmN : m < N
      · rw [Finset.sum_eq_single m (fun k _ hkm => by simp [fS, hτ, Ne.symm hkm])
          (fun h => (h (Finset.mem_range.mpr hmN)).elim)]
        dsimp only [fS]
        rw [Set.indicator_of_mem (show ω ∈ {ω' | stackTau M.s₀ alg K ω' = (m : ℕ∞)} from hτ), hτ, ENat.toNat_coe]
        exact hhistRet_abs m _
      · have : ∑ k ∈ Finset.range N, fS k ω = 0 := Finset.sum_eq_zero fun k hk => by
          have hkm : k ≠ m := by have := Finset.mem_range.mp hk; omega
          simp [fS, hτ, Ne.symm hkm]
        rw [this, abs_zero]; exact Nat.cast_nonneg _
  have hlimE : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ∫ ω, fE k ω ∂M.epEnvMeasure)
      atTop (nhds (∫ ω, multiReturn M alg K ω ∂M.epEnvMeasure)) := by
    have hsum_int : ∀ N, ∑ k ∈ Finset.range N, ∫ ω, fE k ω ∂M.epEnvMeasure =
        ∫ ω, (∑ k ∈ Finset.range N, fE k ω) ∂M.epEnvMeasure := fun N =>
      (integral_finset_sum _ fun k _ => Integrable.of_bound (hm_fE k).aestronglyMeasurable (k : ℝ)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]; dsimp only [fE]
          by_cases h : multiTau M.s₀ alg K ω = (k : ℕ∞)
          · rw [Set.indicator_of_mem (show ω ∈ {ω' | multiTau M.s₀ alg K ω' = (k : ℕ∞)} from h)]
            exact hhistRet_abs k _
          · rw [Set.indicator_of_notMem (show ω ∉ {ω' | multiTau M.s₀ alg K ω' = (k : ℕ∞)} from h), abs_zero]
            exact Nat.cast_nonneg k)).symm
    simp_rw [hsum_int]
    refine tendsto_integral_of_dominated_convergence (fun ω => ((multiTau M.s₀ alg K ω).toNat : ℝ))
      (fun N => (Finset.measurable_sum _ fun k _ => hm_fE k).aestronglyMeasurable)
      (M.integrable_multiTau_toNat hreach hA alg K) (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs]
      cases hτ : multiTau M.s₀ alg K ω with
      | top =>
        have : ∑ k ∈ Finset.range N, fE k ω = 0 := Finset.sum_eq_zero fun k _ => by simp [fE, hτ]
        rw [this, abs_zero]; exact Nat.cast_nonneg _
      | coe m =>
        by_cases hmN : m < N
        · rw [Finset.sum_eq_single m (fun k _ hkm => by simp [fE, hτ, Ne.symm hkm])
            (fun h => (h (Finset.mem_range.mpr hmN)).elim)]
          dsimp only [fE]
          rw [Set.indicator_of_mem (show ω ∈ {ω' | multiTau M.s₀ alg K ω' = (m : ℕ∞)} from hτ), hτ, ENat.toNat_coe]
          exact hhistRet_abs m _
        · have : ∑ k ∈ Finset.range N, fE k ω = 0 := Finset.sum_eq_zero fun k hk => by
            have hkm : k ≠ m := by have := Finset.mem_range.mp hk; omega
            simp [fE, hτ, Ne.symm hkm]
          rw [this, abs_zero]; exact Nat.cast_nonneg _
    · cases hτ : multiTau M.s₀ alg K ω with
      | top =>
        have h0 : ∀ N, ∑ k ∈ Finset.range N, fE k ω = 0 := fun N =>
          Finset.sum_eq_zero fun k _ => by simp [fE, hτ]
        simp_rw [h0]; simp [multiReturn, hτ]
      | coe m =>
        refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN => ?_
        rw [Finset.sum_eq_single m (fun k _ hkm => by simp [fE, hτ, Ne.symm hkm])
          (fun h => (h (Finset.mem_range.mpr (by omega))).elim)]
        dsimp only [fE]
        rw [Set.indicator_of_mem (show ω ∈ {ω' | multiTau M.s₀ alg K ω' = (m : ℕ∞)} from hτ)]
        unfold multiReturn; rw [hτ]; simp only [ENat.coe_ne_top, ↓reduceIte, ENat.toNat_coe]
        exact (multiHistReturn_eq_sum M M.s₀ alg m ω).symm
  have heq_seq : (fun N => ∑ k ∈ Finset.range N, ∫ ω, fS k ω ∂M.stackMeasure) =
      fun N => ∑ k ∈ Finset.range N, ∫ ω, fE k ω ∂M.epEnvMeasure :=
    funext fun N => Finset.sum_congr rfl fun k _ => stackReturn_each_integral_eq M alg K k
  have hret_eq : ∫ ω, stackReturn M alg K ω ∂M.stackMeasure =
      ∫ ω, multiReturn M alg K ω ∂M.epEnvMeasure := by
    rw [heq_seq] at hlimS; exact tendsto_nhds_unique hlimS hlimE
  unfold stackRegret expRegretDet multiRegret
  rw [integral_sub (integrable_const _) hint_ret,
    integral_sub (integrable_const _) (M.integrable_multiReturn hreach hA alg K),
    integral_const, integral_const, hret_eq]
  simp [Measure.real]

-- Lemma 3.2: Freedman's Inequality with Dyadic Peeling on StackEnv S A

-- Recover step-u trace and outcome deterministically from a t-step history h (for u < t)
def replayHist {S A : ℕ} (s₀ : Fin S) :
    (t : ℕ) → MultiHist S A t → (u : ℕ) → (u ≤ t) → Fin S × ℕ × MultiHist S A u
  | _, _, 0, _ => (s₀, 0, Fin.elim0)
  | t, h, u + 1, hu =>
    let prev := replayHist s₀ t h u (Nat.le_of_succ_le hu)
    let entry := h ⟨u, hu⟩
    let h' := snocVec prev.2.2 entry
    match entry.2.2 with
    | .goal => (s₀, prev.2.1 + 1, h')
    | .state s' => (s', prev.2.1, h')

lemma replayHist_stackHist {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A)
    (t : ℕ) : ∀ (u : ℕ) (hu : u ≤ t),
      replayHist s₀ t (stackHist s₀ alg ω t) u hu = stackTrace s₀ alg ω u := by
  have hpref : ∀ (u k : ℕ) (huk : u < k),
      stackHist s₀ alg ω k ⟨u, huk⟩ = (stackState s₀ alg ω u, stackAction s₀ alg ω u, stackNext s₀ alg ω u) := by
    intro u k huk
    induction k with
    | zero => omega
    | succ k ihk =>
      rw [stackHist_succ]
      by_cases hlt : u < k
      · rw [snocVec_lt _ _ ⟨u, huk⟩ hlt]; exact ihk hlt
      · have heq : u = k := by omega
        subst heq; rw [snocVec_last _ _ ⟨u, huk⟩ rfl]
  intro u hu
  induction u with
  | zero => rfl
  | succ u ihu =>
    unfold replayHist
    rw [ihu (Nat.le_of_succ_le hu), hpref u t hu, stackTrace_succ]
    unfold stackState stackEpDone stackHist stackAction
    cases stackNext s₀ alg ω u <;> rfl

-- Martingale sum and predictable quadratic variation for any adapted step payoff ξ
def stackMartSum {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ) (t : ℕ) (ω : StackEnv S A) : ℝ :=
  ∑ u ∈ Finset.range t, ξ u (stackTrace s₀ alg ω u) (stackNext s₀ alg ω u)

def stackMartVar {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ) (t : ℕ) (ω : StackEnv S A) : ℝ :=
  ∑ u ∈ Finset.range t,
    dot (M.P (stackState s₀ alg ω u) (stackAction s₀ alg ω u))
      (fun y => (ξ u (stackTrace s₀ alg ω u) y) ^ 2)

-- Express stackMartSum and stackMartVar as pure functions of the t-step trace
def martSumOfTrace {S A : ℕ} (s₀ : Fin S)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ)
    (t : ℕ) (tr : Fin S × ℕ × MultiHist S A t) : ℝ :=
  ∑ i : Fin t, ξ i.1 (replayHist s₀ t tr.2.2 i.1 (Nat.le_of_lt i.2)) (tr.2.2 i).2.2

def martVarOfTrace {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ)
    (t : ℕ) (tr : Fin S × ℕ × MultiHist S A t) : ℝ :=
  ∑ i : Fin t,
    let prev := replayHist s₀ t tr.2.2 i.1 (Nat.le_of_lt i.2)
    dot (M.P prev.1 (alg i.1 prev.2.2 prev.1)) (fun y => (ξ i.1 prev y) ^ 2)

lemma stackMartSum_eq_ofTrace {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ) (t : ℕ) (ω : StackEnv S A) :
    stackMartSum s₀ alg ξ t ω = martSumOfTrace s₀ ξ t (stackTrace s₀ alg ω t) := by
  have hpref : ∀ (u : Fin t),
      (stackHist s₀ alg ω t u).2.2 = stackNext s₀ alg ω u.1 := by
    intro u
    have h := u.2
    induction t with
    | zero => omega
    | succ t iht =>
      rw [stackHist_succ]
      by_cases hlt : u.1 < t
      · rw [snocVec_lt _ _ u hlt]; exact iht ⟨u.1, hlt⟩ hlt
      · have heq : u.1 = t := by omega
        rw [snocVec_last _ _ u heq, heq]
  unfold stackMartSum martSumOfTrace
  rw [← Fin.sum_univ_eq_sum_range (fun u => ξ u (stackTrace s₀ alg ω u) (stackNext s₀ alg ω u))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ξ i.1 (replayHist s₀ t (stackHist s₀ alg ω t) i.1 (Nat.le_of_lt i.2)) (stackHist s₀ alg ω t i).2.2
  rw [replayHist_stackHist, hpref i]

lemma stackMartVar_eq_ofTrace {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ) (t : ℕ) (ω : StackEnv S A) :
    stackMartVar M s₀ alg ξ t ω = martVarOfTrace M s₀ alg ξ t (stackTrace s₀ alg ω t) := by
  unfold stackMartVar martVarOfTrace
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = dot (M.P (replayHist s₀ t (stackHist s₀ alg ω t) i.1 (Nat.le_of_lt i.2)).1
      (alg i.1 (replayHist s₀ t (stackHist s₀ alg ω t) i.1 (Nat.le_of_lt i.2)).2.2
        (replayHist s₀ t (stackHist s₀ alg ω t) i.1 (Nat.le_of_lt i.2)).1))
    (fun y => (ξ i.1 (replayHist s₀ t (stackHist s₀ alg ω t) i.1 (Nat.le_of_lt i.2)) y) ^ 2)
  rw [replayHist_stackHist]; rfl

-- Exponential supermartingale bound: E[exp(θ S_t - ψ V_t)] <= 1

lemma freedman_supermartingale_le_one {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ)
    {B θ : ℝ} (hB : 0 < B) (hθ0 : 0 < θ) (hθB : θ * B < 3)
    (hmean : ∀ u tr, dot (M.P tr.1 (alg u tr.2.2 tr.1)) (ξ u tr) = 0)
    (hbound : ∀ u tr y, |ξ u tr y| ≤ B) :
    ∀ t : ℕ,
      let ψ := θ ^ 2 / (2 * (1 - θ * B / 3))
      ∫ ω, Real.exp (θ * stackMartSum s₀ alg ξ t ω - ψ * stackMartVar M s₀ alg ξ t ω) ∂M.stackMeasure ≤ 1 := by
  intro t ψ
  induction t with
  | zero =>
    simp [stackMartSum, stackMartVar]
  | succ t ih =>
    have hsplit : ∀ ω : StackEnv S A,
        Real.exp (θ * stackMartSum s₀ alg ξ (t + 1) ω - ψ * stackMartVar M s₀ alg ξ (t + 1) ω) =
          Real.exp (θ * martSumOfTrace s₀ ξ t (stackTrace s₀ alg ω t) -
              ψ * martVarOfTrace M s₀ alg ξ t (stackTrace s₀ alg ω t)) *
          Real.exp (θ * ξ t (stackTrace s₀ alg ω t) (stackNext s₀ alg ω t) -
              ψ * dot (M.P (stackTrace s₀ alg ω t).1 (alg t (stackTrace s₀ alg ω t).2.2 (stackTrace s₀ alg ω t).1))
                (fun y => (ξ t (stackTrace s₀ alg ω t) y) ^ 2)) := by
      intro ω
      rw [← Real.exp_add]
      congr 1
      unfold stackMartSum stackMartVar
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        ← stackMartSum, ← stackMartVar, stackMartSum_eq_ofTrace, stackMartVar_eq_ofTrace]
      simp only [stackState, stackAction, stackHist]
      ring
    simp_rw [hsplit]
    let G : (Fin S × ℕ × MultiHist S A t) → AugState S → ℝ := fun tr y =>
      Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) *
        Real.exp (θ * ξ t tr y - ψ * dot (M.P tr.1 (alg t tr.2.2 tr.1)) (fun z => (ξ t tr z) ^ 2))
    rw [stackTrace_step_integral M s₀ alg t G]
    have hstep_le : ∀ tr : Fin S × ℕ × MultiHist S A t,
        dot (M.P tr.1 (alg t tr.2.2 tr.1)) (G tr) ≤
          Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) := by
      intro tr
      let s := tr.1; let a := alg t tr.2.2 tr.1
      let v_tr := dot (M.P s a) (fun z => (ξ t tr z) ^ 2)
      have hfactor : dot (M.P s a) (G tr) =
          Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) *
          Real.exp (-ψ * v_tr) * dot (M.P s a) (fun y => Real.exp (θ * ξ t tr y)) := by
        unfold dot G
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have : Real.exp (θ * ξ t tr y - ψ * v_tr) = Real.exp (-ψ * v_tr) * Real.exp (θ * ξ t tr y) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      rw [hfactor]
      have hmgf := mgf_dist_le_bernstein (M.P_isDist s a) (hmean t tr) hB (hbound t tr) le_rfl hθ0 hθB
      have h1 : Real.exp (-ψ * v_tr) * dot (M.P s a) (fun y => Real.exp (θ * ξ t tr y)) ≤ 1 := by
        calc Real.exp (-ψ * v_tr) * dot (M.P s a) (fun y => Real.exp (θ * ξ t tr y))
            ≤ Real.exp (-ψ * v_tr) * Real.exp (ψ * v_tr) :=
              mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) *
            Real.exp (-ψ * v_tr) * dot (M.P s a) (fun y => Real.exp (θ * ξ t tr y))
          = Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) *
            (Real.exp (-ψ * v_tr) * dot (M.P s a) (fun y => Real.exp (θ * ξ t tr y))) := by ring
        _ ≤ Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) * 1 :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) := mul_one _
    have hsum_eq : ∑ tr ∈ traceSupport S A t,
          (M.stackMeasure {ω | stackTrace s₀ alg ω t = tr}).toReal *
            Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) =
        ∫ ω, Real.exp (θ * stackMartSum s₀ alg ξ t ω - ψ * stackMartVar M s₀ alg ξ t ω) ∂M.stackMeasure := by
      have h1 := stackTrace_step_integral M s₀ alg t
        (fun tr _ => Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr))
      simp_rw [dot_const (M.P_isDist _ _)] at h1
      rw [← h1]
      congr 1; funext ω; rw [stackMartSum_eq_ofTrace, stackMartVar_eq_ofTrace]
    calc ∑ tr ∈ traceSupport S A t,
          (M.stackMeasure {ω | stackTrace s₀ alg ω t = tr}).toReal * dot (M.P tr.1 (alg t tr.2.2 tr.1)) (G tr)
        ≤ ∑ tr ∈ traceSupport S A t,
          (M.stackMeasure {ω | stackTrace s₀ alg ω t = tr}).toReal *
            Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr) :=
          Finset.sum_le_sum fun tr _ => mul_le_mul_of_nonneg_left (hstep_le tr) ENNReal.toReal_nonneg
      _ = ∫ ω, Real.exp (θ * stackMartSum s₀ alg ξ t ω - ψ * stackMartVar M s₀ alg ξ t ω) ∂M.stackMeasure := hsum_eq
      _ ≤ 1 := ih

-- Fixed-variance Freedman bound on StackEnv S A

lemma freedman_stack_fixed_var {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ)
    {B v lam : ℝ} (hB : 0 < B) (hv : 0 < v) (hlam : 0 < lam)
    (hmean : ∀ u tr, dot (M.P tr.1 (alg u tr.2.2 tr.1)) (ξ u tr) = 0)
    (hbound : ∀ u tr y, |ξ u tr y| ≤ B) (t : ℕ) :
    M.stackMeasure {ω | Real.sqrt (2 * v * lam) + B * lam / 3 ≤ stackMartSum s₀ alg ξ t ω ∧
      stackMartVar M s₀ alg ξ t ω ≤ v} ≤ ENNReal.ofReal (Real.exp (-lam)) := by
  obtain ⟨hθ0, hθB, hopt⟩ := bernstein_opt_theta hB hv hlam
  let a := Real.sqrt (2 * v * lam)
  let D := v + B * a / 3
  let θ := a / D
  let ψ := θ ^ 2 / (2 * (1 - θ * B / 3))
  have hψ_nn : 0 ≤ ψ := by
    dsimp only [ψ]
    have hden : 0 < 1 - θ * B / 3 := by linarith
    exact div_nonneg (sq_nonneg θ) (by linarith)
  let E : Set (StackEnv S A) := {ω | a + B * lam / 3 ≤ stackMartSum s₀ alg ξ t ω ∧
    stackMartVar M s₀ alg ξ t ω ≤ v}
  have hmE : MeasurableSet E := by
    have heq : E = (fun ω => stackTrace s₀ alg ω t) ⁻¹'
        {tr | a + B * lam / 3 ≤ martSumOfTrace s₀ ξ t tr ∧ martVarOfTrace M s₀ alg ξ t tr ≤ v} := by
      ext ω; simp [E, stackMartSum_eq_ofTrace, stackMartVar_eq_ofTrace]
    rw [heq]; exact measurable_stackTrace s₀ alg t MeasurableSet.of_discrete
  have hint_exp : Integrable (fun ω => Real.exp (θ * stackMartSum s₀ alg ξ t ω - ψ * stackMartVar M s₀ alg ξ t ω))
      M.stackMeasure := by
    have heq : (fun ω => Real.exp (θ * stackMartSum s₀ alg ξ t ω - ψ * stackMartVar M s₀ alg ξ t ω)) =
        (fun tr => Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr)) ∘
          (fun ω => stackTrace s₀ alg ω t) := by
      funext ω; simp [stackMartSum_eq_ofTrace, stackMartVar_eq_ofTrace]
    rw [heq]
    have hne_sup : (traceSupport S A t).Nonempty :=
      ⟨stackTrace s₀ alg (fun _ => .goal) t, stackTrace_mem_traceSupport s₀ alg _ t⟩
    let C := (traceSupport S A t).sup' hne_sup
      (fun tr : Fin S × ℕ × MultiHist S A t =>
        Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr))
    refine Integrable.of_bound
      ((Measurable.of_discrete.comp (measurable_stackTrace s₀ alg t)).aestronglyMeasurable) C
      (ae_of_all _ fun ω => by
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Finset.le_sup' (fun tr : Fin S × ℕ × MultiHist S A t =>
          Real.exp (θ * martSumOfTrace s₀ ξ t tr - ψ * martVarOfTrace M s₀ alg ξ t tr))
          (stackTrace_mem_traceSupport s₀ alg ω t))
  have hle_int : (M.stackMeasure E).toReal * Real.exp lam ≤
      ∫ ω, Real.exp (θ * stackMartSum s₀ alg ξ t ω - ψ * stackMartVar M s₀ alg ξ t ω) ∂M.stackMeasure := by
    have hpt : ∀ ω : StackEnv S A,
        Set.indicator E (fun _ => Real.exp lam) ω ≤
          Real.exp (θ * stackMartSum s₀ alg ξ t ω - ψ * stackMartVar M s₀ alg ξ t ω) := by
      intro ω
      by_cases hmem : ω ∈ E
      · rw [Set.indicator_of_mem hmem]
        apply Real.exp_le_exp.mpr
        have h1 : θ * (a + B * lam / 3) ≤ θ * stackMartSum s₀ alg ξ t ω :=
          mul_le_mul_of_nonneg_left hmem.1 hθ0.le
        have h2 : ψ * stackMartVar M s₀ alg ξ t ω ≤ ψ * v :=
          mul_le_mul_of_nonneg_left hmem.2 hψ_nn
        linarith
      · rw [Set.indicator_of_notMem hmem]; exact (Real.exp_pos _).le
    calc (M.stackMeasure E).toReal * Real.exp lam
        = ∫ ω, Set.indicator E (fun _ => Real.exp lam) ω ∂M.stackMeasure := by
          rw [integral_indicator_const _ hmE]; rfl
      _ ≤ ∫ ω, Real.exp (θ * stackMartSum s₀ alg ξ t ω - ψ * stackMartVar M s₀ alg ξ t ω) ∂M.stackMeasure :=
          integral_mono ((integrable_const _).indicator hmE) hint_exp hpt
  have hle1 := le_trans hle_int (freedman_supermartingale_le_one M s₀ alg ξ hB hθ0 hθB hmean hbound t)
  have htoReal : (M.stackMeasure E).toReal ≤ Real.exp (-lam) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos lam)]
    exact hle1
  rw [← ENNReal.ofReal_toReal (measure_ne_top M.stackMeasure E)]
  exact ENNReal.ofReal_le_ofReal htoReal

-- Lemma 3.2: Dyadic Freedman's Inequality (two-sided) on StackEnv S A

theorem lemma32_freedman_dyadic {S A : ℕ} (M : SignedSSP S A) (s₀ : Fin S) (alg : DetLearner S A)
    (ξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ)
    {B lam : ℝ} (hB : 0 < B) (hlam : 1 ≤ lam)
    (hmean : ∀ u tr, dot (M.P tr.1 (alg u tr.2.2 tr.1)) (ξ u tr) = 0)
    (hbound : ∀ u tr y, |ξ u tr y| ≤ B) {t : ℕ} (_ht : 1 ≤ t) :
    M.stackMeasure {ω | 2 * Real.sqrt (stackMartVar M s₀ alg ξ t ω * lam) + 2 * B * lam ≤
        |stackMartSum s₀ alg ξ t ω|} ≤
      ENNReal.ofReal (2 * ((Nat.clog 2 t : ℝ) + 1) * Real.exp (-lam)) := by
  let rmax := Nat.clog 2 t
  let vgrid : ℕ → ℝ := fun r => B ^ 2 * (2 : ℝ) ^ r
  have hv_pos : ∀ r, 0 < vgrid r := fun r => by dsimp only [vgrid]; positivity
  -- Pointwise variance bound: 0 <= V_t <= B^2 * t <= vgrid rmax
  have hV_bounds : ∀ ω : StackEnv S A,
      0 ≤ stackMartVar M s₀ alg ξ t ω ∧ stackMartVar M s₀ alg ξ t ω ≤ vgrid rmax := by
    intro ω
    refine ⟨Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun y _ => mul_nonneg (M.P_nonneg _ _ _) (sq_nonneg _), ?_⟩
    have hle_t : stackMartVar M s₀ alg ξ t ω ≤ B ^ 2 * (t : ℝ) := by
      calc stackMartVar M s₀ alg ξ t ω
          ≤ ∑ _u ∈ Finset.range t, B ^ 2 := by
            refine Finset.sum_le_sum fun u _ => ?_
            calc dot (M.P (stackState s₀ alg ω u) (stackAction s₀ alg ω u))
                  (fun y => (ξ u (stackTrace s₀ alg ω u) y) ^ 2)
                ≤ ∑ y : AugState S, M.P (stackState s₀ alg ω u) (stackAction s₀ alg ω u) y * B ^ 2 :=
                  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                    (by have := hbound u (stackTrace s₀ alg ω u) y; nlinarith [sq_abs (ξ u (stackTrace s₀ alg ω u) y), abs_nonneg (ξ u (stackTrace s₀ alg ω u) y)])
                    (M.P_nonneg _ _ _)
              _ = B ^ 2 := by rw [← Finset.sum_mul, M.P_sum, one_mul]
        _ = B ^ 2 * (t : ℝ) := by simp [mul_comm]
    have ht_le : (t : ℝ) ≤ (2 : ℝ) ^ rmax := by
      have : t ≤ 2 ^ rmax := Nat.le_pow_clog (by norm_num) t
      exact_mod_cast this
    exact le_trans hle_t (mul_le_mul_of_nonneg_left ht_le (sq_nonneg B))
  -- Dyadic covering of the bad event
  let E_r : ℕ → Set (StackEnv S A) := fun r =>
    {ω | Real.sqrt (2 * vgrid r * lam) + B * lam / 3 ≤ |stackMartSum s₀ alg ξ t ω| ∧
      stackMartVar M s₀ alg ξ t ω ≤ vgrid r}
  have hcover : {ω : StackEnv S A | 2 * Real.sqrt (stackMartVar M s₀ alg ξ t ω * lam) + 2 * B * lam ≤
      |stackMartSum s₀ alg ξ t ω|} ⊆ ⋃ r ∈ Finset.range (rmax + 1), E_r r := by
    intro ω hω
    rw [Set.mem_setOf_eq] at hω
    rw [Set.mem_iUnion₂]
    rcases hV_bounds ω with ⟨hV0, hVmax⟩
    by_cases h0 : stackMartVar M s₀ alg ξ t ω ≤ vgrid 0
    · refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_, h0⟩
      have hsq2 : Real.sqrt (2 * vgrid 0 * lam) ≤ Real.sqrt 2 * B * lam := by
        have h1 : 2 * vgrid 0 * lam ≤ (Real.sqrt 2 * B * lam) ^ 2 := by
          dsimp only [vgrid]; rw [pow_zero, mul_one]
          have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hpow : (Real.sqrt 2 * B * lam) ^ 2 = 2 * B ^ 2 * lam ^ 2 := by
            rw [mul_pow, mul_pow, hsq]
          have : lam ≤ lam ^ 2 := by nlinarith
          nlinarith [sq_nonneg B, hpow]
        calc Real.sqrt (2 * vgrid 0 * lam) ≤ Real.sqrt ((Real.sqrt 2 * B * lam) ^ 2) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt 2 * B * lam := Real.sqrt_sq (by positivity)
      have hc : Real.sqrt 2 + 1 / 3 ≤ 2 := by
        have : Real.sqrt 2 ≤ 3 / 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 3 / 2 := Real.sqrt_sq (by norm_num)
        linarith
      have hsqrt_nn : 0 ≤ Real.sqrt (stackMartVar M s₀ alg ξ t ω * lam) := Real.sqrt_nonneg _
      have hbl : Real.sqrt (2 * vgrid 0 * lam) + B * lam / 3 ≤ 2 * B * lam := by
        have hBlam_nn : 0 ≤ B * lam := by positivity
        nlinarith
      linarith
    · push_neg at h0
      have hex : ∃ r ≤ rmax, stackMartVar M s₀ alg ξ t ω ≤ vgrid r := ⟨rmax, le_rfl, hVmax⟩
      classical
      set r := Nat.find hex
      have hr_spec : r ≤ rmax ∧ stackMartVar M s₀ alg ξ t ω ≤ vgrid r := Nat.find_spec hex
      have hr_pos : 0 < r := by
        by_contra h
        have hr0 : r = 0 := by omega
        have := hr_spec.2; rw [hr0] at this; linarith
      have hr_min := Nat.find_min hex (Nat.sub_lt hr_pos Nat.one_pos)
      have hgt_prev : vgrid (r - 1) < stackMartVar M s₀ alg ξ t ω := by
        by_contra hle; push_neg at hle
        exact hr_min ⟨Nat.le_trans (Nat.sub_le r 1) hr_spec.1, hle⟩
      have hdouble : vgrid r = 2 * vgrid (r - 1) := by
        dsimp only [vgrid]
        have : r = (r - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]; ring
      have hsq_lt : Real.sqrt (2 * vgrid r * lam) ≤ 2 * Real.sqrt (stackMartVar M s₀ alg ξ t ω * lam) := by
        have h1 : 2 * vgrid r * lam ≤ (2 * Real.sqrt (stackMartVar M s₀ alg ξ t ω * lam)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith
        calc Real.sqrt (2 * vgrid r * lam) ≤ Real.sqrt ((2 * Real.sqrt (stackMartVar M s₀ alg ξ t ω * lam)) ^ 2) :=
              Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt (stackMartVar M s₀ alg ξ t ω * lam) := Real.sqrt_sq (by positivity)
      refine ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr_spec.1), ?_, hr_spec.2⟩
      have : B * lam / 3 ≤ 2 * B * lam := by linarith [mul_pos hB (show 0 < lam by linarith)]
      linarith
  -- Bound each E_r by 2 exp(-lam) using freedman_stack_fixed_var on ξ and -ξ
  have hE_r_le : ∀ r, M.stackMeasure (E_r r) ≤ ENNReal.ofReal (2 * Real.exp (-lam)) := by
    intro r
    let negξ : ∀ u : ℕ, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ := fun u tr y => -(ξ u tr y)
    have hneg_mean : ∀ u tr, dot (M.P tr.1 (alg u tr.2.2 tr.1)) (negξ u tr) = 0 := by
      intro u tr; unfold dot negξ; simp_rw [mul_neg, Finset.sum_neg_distrib]
      rw [← dot, hmean u tr, neg_zero]
    have hneg_bound : ∀ u tr y, |negξ u tr y| ≤ B := fun u tr y => by
      dsimp only [negξ]; rw [abs_neg]; exact hbound u tr y
    have hneg_sum : ∀ ω, stackMartSum s₀ alg negξ t ω = -stackMartSum s₀ alg ξ t ω := fun ω => by
      unfold stackMartSum negξ; rw [Finset.sum_neg_distrib]
    have hneg_var : ∀ ω, stackMartVar M s₀ alg negξ t ω = stackMartVar M s₀ alg ξ t ω := fun ω => by
      unfold stackMartVar negξ; refine Finset.sum_congr rfl fun _ _ => by unfold dot; simp
    have hsub : E_r r ⊆
        {ω | Real.sqrt (2 * vgrid r * lam) + B * lam / 3 ≤ stackMartSum s₀ alg ξ t ω ∧
          stackMartVar M s₀ alg ξ t ω ≤ vgrid r} ∪
        {ω | Real.sqrt (2 * vgrid r * lam) + B * lam / 3 ≤ stackMartSum s₀ alg negξ t ω ∧
          stackMartVar M s₀ alg negξ t ω ≤ vgrid r} := by
      intro ω ⟨habs, hvr⟩
      rw [le_abs] at habs
      rcases habs with hpos | hneg
      · exact Or.inl ⟨hpos, hvr⟩
      · exact Or.inr ⟨by rw [hneg_sum]; exact hneg, by rw [hneg_var]; exact hvr⟩
    have hpos_b := freedman_stack_fixed_var M s₀ alg ξ hB (hv_pos r) (by linarith) hmean hbound t
    have hneg_b := freedman_stack_fixed_var M s₀ alg negξ hB (hv_pos r) (by linarith) hneg_mean hneg_bound t
    calc M.stackMeasure (E_r r)
        ≤ _ := measure_mono hsub
      _ ≤ _ + _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-lam)) + ENNReal.ofReal (Real.exp (-lam)) := add_le_add hpos_b hneg_b
      _ = ENNReal.ofReal (2 * Real.exp (-lam)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
  calc M.stackMeasure {ω | 2 * Real.sqrt (stackMartVar M s₀ alg ξ t ω * lam) + 2 * B * lam ≤
          |stackMartSum s₀ alg ξ t ω|}
      ≤ M.stackMeasure (⋃ r ∈ Finset.range (rmax + 1), E_r r) := measure_mono hcover
    _ ≤ ∑ r ∈ Finset.range (rmax + 1), M.stackMeasure (E_r r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ Finset.range (rmax + 1), ENNReal.ofReal (2 * Real.exp (-lam)) :=
        Finset.sum_le_sum fun r _ => hE_r_le r
    _ = ENNReal.ofReal (2 * ((rmax : ℝ) + 1) * Real.exp (-lam)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring

end FrontierRL.SignedSSP387

-- ===== Stage4a_SMOVO_Algo.lean =====
namespace FrontierRL.SignedSSP387

-- Section 16: SM-OVO Schedule and Elementary Numeric Bounds

noncomputable def iotaFn (S A K j : ℕ) : ℝ :=
  5 * Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) + 5

lemma iotaFn_ge_ten {S A K : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) (j : ℕ) :
    10 ≤ iotaFn S A K j := by
  unfold iotaFn
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h3le : (3 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2) := by
    have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    have h1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) := by nlinarith
    nlinarith
  have hexp_lt : Real.exp 1 < (S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2) :=
    lt_of_lt_of_le exp_one_lt_three h3le
  have hlog : (1 : ℝ) < Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  linarith

lemma iotaFn_mono {S A K : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    iotaFn S A K j₁ ≤ iotaFn S A K j₂ := by
  unfold iotaFn
  have hS1 : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hA1 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hK1 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hpow : (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) h
  have hpos1 : 0 < (S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j₁ + 2) := by positivity
  have hle : (S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j₁ + 2) ≤
      (S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j₂ + 2) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [Real.log_le_log hpos1 hle]

lemma exp_neg_five_lt : Real.exp (-5 : ℝ) < 1 / 54 := by
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hpow10 : (3 / 2 : ℝ) ^ 10 ≤ Real.exp 5 := by
    calc (3 / 2 : ℝ) ^ 10 ≤ (Real.exp (1 / 2 : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) hhalf 10
      _ = Real.exp ((10 : ℕ) * (1 / 2 : ℝ)) := (Real.exp_nat_mul (1 / 2 : ℝ) 10).symm
      _ = Real.exp 5 := by norm_num
  have h54 : (54 : ℝ) < Real.exp 5 := by
    have : (54 : ℝ) < (3 / 2 : ℝ) ^ 10 := by norm_num
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h54

lemma summable_inv_sq_shift : Summable (fun i : ℕ => (1 : ℝ) / ((i : ℝ) + 2) ^ 2) := by
  refine summable_of_sum_range_le (c := 1) (fun i => by positivity) fun N => ?_
  have hle : ∀ i : ℕ, (1 : ℝ) / ((i : ℝ) + 2) ^ 2 ≤
      1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := fun i => by
    have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hdiff : 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) = 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htele : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  calc ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 2) ^ 2
      ≤ ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 1 - 1 / ((N : ℝ) + 1) := htele N
    _ ≤ 1 := by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]

lemma tsum_inv_sq_shift_le_one : ∑' i : ℕ, ((1 : ℝ) / ((i : ℝ) + 2) ^ 2) ≤ 1 := by
  refine le_of_tendsto summable_inv_sq_shift.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
  have hle : ∀ i : ℕ, (1 : ℝ) / ((i : ℝ) + 2) ^ 2 ≤
      1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := fun i => by
    have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hdiff : 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) = 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htele : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  calc ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 2) ^ 2
      ≤ ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 1 - 1 / ((N : ℝ) + 1) := htele N
    _ ≤ 1 := by linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]

lemma tsum_inv_sq_shift_ennreal_le_one :
    ∑' i : ℕ, ENNReal.ofReal ((1 : ℝ) / ((i : ℝ) + 2) ^ 2) ≤ 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summable_inv_sq_shift,
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal tsum_inv_sq_shift_le_one

lemma add_two_le_two_mul_pow (j : ℕ) : j + 2 ≤ 2 * 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    rw [pow_succ]; omega

-- Section 17: SM-OVO Feasible Set, Compactness, and Argmax Selection

def smOvoFeasible {S A : ℕ} (r : Fin S → Fin A → ℝ) (Rstar ι : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → AugState S → ℝ)
    (π : StatDetPolicy S A) (V Sig : Fin S → ℝ) : Prop :=
  (∀ s : Fin S, -Rstar ≤ V s ∧ V s ≤ Rstar ∧ 0 ≤ Sig s ∧ Sig s ≤ Rstar ^ 2) ∧
  (∀ s : Fin S, (V s) ^ 2 + Sig s ≤ Rstar ^ 2) ∧
  (∀ s : Fin S,
    let a := π s
    let nbar : ℝ := ((max (N s a) 1 : ℕ) : ℝ)
    |V s - r s a - dot (Phat s a) (AugState.extZero V)| ≤
      2 * Real.sqrt 2 * Real.sqrt (varDist (Phat s a) (AugState.extZero V) * ι / nbar) +
        8 * Rstar * ι / nbar) ∧
  (∀ s : Fin S,
    let a := π s
    let nbar : ℝ := ((max (N s a) 1 : ℕ) : ℝ)
    let Splus : ℝ := (S : ℝ) + 1
    (1 / 2) * varDist (Phat s a) (AugState.extZero V) -
      2 * Real.sqrt (Splus * varDist (Phat s a) (AugState.extZero Sig) * ι / nbar) -
      8 * Splus * Rstar ^ 2 * ι / nbar ≤
      Sig s - dot (Phat s a) (AugState.extZero Sig) ∧
    Sig s - dot (Phat s a) (AugState.extZero Sig) ≤
      2 * varDist (Phat s a) (AugState.extZero V) +
      2 * Real.sqrt (Splus * varDist (Phat s a) (AugState.extZero Sig) * ι / nbar) +
      18 * Splus * Rstar ^ 2 * ι / nbar)

lemma continuous_extZero_apply {S : ℕ} (y : AugState S) :
    Continuous (fun f : Fin S → ℝ => AugState.extZero f y) := by
  cases y with
  | goal => exact continuous_const
  | state s => exact continuous_apply s

lemma continuous_dot_extZero {S : ℕ} (q : AugState S → ℝ) :
    Continuous (fun f : Fin S → ℝ => dot q (AugState.extZero f)) := by
  unfold dot
  exact continuous_finset_sum Finset.univ fun y _ =>
    continuous_const.mul (continuous_extZero_apply y)

lemma continuous_varDist_extZero {S : ℕ} (q : AugState S → ℝ) :
    Continuous (fun f : Fin S → ℝ => varDist q (AugState.extZero f)) := by
  unfold varDist
  exact continuous_finset_sum Finset.univ fun y _ =>
    continuous_const.mul (((continuous_extZero_apply y).sub (continuous_dot_extZero q)).pow 2)

lemma isCompact_smOvoFiber {S A : ℕ} (r : Fin S → Fin A → ℝ) (Rstar ι : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → AugState S → ℝ)
    (π : StatDetPolicy S A) :
    IsCompact {p : (Fin S → ℝ) × (Fin S → ℝ) | smOvoFeasible r Rstar ι N Phat π p.1 p.2} := by
  let box : Set ((Fin S → ℝ) × (Fin S → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin S => Set.Icc (-Rstar) Rstar) ×ˢ
      (Set.pi Set.univ fun _ : Fin S => Set.Icc 0 (Rstar ^ 2))
  have hcomp_box : IsCompact box :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : {p : (Fin S → ℝ) × (Fin S → ℝ) | smOvoFeasible r Rstar ι N Phat π p.1 p.2} ⊆ box := by
    intro p hp
    refine ⟨fun s _ => ⟨(hp.1 s).1, (hp.1 s).2.1⟩, fun s _ => ⟨(hp.1 s).2.2.1, (hp.1 s).2.2.2⟩⟩
  refine hcomp_box.of_isClosed_subset ?_ hsub
  have hcV : ∀ s : Fin S, Continuous (fun p : (Fin S → ℝ) × (Fin S → ℝ) => p.1 s) :=
    fun s => (continuous_apply s).comp continuous_fst
  have hcS : ∀ s : Fin S, Continuous (fun p : (Fin S → ℝ) × (Fin S → ℝ) => p.2 s) :=
    fun s => (continuous_apply s).comp continuous_snd
  have hcDotV : ∀ s : Fin S, Continuous (fun p : (Fin S → ℝ) × (Fin S → ℝ) =>
      dot (Phat s (π s)) (AugState.extZero p.1)) :=
    fun s => (continuous_dot_extZero _).comp continuous_fst
  have hcDotS : ∀ s : Fin S, Continuous (fun p : (Fin S → ℝ) × (Fin S → ℝ) =>
      dot (Phat s (π s)) (AugState.extZero p.2)) :=
    fun s => (continuous_dot_extZero _).comp continuous_snd
  have hcVarV : ∀ s : Fin S, Continuous (fun p : (Fin S → ℝ) × (Fin S → ℝ) =>
      varDist (Phat s (π s)) (AugState.extZero p.1)) :=
    fun s => (continuous_varDist_extZero _).comp continuous_fst
  have hcVarS : ∀ s : Fin S, Continuous (fun p : (Fin S → ℝ) × (Fin S → ℝ) =>
      varDist (Phat s (π s)) (AugState.extZero p.2)) :=
    fun s => (continuous_varDist_extZero _).comp continuous_snd
  have h0 : IsClosed {p : (Fin S → ℝ) × (Fin S → ℝ) |
      ∀ s : Fin S, -Rstar ≤ p.1 s ∧ p.1 s ≤ Rstar ∧ 0 ≤ p.2 s ∧ p.2 s ≤ Rstar ^ 2} := by
    rw [show {p : (Fin S → ℝ) × (Fin S → ℝ) |
        ∀ s : Fin S, -Rstar ≤ p.1 s ∧ p.1 s ≤ Rstar ∧ 0 ≤ p.2 s ∧ p.2 s ≤ Rstar ^ 2} =
        ⋂ s : Fin S, ({p | -Rstar ≤ p.1 s} ∩ {p | p.1 s ≤ Rstar} ∩
          {p | 0 ≤ p.2 s} ∩ {p | p.2 s ≤ Rstar ^ 2}) by ext p; simp [and_assoc]]
    refine isClosed_iInter fun s =>
      (((isClosed_le continuous_const (hcV s)).inter (isClosed_le (hcV s) continuous_const)).inter
        (isClosed_le continuous_const (hcS s))).inter (isClosed_le (hcS s) continuous_const)
  have h1 : IsClosed {p : (Fin S → ℝ) × (Fin S → ℝ) | ∀ s : Fin S, (p.1 s) ^ 2 + p.2 s ≤ Rstar ^ 2} := by
    rw [show {p : (Fin S → ℝ) × (Fin S → ℝ) | ∀ s : Fin S, (p.1 s) ^ 2 + p.2 s ≤ Rstar ^ 2} =
        ⋂ s : Fin S, {p | (p.1 s) ^ 2 + p.2 s ≤ Rstar ^ 2} by ext p; simp]
    exact isClosed_iInter fun s => isClosed_le (((hcV s).pow 2).add (hcS s)) continuous_const
  have h2 : IsClosed {p : (Fin S → ℝ) × (Fin S → ℝ) |
      ∀ s : Fin S,
        |p.1 s - r s (π s) - dot (Phat s (π s)) (AugState.extZero p.1)| ≤
          2 * Real.sqrt 2 * Real.sqrt (varDist (Phat s (π s)) (AugState.extZero p.1) * ι /
            ((max (N s (π s)) 1 : ℕ) : ℝ)) +
            8 * Rstar * ι / ((max (N s (π s)) 1 : ℕ) : ℝ)} := by
    rw [show {p : (Fin S → ℝ) × (Fin S → ℝ) |
        ∀ s : Fin S,
          |p.1 s - r s (π s) - dot (Phat s (π s)) (AugState.extZero p.1)| ≤
            2 * Real.sqrt 2 * Real.sqrt (varDist (Phat s (π s)) (AugState.extZero p.1) * ι /
              ((max (N s (π s)) 1 : ℕ) : ℝ)) +
              8 * Rstar * ι / ((max (N s (π s)) 1 : ℕ) : ℝ)} =
        ⋂ s : Fin S, {p |
          |p.1 s - r s (π s) - dot (Phat s (π s)) (AugState.extZero p.1)| ≤
            2 * Real.sqrt 2 * Real.sqrt (varDist (Phat s (π s)) (AugState.extZero p.1) * ι /
              ((max (N s (π s)) 1 : ℕ) : ℝ)) +
              8 * Rstar * ι / ((max (N s (π s)) 1 : ℕ) : ℝ)} by ext p; simp]
    refine isClosed_iInter fun s => isClosed_le ?_ ?_
    · exact (((hcV s).sub continuous_const).sub (hcDotV s)).abs
    · exact (continuous_const.mul ((((hcVarV s).mul continuous_const).div_const _).sqrt)).add continuous_const
  have h3 : IsClosed {p : (Fin S → ℝ) × (Fin S → ℝ) |
      ∀ s : Fin S,
        (1 / 2) * varDist (Phat s (π s)) (AugState.extZero p.1) -
          2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
            ((max (N s (π s)) 1 : ℕ) : ℝ)) -
          8 * ((S : ℝ) + 1) * Rstar ^ 2 * ι / ((max (N s (π s)) 1 : ℕ) : ℝ) ≤
          p.2 s - dot (Phat s (π s)) (AugState.extZero p.2) ∧
        p.2 s - dot (Phat s (π s)) (AugState.extZero p.2) ≤
          2 * varDist (Phat s (π s)) (AugState.extZero p.1) +
          2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
            ((max (N s (π s)) 1 : ℕ) : ℝ)) +
          18 * ((S : ℝ) + 1) * Rstar ^ 2 * ι / ((max (N s (π s)) 1 : ℕ) : ℝ)} := by
    rw [show {p : (Fin S → ℝ) × (Fin S → ℝ) |
        ∀ s : Fin S,
          (1 / 2) * varDist (Phat s (π s)) (AugState.extZero p.1) -
            2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
              ((max (N s (π s)) 1 : ℕ) : ℝ)) -
            8 * ((S : ℝ) + 1) * Rstar ^ 2 * ι / ((max (N s (π s)) 1 : ℕ) : ℝ) ≤
            p.2 s - dot (Phat s (π s)) (AugState.extZero p.2) ∧
          p.2 s - dot (Phat s (π s)) (AugState.extZero p.2) ≤
            2 * varDist (Phat s (π s)) (AugState.extZero p.1) +
            2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
              ((max (N s (π s)) 1 : ℕ) : ℝ)) +
            18 * ((S : ℝ) + 1) * Rstar ^ 2 * ι / ((max (N s (π s)) 1 : ℕ) : ℝ)} =
        ⋂ s : Fin S, ({p |
          (1 / 2) * varDist (Phat s (π s)) (AugState.extZero p.1) -
            2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
              ((max (N s (π s)) 1 : ℕ) : ℝ)) -
            8 * ((S : ℝ) + 1) * Rstar ^ 2 * ι / ((max (N s (π s)) 1 : ℕ) : ℝ) ≤
            p.2 s - dot (Phat s (π s)) (AugState.extZero p.2)} ∩ {p |
          p.2 s - dot (Phat s (π s)) (AugState.extZero p.2) ≤
            2 * varDist (Phat s (π s)) (AugState.extZero p.1) +
            2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
              ((max (N s (π s)) 1 : ℕ) : ℝ)) +
            18 * ((S : ℝ) + 1) * Rstar ^ 2 * ι / ((max (N s (π s)) 1 : ℕ) : ℝ)}) by ext p; simp]
    refine isClosed_iInter fun s => ?_
    have hcSqrtS : Continuous (fun p : (Fin S → ℝ) × (Fin S → ℝ) =>
        2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
          ((max (N s (π s)) 1 : ℕ) : ℝ))) :=
      continuous_const.mul ((((continuous_const.mul (hcVarS s)).mul continuous_const).div_const _).sqrt)
    refine (isClosed_le (((continuous_const.mul (hcVarV s)).sub hcSqrtS).sub continuous_const)
      ((hcS s).sub (hcDotS s))).inter
      (isClosed_le ((hcS s).sub (hcDotS s))
        (((continuous_const.mul (hcVarV s)).add hcSqrtS).add continuous_const))
  have heq : {p : (Fin S → ℝ) × (Fin S → ℝ) | smOvoFeasible r Rstar ι N Phat π p.1 p.2} =
      {p | ∀ s, -Rstar ≤ p.1 s ∧ p.1 s ≤ Rstar ∧ 0 ≤ p.2 s ∧ p.2 s ≤ Rstar ^ 2} ∩
      {p | ∀ s, (p.1 s) ^ 2 + p.2 s ≤ Rstar ^ 2} ∩
      {p | ∀ s, |p.1 s - r s (π s) - dot (Phat s (π s)) (AugState.extZero p.1)| ≤
        2 * Real.sqrt 2 * Real.sqrt (varDist (Phat s (π s)) (AugState.extZero p.1) * ι /
          ((max (N s (π s)) 1 : ℕ) : ℝ)) +
          8 * Rstar * ι / ((max (N s (π s)) 1 : ℕ) : ℝ)} ∩
      {p | ∀ s,
        (1 / 2) * varDist (Phat s (π s)) (AugState.extZero p.1) -
          2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
            ((max (N s (π s)) 1 : ℕ) : ℝ)) -
          8 * ((S : ℝ) + 1) * Rstar ^ 2 * ι / ((max (N s (π s)) 1 : ℕ) : ℝ) ≤
          p.2 s - dot (Phat s (π s)) (AugState.extZero p.2) ∧
        p.2 s - dot (Phat s (π s)) (AugState.extZero p.2) ≤
          2 * varDist (Phat s (π s)) (AugState.extZero p.1) +
          2 * Real.sqrt (((S : ℝ) + 1) * varDist (Phat s (π s)) (AugState.extZero p.2) * ι /
            ((max (N s (π s)) 1 : ℕ) : ℝ)) +
          18 * ((S : ℝ) + 1) * Rstar ^ 2 * ι / ((max (N s (π s)) 1 : ℕ) : ℝ)} := by
    ext p; simp [smOvoFeasible, and_assoc]
  rw [heq]
  exact ((h0.inter h1).inter h2).inter h3

lemma smOvo_exists_argmax {S A : ℕ} (s₀ : Fin S) (r : Fin S → Fin A → ℝ) (Rstar ι : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → AugState S → ℝ)
    (hne : ∃ π V Sig, smOvoFeasible r Rstar ι N Phat π V Sig) :
    ∃ π V Sig, smOvoFeasible r Rstar ι N Phat π V Sig ∧
      ∀ π' V' Sig', smOvoFeasible r Rstar ι N Phat π' V' Sig' → V' s₀ ≤ V s₀ := by
  classical
  let fiber : StatDetPolicy S A → Set ((Fin S → ℝ) × (Fin S → ℝ)) := fun π =>
    {p | smOvoFeasible r Rstar ι N Phat π p.1 p.2}
  have hfiber_max : ∀ π : StatDetPolicy S A, (fiber π).Nonempty →
      ∃ p ∈ fiber π, ∀ q ∈ fiber π, q.1 s₀ ≤ p.1 s₀ := by
    intro π hπ
    have hcomp := isCompact_smOvoFiber r Rstar ι N Phat π
    have hcont : ContinuousOn (fun p : (Fin S → ℝ) × (Fin S → ℝ) => p.1 s₀) (fiber π) :=
      ((continuous_apply s₀).comp continuous_fst).continuousOn
    obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hπ hcont
    exact ⟨p, hp, fun q hq => hmax hq⟩
  let validPols : Finset (StatDetPolicy S A) := Finset.univ.filter (fun π => (fiber π).Nonempty)
  have hvalid_ne : validPols.Nonempty := by
    rcases hne with ⟨π, V, Sig, hf⟩
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(V, Sig), hf⟩⟩⟩
  let bestVal : StatDetPolicy S A → ℝ := fun π =>
    if h : (fiber π).Nonempty then (Classical.choose (hfiber_max π h)).1 s₀ else 0
  obtain ⟨π_best, hπ_mem, hπ_max⟩ := validPols.exists_max_image bestVal hvalid_ne
  have hπ_ne : (fiber π_best).Nonempty := (Finset.mem_filter.mp hπ_mem).2
  set p_best := Classical.choose (hfiber_max π_best hπ_ne)
  have hp_spec := Classical.choose_spec (hfiber_max π_best hπ_ne)
  refine ⟨π_best, p_best.1, p_best.2, hp_spec.1, fun π' V' Sig' hf' => ?_⟩
  have hπ'_ne : (fiber π').Nonempty := ⟨(V', Sig'), hf'⟩
  have hπ'_mem : π' ∈ validPols := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ'_ne⟩
  have h1 : V' s₀ ≤ bestVal π' := by
    dsimp only [bestVal]; rw [dif_pos hπ'_ne]
    exact (Classical.choose_spec (hfiber_max π' hπ'_ne)).2 (V', Sig') hf'
  have h2 : bestVal π' ≤ bestVal π_best := hπ_max π' hπ'_mem
  have h3 : bestVal π_best = p_best.1 s₀ := by dsimp only [bestVal]; rw [dif_pos hπ_ne]
  linarith

noncomputable def smOvoSelect {S A : ℕ} (hA : 0 < A) (s₀ : Fin S)
    (r : Fin S → Fin A → ℝ) (Rstar ι : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → AugState S → ℝ) :
    StatDetPolicy S A × (Fin S → ℝ) × (Fin S → ℝ) :=
  letI := Classical.propDecidable
  if hne : ∃ π V Sig, smOvoFeasible r Rstar ι N Phat π V Sig then
    let ex := smOvo_exists_argmax s₀ r Rstar ι N Phat hne
    let π := Classical.choose ex
    let ex2 := Classical.choose_spec ex
    let V := Classical.choose ex2
    let ex3 := Classical.choose_spec ex2
    let Sig := Classical.choose ex3
    (π, V, Sig)
  else
    (fun _ => ⟨0, hA⟩, fun _ => 0, fun _ => 0)

lemma smOvoSelect_spec {S A : ℕ} (hA : 0 < A) (s₀ : Fin S)
    (r : Fin S → Fin A → ℝ) (Rstar ι : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → AugState S → ℝ)
    (hne : ∃ π V Sig, smOvoFeasible r Rstar ι N Phat π V Sig) :
    let sel := smOvoSelect hA s₀ r Rstar ι N Phat
    smOvoFeasible r Rstar ι N Phat sel.1 sel.2.1 sel.2.2 ∧
    ∀ π' V' Sig', smOvoFeasible r Rstar ι N Phat π' V' Sig' → V' s₀ ≤ sel.2.1 s₀ := by
  classical
  dsimp only [smOvoSelect]
  rw [dif_pos hne]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (smOvo_exists_argmax s₀ r Rstar ι N Phat hne)))

lemma smOvoSelect_bounds {S A : ℕ} (hA : 0 < A) (s₀ : Fin S)
    (r : Fin S → Fin A → ℝ) {Rstar : ℝ} (hR : 0 ≤ Rstar) (ι : ℝ)
    (N : Fin S → Fin A → ℕ) (Phat : Fin S → Fin A → AugState S → ℝ) :
    let sel := smOvoSelect hA s₀ r Rstar ι N Phat
    ∀ s : Fin S, |sel.2.1 s| ≤ Rstar ∧ 0 ≤ sel.2.2 s ∧ sel.2.2 s ≤ Rstar ^ 2 := by
  classical
  dsimp only [smOvoSelect]
  split_ifs with hne
  · intro s
    have hf := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (smOvo_exists_argmax s₀ r Rstar ι N Phat hne)))).1.1 s
    exact ⟨abs_le.mpr ⟨hf.1, hf.2.1⟩, hf.2.2.1, hf.2.2.2⟩
  · intro s
    simp only [abs_zero]
    exact ⟨hR, le_rfl, sq_nonneg Rstar⟩

-- Section 18: History-Driven Empirical Distributions, Interval Partition, and SM-OVO Learner

def histPrefix {S A : ℕ} {u : ℕ} (h : MultiHist S A u) (k : ℕ) (hk : k ≤ u) : MultiHist S A k :=
  fun i => h ⟨i.1, lt_of_lt_of_le i.2 hk⟩

noncomputable def histEmpDist {S A u : ℕ} (h : MultiHist S A u) (s : Fin S) (a : Fin A) :
    AugState S → ℝ :=
  if histVisitCount h s a = 0 then fun y => if y = .goal then 1 else 0
  else fun y =>
    (((Finset.univ : Finset (Fin u)).filter
      (fun i => (h i).1 = s ∧ (h i).2.1 = a ∧ (h i).2.2 = y)).card : ℝ) /
      (histVisitCount h s a : ℝ)

lemma histEmpDist_isDist {S A u : ℕ} (h : MultiHist S A u) (s : Fin S) (a : Fin A) :
    IsDist (histEmpDist h s a) := by
  unfold histEmpDist
  by_cases h0 : histVisitCount h s a = 0
  · rw [if_pos h0]
    refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_ite_eq']; simp
  · rw [if_neg h0]
    have hn_pos : (0 : ℝ) < (histVisitCount h s a : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    refine ⟨fun y => div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have hcard : ∑ y : AugState S,
        ((Finset.univ : Finset (Fin u)).filter (fun i => (h i).1 = s ∧ (h i).2.1 = a ∧ (h i).2.2 = y)).card =
        histVisitCount h s a := by
      symm; unfold histVisitCount
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun i : Fin u => (h i).2.2) (t := (Finset.univ : Finset (AugState S)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1; ext i; simp [and_assoc]
    rw [hcard, div_self hn_pos.ne']

-- Key bridge: on StackEnv, histEmpDist equals empDist on the (s, a) stack slice!

lemma histEmpDist_eq_empDist_stack {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A)
    (ω : StackEnv S A) (s : Fin S) (a : Fin A) :
    ∀ u : ℕ,
      histEmpDist (stackHist s₀ alg ω u) s a =
        empDist (histVisitCount (stackHist s₀ alg ω u) s a) (stackSlice s a ω) := by
  -- Prove stronger fiber-card equality by induction on u
  have hcard_eq : ∀ (u : ℕ) (y : AugState S),
      ((Finset.univ : Finset (Fin u)).filter
        (fun i => (stackHist s₀ alg ω u i).1 = s ∧ (stackHist s₀ alg ω u i).2.1 = a ∧
          (stackHist s₀ alg ω u i).2.2 = y)).card =
      ((Finset.range (histVisitCount (stackHist s₀ alg ω u) s a)).filter
        (fun k => stackSlice s a ω k = y)).card := by
    intro u
    induction u with
    | zero =>
      intro y; simp [histVisitCount, stackHist, stackTrace]
    | succ u ih =>
      intro y
      have hhist1 := stackHist_succ s₀ alg ω u
      have hcnt1 : histVisitCount (stackHist s₀ alg ω (u + 1)) s a =
          histVisitCount (stackHist s₀ alg ω u) s a +
            if stackState s₀ alg ω u = s ∧ stackAction s₀ alg ω u = a then 1 else 0 := by
        rw [hhist1, histVisitCount_snoc]
      -- Split Fin (u + 1) filter into castSucc image + optional Fin.last u
      let P : Fin (u + 1) → Prop := fun i =>
        (stackHist s₀ alg ω (u + 1) i).1 = s ∧ (stackHist s₀ alg ω (u + 1) i).2.1 = a ∧
          (stackHist s₀ alg ω (u + 1) i).2.2 = y
      have hpart : (Finset.univ : Finset (Fin (u + 1))).filter P =
          ((Finset.univ : Finset (Fin u)).filter (fun i =>
            (stackHist s₀ alg ω u i).1 = s ∧ (stackHist s₀ alg ω u i).2.1 = a ∧
              (stackHist s₀ alg ω u i).2.2 = y)).image Fin.castSucc ∪
          (if stackState s₀ alg ω u = s ∧ stackAction s₀ alg ω u = a ∧ stackNext s₀ alg ω u = y
            then {Fin.last u} else ∅) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        by_cases hilt : i.1 < u
        · have hi_eq : i = Fin.castSucc ⟨i.1, hilt⟩ := Fin.ext rfl
          have hne : i ≠ Fin.last u := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hsn : stackHist s₀ alg ω (u + 1) i = stackHist s₀ alg ω u ⟨i.1, hilt⟩ := by
            rw [hhist1]; exact snocVec_lt _ _ i hilt
          constructor
          · intro hp; exact Or.inl ⟨⟨i.1, hilt⟩, by dsimp only [P] at hp; rwa [hsn] at hp, hi_eq.symm⟩
          · rintro (⟨j, hj, hji⟩ | hl)
            · have : j = ⟨i.1, hilt⟩ := Fin.ext (by simpa using congrArg Fin.val hji)
              subst this; dsimp only [P]; rwa [hsn]
            · split_ifs at hl
              · exact (hne (Finset.mem_singleton.mp hl)).elim
              · exact (Finset.notMem_empty _ hl).elim
        · have hi_eq : i.1 = u := by omega
          have hi_last : i = Fin.last u := Fin.ext hi_eq
          have hsn : stackHist s₀ alg ω (u + 1) i =
              (stackState s₀ alg ω u, stackAction s₀ alg ω u, stackNext s₀ alg ω u) := by
            rw [hhist1]; exact snocVec_last _ _ i hi_eq
          constructor
          · intro hp; dsimp only [P] at hp; rw [hsn] at hp
            exact Or.inr (by rw [if_pos hp]; exact Finset.mem_singleton.mpr hi_last)
          · rintro (⟨j, _, hji⟩ | hl)
            · have := congrArg Fin.val hji; simp at this; omega
            · split_ifs at hl with hc
              · dsimp only [P]; rwa [hsn]
              · exact (Finset.notMem_empty _ hl).elim
      have hdisj : Disjoint
          (((Finset.univ : Finset (Fin u)).filter (fun i =>
            (stackHist s₀ alg ω u i).1 = s ∧ (stackHist s₀ alg ω u i).2.1 = a ∧
              (stackHist s₀ alg ω u i).2.2 = y)).image Fin.castSucc)
          (if stackState s₀ alg ω u = s ∧ stackAction s₀ alg ω u = a ∧ stackNext s₀ alg ω u = y
            then {Fin.last u} else ∅) := by
        rw [Finset.disjoint_left]; intro i hi hl
        rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
        split_ifs at hl
        · have := congrArg Fin.val (Finset.mem_singleton.mp hl); simp at this; omega
        · exact Finset.notMem_empty _ hl
      change ((Finset.univ : Finset (Fin (u + 1))).filter P).card = _
      rw [hpart, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castSucc_injective u), ih y, hcnt1]
      by_cases hsa : stackState s₀ alg ω u = s ∧ stackAction s₀ alg ω u = a
      · rcases hsa with ⟨hs, ha⟩
        have hnx_eq : stackNext s₀ alg ω u =
            stackSlice s a ω (histVisitCount (stackHist s₀ alg ω u) s a) := by
          unfold stackNext stackSlice; rw [hs, ha]
        by_cases hy : stackSlice s a ω (histVisitCount (stackHist s₀ alg ω u) s a) = y
        · have hnot : histVisitCount (stackHist s₀ alg ω u) s a ∉
              (Finset.range (histVisitCount (stackHist s₀ alg ω u) s a)).filter
                (fun k => stackSlice s a ω k = y) := by simp
          rw [if_pos ⟨hs, ha, hnx_eq.trans hy⟩, if_pos ⟨hs, ha⟩, Finset.range_add_one,
            Finset.filter_insert, if_pos hy, Finset.card_insert_of_notMem hnot]
          simp
        · rw [if_neg (fun h => hy (hnx_eq.symm.trans h.2.2)), if_pos ⟨hs, ha⟩,
            Finset.range_add_one, Finset.filter_insert, if_neg hy]
          simp
      · rw [if_neg (fun h => hsa ⟨h.1, h.2.1⟩), if_neg hsa, add_zero]
        simp
  intro u
  funext y
  unfold histEmpDist empDist
  by_cases h0 : histVisitCount (stackHist s₀ alg ω u) s a = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    rw [hcard_eq u y]

-- Step doubling predicate: 1-indexed step (u + 1) is a power of 2
def isStepDoubling (u : ℕ) : Prop := u + 1 = 2 ^ Nat.log 2 (u + 1)

instance decidableIsStepDoubling (u : ℕ) : Decidable (isStepDoubling u) := by
  unfold isStepDoubling; infer_instance

lemma isStepDoubling_iff (u : ℕ) : isStepDoubling u ↔ ∃ j : ℕ, u + 1 = 2 ^ j := by
  unfold isStepDoubling
  constructor
  · intro h; exact ⟨Nat.log 2 (u + 1), h⟩
  · rintro ⟨j, hj⟩
    have hlog : Nat.log 2 (2 ^ j) = j := Nat.log_pow (by norm_num) j
    rw [hj, hlog]

-- Recursive 0-indexed interval start step u_start <= u (determined purely by h : MultiHist S A u)
def smOvoIntervalStart {S A : ℕ} : (u : ℕ) → MultiHist S A u → ℕ
  | 0, _ => 0
  | u + 1, h =>
    let h_prev : MultiHist S A u := fun i => h i.castSucc
    let u₀ := smOvoIntervalStart u h_prev
    let last := h (Fin.last u)
    let s := last.1
    let a := last.2.1
    let nx := last.2.2
    let N_prior := ((Finset.univ : Finset (Fin u)).filter
      (fun i => i.1 < u₀ ∧ (h_prev i).1 = s ∧ (h_prev i).2.1 = a)).card
    let n_within := 1 + ((Finset.univ : Finset (Fin u)).filter
      (fun i => u₀ ≤ i.1 ∧ (h_prev i).1 = s ∧ (h_prev i).2.1 = a)).card
    if nx = .goal ∨ n_within = max N_prior 1 ∨ isStepDoubling u then u + 1 else u₀

lemma smOvoIntervalStart_le {S A : ℕ} : ∀ (u : ℕ) (h : MultiHist S A u),
    smOvoIntervalStart u h ≤ u
  | 0, _ => le_rfl
  | u + 1, h => by
    unfold smOvoIntervalStart
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le (smOvoIntervalStart_le u _)

-- Block index for an interval starting at 0-indexed step u₀ (1-indexed step u₀ + 1)
def smOvoBlockIdx (u₀ : ℕ) : ℕ :=
  if u₀ = 0 then 0 else Nat.log 2 u₀

lemma smOvoBlockIdx_mono {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) : smOvoBlockIdx u₁ ≤ smOvoBlockIdx u₂ := by
  unfold smOvoBlockIdx
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.log_mono_right h

lemma lt_two_pow_blockIdx_succ (u₀ : ℕ) : u₀ < 2 ^ (smOvoBlockIdx u₀ + 1) := by
  unfold smOvoBlockIdx
  split_ifs with h0
  · subst h0; norm_num
  · exact Nat.lt_pow_succ_log_self (by norm_num) u₀

lemma blockIdx_ge_of_pow_le {u₀ j : ℕ} (h : 2 ^ j ≤ u₀) : j ≤ smOvoBlockIdx u₀ := by
  unfold smOvoBlockIdx
  have hpos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  rw [if_neg (by omega)]
  have h1 := Nat.log_mono_right (b := 2) h
  rwa [Nat.log_pow (by norm_num) j] at h1

-- Extract the interval-start triple (π, Vtil, Sigtil) from history h : MultiHist S A u
noncomputable def smOvoTripleOfHist {S A : ℕ} (hA : 0 < A) (s₀ : Fin S)
    (r : Fin S → Fin A → ℝ) (K : ℕ) (Rstar : ℝ) {u : ℕ} (h : MultiHist S A u) :
    StatDetPolicy S A × (Fin S → ℝ) × (Fin S → ℝ) :=
  let u₀ := smOvoIntervalStart u h
  let h₀ := histPrefix h u₀ (smOvoIntervalStart_le u h)
  let N₀ : Fin S → Fin A → ℕ := fun s a => histVisitCount h₀ s a
  let Phat₀ : Fin S → Fin A → AugState S → ℝ := fun s a => histEmpDist h₀ s a
  let ι₀ := iotaFn S A K (smOvoBlockIdx u₀)
  smOvoSelect hA s₀ r Rstar ι₀ N₀ Phat₀

-- The deterministic SM-OVO learner and its UniversalLearner.{0} wrapper
noncomputable def smOvoDetLearner {S A : ℕ} (hA : 0 < A) (s₀ : Fin S)
    (r : Fin S → Fin A → ℝ) (K : ℕ) (Rstar : ℝ) : DetLearner S A :=
  fun _u h s => (smOvoTripleOfHist hA s₀ r K Rstar h).1 s

noncomputable def smOvoLearner : UniversalLearner.{0} :=
  fun _S _A hA s₀ r _hr K _hK Rstar _hR =>
    (smOvoDetLearner hA s₀ r K Rstar).toRand

-- Step-indexed helpers along any trajectory ω : StackEnv S A

noncomputable def smOvoStart {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (u : ℕ) : ℕ :=
  smOvoIntervalStart u (stackHist s₀ (smOvoDetLearner hA s₀ r K Rstar) ω u)

lemma smOvoStart_le {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (u : ℕ) : smOvoStart hA s₀ r K Rstar ω u ≤ u :=
  smOvoIntervalStart_le u _

lemma smOvoStart_succ {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (u : ℕ) :
    let alg := smOvoDetLearner hA s₀ r K Rstar
    let u₀ := smOvoStart hA s₀ r K Rstar ω u
    let s := stackState s₀ alg ω u
    let a := stackAction s₀ alg ω u
    let nx := stackNext s₀ alg ω u
    let N_prior := histVisitCount (stackHist s₀ alg ω u₀) s a
    let n_within := 1 + (histVisitCount (stackHist s₀ alg ω u) s a - N_prior)
    smOvoStart hA s₀ r K Rstar ω (u + 1) =
      if nx = .goal ∨ n_within = max N_prior 1 ∨ isStepDoubling u then u + 1 else u₀ := by
  intro alg u₀ s a nx N_prior n_within
  unfold smOvoStart
  have hhist1 := stackHist_succ s₀ alg ω u
  have hprev_eq : (fun i : Fin u => stackHist s₀ alg ω (u + 1) i.castSucc) = stackHist s₀ alg ω u := by
    funext i; rw [hhist1]; exact snocVec_lt _ _ i.castSucc i.2
  have hlast_eq : stackHist s₀ alg ω (u + 1) (Fin.last u) = (s, a, nx) := by
    rw [hhist1]; exact snocVec_last _ _ (Fin.last u) rfl
  have hN_eq : ((Finset.univ : Finset (Fin u)).filter
      (fun i => i.1 < u₀ ∧ (stackHist s₀ alg ω u i).1 = s ∧ (stackHist s₀ alg ω u i).2.1 = a)).card =
      N_prior := by
    have hu₀_le : u₀ ≤ u := smOvoStart_le hA s₀ r K Rstar ω u
    refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2.1⟩ : Fin u₀)) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hiu, hs', ha'⟩
      rw [Finset.mem_filter]
      have hp := stackHist_prefix s₀ alg ω hu₀_le ⟨i.1, hiu⟩
      exact ⟨Finset.mem_univ _, hp ▸ hs', hp ▸ ha'⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin u₀ → ℕ) h)
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hs', ha'⟩
      have hp := stackHist_prefix s₀ alg ω hu₀_le i
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hu₀_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2, ?_, ?_⟩, rfl⟩
      · rw [hp]; exact hs'
      · rw [hp]; exact ha'
  have hpart_tot : histVisitCount (stackHist s₀ alg ω u) s a =
      N_prior + ((Finset.univ : Finset (Fin u)).filter
        (fun i => u₀ ≤ i.1 ∧ (stackHist s₀ alg ω u i).1 = s ∧ (stackHist s₀ alg ω u i).2.1 = a)).card := by
    rw [← hN_eq]
    unfold histVisitCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hlt : i.1 < u₀
      · have hge : ¬ u₀ ≤ i.1 := by omega
        simp [hlt, hge]
      · have hge : u₀ ≤ i.1 := by omega
        simp [hlt, hge]
    · rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2.1
      have := (Finset.mem_filter.mp h2).2.1; omega
  have hn_eq : 1 + ((Finset.univ : Finset (Fin u)).filter
      (fun i => u₀ ≤ i.1 ∧ (stackHist s₀ alg ω u i).1 = s ∧ (stackHist s₀ alg ω u i).2.1 = a)).card =
      n_within := by
    dsimp only [n_within]; omega
  have hprev_pt : ∀ i : Fin u,
      stackHist s₀ (smOvoDetLearner hA s₀ r K Rstar) ω (u + 1) i.castSucc =
        stackHist s₀ (smOvoDetLearner hA s₀ r K Rstar) ω u i :=
    fun i => congrFun hprev_eq i
  conv_lhs => unfold smOvoIntervalStart; dsimp only; rw [hprev_eq, hlast_eq]
  dsimp only
  simp_rw [hprev_pt]
  change (if nx = .goal ∨
      1 + ((Finset.univ : Finset (Fin u)).filter
        (fun i => u₀ ≤ i.1 ∧ (stackHist s₀ alg ω u i).1 = s ∧ (stackHist s₀ alg ω u i).2.1 = a)).card =
        max ((Finset.univ : Finset (Fin u)).filter
          (fun i => i.1 < u₀ ∧ (stackHist s₀ alg ω u i).1 = s ∧ (stackHist s₀ alg ω u i).2.1 = a)).card 1 ∨
      isStepDoubling u then u + 1 else u₀) = _
  rw [hN_eq, hn_eq]

lemma smOvoStart_mono {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) : Monotone (smOvoStart hA s₀ r K Rstar ω) := by
  refine monotone_nat_of_le_succ fun u => ?_
  rw [smOvoStart_succ]
  split_ifs
  · exact Nat.le_succ_of_le (smOvoStart_le hA s₀ r K Rstar ω u)
  · exact le_rfl

lemma smOvoStart_pow_two {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (j : ℕ) :
    smOvoStart hA s₀ r K Rstar ω (2 ^ j) = 2 ^ j := by
  have hpos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have heq : 2 ^ j = (2 ^ j - 1) + 1 := by omega
  conv_lhs => rw [heq]
  rw [smOvoStart_succ]
  have hsd : isStepDoubling (2 ^ j - 1) := by
    rw [isStepDoubling_iff]; exact ⟨j, by omega⟩
  rw [if_pos (Or.inr (Or.inr hsd)), ← heq]

-- Hist visit count is monotone along a stack trajectory
lemma stackVisitCount_mono {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A)
    (s : Fin S) (a : Fin A) {u₁ u₂ : ℕ} (h : u₁ ≤ u₂) :
    histVisitCount (stackHist s₀ alg ω u₁) s a ≤ histVisitCount (stackHist s₀ alg ω u₂) s a := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ihm => rw [stackHist_succ, histVisitCount_snoc]; omega

-- Within-interval count bound: count doubling enforces n_within <= max N_prior 1 at every step u!
lemma smOvo_within_count_le {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A) (s : Fin S) (a : Fin A) :
    ∀ u : ℕ,
      let alg := smOvoDetLearner hA s₀ r K Rstar
      let u₀ := smOvoStart hA s₀ r K Rstar ω u
      histVisitCount (stackHist s₀ alg ω u) s a - histVisitCount (stackHist s₀ alg ω u₀) s a <
        max (histVisitCount (stackHist s₀ alg ω u₀) s a) 1 := by
  intro u
  induction u with
  | zero =>
    simp [smOvoStart, smOvoIntervalStart]
  | succ u ih =>
    dsimp only at ih ⊢
    set alg := smOvoDetLearner hA s₀ r K Rstar
    set u₀ := smOvoStart hA s₀ r K Rstar ω u
    have hsucc := smOvoStart_succ hA s₀ r K Rstar ω u
    have hcnt1 : histVisitCount (stackHist s₀ alg ω (u + 1)) s a =
        histVisitCount (stackHist s₀ alg ω u) s a +
          if stackState s₀ alg ω u = s ∧ stackAction s₀ alg ω u = a then 1 else 0 := by
      rw [stackHist_succ, histVisitCount_snoc]
    by_cases htrig : stackNext s₀ alg ω u = .goal ∨
        1 + (histVisitCount (stackHist s₀ alg ω u) (stackState s₀ alg ω u) (stackAction s₀ alg ω u) -
          histVisitCount (stackHist s₀ alg ω u₀) (stackState s₀ alg ω u) (stackAction s₀ alg ω u)) =
          max (histVisitCount (stackHist s₀ alg ω u₀) (stackState s₀ alg ω u) (stackAction s₀ alg ω u)) 1 ∨
        isStepDoubling u
    · have hu1 : smOvoStart hA s₀ r K Rstar ω (u + 1) = u + 1 := by
        rw [hsucc, if_pos htrig]
      rw [hu1, Nat.sub_self]
      omega
    · have hu1 : smOvoStart hA s₀ r K Rstar ω (u + 1) = u₀ := by
        rw [hsucc, if_neg htrig]
      rw [hu1, hcnt1]
      by_cases hsa : stackState s₀ alg ω u = s ∧ stackAction s₀ alg ω u = a
      · rcases hsa with ⟨hs, ha⟩
        have hne : 1 + (histVisitCount (stackHist s₀ alg ω u) s a -
            histVisitCount (stackHist s₀ alg ω u₀) s a) ≠
            max (histVisitCount (stackHist s₀ alg ω u₀) s a) 1 := by
          intro heq
          apply htrig; exact Or.inr (Or.inl (by rw [hs, ha]; exact heq))
        rw [if_pos ⟨hs, ha⟩]
        have hmono := stackVisitCount_mono s₀ alg ω s a (smOvoStart_le hA s₀ r K Rstar ω u)
        have hih_eq : histVisitCount (stackHist s₀ alg ω u) s a -
            histVisitCount (stackHist s₀ alg ω u₀) s a <
            max (histVisitCount (stackHist s₀ alg ω u₀) s a) 1 := ih
        omega
      · rw [if_neg hsa, add_zero]; exact ih

-- Section 19: Martingale Family Helpers and Lemma 3.3 (Block Good Events & Last Failure Time J)

-- Uniform martingale difference constructor from an adapted function g : (u : ℕ) → MultiHist S A u → AugState S → ℝ
def adaptedMartDiff {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A) (K : ℕ)
    (sign : ℝ) (g : ∀ u : ℕ, MultiHist S A u → AugState S → ℝ)
    (u : ℕ) (tr : Fin S × ℕ × MultiHist S A u) (y : AugState S) : ℝ :=
  if tr.2.1 < K then
    sign * (dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2) - g u tr.2.2 y)
  else 0

lemma adaptedMartDiff_mean {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A) (K : ℕ)
    (sign : ℝ) (g : ∀ u : ℕ, MultiHist S A u → AugState S → ℝ)
    (u : ℕ) (tr : Fin S × ℕ × MultiHist S A u) :
    dot (M.P tr.1 (alg u tr.2.2 tr.1)) (adaptedMartDiff M alg K sign g u tr) = 0 := by
  unfold adaptedMartDiff
  split_ifs
  · unfold dot
    simp_rw [mul_left_comm _ sign, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, M.P_sum, one_mul]
    change sign * (dot _ _ - dot _ _) = 0; ring
  · unfold dot; simp

lemma adaptedMartDiff_bound {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A) (K : ℕ)
    {sign lo hi B : ℝ} (hsign : |sign| ≤ 1) (hB : hi - lo ≤ B) (hB0 : 0 ≤ B)
    (g : ∀ u : ℕ, MultiHist S A u → AugState S → ℝ)
    (hg : ∀ u h y, lo ≤ g u h y ∧ g u h y ≤ hi)
    (u : ℕ) (tr : Fin S × ℕ × MultiHist S A u) (y : AugState S) :
    |adaptedMartDiff M alg K sign g u tr y| ≤ B := by
  unfold adaptedMartDiff
  split_ifs
  · have hdot_lo : lo ≤ dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2) := by
      calc lo = ∑ z : AugState S, M.P tr.1 (alg u tr.2.2 tr.1) z * lo := by
            rw [← Finset.sum_mul, M.P_sum, one_mul]
        _ ≤ dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hg u tr.2.2 z).1 (M.P_nonneg _ _ _)
    have hdot_hi : dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2) ≤ hi := by
      calc dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2)
          ≤ ∑ z : AugState S, M.P tr.1 (alg u tr.2.2 tr.1) z * hi :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hg u tr.2.2 z).2 (M.P_nonneg _ _ _)
        _ = hi := by rw [← Finset.sum_mul, M.P_sum, one_mul]
    have hdiff : |dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2) - g u tr.2.2 y| ≤ B := by
      rw [abs_le]; constructor <;> linarith [(hg u tr.2.2 y).1, (hg u tr.2.2 y).2]
    rw [abs_mul]
    calc |sign| * |dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2) - g u tr.2.2 y|
        ≤ 1 * B := mul_le_mul hsign hdiff (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  · rw [abs_zero]; exact hB0

lemma adaptedMartDiff_var_eq {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A) (K : ℕ)
    {sign : ℝ} (hsign : sign ^ 2 = 1)
    (g : ∀ u : ℕ, MultiHist S A u → AugState S → ℝ)
    (u : ℕ) (tr : Fin S × ℕ × MultiHist S A u) :
    dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (adaptedMartDiff M alg K sign g u tr y) ^ 2) =
      if tr.2.1 < K then varDist (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2) else 0 := by
  unfold adaptedMartDiff
  split_ifs
  · change ∑ y : AugState S,
        M.P tr.1 (alg u tr.2.2 tr.1) y *
          (sign * (dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2) - g u tr.2.2 y)) ^ 2 =
      ∑ y : AugState S,
        M.P tr.1 (alg u tr.2.2 tr.1) y * (g u tr.2.2 y - dot (M.P tr.1 (alg u tr.2.2 tr.1)) (g u tr.2.2)) ^ 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_pow, hsign, one_mul]; ring
  · unfold dot; simp

-- The five SM-OVO martingale difference families (for a given model M, K, Rstar)

noncomputable def smOvoVtil {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) {u : ℕ} (h : MultiHist S A u) : AugState S → ℝ :=
  AugState.extZero (smOvoTripleOfHist hA s₀ r K Rstar h).2.1

noncomputable def smOvoSigtil {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) {u : ℕ} (h : MultiHist S A u) : AugState S → ℝ :=
  AugState.extZero (smOvoTripleOfHist hA s₀ r K Rstar h).2.2

noncomputable def smOvoDelta {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    {u : ℕ} (h : MultiHist S A u) (y : AugState S) : ℝ :=
  smOvoVtil hA M.s₀ M.r K Rstar h y - AugState.extZero M.Vstar y

noncomputable def smOvoPowSig {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) (i : ℕ) {u : ℕ} (h : MultiHist S A u) (y : AugState S) : ℝ :=
  (smOvoSigtil hA s₀ r K Rstar h y) ^ (2 ^ i)

noncomputable def smOvoM (Rstar : ℝ) (i : ℕ) : ℝ := (Rstar ^ 2) ^ (2 ^ i)

noncomputable def xiV {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ) :=
  adaptedMartDiff M (smOvoDetLearner hA M.s₀ M.r K Rstar) K 1
    (fun _ h => smOvoVtil hA M.s₀ M.r K Rstar h)

noncomputable def xiStar {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ) :=
  adaptedMartDiff M (smOvoDetLearner hA M.s₀ M.r K Rstar) K (-1)
    (fun _ _ => AugState.extZero M.Vstar)

noncomputable def xiDelta {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ) :=
  adaptedMartDiff M (smOvoDetLearner hA M.s₀ M.r K Rstar) K 1
    (fun _ h y => (smOvoDelta M hA K Rstar h y) ^ 2)

noncomputable def xiNeg1 {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ) :=
  adaptedMartDiff M (smOvoDetLearner hA M.s₀ M.r K Rstar) K (-1)
    (fun _ h => smOvoSigtil hA M.s₀ M.r K Rstar h)

noncomputable def xiPow {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ) (i : ℕ) :=
  adaptedMartDiff M (smOvoDetLearner hA M.s₀ M.r K Rstar) K 1
    (fun _ h => smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) h)

-- Block-j good event E_j on StackEnv S A

def smOvoGoodBlock {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ) (j : ℕ) :
    Set (StackEnv S A) :=
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  let ι := iotaFn S A K j
  {ω |
    (∀ (s : Fin S) (a : Fin A) (s' : AugState S) (n : ℕ), 1 ≤ n → n ≤ 2 ^ (j + 1) →
      EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s') ∧
    (∀ (s : Fin S) (a : Fin A) (n : ℕ), 1 ≤ n → n ≤ 2 ^ (j + 1) →
      EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
      EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar)) ∧
    (∀ t ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
      |stackMartSum M.s₀ alg (xiV M hA K Rstar) t ω| <
        2 * Real.sqrt (stackMartVar M M.s₀ alg (xiV M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι ∧
      |stackMartSum M.s₀ alg (xiStar M hA K Rstar) t ω| <
        2 * Real.sqrt (stackMartVar M M.s₀ alg (xiStar M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι ∧
      |stackMartSum M.s₀ alg (xiDelta M hA K Rstar) t ω| <
        2 * Real.sqrt (stackMartVar M M.s₀ alg (xiDelta M hA K Rstar) t ω * ι) + 2 * (4 * Rstar ^ 2) * ι ∧
      |stackMartSum M.s₀ alg (xiNeg1 M hA K Rstar) t ω| <
        2 * Real.sqrt (stackMartVar M M.s₀ alg (xiNeg1 M hA K Rstar) t ω * ι) + 2 * (Rstar ^ 2) * ι ∧
      ∀ i : ℕ,
        let lam_i := ι + 2 * Real.log ((i : ℝ) + 2)
        |stackMartSum M.s₀ alg (xiPow M hA K Rstar i) t ω| <
          2 * Real.sqrt (stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) t ω * lam_i) +
            2 * smOvoM Rstar (i + 1) * lam_i)}

-- Helper: empDist n seq depends only on prefixEnv n seq
lemma empDist_eq_prefix {S : ℕ} (n : ℕ) (seq : ℕ → AugState S) :
    empDist n seq = empDist n (fun k => if hk : k < n then prefixEnv n seq ⟨k, hk⟩ else .goal) := by
  funext y; unfold empDist
  split_ifs with h0
  · rfl
  · have hfilt : (Finset.range n).filter (fun k => seq k = y) =
        (Finset.range n).filter (fun k => (if hk : k < n then prefixEnv n seq ⟨k, hk⟩ else .goal) = y) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, prefixEnv]
      constructor
      · rintro ⟨hk, he⟩; exact ⟨hk, by rw [dif_pos hk]; exact he⟩
      · rintro ⟨hk, he⟩; rw [dif_pos hk] at he; exact ⟨hk, he⟩
    dsimp only; rw [hfilt]

-- Helper: measurability of smOvoGoodBlock (every clause depends on finitely many stack coordinates!)
lemma measurableSet_smOvoGoodBlock {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ) (j : ℕ) :
    MeasurableSet (smOvoGoodBlock M hA K Rstar j) := by
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  let ι := iotaFn S A K j
  have hm_slice : ∀ s a n, Measurable (fun ω : StackEnv S A => prefixEnv n (stackSlice s a ω)) :=
    fun s a n => measurable_pi_lambda _ fun k => measurable_pi_apply (s, a, k.1)
  have hm_emp : ∀ s a n (P : (AugState S → ℝ) → Prop),
      MeasurableSet {ω : StackEnv S A | P (empDist n (stackSlice s a ω))} := by
    intro s a n P
    let empPref : (Fin n → AugState S) → AugState S → ℝ := fun w =>
      empDist n (fun k => if hk : k < n then w ⟨k, hk⟩ else .goal)
    have hpre : {ω : StackEnv S A | P (empDist n (stackSlice s a ω))} =
        (fun ω => prefixEnv n (stackSlice s a ω)) ⁻¹' {w | P (empPref w)} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, empPref]; rw [← empDist_eq_prefix]
    rw [hpre]
    exact hm_slice s a n MeasurableSet.of_discrete
  have hm_mart : ∀ (ξ : ∀ u, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ) (t : ℕ) (B lam : ℝ),
      MeasurableSet {ω : StackEnv S A |
        |stackMartSum M.s₀ alg ξ t ω| < 2 * Real.sqrt (stackMartVar M M.s₀ alg ξ t ω * lam) + 2 * B * lam} := by
    intro ξ t B lam
    have hpre : {ω : StackEnv S A |
        |stackMartSum M.s₀ alg ξ t ω| < 2 * Real.sqrt (stackMartVar M M.s₀ alg ξ t ω * lam) + 2 * B * lam} =
        (fun ω => stackTrace M.s₀ alg ω t) ⁻¹' {tr |
          |martSumOfTrace M.s₀ ξ t tr| < 2 * Real.sqrt (martVarOfTrace M M.s₀ alg ξ t tr * lam) + 2 * B * lam} := by
      ext ω; simp [stackMartSum_eq_ofTrace, stackMartVar_eq_ofTrace]
    rw [hpre]; exact measurable_stackTrace M.s₀ alg t MeasurableSet.of_discrete
  have hm1 : MeasurableSet {ω : StackEnv S A |
      ∀ (s : Fin S) (a : Fin A) (s' : AugState S) (n : ℕ), 1 ≤ n → n ≤ 2 ^ (j + 1) →
        EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} := by
    have heq : {ω : StackEnv S A |
        ∀ (s : Fin S) (a : Fin A) (s' : AugState S) (n : ℕ), 1 ≤ n → n ≤ 2 ^ (j + 1) →
          EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} =
        ⋂ s : Fin S, ⋂ a : Fin A, ⋂ s' : AugState S, ⋂ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
          {ω | EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_Icc]
      exact ⟨fun h s a s' n hn => h s a s' n hn.1 hn.2, fun h s a s' n h1 h2 => h s a s' n ⟨h1, h2⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun a => MeasurableSet.iInter fun s' =>
      MeasurableSet.biInter (Finset.countable_toSet _) fun n _ =>
        hm_emp s a n (fun qhat => EventE1 (M.P s a) qhat n ι s')
  have hm2 : MeasurableSet {ω : StackEnv S A |
      ∀ (s : Fin S) (a : Fin A) (n : ℕ), 1 ≤ n → n ≤ 2 ^ (j + 1) →
        EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
        EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar)} := by
    have heq : {ω : StackEnv S A |
        ∀ (s : Fin S) (a : Fin A) (n : ℕ), 1 ≤ n → n ≤ 2 ^ (j + 1) →
          EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
          EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar)} =
        ⋂ s : Fin S, ⋂ a : Fin A, ⋂ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
          {ω | EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
            EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar)} := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_Icc]
      exact ⟨fun h s a n hn => h s a n hn.1 hn.2, fun h s a n h1 h2 => h s a n ⟨h1, h2⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun a =>
      MeasurableSet.biInter (Finset.countable_toSet _) fun n _ =>
        hm_emp s a n (fun qhat =>
          EventE2 (M.P s a) qhat n ι Rstar (AugState.extZero M.Vstar) ∧
          EventE3 (M.P s a) qhat n ι Rstar (AugState.extZero M.Vstar))
  have hm3 : MeasurableSet {ω : StackEnv S A |
      ∀ t ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
        |stackMartSum M.s₀ alg (xiV M hA K Rstar) t ω| <
          2 * Real.sqrt (stackMartVar M M.s₀ alg (xiV M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι ∧
        |stackMartSum M.s₀ alg (xiStar M hA K Rstar) t ω| <
          2 * Real.sqrt (stackMartVar M M.s₀ alg (xiStar M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι ∧
        |stackMartSum M.s₀ alg (xiDelta M hA K Rstar) t ω| <
          2 * Real.sqrt (stackMartVar M M.s₀ alg (xiDelta M hA K Rstar) t ω * ι) + 2 * (4 * Rstar ^ 2) * ι ∧
        |stackMartSum M.s₀ alg (xiNeg1 M hA K Rstar) t ω| <
          2 * Real.sqrt (stackMartVar M M.s₀ alg (xiNeg1 M hA K Rstar) t ω * ι) + 2 * (Rstar ^ 2) * ι ∧
        ∀ i : ℕ,
          let lam_i := ι + 2 * Real.log ((i : ℝ) + 2)
          |stackMartSum M.s₀ alg (xiPow M hA K Rstar i) t ω| <
            2 * Real.sqrt (stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) t ω * lam_i) +
              2 * smOvoM Rstar (i + 1) * lam_i} := by
    have heq : {ω : StackEnv S A |
        ∀ t ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
          |stackMartSum M.s₀ alg (xiV M hA K Rstar) t ω| <
            2 * Real.sqrt (stackMartVar M M.s₀ alg (xiV M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι ∧
          |stackMartSum M.s₀ alg (xiStar M hA K Rstar) t ω| <
            2 * Real.sqrt (stackMartVar M M.s₀ alg (xiStar M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι ∧
          |stackMartSum M.s₀ alg (xiDelta M hA K Rstar) t ω| <
            2 * Real.sqrt (stackMartVar M M.s₀ alg (xiDelta M hA K Rstar) t ω * ι) + 2 * (4 * Rstar ^ 2) * ι ∧
          |stackMartSum M.s₀ alg (xiNeg1 M hA K Rstar) t ω| <
            2 * Real.sqrt (stackMartVar M M.s₀ alg (xiNeg1 M hA K Rstar) t ω * ι) + 2 * (Rstar ^ 2) * ι ∧
          ∀ i : ℕ,
            let lam_i := ι + 2 * Real.log ((i : ℝ) + 2)
            |stackMartSum M.s₀ alg (xiPow M hA K Rstar i) t ω| <
              2 * Real.sqrt (stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) t ω * lam_i) +
                2 * smOvoM Rstar (i + 1) * lam_i} =
        ⋂ t ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
          ({ω | |stackMartSum M.s₀ alg (xiV M hA K Rstar) t ω| <
              2 * Real.sqrt (stackMartVar M M.s₀ alg (xiV M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι} ∩
          ({ω | |stackMartSum M.s₀ alg (xiStar M hA K Rstar) t ω| <
              2 * Real.sqrt (stackMartVar M M.s₀ alg (xiStar M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι} ∩
          ({ω | |stackMartSum M.s₀ alg (xiDelta M hA K Rstar) t ω| <
              2 * Real.sqrt (stackMartVar M M.s₀ alg (xiDelta M hA K Rstar) t ω * ι) + 2 * (4 * Rstar ^ 2) * ι} ∩
          ({ω | |stackMartSum M.s₀ alg (xiNeg1 M hA K Rstar) t ω| <
              2 * Real.sqrt (stackMartVar M M.s₀ alg (xiNeg1 M hA K Rstar) t ω * ι) + 2 * (Rstar ^ 2) * ι} ∩
          (⋂ i : ℕ, {ω | |stackMartSum M.s₀ alg (xiPow M hA K Rstar i) t ω| <
              2 * Real.sqrt (stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) t ω * (ι + 2 * Real.log ((i : ℝ) + 2))) +
                2 * smOvoM Rstar (i + 1) * (ι + 2 * Real.log ((i : ℝ) + 2))}))))) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun t _ =>
      (hm_mart _ t _ _).inter ((hm_mart _ t _ _).inter ((hm_mart _ t _ _).inter
        ((hm_mart _ t _ _).inter (MeasurableSet.iInter fun i => hm_mart _ t _ _))))
  exact hm1.inter (hm2.inter hm3)

-- Helper: Lemma 3.3 numeric arithmetic bound for P(E_j^c)
lemma lemma33_union_arith {S A K : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) (j : ℕ) :
    (2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
      3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
      10 * (((2 ^ j : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1)) *
      Real.exp (-iotaFn S A K j) ≤
      1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3 := by
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hSAK_ge1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) := by
    have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    nlinarith
  have hbracket :
      2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
      3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
      10 * (((2 ^ j : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ≤
      54 * (S : ℝ) ^ 2 * (A : ℝ) * ((2 : ℝ) ^ j) ^ 2 := by
    have h2S : 2 * ((S : ℝ) + 1) + 3 ≤ 7 * (S : ℝ) := by linarith
    have hj2 : (((j + 1 : ℕ) : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ j := by
      have h := add_two_le_two_mul_pow j
      have hR : ((j + 2 : ℕ) : ℝ) ≤ ((2 * 2 ^ j : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hR ⊢; linarith
    have h2j1 : (((2 ^ j : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (j + 1) := by
      push_cast; rw [pow_succ]; linarith
    have hpart1 : 2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
        3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) ≤
        14 * (S : ℝ) ^ 2 * (A : ℝ) * (2 : ℝ) ^ j := by
      have hl : 2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
          3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) =
          (2 * ((S : ℝ) + 1) + 3) * ((S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1)) := by ring
      rw [hl, pow_succ]
      have hSA2 : 0 ≤ (S : ℝ) * (A : ℝ) * ((2 : ℝ) ^ j * 2) := by positivity
      have := mul_le_mul_of_nonneg_right h2S hSA2
      linarith
    have hpart2 : 10 * (((2 ^ j : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ≤
        40 * ((2 : ℝ) ^ j) ^ 2 := by
      have hprod := mul_le_mul h2j1 hj2 (by positivity) (by positivity)
      rw [pow_succ] at hprod
      nlinarith
    have hS2A : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith
    have h2j_sq : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hS2A (sq_nonneg ((2 : ℝ) ^ j)),
      mul_le_mul_of_nonneg_left h2j_sq (by positivity : 0 ≤ 14 * (S : ℝ) ^ 2 * (A : ℝ))]
  have hexp_eq : Real.exp (-iotaFn S A K j) =
      Real.exp (-5 : ℝ) * (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) ^ 5) := by
    unfold iotaFn
    have harg_pos : 0 < (S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2) := by positivity
    rw [show -(5 * Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) + 5) =
      (-5 : ℝ) + -(5 * Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2))) by ring,
      Real.exp_add]
    congr 1
    rw [Real.exp_neg, inv_eq_one_div,
      show 5 * Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) =
        ((5 : ℕ) : ℝ) * Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) by norm_num,
      Real.exp_nat_mul, Real.exp_log harg_pos]
  rw [hexp_eq]
  have h54e : 54 * Real.exp (-5 : ℝ) ≤ 1 := by linarith [exp_neg_five_lt]
  have hpow_le : 1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) ^ 5 ≤
      1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 5 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) 5
  have hpos_zpow : 0 ≤ 1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) ^ 5 := by positivity
  calc (2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
        3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
        10 * (((2 ^ j : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1)) *
        (Real.exp (-5 : ℝ) * (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) ^ 5))
      ≤ (54 * (S : ℝ) ^ 2 * (A : ℝ) * ((2 : ℝ) ^ j) ^ 2) *
          (Real.exp (-5 : ℝ) * (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) ^ 5)) :=
        mul_le_mul_of_nonneg_right hbracket (mul_nonneg (Real.exp_pos _).le hpos_zpow)
    _ = (54 * Real.exp (-5 : ℝ)) *
          ((S : ℝ) ^ 2 * (A : ℝ) * ((2 : ℝ) ^ j) ^ 2 *
            (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j + 2)) ^ 5)) := by ring
    _ ≤ 1 * ((S : ℝ) ^ 2 * (A : ℝ) * ((2 : ℝ) ^ j) ^ 2 *
          (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 5)) := by
        refine mul_le_mul h54e (mul_le_mul_of_nonneg_left hpow_le (by positivity))
          (by positivity) zero_le_one
    _ ≤ 1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3 := by
        rw [one_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (S : ℝ) ^ 2 * (A : ℝ) * ((2 : ℝ) ^ j) ^ 2 ≤
            ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 2 := by
          have hAK : (1 : ℝ) ≤ (A : ℝ) * (K : ℝ) ^ 2 := by nlinarith
          have : ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 2 =
              ((S : ℝ) ^ 2 * (A : ℝ) * ((2 : ℝ) ^ j) ^ 2) * ((A : ℝ) * (K : ℝ) ^ 2) := by ring
          rw [this]
          exact le_mul_of_one_le_right (by positivity) hAK
        have h3 : ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 5 =
            ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 2 *
              ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3 := by ring
        rw [one_mul, h3]
        exact mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3)

-- Lemma 3.3 Part 1: Block failure probability bound P(E_j^c) <= (S A K 2^j)^{-3}

theorem lemma33_goodBlock_prob {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    (j : ℕ) :
    M.stackMeasure (smOvoGoodBlock M hA K Rstar j)ᶜ ≤
      ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3) := by
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  let ι := iotaFn S A K j
  have hι10 : 10 ≤ ι := iotaFn_ge_ten hS hA hK j
  have hι1 : 1 ≤ ι := by linarith
  have hR_pos : 0 < Rstar := by linarith
  have hVstar_le : ∀ y : AugState S, |AugState.extZero M.Vstar y| ≤ Rstar := fun y => by
    cases y with
    | goal => simp [AugState.extZero]; linarith
    | state s => exact le_trans (M.Rstar_ge_abs_Vstar hreach hA hopt s) hRstar
  -- Union bound over the 3 groups: (E1), (E2&E3), and Freedman martingales
  let B1 : Set (StackEnv S A) := ⋃ s : Fin S, ⋃ a : Fin A, ⋃ s' : AugState S,
    ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)), {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'}
  let B2 : Set (StackEnv S A) := ⋃ s : Fin S, ⋃ a : Fin A,
    ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
      {ω | ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
        EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))}
  let B3_t : ℕ → Set (StackEnv S A) := fun t =>
    {ω | 2 * Real.sqrt (stackMartVar M M.s₀ alg (xiV M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι ≤
      |stackMartSum M.s₀ alg (xiV M hA K Rstar) t ω|} ∪
    {ω | 2 * Real.sqrt (stackMartVar M M.s₀ alg (xiStar M hA K Rstar) t ω * ι) + 2 * (2 * Rstar) * ι ≤
      |stackMartSum M.s₀ alg (xiStar M hA K Rstar) t ω|} ∪
    {ω | 2 * Real.sqrt (stackMartVar M M.s₀ alg (xiDelta M hA K Rstar) t ω * ι) + 2 * (4 * Rstar ^ 2) * ι ≤
      |stackMartSum M.s₀ alg (xiDelta M hA K Rstar) t ω|} ∪
    {ω | 2 * Real.sqrt (stackMartVar M M.s₀ alg (xiNeg1 M hA K Rstar) t ω * ι) + 2 * (Rstar ^ 2) * ι ≤
      |stackMartSum M.s₀ alg (xiNeg1 M hA K Rstar) t ω|} ∪
    ⋃ i : ℕ, {ω | 2 * Real.sqrt (stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) t ω *
        (ι + 2 * Real.log ((i : ℝ) + 2))) +
        2 * smOvoM Rstar (i + 1) * (ι + 2 * Real.log ((i : ℝ) + 2)) ≤
      |stackMartSum M.s₀ alg (xiPow M hA K Rstar i) t ω|}
  let B3 : Set (StackEnv S A) := ⋃ t ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)), B3_t t
  have hsub : (smOvoGoodBlock M hA K Rstar j)ᶜ ⊆ B1 ∪ B2 ∪ B3 := by
    intro ω hω
    simp only [Set.mem_compl_iff, smOvoGoodBlock, Set.mem_setOf_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnb1, hnb2⟩, hnb3⟩
    apply hω
    refine ⟨?_, ?_, ?_⟩
    · intro s a s' n hn1 hn2
      by_contra hne
      apply hnb1
      simp only [B1, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_Icc]
      exact ⟨s, a, s', n, ⟨hn1, hn2⟩, hne⟩
    · intro s a n hn1 hn2
      by_contra hne
      apply hnb2
      simp only [B2, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_Icc]
      exact ⟨s, a, n, ⟨hn1, hn2⟩, hne⟩
    · intro t ht
      have hnt : ω ∉ B3_t t := fun hm => hnb3 (Set.mem_iUnion₂.mpr ⟨t, ht, hm⟩)
      simp only [B3_t, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_le] at hnt
      rcases hnt with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
  -- Bound B1
  have hB1 : M.stackMeasure B1 ≤
      ENNReal.ofReal (2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) * Real.exp (-ι)) := by
    have hstep : ∀ (s : Fin S) (a : Fin A) (s' : AugState S) (n : ℕ), 1 ≤ n →
        M.stackMeasure {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} ≤
          ENNReal.ofReal (2 * Real.exp (-ι)) := by
      intro s a s' n hn1
      haveI : IsProbabilityMeasure (distMeasure (M.P s a)) := isProbabilityMeasure_distMeasure (M.P_isDist s a)
      have hmp := measurePreserving_stackSlice M s a
      have hm_set : MeasurableSet {seq : ℕ → AugState S | ¬ EventE1 (M.P s a) (empDist n seq) n ι s'} := by
        let empPref : (Fin n → AugState S) → AugState S → ℝ := fun w =>
          empDist n (fun k => if hk : k < n then w ⟨k, hk⟩ else .goal)
        have hpre : {seq : ℕ → AugState S | ¬ EventE1 (M.P s a) (empDist n seq) n ι s'} =
            prefixEnv n ⁻¹' {w | ¬ EventE1 (M.P s a) (empPref w) n ι s'} := by
          ext seq; simp only [Set.mem_setOf_eq, Set.mem_preimage, empPref]; rw [← empDist_eq_prefix]
        rw [hpre]
        exact (measurable_pi_lambda _ fun k => measurable_pi_apply k.1) MeasurableSet.of_discrete
      have hpre_eq : {ω : StackEnv S A | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} =
          stackSlice s a ⁻¹' {seq | ¬ EventE1 (M.P s a) (empDist n seq) n ι s'} := rfl
      rw [hpre_eq, hmp.measure_preimage hm_set.nullMeasurableSet]
      exact lemma31_part1 (M.P_isDist s a) hn1 hι1 s'
    calc M.stackMeasure B1
        ≤ ∑ s : Fin S, M.stackMeasure (⋃ a : Fin A, ⋃ s' : AugState S,
            ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)), {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'}) := by
          rw [show B1 = ⋃ s ∈ (Finset.univ : Finset (Fin S)), ⋃ a : Fin A, ⋃ s' : AugState S,
            ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)), {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} by simp [B1]]
          exact measure_biUnion_finset_le _ _
      _ ≤ ∑ s : Fin S, ∑ a : Fin A, ∑ s' : AugState S, ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
            M.stackMeasure {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc M.stackMeasure _
              ≤ ∑ a : Fin A, M.stackMeasure (⋃ s' : AugState S,
                  ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)), {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'}) := by
                rw [show (⋃ a : Fin A, ⋃ s' : AugState S, ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                    {ω : StackEnv S A | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'}) =
                  ⋃ a ∈ (Finset.univ : Finset (Fin A)), ⋃ s' : AugState S, ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                    {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} by simp]
                exact measure_biUnion_finset_le _ _
            _ ≤ ∑ a : Fin A, ∑ s' : AugState S,
                  M.stackMeasure (⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                    {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'}) :=
                Finset.sum_le_sum fun a _ => by
                  rw [show (⋃ s' : AugState S, ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                      {ω : StackEnv S A | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'}) =
                    ⋃ s' ∈ (Finset.univ : Finset (AugState S)), ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                      {ω | ¬ EventE1 (M.P s a) (empDist n (stackSlice s a ω)) n ι s'} by
                    ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]]
                  exact measure_biUnion_finset_le _ _
            _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s' _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ _s : Fin S, ∑ _a : Fin A, ∑ _s' : AugState S, ∑ _n ∈ Finset.Icc 1 (2 ^ (j + 1)),
            ENNReal.ofReal (2 * Real.exp (-ι)) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun s' _ =>
            Finset.sum_le_sum fun n hn => hstep s a s' n (Finset.mem_Icc.mp hn).1
      _ = ENNReal.ofReal (2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) * Real.exp (-ι)) := by
          have hcardIcc : (Finset.Icc 1 (2 ^ (j + 1))).card = 2 ^ (j + 1) := by
            rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, AugState.card_eq,
            hcardIcc, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
  -- Bound B2
  have hB2 : M.stackMeasure B2 ≤
      ENNReal.ofReal (3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) * Real.exp (-ι)) := by
    have hstep : ∀ (s : Fin S) (a : Fin A) (n : ℕ), 1 ≤ n →
        M.stackMeasure {ω | ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
          EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))} ≤
          ENNReal.ofReal (3 * Real.exp (-ι)) := by
      intro s a n hn1
      haveI : IsProbabilityMeasure (distMeasure (M.P s a)) := isProbabilityMeasure_distMeasure (M.P_isDist s a)
      have hmp := measurePreserving_stackSlice M s a
      have hm_set : MeasurableSet {seq : ℕ → AugState S |
          ¬ (EventE2 (M.P s a) (empDist n seq) n ι Rstar (AugState.extZero M.Vstar) ∧
            EventE3 (M.P s a) (empDist n seq) n ι Rstar (AugState.extZero M.Vstar))} := by
        let empPref : (Fin n → AugState S) → AugState S → ℝ := fun w =>
          empDist n (fun k => if hk : k < n then w ⟨k, hk⟩ else .goal)
        have hpre : {seq : ℕ → AugState S |
            ¬ (EventE2 (M.P s a) (empDist n seq) n ι Rstar (AugState.extZero M.Vstar) ∧
              EventE3 (M.P s a) (empDist n seq) n ι Rstar (AugState.extZero M.Vstar))} =
            prefixEnv n ⁻¹' {w | ¬ (EventE2 (M.P s a) (empPref w) n ι Rstar (AugState.extZero M.Vstar) ∧
              EventE3 (M.P s a) (empPref w) n ι Rstar (AugState.extZero M.Vstar))} := by
          ext seq; simp only [Set.mem_setOf_eq, Set.mem_preimage, empPref]; rw [← empDist_eq_prefix]
        rw [hpre]
        exact (measurable_pi_lambda _ fun k => measurable_pi_apply k.1) MeasurableSet.of_discrete
      have hpre_eq : {ω : StackEnv S A |
          ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
            EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))} =
          stackSlice s a ⁻¹' {seq |
            ¬ (EventE2 (M.P s a) (empDist n seq) n ι Rstar (AugState.extZero M.Vstar) ∧
              EventE3 (M.P s a) (empDist n seq) n ι Rstar (AugState.extZero M.Vstar))} := rfl
      rw [hpre_eq, hmp.measure_preimage hm_set.nullMeasurableSet]
      exact lemma31_part3_prob (M.P_isDist s a) hn1 hι1 hR_pos _ hVstar_le
    calc M.stackMeasure B2
        ≤ ∑ s : Fin S, ∑ a : Fin A, ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
            M.stackMeasure {ω | ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
              EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))} := by
          calc M.stackMeasure B2
              ≤ ∑ s : Fin S, M.stackMeasure (⋃ a : Fin A, ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                  {ω | ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
                    EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))}) := by
                rw [show B2 = ⋃ s ∈ (Finset.univ : Finset (Fin S)), ⋃ a : Fin A, ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                  {ω | ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
                    EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))} by simp [B2]]
                exact measure_biUnion_finset_le _ _
            _ ≤ ∑ s : Fin S, ∑ a : Fin A, M.stackMeasure (⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                  {ω | ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
                    EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))}) :=
                Finset.sum_le_sum fun s _ => by
                  rw [show (⋃ a : Fin A, ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                      {ω : StackEnv S A | ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
                        EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))}) =
                    ⋃ a ∈ (Finset.univ : Finset (Fin A)), ⋃ n ∈ Finset.Icc 1 (2 ^ (j + 1)),
                      {ω | ¬ (EventE2 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar) ∧
                        EventE3 (M.P s a) (empDist n (stackSlice s a ω)) n ι Rstar (AugState.extZero M.Vstar))} by
                    ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]]
                  exact measure_biUnion_finset_le _ _
            _ ≤ _ := Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ _s : Fin S, ∑ _a : Fin A, ∑ _n ∈ Finset.Icc 1 (2 ^ (j + 1)), ENNReal.ofReal (3 * Real.exp (-ι)) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun n hn => hstep s a n (Finset.mem_Icc.mp hn).1
      _ = ENNReal.ofReal (3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) * Real.exp (-ι)) := by
          have hcardIcc : (Finset.Icc 1 (2 ^ (j + 1))).card = 2 ^ (j + 1) := by
            rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcardIcc, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
  -- Bound B3 via Lemma 3.2 (Freedman) on each of the 5 martingale families
  have hVtil_b : ∀ u (h : MultiHist S A u) y, -Rstar ≤ smOvoVtil hA M.s₀ M.r K Rstar h y ∧
      smOvoVtil hA M.s₀ M.r K Rstar h y ≤ Rstar := fun u h y => by
    cases y with
    | goal => simp [smOvoVtil, AugState.extZero]; linarith
    | state s => exact abs_le.mp (smOvoSelect_bounds hA M.s₀ M.r hR_pos.le _ _ _ s).1
  have hSig_b : ∀ u (h : MultiHist S A u) y, 0 ≤ smOvoSigtil hA M.s₀ M.r K Rstar h y ∧
      smOvoSigtil hA M.s₀ M.r K Rstar h y ≤ Rstar ^ 2 := fun u h y => by
    cases y with
    | goal => simp [smOvoSigtil, AugState.extZero]; exact sq_nonneg Rstar
    | state s => exact (smOvoSelect_bounds hA M.s₀ M.r hR_pos.le _ _ _ s).2
  have hDelta2_b : ∀ u (h : MultiHist S A u) y, 0 ≤ (smOvoDelta M hA K Rstar h y) ^ 2 ∧
      (smOvoDelta M hA K Rstar h y) ^ 2 ≤ 4 * Rstar ^ 2 := fun u h y => by
    refine ⟨sq_nonneg _, ?_⟩
    have h1 : |smOvoDelta M hA K Rstar h y| ≤ 2 * Rstar := by
      unfold smOvoDelta
      calc |smOvoVtil hA M.s₀ M.r K Rstar h y - AugState.extZero M.Vstar y|
          ≤ |smOvoVtil hA M.s₀ M.r K Rstar h y| + |AugState.extZero M.Vstar y| := abs_sub _ _
        _ ≤ Rstar + Rstar := add_le_add (abs_le.mpr (hVtil_b u h y)) (hVstar_le y)
        _ = 2 * Rstar := by ring
    nlinarith [sq_abs (smOvoDelta M hA K Rstar h y), abs_nonneg (smOvoDelta M hA K Rstar h y)]
  have hPow_b : ∀ i u (h : MultiHist S A u) y, 0 ≤ smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) h y ∧
      smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) h y ≤ smOvoM Rstar (i + 1) := fun i u h y => by
    unfold smOvoPowSig smOvoM
    have hs := hSig_b u h y
    exact ⟨pow_nonneg hs.1 _, pow_le_pow_left₀ hs.1 hs.2 _⟩
  have hB3_each : ∀ t ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
      M.stackMeasure (B3_t t) ≤
        ENNReal.ofReal (10 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans (Nat.one_le_pow j 2 (by norm_num)) (Finset.mem_Icc.mp ht).1
    have hclog : (Nat.clog 2 t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      have : Nat.clog 2 t ≤ j + 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (Finset.mem_Icc.mp ht).2
      exact_mod_cast this
    have h1 := lemma32_freedman_dyadic M M.s₀ alg (xiV M hA K Rstar)
      (B := 2 * Rstar) (lam := ι) (by positivity) hι1
      (adaptedMartDiff_mean _ _ _ _ _)
      (adaptedMartDiff_bound M alg K (by norm_num) (by ring_nf; rfl) (by positivity) _ hVtil_b) ht1
    have h2 := lemma32_freedman_dyadic M M.s₀ alg (xiStar M hA K Rstar)
      (B := 2 * Rstar) (lam := ι) (by positivity) hι1
      (adaptedMartDiff_mean _ _ _ _ _)
      (adaptedMartDiff_bound M alg K (by norm_num) (by ring_nf; rfl) (by positivity) _
        (fun _ _ y => abs_le.mp (hVstar_le y))) ht1
    have h3 := lemma32_freedman_dyadic M M.s₀ alg (xiDelta M hA K Rstar)
      (B := 4 * Rstar ^ 2) (lam := ι) (by positivity) hι1
      (adaptedMartDiff_mean _ _ _ _ _)
      (adaptedMartDiff_bound M alg K (by norm_num) (by ring_nf; rfl) (by positivity) _ hDelta2_b) ht1
    have h4 := lemma32_freedman_dyadic M M.s₀ alg (xiNeg1 M hA K Rstar)
      (B := Rstar ^ 2) (lam := ι) (by positivity) hι1
      (adaptedMartDiff_mean _ _ _ _ _)
      (adaptedMartDiff_bound M alg K (by norm_num) (by ring_nf; rfl) (by positivity) _ hSig_b) ht1
    have h5 : M.stackMeasure (⋃ i : ℕ, {ω | 2 * Real.sqrt (stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) t ω *
          (ι + 2 * Real.log ((i : ℝ) + 2))) +
          2 * smOvoM Rstar (i + 1) * (ι + 2 * Real.log ((i : ℝ) + 2)) ≤
        |stackMartSum M.s₀ alg (xiPow M hA K Rstar i) t ω|}) ≤
        ENNReal.ofReal (2 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) := by
      have hi_bound : ∀ i : ℕ,
          M.stackMeasure {ω | 2 * Real.sqrt (stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) t ω *
              (ι + 2 * Real.log ((i : ℝ) + 2))) +
              2 * smOvoM Rstar (i + 1) * (ι + 2 * Real.log ((i : ℝ) + 2)) ≤
            |stackMartSum M.s₀ alg (xiPow M hA K Rstar i) t ω|} ≤
          ENNReal.ofReal (2 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) *
            ENNReal.ofReal ((1 : ℝ) / ((i : ℝ) + 2) ^ 2) := by
        intro i
        have hi2 : (2 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
        have hlog_nn : 0 ≤ Real.log ((i : ℝ) + 2) := Real.log_nonneg (by linarith)
        have hlam_i : 1 ≤ ι + 2 * Real.log ((i : ℝ) + 2) := by linarith
        have hMi_pos : 0 < smOvoM Rstar (i + 1) := by unfold smOvoM; positivity
        have hf := lemma32_freedman_dyadic M M.s₀ alg (xiPow M hA K Rstar i)
          (B := smOvoM Rstar (i + 1)) (lam := ι + 2 * Real.log ((i : ℝ) + 2)) hMi_pos hlam_i
          (adaptedMartDiff_mean _ _ _ _ _)
          (adaptedMartDiff_bound M alg K (by norm_num) (by ring_nf; rfl) hMi_pos.le _ (hPow_b i)) ht1
        have hexp_i : Real.exp (-(ι + 2 * Real.log ((i : ℝ) + 2))) =
            Real.exp (-ι) * ((1 : ℝ) / ((i : ℝ) + 2) ^ 2) := by
          rw [show -(ι + 2 * Real.log ((i : ℝ) + 2)) = -ι + -(2 * Real.log ((i : ℝ) + 2)) by ring,
            Real.exp_add]
          congr 1
          rw [Real.exp_neg, inv_eq_one_div,
            show 2 * Real.log ((i : ℝ) + 2) = ((2 : ℕ) : ℝ) * Real.log ((i : ℝ) + 2) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by linarith)]
        refine le_trans hf ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hexp_i]
        have hmul_le : 2 * ((Nat.clog 2 t : ℝ) + 1) ≤ 2 * (((j + 1 : ℕ) : ℝ) + 1) := by linarith
        have hnn : 0 ≤ Real.exp (-ι) * ((1 : ℝ) / ((i : ℝ) + 2) ^ 2) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmul_le hnn]
      calc M.stackMeasure (⋃ i : ℕ, _)
          ≤ ∑' i : ℕ, M.stackMeasure _ := measure_iUnion_le _
        _ ≤ ∑' i : ℕ, (ENNReal.ofReal (2 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) *
              ENNReal.ofReal ((1 : ℝ) / ((i : ℝ) + 2) ^ 2)) := ENNReal.tsum_le_tsum hi_bound
        _ = ENNReal.ofReal (2 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) *
              ∑' i : ℕ, ENNReal.ofReal ((1 : ℝ) / ((i : ℝ) + 2) ^ 2) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (2 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) * 1 :=
            mul_le_mul_left' tsum_inv_sq_shift_ennreal_le_one _
        _ = ENNReal.ofReal (2 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) := mul_one _
    have hmono_c : ENNReal.ofReal (2 * ((Nat.clog 2 t : ℝ) + 1) * Real.exp (-ι)) ≤
        ENNReal.ofReal (2 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [Real.exp_pos (-ι)])
    have h1' := le_trans h1 hmono_c
    have h2' := le_trans h2 hmono_c
    have h3' := le_trans h3 hmono_c
    have h4' := le_trans h4 hmono_c
    have hU := le_trans (measure_union_le _ _) (add_le_add (le_trans (measure_union_le _ _)
      (add_le_add (le_trans (measure_union_le _ _) (add_le_add (le_trans (measure_union_le _ _)
        (add_le_add h1' h2')) h3')) h4')) h5)
    refine le_trans hU ?_
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; linarith)
  have hB3 : M.stackMeasure B3 ≤
      ENNReal.ofReal (10 * (((2 ^ j : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) := by
    calc M.stackMeasure B3
        ≤ ∑ t ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)), M.stackMeasure (B3_t t) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)),
            ENNReal.ofReal (10 * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) :=
          Finset.sum_le_sum hB3_each
      _ = ENNReal.ofReal (10 * (((2 ^ j : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) := by
          have hcard : (Finset.Icc (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j + 1 := by
            rw [Nat.card_Icc, pow_succ]; omega
          rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
  calc M.stackMeasure (smOvoGoodBlock M hA K Rstar j)ᶜ
      ≤ M.stackMeasure (B1 ∪ B2 ∪ B3) := measure_mono hsub
    _ ≤ M.stackMeasure B1 + M.stackMeasure B2 + M.stackMeasure B3 :=
        le_trans (measure_union_le _ _) (add_le_add_right (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) * Real.exp (-ι)) +
        ENNReal.ofReal (3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) * Real.exp (-ι)) +
        ENNReal.ofReal (10 * (((2 ^ j : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) * Real.exp (-ι)) :=
        add_le_add (add_le_add hB1 hB2) hB3
    _ = ENNReal.ofReal ((2 * (S : ℝ) * ((S : ℝ) + 1) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
          3 * (S : ℝ) * (A : ℝ) * (2 : ℝ) ^ (j + 1) +
          10 * (((2 ^ j : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1)) * Real.exp (-ι)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3) :=
        ENNReal.ofReal_le_ofReal (lemma33_union_arith hS hA hK j)

-- Last failure index J : StackEnv S A → Option ℕ (none = all blocks good / J = -1, some j = last failed block j)
-- and failure-cutoff time tStar = 0 (if J = -1) or 2^(j+1) (if J = j)

def smOvoEventuallyGood {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) : Prop :=
  ∃ N : ℕ, ∀ j ≥ N, ω ∈ smOvoGoodBlock M hA K Rstar j

noncomputable def smOvoLastFail {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) : ℤ :=
  letI := Classical.propDecidable
  if h : smOvoEventuallyGood M hA K Rstar ω then
    let N := Nat.find h
    if N = 0 then -1 else ((N - 1 : ℕ) : ℤ)
  else -1

noncomputable def smOvoTStar {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) : ℕ :=
  let J := smOvoLastFail M hA K Rstar ω
  if 0 ≤ J then 2 ^ (J.toNat + 1) else 0

-- Lemma 3.3 Part 2: Borel-Cantelli gives eventual goodness a.s. and P(J = j) <= (S A K 2^j)^{-3}

theorem lemma33_borel_cantelli {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar) :
    (∀ᵐ ω ∂M.stackMeasure, smOvoEventuallyGood M hA K Rstar ω) ∧
    (∀ ω, smOvoEventuallyGood M hA K Rstar ω →
      ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j) ∧
    (∀ j : ℕ, MeasurableSet {ω | smOvoEventuallyGood M hA K Rstar ω ∧ smOvoLastFail M hA K Rstar ω = (j : ℤ)}) ∧
    (∀ j : ℕ, M.stackMeasure {ω | smOvoEventuallyGood M hA K Rstar ω ∧ smOvoLastFail M hA K Rstar ω = (j : ℤ)} ≤
      ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3)) := by
  have hprob := fun j => lemma33_goodBlock_prob M hS hA hreach hopt hK hR hRstar j
  have hgeom_sum : ∀ N : ℕ,
      ∑' k : ℕ, ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ (N + k)) ^ 3) ≤
        ENNReal.ofReal ((8 / 7 : ℝ) * (1 / 8 : ℝ) ^ N) := by
    intro N
    have hSAK1 : (1 : ℝ) ≤ ((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) := by
        have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
        have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
        have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
        nlinarith
      exact one_le_pow₀ h1
    have hterm : ∀ k : ℕ,
        1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ (N + k)) ^ 3 ≤
          (1 / 8 : ℝ) ^ N * (1 / 8 : ℝ) ^ k := by
      intro k
      have heq : ((2 : ℝ) ^ (N + k)) ^ 3 = (8 : ℝ) ^ N * (8 : ℝ) ^ k := by
        rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm N 3, mul_comm k 3, pow_mul, pow_mul]
        norm_num
      have h8 : (1 / 8 : ℝ) ^ N * (1 / 8 : ℝ) ^ k = 1 / ((8 : ℝ) ^ N * (8 : ℝ) ^ k) := by
        rw [one_div_pow, one_div_pow, one_div_mul_one_div]
      rw [mul_pow, heq, h8]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact le_mul_of_one_le_left (by positivity) hSAK1
    have htsum_geom : ∑' k : ℕ, ((1 / 8 : ℝ) ^ N * (1 / 8 : ℝ) ^ k) = (8 / 7 : ℝ) * (1 / 8 : ℝ) ^ N := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hsum_k : Summable (fun k : ℕ => (1 / 8 : ℝ) ^ N * (1 / 8 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_orig : Summable (fun k : ℕ => 1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ (N + k)) ^ 3) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hterm hsum_k
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_orig]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← htsum_geom]; exact hsum_orig.tsum_le_tsum hterm hsum_k)
  -- Borel-Cantelli: measure of complement of smOvoEventuallyGood is 0
  have hae : ∀ᵐ ω ∂M.stackMeasure, smOvoEventuallyGood M hA K Rstar ω := by
    rw [ae_iff]
    have hcompl : {ω | ¬ smOvoEventuallyGood M hA K Rstar ω} =
        ⋂ N : ℕ, ⋃ k : ℕ, (smOvoGoodBlock M hA K Rstar (N + k))ᶜ := by
      ext ω; simp only [smOvoEventuallyGood, Set.mem_setOf_eq, not_exists, not_forall,
        Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff]
      constructor
      · intro h N; obtain ⟨j, hjN, hj⟩ := h N; exact ⟨j - N, by rwa [Nat.add_sub_of_le hjN]⟩
      · intro h N; obtain ⟨k, hk⟩ := h N; exact ⟨N + k, Nat.le_add_right N k, hk⟩
    rw [hcompl]
    have hle_N : ∀ N : ℕ,
        M.stackMeasure (⋂ N' : ℕ, ⋃ k : ℕ, (smOvoGoodBlock M hA K Rstar (N' + k))ᶜ) ≤
          ENNReal.ofReal ((8 / 7 : ℝ) * (1 / 8 : ℝ) ^ N) := fun N =>
      calc M.stackMeasure (⋂ N' : ℕ, ⋃ k : ℕ, (smOvoGoodBlock M hA K Rstar (N' + k))ᶜ)
          ≤ M.stackMeasure (⋃ k : ℕ, (smOvoGoodBlock M hA K Rstar (N + k))ᶜ) :=
            measure_mono (Set.iInter_subset _ N)
        _ ≤ ∑' k : ℕ, M.stackMeasure (smOvoGoodBlock M hA K Rstar (N + k))ᶜ := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ (N + k)) ^ 3) :=
            ENNReal.tsum_le_tsum fun k => hprob (N + k)
        _ ≤ ENNReal.ofReal ((8 / 7 : ℝ) * (1 / 8 : ℝ) ^ N) := hgeom_sum N
    have htend : Tendsto (fun N : ℕ => ENNReal.ofReal ((8 / 7 : ℝ) * (1 / 8 : ℝ) ^ N)) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num : (1 / 8 : ℝ) < 1)).const_mul (8 / 7 : ℝ)
    exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle_N)) (zero_le _)
  -- Property of J: every j > J is good, and if J = j >= 0 then j failed!
  have hgood_gt : ∀ ω, smOvoEventuallyGood M hA K Rstar ω →
      ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j := by
    intro ω hev j hj
    classical
    unfold smOvoLastFail at hj
    dsimp only at hj
    rw [dif_pos hev] at hj
    have hspec := Nat.find_spec hev
    split_ifs at hj with h0
    · exact hspec j (by omega)
    · exact hspec j (by omega)
  have hchar_eq : ∀ j : ℕ,
      {ω | smOvoEventuallyGood M hA K Rstar ω ∧ smOvoLastFail M hA K Rstar ω = (j : ℤ)} =
        (smOvoGoodBlock M hA K Rstar j)ᶜ ∩ ⋂ k : ℕ, smOvoGoodBlock M hA K Rstar (j + 1 + k) := by
    intro j
    classical
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hev, heq⟩
      unfold smOvoLastFail at heq
      dsimp only at heq
      rw [dif_pos hev] at heq
      have hspec := Nat.find_spec hev
      by_cases h0 : Nat.find hev = 0
      · rw [if_pos h0] at heq; omega
      · rw [if_neg h0] at heq
        have hfind : Nat.find hev = j + 1 := by
          have : Nat.find hev - 1 = j := Int.ofNat.inj heq
          omega
        have hmin := Nat.find_min hev (show j < Nat.find hev by omega)
        push_neg at hmin
        obtain ⟨j', hj'ge, hj'bad⟩ := hmin
        have hj'_eq : j' = j := by
          by_contra hne
          have hge : Nat.find hev ≤ j' := by omega
          exact hj'bad (hspec j' hge)
        rw [hj'_eq] at hj'bad
        exact ⟨hj'bad, fun k => hspec (j + 1 + k) (by omega)⟩
    · rintro ⟨hbad, hgood⟩
      have hev : smOvoEventuallyGood M hA K Rstar ω :=
        ⟨j + 1, fun m hm => by
          have : m = j + 1 + (m - (j + 1)) := by omega
          rw [this]; exact hgood _⟩
      refine ⟨hev, ?_⟩
      unfold smOvoLastFail
      rw [dif_pos hev]
      have hle : Nat.find hev ≤ j + 1 := Nat.find_min' hev fun m hm => by
        have : m = j + 1 + (m - (j + 1)) := by omega
        rw [this]; exact hgood _
      have hgt : j < Nat.find hev := by
        by_contra hle'
        push_neg at hle'
        exact hbad (Nat.find_spec hev j hle')
      have hfind : Nat.find hev = j + 1 := by omega
      rw [if_neg (by omega), hfind]; simp
  refine ⟨hae, hgood_gt, fun j => ?_, fun j => ?_⟩
  · rw [hchar_eq j]
    exact (measurableSet_smOvoGoodBlock M hA K Rstar j).compl.inter
      (MeasurableSet.iInter fun k => measurableSet_smOvoGoodBlock M hA K Rstar (j + 1 + k))
  · rw [hchar_eq j]
    exact le_trans (measure_mono Set.inter_subset_left) (hprob j)

-- Section 20: Lemma 3.4 (Feasibility & Optimism), Lemma 3.5 (Harmonic & Switch Bounds), and Universal Telescoping

-- Post-tStar interval start properties
lemma smOvo_post_block_good {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    {ω : StackEnv S A} (_hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    {u : ℕ} (hu : smOvoTStar M hA K Rstar ω ≤ u) :
    smOvoTStar M hA K Rstar ω ≤ smOvoStart hA M.s₀ M.r K Rstar ω u ∧
    ω ∈ smOvoGoodBlock M hA K Rstar (smOvoBlockIdx (smOvoStart hA M.s₀ M.r K Rstar ω u)) := by
  have hge_tStar : smOvoTStar M hA K Rstar ω ≤ smOvoStart hA M.s₀ M.r K Rstar ω u := by
    unfold smOvoTStar at hu ⊢
    dsimp only at hu ⊢
    split_ifs at hu ⊢ with hJ
    · have hpow := smOvoStart_pow_two hA M.s₀ M.r K Rstar ω ((smOvoLastFail M hA K Rstar ω).toNat + 1)
      rw [← hpow]
      exact smOvoStart_mono hA M.s₀ M.r K Rstar ω hu
    · exact Nat.zero_le _
  refine ⟨hge_tStar, hgood_gt _ ?_⟩
  unfold smOvoTStar at hge_tStar
  dsimp only at hge_tStar
  split_ifs at hge_tStar with hJ
  · have hblk : (smOvoLastFail M hA K Rstar ω).toNat + 1 ≤
        smOvoBlockIdx (smOvoStart hA M.s₀ M.r K Rstar ω u) :=
      blockIdx_ge_of_pow_le hge_tStar
    omega
  · omega

-- Lemma 3.4: True optimal triple (π_star, V_star, Sig_star) is feasible on every post-tStar step,
-- hence the selected triple is feasible and optimistic: Vstar s₀ <= Vtil s₀!

theorem lemma34_feasibility_optimism {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {u : ℕ}
    (hgood : ω ∈ smOvoGoodBlock M hA K Rstar (smOvoBlockIdx (smOvoStart hA M.s₀ M.r K Rstar ω u))) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let h := stackHist M.s₀ alg ω u
    let u₀ := smOvoStart hA M.s₀ M.r K Rstar ω u
    let h₀ := histPrefix h u₀ (smOvoIntervalStart_le u h)
    let N₀ : Fin S → Fin A → ℕ := fun s a => histVisitCount h₀ s a
    let Phat₀ : Fin S → Fin A → AugState S → ℝ := fun s a => histEmpDist h₀ s a
    let ι₀ := iotaFn S A K (smOvoBlockIdx u₀)
    let sel := smOvoTripleOfHist hA M.s₀ M.r K Rstar h
    smOvoFeasible M.r Rstar ι₀ N₀ Phat₀ sel.1 sel.2.1 sel.2.2 ∧
    M.Vstar M.s₀ ≤ sel.2.1 M.s₀ := by
  intro alg h u₀ h₀ N₀ Phat₀ ι₀ sel
  have hι1 : 1 ≤ ι₀ := by linarith [iotaFn_ge_ten hS hA hK (smOvoBlockIdx u₀)]
  have hR_nn : 0 ≤ Rstar := by linarith
  -- Connect h₀ to stackHist at u₀
  have hh₀_eq : h₀ = stackHist M.s₀ alg ω u₀ := by
    funext i; exact stackHist_prefix M.s₀ alg ω (smOvoStart_le hA M.s₀ M.r K Rstar ω u) i
  have hPhat_eq : ∀ s a, Phat₀ s a = empDist (N₀ s a) (stackSlice s a ω) := fun s a => by
    dsimp only [Phat₀, N₀]; rw [hh₀_eq]; exact histEmpDist_eq_empDist_stack M.s₀ alg ω s a u₀
  have hN_le : ∀ s a, N₀ s a ≤ 2 ^ (smOvoBlockIdx u₀ + 1) := fun s a => by
    exact le_trans (histVisitCount_le h₀ s a) (Nat.le_of_lt (lt_two_pow_blockIdx_succ u₀))
  -- Define Sig_star = W^{π_star} - V_star^2 from Proposition 1.1
  have hbell := M.prop11_bellman_stationary hreach hA π_star
  let V : Fin S → ℝ := fun s => epValue M π_star.toDet s
  let W : Fin S → ℝ := fun s => epSecondMoment M π_star.toDet s
  let Sig : Fin S → ℝ := fun s => W s - (V s) ^ 2
  have hV_eq : (fun s : Fin S => epValue M π_star.toDet s) = M.Vstar := funext hopt
  have hW_le : ∀ s : Fin S, W s ≤ Rstar ^ 2 := fun s => by
    have hsqrt : Real.sqrt (W s) ≤ Rstar :=
      le_trans (Finset.le_sup' (fun s' => Real.sqrt (epSecondMoment M π_star.toDet s')) (Finset.mem_univ s)) hRstar
    have hW_nn : 0 ≤ W s := le_trans (sq_nonneg (V s)) (M.epValue_sq_le_epSecondMoment hreach hA π_star.toDet s)
    calc W s = (Real.sqrt (W s)) ^ 2 := (Real.sq_sqrt hW_nn).symm
      _ ≤ Rstar ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hV_abs : ∀ y : AugState S, |AugState.extZero M.Vstar y| ≤ Rstar := fun y => by
    cases y with
    | goal => simp [AugState.extZero]; exact hR_nn
    | state s => exact le_trans (M.Rstar_ge_abs_Vstar hreach hA hopt s) hRstar
  have hSig_abs : ∀ y : AugState S, |AugState.extZero Sig y| ≤ Rstar ^ 2 := fun y => by
    cases y with
    | goal => simp [AugState.extZero]; exact sq_nonneg Rstar
    | state s =>
      rw [AugState.extZero, abs_of_nonneg (hbell.1 s)]
      have : Sig s ≤ W s := by dsimp only [Sig]; linarith [sq_nonneg (V s)]
      exact le_trans this (hW_le s)
  -- Verify (π_star, M.Vstar, Sig) lies in smOvoFeasible!
  have hfeas_star : smOvoFeasible M.r Rstar ι₀ N₀ Phat₀ π_star M.Vstar Sig := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s
      have habs := abs_le.mp (hV_abs (.state s))
      have hS0 := hbell.1 s
      have hS_le : Sig s ≤ Rstar ^ 2 := by
        have : Sig s ≤ W s := by dsimp only [Sig]; linarith [sq_nonneg (V s)]
        exact le_trans this (hW_le s)
      exact ⟨habs.1, habs.2, hS0, hS_le⟩
    · intro s
      have heq : (M.Vstar s) ^ 2 + Sig s = W s := by
        rw [← hopt s]; dsimp only [Sig, V]; ring
      rw [heq]; exact hW_le s
    · intro s
      dsimp only
      let a := π_star s
      have hVbell := hbell.2.1 s
      rw [hV_eq] at hVbell
      have hdiff : M.Vstar s - M.r s a - dot (Phat₀ s a) (AugState.extZero M.Vstar) =
          -(dot (Phat₀ s a) (AugState.extZero M.Vstar) - dot (M.P s a) (AugState.extZero M.Vstar)) := by
        linarith
      rw [hdiff, abs_neg]
      have hE23 : N₀ s a = 0 ∨
          (EventE2 (M.P s a) (Phat₀ s a) (N₀ s a) ι₀ Rstar (AugState.extZero M.Vstar) ∧
           EventE3 (M.P s a) (Phat₀ s a) (N₀ s a) ι₀ Rstar (AugState.extZero M.Vstar)) := by
        by_cases h0 : N₀ s a = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          rw [hPhat_eq s a]
          exact hgood.2.1 s a (N₀ s a) (Nat.pos_of_ne_zero h0) (hN_le s a)
      exact (lemma31_part3_det (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι1 hR_nn _ hV_abs hE23).2
    · intro s
      dsimp only
      let a := π_star s
      let nbar : ℝ := ((max (N₀ s a) 1 : ℕ) : ℝ)
      let Splus : ℝ := (S : ℝ) + 1
      have hSbell : Sig s = varDist (M.P s a) (AugState.extZero M.Vstar) + dot (M.P s a) (AugState.extZero Sig) := by
        have h := hbell.2.2.2 s
        simpa [Sig, W, V, a, hV_eq] using h
      have hE1 : N₀ s a = 0 ∨ ∀ s' : AugState S, EventE1 (M.P s a) (Phat₀ s a) (N₀ s a) ι₀ s' := by
        by_cases h0 : N₀ s a = 0
        · exact Or.inl h0
        · refine Or.inr fun s' => ?_
          rw [hPhat_eq s a]
          exact hgood.1 s a s' (N₀ s a) (Nat.pos_of_ne_zero h0) (hN_le s a)
      have hV_c := lemma31_part2_var_dot (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι1 hR_nn hE1 _ hV_abs
      have hSig_c := lemma31_part2_var_dot (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι1 (sq_nonneg Rstar) hE1 _ hSig_abs
      dsimp only at hV_c hSig_c
      have hS_decomp : Sig s - dot (Phat₀ s a) (AugState.extZero Sig) =
          varDist (M.P s a) (AugState.extZero M.Vstar) -
            (dot (Phat₀ s a) (AugState.extZero Sig) - dot (M.P s a) (AugState.extZero Sig)) := by
        linarith
      have hSig_dot := abs_le.mp hSig_c.2.2.2
      rw [hS_decomp]
      constructor
      · have hvar_lo : (1 / 2) * varDist (Phat₀ s a) (AugState.extZero M.Vstar) -
            2 * Splus * Rstar ^ 2 * ι₀ / nbar ≤ varDist (M.P s a) (AugState.extZero M.Vstar) := by
          have h4 : (1 / 2) * (4 * Splus * Rstar ^ 2 * ι₀ / nbar) = 2 * Splus * Rstar ^ 2 * ι₀ / nbar := by ring
          have := hV_c.2.1; linarith
        have h8 : 2 * Splus * Rstar ^ 2 * ι₀ / nbar + 6 * Splus * Rstar ^ 2 * ι₀ / nbar =
            8 * Splus * Rstar ^ 2 * ι₀ / nbar := by ring
        have hSsq : (Rstar ^ 2) * ι₀ = Rstar ^ 2 * ι₀ := rfl
        linarith [hSig_dot.2]
      · have hvar_hi := hV_c.1
        have h18 : 12 * Splus * Rstar ^ 2 * ι₀ / nbar + 6 * Splus * Rstar ^ 2 * ι₀ / nbar =
            18 * Splus * Rstar ^ 2 * ι₀ / nbar := by ring
        linarith [hSig_dot.1]
  have hsel := smOvoSelect_spec hA M.s₀ M.r Rstar ι₀ N₀ Phat₀ ⟨π_star, M.Vstar, Sig, hfeas_star⟩
  exact ⟨hsel.1, hsel.2 π_star M.Vstar Sig hfeas_star⟩

-- Lemma 3.5: Deterministic Harmonic Sum L and Switch Count M_sw Bounds

def smOvoIsSwitch {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A) (u : ℕ) : Prop :=
  stackNext s₀ (smOvoDetLearner hA s₀ r K Rstar) ω u ≠ .goal ∧
  smOvoStart hA s₀ r K Rstar ω (u + 1) = u + 1

noncomputable instance decidableSmOvoIsSwitch {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A) (u : ℕ) :
    Decidable (smOvoIsSwitch hA s₀ r K Rstar ω u) := by
  unfold smOvoIsSwitch; infer_instance

noncomputable def smOvoSwitchCount {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A) (tStar T : ℕ) : ℕ :=
  ((Finset.Ico tStar T).filter (smOvoIsSwitch hA s₀ r K Rstar ω)).card

noncomputable def smOvoHarmonic {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A) (tStar T : ℕ) (ι : ℝ) : ℝ :=
  let alg := smOvoDetLearner hA s₀ r K Rstar
  ∑ u ∈ Finset.Ico tStar T,
    ι / ((max (histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u))
      (stackState s₀ alg ω u) (stackAction s₀ alg ω u)) 1 : ℕ) : ℝ)

lemma harmonic_sum_le_one_add_log (N : ℕ) (T : ℕ) (hNT : N ≤ T) (hT : 1 ≤ T) :
    ∑ c ∈ Finset.range N, (1 : ℝ) / ((c : ℝ) + 1) ≤ 1 + Real.log (T : ℝ) := by
  have h1 : ∀ n : ℕ, 1 ≤ n → ∑ c ∈ Finset.range n, (1 : ℝ) / ((c : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rw [Finset.sum_range_succ]
        have hstep : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hsub : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = -Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
            rw [← Real.log_inv, inv_div, Real.log_div (by positivity) hn_pos.ne']
          rw [hsub]
          have hlog_le := Real.log_le_sub_one_of_pos (div_pos hn_pos (by positivity : 0 < (n : ℝ) + 1))
          have hcalc : -((n : ℝ) / ((n : ℝ) + 1) - 1) = 1 / ((n : ℝ) + 1) := by
            field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
          linarith
        have hih := ih hn1
        push_cast; linarith
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Finset.range_zero, Finset.sum_empty]
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith [Real.log_nonneg hT1]
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hlog_mono : Real.log (N : ℝ) ≤ Real.log (T : ℝ) :=
      Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast hNT)
    linarith [h1 N hN1]

theorem lemma35_harmonic_and_switches {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A) {tStar T : ℕ} (hT : 1 ≤ T) {ι : ℝ} (hι : 0 ≤ ι) :
    smOvoHarmonic hA s₀ r K Rstar ω tStar T ι ≤ 2 * (S : ℝ) * (A : ℝ) * ι * (1 + Real.log (T : ℝ)) ∧
    (smOvoSwitchCount hA s₀ r K Rstar ω tStar T : ℝ) ≤
      ((S : ℝ) * (A : ℝ) + 1) * (1 + Real.log (T : ℝ) / Real.log 2) := by
  let alg := smOvoDetLearner hA s₀ r K Rstar
  -- Part 1: Harmonic sum bound
  have hL : smOvoHarmonic hA s₀ r K Rstar ω tStar T ι ≤
      2 * (S : ℝ) * (A : ℝ) * ι * (1 + Real.log (T : ℝ)) := by
    unfold smOvoHarmonic
    have hle_full : ∑ u ∈ Finset.Ico tStar T,
          ι / ((max (histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u))
            (stackState s₀ alg ω u) (stackAction s₀ alg ω u)) 1 : ℕ) : ℝ) ≤
        ∑ u ∈ Finset.range T,
          ι / ((max (histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u))
            (stackState s₀ alg ω u) (stackAction s₀ alg ω u)) 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2)
        (fun _ _ _ => by positivity)
    -- At step u, the c-th visit (c = 1 + prior count at u) satisfies c <= 2 * Nbar_m(s_u, a_u)
    have hstep_le : ∀ u ∈ Finset.range T,
        ι / ((max (histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u))
          (stackState s₀ alg ω u) (stackAction s₀ alg ω u)) 1 : ℕ) : ℝ) ≤
        2 * ι / (((histVisitCount (stackHist s₀ alg ω u)
          (stackState s₀ alg ω u) (stackAction s₀ alg ω u) : ℕ) : ℝ) + 1) := by
      intro u _
      let s := stackState s₀ alg ω u
      let a := stackAction s₀ alg ω u
      let u₀ := smOvoStart hA s₀ r K Rstar ω u
      have hw : histVisitCount (stackHist s₀ alg ω u) s a - histVisitCount (stackHist s₀ alg ω u₀) s a <
          max (histVisitCount (stackHist s₀ alg ω u₀) s a) 1 :=
        smOvo_within_count_le hA s₀ r K Rstar ω s a u
      have hmono := stackVisitCount_mono s₀ alg ω s a (smOvoStart_le hA s₀ r K Rstar ω u)
      have hnat : histVisitCount (stackHist s₀ alg ω u) s a + 1 ≤
          2 * max (histVisitCount (stackHist s₀ alg ω u₀) s a) 1 := by omega
      have hR : ((histVisitCount (stackHist s₀ alg ω u) s a : ℕ) : ℝ) + 1 ≤
          2 * ((max (histVisitCount (stackHist s₀ alg ω u₀) s a) 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hpos1 : (0 : ℝ) < ((max (histVisitCount (stackHist s₀ alg ω u₀) s a) 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < max (histVisitCount (stackHist s₀ alg ω u₀) s a) 1 by omega)
      have hpos2 : (0 : ℝ) < ((histVisitCount (stackHist s₀ alg ω u) s a : ℕ) : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hpos1 hpos2]
      nlinarith
    -- Partition range T by (stackState u, stackAction u)
    have hpart : ∑ u ∈ Finset.range T,
          2 * ι / (((histVisitCount (stackHist s₀ alg ω u)
            (stackState s₀ alg ω u) (stackAction s₀ alg ω u) : ℕ) : ℝ) + 1) =
        ∑ p : Fin S × Fin A,
          ∑ u ∈ (Finset.range T).filter (fun u => (stackState s₀ alg ω u, stackAction s₀ alg ω u) = p),
            2 * ι / (((histVisitCount (stackHist s₀ alg ω u) p.1 p.2 : ℕ) : ℝ) + 1) := by
      rw [← Finset.sum_fiberwise (Finset.range T) (fun u => (stackState s₀ alg ω u, stackAction s₀ alg ω u))]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u hu => ?_
      have hp := (Finset.mem_filter.mp hu).2
      have hs : stackState s₀ alg ω u = p.1 := congrArg Prod.fst hp
      have ha : stackAction s₀ alg ω u = p.2 := congrArg Prod.snd hp
      rw [hs, ha]
    have hpair_le : ∀ p : Fin S × Fin A,
        ∑ u ∈ (Finset.range T).filter (fun u => (stackState s₀ alg ω u, stackAction s₀ alg ω u) = p),
          2 * ι / (((histVisitCount (stackHist s₀ alg ω u) p.1 p.2 : ℕ) : ℝ) + 1) ≤
        2 * ι * (1 + Real.log (T : ℝ)) := by
      intro p
      let Np := histVisitCount (stackHist s₀ alg ω T) p.1 p.2
      have hbij : ∑ u ∈ (Finset.range T).filter (fun u => (stackState s₀ alg ω u, stackAction s₀ alg ω u) = p),
            2 * ι / (((histVisitCount (stackHist s₀ alg ω u) p.1 p.2 : ℕ) : ℝ) + 1) ≤
          ∑ c ∈ Finset.range Np, 2 * ι / ((c : ℝ) + 1) := by
        -- Map each visit u to its visit index c = histVisitCount (stackHist u) p.1 p.2 ∈ range Np (injective!)
        have hmaps : ∀ u ∈ (Finset.range T).filter (fun u => (stackState s₀ alg ω u, stackAction s₀ alg ω u) = p),
            histVisitCount (stackHist s₀ alg ω u) p.1 p.2 ∈ Finset.range Np := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huT, hp⟩
          rw [Finset.mem_range]
          have h1 : histVisitCount (stackHist s₀ alg ω (u + 1)) p.1 p.2 =
              histVisitCount (stackHist s₀ alg ω u) p.1 p.2 + 1 := by
            rw [stackHist_succ, histVisitCount_snoc, if_pos ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩]
          have h2 := stackVisitCount_mono s₀ alg ω p.1 p.2 (show u + 1 ≤ T by have := Finset.mem_range.mp huT; omega)
          dsimp only [Np]; omega
        have hinj : Set.InjOn (fun u => histVisitCount (stackHist s₀ alg ω u) p.1 p.2)
            ↑((Finset.range T).filter (fun u => (stackState s₀ alg ω u, stackAction s₀ alg ω u) = p)) := by
          intro u₁ h1 u₂ h2 heq
          dsimp only at heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
            have hstep1 : histVisitCount (stackHist s₀ alg ω (u₁ + 1)) p.1 p.2 =
                histVisitCount (stackHist s₀ alg ω u₁) p.1 p.2 + 1 := by
              rw [stackHist_succ, histVisitCount_snoc, if_pos ⟨congrArg Prod.fst hp1, congrArg Prod.snd hp1⟩]
            have hmon := stackVisitCount_mono s₀ alg ω p.1 p.2 (show u₁ + 1 ≤ u₂ by omega)
            omega
          · have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
            have hstep2 : histVisitCount (stackHist s₀ alg ω (u₂ + 1)) p.1 p.2 =
                histVisitCount (stackHist s₀ alg ω u₂) p.1 p.2 + 1 := by
              rw [stackHist_succ, histVisitCount_snoc, if_pos ⟨congrArg Prod.fst hp2, congrArg Prod.snd hp2⟩]
            have hmon := stackVisitCount_mono s₀ alg ω p.1 p.2 (show u₂ + 1 ≤ u₁ by omega)
            omega
        rw [← Finset.sum_image (f := fun c : ℕ => 2 * ι / ((c : ℝ) + 1)) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
      have hNleT : Np ≤ T := histVisitCount_le _ _ _
      calc ∑ u ∈ (Finset.range T).filter _, _
          ≤ ∑ c ∈ Finset.range Np, 2 * ι / ((c : ℝ) + 1) := hbij
        _ = (2 * ι) * ∑ c ∈ Finset.range Np, (1 : ℝ) / ((c : ℝ) + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (2 * ι) * (1 + Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log Np T hNleT hT) (by positivity)
    calc smOvoHarmonic hA s₀ r K Rstar ω tStar T ι
        ≤ ∑ u ∈ Finset.range T, _ := hle_full
      _ ≤ ∑ u ∈ Finset.range T,
            2 * ι / (((histVisitCount (stackHist s₀ alg ω u)
              (stackState s₀ alg ω u) (stackAction s₀ alg ω u) : ℕ) : ℝ) + 1) :=
          Finset.sum_le_sum hstep_le
      _ = ∑ p : Fin S × Fin A, _ := hpart
      _ ≤ ∑ _p : Fin S × Fin A, (2 * ι * (1 + Real.log (T : ℝ))) :=
          Finset.sum_le_sum fun p _ => hpair_le p
      _ = 2 * (S : ℝ) * (A : ℝ) * ι * (1 + Real.log (T : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  -- Part 2: Switch count bound
  have hMsw : (smOvoSwitchCount hA s₀ r K Rstar ω tStar T : ℝ) ≤
      ((S : ℝ) * (A : ℝ) + 1) * (1 + Real.log (T : ℝ) / Real.log 2) := by
    -- Every switch in Ico tStar T lies in range T and triggers either step doubling or count doubling for some (s, a)
    let Sstep := (Finset.range T).filter isStepDoubling
    let Scnt : (Fin S × Fin A) → Finset ℕ := fun p =>
      (Finset.range T).filter fun u =>
        (stackState s₀ alg ω u, stackAction s₀ alg ω u) = p ∧
        1 + (histVisitCount (stackHist s₀ alg ω u) p.1 p.2 -
          histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u)) p.1 p.2) =
          max (histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u)) p.1 p.2) 1
    have hsub_sw : (Finset.Ico tStar T).filter (smOvoIsSwitch hA s₀ r K Rstar ω) ⊆
        Sstep ∪ Finset.univ.biUnion Scnt := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huIco, hne_goal, hstart1⟩
      have huT : u < T := (Finset.mem_Ico.mp huIco).2
      rw [smOvoStart_succ] at hstart1
      by_cases hcond : stackNext s₀ alg ω u = .goal ∨
          1 + (histVisitCount (stackHist s₀ alg ω u) (stackState s₀ alg ω u) (stackAction s₀ alg ω u) -
            histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u))
              (stackState s₀ alg ω u) (stackAction s₀ alg ω u)) =
            max (histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u))
              (stackState s₀ alg ω u) (stackAction s₀ alg ω u)) 1 ∨
          isStepDoubling u
      · rcases hcond with hgl | hcd | hsd
        · exact (hne_goal hgl).elim
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(stackState s₀ alg ω u, stackAction s₀ alg ω u), Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huT, rfl, hcd⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huT, hsd⟩)
      · rw [if_neg hcond] at hstart1
        have := smOvoStart_le hA s₀ r K Rstar ω u; omega
    -- Bound |Sstep| <= Nat.log 2 T + 1
    have hcard_step : Sstep.card ≤ Nat.log 2 T + 1 := by
      have hsub : Sstep.image (fun u => Nat.log 2 (u + 1)) ⊆ Finset.range (Nat.log 2 T + 1) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)))
      have hinj : Set.InjOn (fun u => Nat.log 2 (u + 1)) ↑Sstep := by
        intro u₁ h1 u₂ h2 heq
        have hs1 : u₁ + 1 = 2 ^ Nat.log 2 (u₁ + 1) := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hs2 : u₂ + 1 = 2 ^ Nat.log 2 (u₂ + 1) := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        dsimp only at heq
        rw [heq] at hs1
        omega
      calc Sstep.card = (Sstep.image (fun u => Nat.log 2 (u + 1))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Nat.log 2 T + 1)).card := Finset.card_le_card hsub
        _ = Nat.log 2 T + 1 := Finset.card_range _
    -- Bound |Scnt p| <= Nat.log 2 T + 1 by tracking visits at smOvoStart u
    have hcard_cnt : ∀ p : Fin S × Fin A, (Scnt p).card ≤ Nat.log 2 T + 1 := by
      intro p
      have hind : ∀ u : ℕ,
          let k := ((Scnt p).filter (· < u)).card
          k = 0 ∨ 2 ^ (k - 1) ≤ histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u)) p.1 p.2 := by
        intro u
        induction u with
        | zero => left; simp
        | succ u ih =>
          dsimp only at ih ⊢
          have hfilt : (Scnt p).filter (· < u + 1) =
              if u ∈ Scnt p then insert u ((Scnt p).filter (· < u)) else (Scnt p).filter (· < u) := by
            ext x
            split_ifs with hu
            · simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hx, hlt⟩
                by_cases hxu : x = u
                · exact Or.inl hxu
                · exact Or.inr ⟨hx, by omega⟩
              · rintro (hxu | ⟨hx, hlt⟩)
                · subst hxu; exact ⟨hu, Nat.lt_succ_self _⟩
                · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
            · simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hx, hlt⟩
                have hne : x ≠ u := fun heq => hu (heq ▸ hx)
                exact ⟨hx, by omega⟩
              · rintro ⟨hx, hlt⟩; exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
          rw [hfilt]
          split_ifs with hu
          · have hnot : u ∉ (Scnt p).filter (· < u) := by simp
            rw [Finset.card_insert_of_notMem hnot]
            right
            rcases Finset.mem_filter.mp hu with ⟨_, hp_eq, hcd⟩
            have hs_eq : stackState s₀ alg ω u = p.1 := congrArg Prod.fst hp_eq
            have ha_eq : stackAction s₀ alg ω u = p.2 := congrArg Prod.snd hp_eq
            have hstart1 : smOvoStart hA s₀ r K Rstar ω (u + 1) = u + 1 := by
              rw [smOvoStart_succ, if_pos (Or.inr (Or.inl (by rw [hs_eq, ha_eq]; exact hcd)))]
            have hcnt1 : histVisitCount (stackHist s₀ alg ω (u + 1)) p.1 p.2 =
                histVisitCount (stackHist s₀ alg ω u) p.1 p.2 + 1 := by
              rw [stackHist_succ, histVisitCount_snoc, if_pos ⟨hs_eq, ha_eq⟩]
            have hmono := stackVisitCount_mono s₀ alg ω p.1 p.2 (smOvoStart_le hA s₀ r K Rstar ω u)
            rw [hstart1, hcnt1]
            rcases ih with hk0 | hkpow
            · rw [hk0]; simp
            · by_cases h0 : ((Scnt p).filter (· < u)).card = 0
              · rw [h0]; simp
              · rw [show ((Scnt p).filter (· < u)).card + 1 - 1 = (((Scnt p).filter (· < u)).card - 1) + 1 by omega,
                  pow_succ]
                omega
          · rcases ih with hk0 | hkpow
            · exact Or.inl hk0
            · right
              exact le_trans hkpow (stackVisitCount_mono s₀ alg ω p.1 p.2
                (smOvoStart_mono hA s₀ r K Rstar ω (Nat.le_succ u)))
      have hfiltT : (Scnt p).filter (· < T) = Scnt p := by
        ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hu; exact Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hT_ind := hind T
      dsimp only at hT_ind
      rw [hfiltT] at hT_ind
      rcases hT_ind with h0 | hpow
      · omega
      · have hleT : 2 ^ ((Scnt p).card - 1) ≤ T :=
          le_trans hpow (le_trans (stackVisitCount_mono s₀ alg ω p.1 p.2 (smOvoStart_le hA s₀ r K Rstar ω T))
            (histVisitCount_le _ _ _))
        have hlog := Nat.le_log_of_pow_le (by norm_num) hleT
        omega
    have hcard_nat : smOvoSwitchCount hA s₀ r K Rstar ω tStar T ≤ (S * A + 1) * (Nat.log 2 T + 1) := by
      unfold smOvoSwitchCount
      calc ((Finset.Ico tStar T).filter (smOvoIsSwitch hA s₀ r K Rstar ω)).card
          ≤ (Sstep ∪ Finset.univ.biUnion Scnt).card := Finset.card_le_card hsub_sw
        _ ≤ Sstep.card + (Finset.univ.biUnion Scnt).card := Finset.card_union_le _ _
        _ ≤ Sstep.card + ∑ p : Fin S × Fin A, (Scnt p).card := add_le_add_left Finset.card_biUnion_le _
        _ ≤ (Nat.log 2 T + 1) + ∑ _p : Fin S × Fin A, (Nat.log 2 T + 1) :=
            add_le_add hcard_step (Finset.sum_le_sum fun p _ => hcard_cnt p)
        _ = (S * A + 1) * (Nat.log 2 T + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
            ring
    have hlog2 : (Nat.log 2 T : ℝ) ≤ Real.log (T : ℝ) / Real.log 2 := by
      have hpow : ((2 ^ Nat.log 2 T : ℕ) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2_pos]
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 T) (by simpa using hpow)
      rwa [Real.log_pow] at h1
    have hcast : (smOvoSwitchCount hA s₀ r K Rstar ω tStar T : ℝ) ≤
        ((S : ℝ) * (A : ℝ) + 1) * ((Nat.log 2 T : ℝ) + 1) := by
      exact_mod_cast hcard_nat
    have hSA_nn : 0 ≤ (S : ℝ) * (A : ℝ) + 1 := by positivity
    nlinarith
  exact ⟨hL, hMsw⟩

-- Universal step-by-step telescoping lemma over post-tStar steps Ico tStar T
-- For ANY adapted function F u (depending only on smOvoStart u) with F u .goal = 0,
-- splitting into episode-ends (nx = .goal), switches (isSwitch u), and interior steps (F (u+1) = F u)!

lemma smOvo_telescoping {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A)
    (F : ℕ → AugState S → ℝ)
    (hF_goal : ∀ u, F u .goal = 0)
    (hF_const : ∀ u, smOvoStart hA s₀ r K Rstar ω (u + 1) = smOvoStart hA s₀ r K Rstar ω u →
      F (u + 1) = F u) :
    ∀ {tStar T : ℕ} (_hT : tStar < T),
      let alg := smOvoDetLearner hA s₀ r K Rstar
      stackNext s₀ alg ω (T - 1) = .goal →
      ∑ u ∈ Finset.Ico tStar T, (F u (.state (stackState s₀ alg ω u)) - F u (stackNext s₀ alg ω u)) =
        F tStar (.state (stackState s₀ alg ω tStar)) +
        (∑ u ∈ (Finset.Ico tStar (T - 1)).filter (fun u => stackNext s₀ alg ω u = .goal),
          F (u + 1) (.state s₀)) +
        (∑ u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA s₀ r K Rstar ω),
          (F (u + 1) (.state (stackState s₀ alg ω (u + 1))) - F u (.state (stackState s₀ alg ω (u + 1))))) := by
  -- Prove general identity without assuming last step is goal, then specialize!
  have hgen : ∀ (tStar m : ℕ),
      let alg := smOvoDetLearner hA s₀ r K Rstar
      ∑ u ∈ Finset.Ico tStar (tStar + m + 1),
          (F u (.state (stackState s₀ alg ω u)) - F u (stackNext s₀ alg ω u)) =
        F tStar (.state (stackState s₀ alg ω tStar)) -
        F (tStar + m) (stackNext s₀ alg ω (tStar + m)) +
        (∑ u ∈ (Finset.Ico tStar (tStar + m)).filter (fun u => stackNext s₀ alg ω u = .goal),
          F (u + 1) (.state s₀)) +
        (∑ u ∈ (Finset.Ico tStar (tStar + m)).filter (smOvoIsSwitch hA s₀ r K Rstar ω),
          (F (u + 1) (.state (stackState s₀ alg ω (u + 1))) - F u (.state (stackState s₀ alg ω (u + 1))))) := by
    intro tStar m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      dsimp only at ih ⊢
      set alg := smOvoDetLearner hA s₀ r K Rstar
      set v := tStar + m
      have hv_ge : tStar ≤ v := Nat.le_add_right tStar m
      rw [show tStar + (m + 1) + 1 = (v + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (show tStar ≤ v + 1 by omega), ih]
      have hIco : Finset.Ico tStar (v + 1) = insert v (Finset.Ico tStar v) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [show tStar + (m + 1) = v + 1 by omega, hIco, Finset.filter_insert, Finset.filter_insert]
      have hnot_g : v ∉ (Finset.Ico tStar v).filter (fun u => stackNext s₀ alg ω u = .goal) := by simp
      have hnot_s : v ∉ (Finset.Ico tStar v).filter (smOvoIsSwitch hA s₀ r K Rstar ω) := by simp
      cases hnx : stackNext s₀ alg ω v with
      | goal =>
        have hst1 : stackState s₀ alg ω (v + 1) = s₀ := by
          unfold stackState; rw [stackTrace_succ, hnx]
        have hnsw : ¬ smOvoIsSwitch hA s₀ r K Rstar ω v := fun h => h.1 hnx
        rw [if_pos rfl, if_neg hnsw, Finset.sum_insert hnot_g, hF_goal v, hst1]
        ring
      | state s' =>
        have hst1 : stackState s₀ alg ω (v + 1) = s' := by
          unfold stackState; rw [stackTrace_succ, hnx]
        have hng : stackNext s₀ alg ω v ≠ .goal := by rw [hnx]; simp
        rw [if_neg (by simp)]
        by_cases hsw : smOvoIsSwitch hA s₀ r K Rstar ω v
        · rw [if_pos hsw, Finset.sum_insert hnot_s, hst1]
          ring
        · rw [if_neg hsw]
          have hsame : smOvoStart hA s₀ r K Rstar ω (v + 1) = smOvoStart hA s₀ r K Rstar ω v := by
            have hsucc := smOvoStart_succ hA s₀ r K Rstar ω v
            by_cases hc : stackNext s₀ alg ω v = .goal ∨
                1 + (histVisitCount (stackHist s₀ alg ω v) (stackState s₀ alg ω v) (stackAction s₀ alg ω v) -
                  histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω v))
                    (stackState s₀ alg ω v) (stackAction s₀ alg ω v)) =
                  max (histVisitCount (stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω v))
                    (stackState s₀ alg ω v) (stackAction s₀ alg ω v)) 1 ∨
                isStepDoubling v
            · exact (hsw ⟨hng, by rw [hsucc, if_pos hc]⟩).elim
            · rw [hsucc, if_neg hc]
          have hFeq : F (v + 1) = F v := hF_const v hsame
          rw [hFeq, hst1]
          ring
  intro tStar T hT alg hlast
  have hTeq : T = tStar + (T - tStar - 1) + 1 := by omega
  have hTm1 : T - 1 = tStar + (T - tStar - 1) := by omega
  have h1 := hgen tStar (T - tStar - 1)
  dsimp only at h1
  rw [← hTeq, ← hTm1, hlast, hF_goal, sub_zero] at h1
  exact h1

-- Convenience lemma: smOvoTripleOfHist at step u depends ONLY on smOvoStart u!
lemma smOvoTripleOfHist_depends_on_start {S A : ℕ} (hA : 0 < A) (s₀ : Fin S)
    (r : Fin S → Fin A → ℝ) (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A) {u₁ u₂ : ℕ}
    (hsame : smOvoStart hA s₀ r K Rstar ω u₁ = smOvoStart hA s₀ r K Rstar ω u₂) :
    let alg := smOvoDetLearner hA s₀ r K Rstar
    smOvoTripleOfHist hA s₀ r K Rstar (stackHist s₀ alg ω u₁) =
      smOvoTripleOfHist hA s₀ r K Rstar (stackHist s₀ alg ω u₂) := by
  intro alg
  unfold smOvoTripleOfHist
  have h1 : histPrefix (stackHist s₀ alg ω u₁) (smOvoStart hA s₀ r K Rstar ω u₁)
      (smOvoStart_le hA s₀ r K Rstar ω u₁) =
      stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u₁) :=
    funext fun i => stackHist_prefix s₀ alg ω (smOvoStart_le hA s₀ r K Rstar ω u₁) i
  have h2 : histPrefix (stackHist s₀ alg ω u₂) (smOvoStart hA s₀ r K Rstar ω u₂)
      (smOvoStart_le hA s₀ r K Rstar ω u₂) =
      stackHist s₀ alg ω (smOvoStart hA s₀ r K Rstar ω u₂) :=
    funext fun i => stackHist_prefix s₀ alg ω (smOvoStart_le hA s₀ r K Rstar ω u₂) i
  change smOvoSelect hA s₀ r Rstar (iotaFn S A K (smOvoBlockIdx (smOvoStart hA s₀ r K Rstar ω u₁)))
      (fun s a => histVisitCount (histPrefix (stackHist s₀ alg ω u₁) (smOvoStart hA s₀ r K Rstar ω u₁) _) s a)
      (fun s a => histEmpDist (histPrefix (stackHist s₀ alg ω u₁) (smOvoStart hA s₀ r K Rstar ω u₁) _) s a) =
    smOvoSelect hA s₀ r Rstar (iotaFn S A K (smOvoBlockIdx (smOvoStart hA s₀ r K Rstar ω u₂)))
      (fun s a => histVisitCount (histPrefix (stackHist s₀ alg ω u₂) (smOvoStart hA s₀ r K Rstar ω u₂) _) s a)
      (fun s a => histEmpDist (histPrefix (stackHist s₀ alg ω u₂) (smOvoStart hA s₀ r K Rstar ω u₂) _) s a)
  rw [h1, h2, hsame]

end FrontierRL.SignedSSP387

-- ===== Stage4b_PostRegret.lean =====
namespace FrontierRL.SignedSSP387

-- Section 21: Elementary Algebra Helpers and Lemma 3.6 (Higher-Order Variance Recursion)

lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsq : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have h1 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
    have h2 : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
    have h3 : 0 ≤ Real.sqrt x * Real.sqrt y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  calc Real.sqrt (x + y) ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt x + Real.sqrt y := Real.sqrt_sq (by positivity)

lemma sqrt_add3_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.sqrt (x + y + z) ≤ Real.sqrt x + Real.sqrt y + Real.sqrt z :=
  le_trans (sqrt_add_le_add_sqrt (add_nonneg hx hy) hz)
    (add_le_add_right (sqrt_add_le_add_sqrt hx hy) _)

lemma sqrt_self_bound {x c d : ℝ} (hx : 0 ≤ x) (_hd : 0 ≤ d) (h : x ≤ c + d * Real.sqrt x) :
    x ≤ 2 * c + d ^ 2 := by
  have ham : d * Real.sqrt x ≤ x / 2 + d ^ 2 / 2 := by
    have hsq : 0 ≤ (Real.sqrt x - d) ^ 2 := sq_nonneg _
    have hrx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
    nlinarith
  linarith

lemma amgm_sqrt_mul {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    Real.sqrt (a * b) ≤ (t / 2) * a + b / (2 * t) := by
  have hsq : a * b ≤ ((t / 2) * a + b / (2 * t)) ^ 2 := by
    have hdiff : ((t / 2) * a + b / (2 * t)) ^ 2 - a * b = ((t / 2) * a - b / (2 * t)) ^ 2 := by
      field_simp [ht.ne']; ring
    nlinarith [sq_nonneg ((t / 2) * a - b / (2 * t))]
  calc Real.sqrt (a * b) ≤ Real.sqrt (((t / 2) * a + b / (2 * t)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (t / 2) * a + b / (2 * t) := Real.sqrt_sq (by positivity)

lemma finset_sum_sqrt_mul_le {α : Type*} (s : Finset α) (a b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x) :
    ∑ x ∈ s, Real.sqrt (a x * b x) ≤ Real.sqrt ((∑ x ∈ s, a x) * (∑ x ∈ s, b x)) := by
  have hrew : ∑ x ∈ s, Real.sqrt (a x * b x) = ∑ x ∈ s, Real.sqrt (a x) * Real.sqrt (b x) :=
    Finset.sum_congr rfl fun x hx => Real.sqrt_mul (ha x hx) (b x)
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (a x)) (fun x => Real.sqrt (b x))
  have ha_sq : ∑ x ∈ s, (Real.sqrt (a x)) ^ 2 = ∑ x ∈ s, a x :=
    Finset.sum_congr rfl fun x hx => Real.sq_sqrt (ha x hx)
  have hb_sq : ∑ x ∈ s, (Real.sqrt (b x)) ^ 2 = ∑ x ∈ s, b x :=
    Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hb x hx)
  rw [ha_sq, hb_sq] at hcs
  have hnn : 0 ≤ ∑ x ∈ s, Real.sqrt (a x) * Real.sqrt (b x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc ∑ x ∈ s, Real.sqrt (a x) * Real.sqrt (b x)
      = Real.sqrt ((∑ x ∈ s, Real.sqrt (a x) * Real.sqrt (b x)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((∑ x ∈ s, a x) * (∑ x ∈ s, b x)) := Real.sqrt_le_sqrt hcs

lemma varDist_sq_le_mul_varDist {S : ℕ} {q : AugState S → ℝ} (hq : IsDist q)
    {B : ℝ} (_hB : 0 ≤ B) (h : AugState S → ℝ) (hh : ∀ y, |h y| ≤ B) :
    varDist q (fun y => (h y) ^ 2) ≤ 4 * B ^ 2 * varDist q h := by
  have hdot_le : |dot q h| ≤ B := by
    calc |dot q h| ≤ ∑ y : AugState S, |q y * h y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : AugState S, q y * B := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hq.1 y)]; exact mul_le_mul_of_nonneg_left (hh y) (hq.1 y)
      _ = B := by rw [← Finset.sum_mul, hq.2, one_mul]
  calc varDist q (fun y => (h y) ^ 2)
      ≤ dot q (fun y => ((h y) ^ 2 - (dot q h) ^ 2) ^ 2) :=
        varDist_le_dot_sub_sq hq (fun y => (h y) ^ 2) ((dot q h) ^ 2)
    _ = ∑ y : AugState S, q y * ((h y + dot q h) ^ 2 * (h y - dot q h) ^ 2) := by
        unfold dot; refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ y : AugState S, q y * (4 * B ^ 2 * (h y - dot q h) ^ 2) := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hq.1 y)
        have hsum : |h y + dot q h| ≤ 2 * B :=
          le_trans (abs_add_le _ _) (by linarith [hh y, hdot_le])
        nlinarith [sq_abs (h y + dot q h), abs_nonneg (h y + dot q h)]
    _ = 4 * B ^ 2 * varDist q h := by
        unfold varDist; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring

-- Lemma 3.6 Part 1: Universal variance-telescoping identity

lemma lemma36_part1 {S : ℕ} {q : AugState S → ℝ} (hq : IsDist q) (s : AugState S)
    (h : AugState S → ℝ) :
    varDist q h = (dot q (fun y => (h y) ^ 2) - (h s) ^ 2) + (h s + dot q h) * (h s - dot q h) := by
  rw [varDist_eq_dot_sq_sub hq h]; ring

-- Lemma 3.6 Part 2: Higher-order power bound for f_i = f_0^{2^i}

lemma lemma36_part2 {S : ℕ} {q : AugState S → ℝ} (hq : IsDist q) (s : AugState S)
    {M₀ U₀ : ℝ} (hM₀ : 0 < M₀) (hU₀ : 0 ≤ U₀)
    (f₀ : AugState S → ℝ) (hf₀ : ∀ y, 0 ≤ f₀ y ∧ f₀ y ≤ M₀)
    (hstep0 : f₀ s - dot q f₀ ≤ U₀) :
    let f : ℕ → AugState S → ℝ := fun i y => (f₀ y) ^ (2 ^ i)
    let M : ℕ → ℝ := fun i => M₀ ^ (2 ^ i)
    ∀ i : ℕ,
      f i s - dot q (f i) ≤ (2 : ℝ) ^ i * (M i / M₀) * U₀ ∧
      varDist q (f i) ≤ (dot q (f (i + 1)) - f (i + 1) s) + (2 : ℝ) ^ (i + 1) * (M (i + 1) / M₀) * U₀ := by
  intro f M
  have hfi_bounds : ∀ i y, 0 ≤ f i y ∧ f i y ≤ M i := fun i y =>
    ⟨pow_nonneg (hf₀ y).1 _, pow_le_pow_left₀ (hf₀ y).1 (hf₀ y).2 _⟩
  have hfi_sq : ∀ i y, (f i y) ^ 2 = f (i + 1) y := fun i y => by
    dsimp only [f]; rw [← pow_mul, ← pow_succ]
  have hMi_sq : ∀ i, (M i) ^ 2 = M (i + 1) := fun i => by
    dsimp only [M]; rw [← pow_mul, ← pow_succ]
  have hdot_bounds : ∀ i, 0 ≤ dot q (f i) ∧ dot q (f i) ≤ M i := fun i => by
    constructor
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (hq.1 y) (hfi_bounds i y).1
    · calc dot q (f i) ≤ ∑ y : AugState S, q y * M i :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfi_bounds i y).2 (hq.1 y)
        _ = M i := by rw [← Finset.sum_mul, hq.2, one_mul]
  have hfirst : ∀ i : ℕ, f i s - dot q (f i) ≤ (2 : ℝ) ^ i * (M i / M₀) * U₀ := by
    intro i
    induction i with
    | zero =>
      have hM : M 0 = M₀ := by dsimp only [M]; simp
      have hf : f 0 = f₀ := funext fun y => by dsimp only [f]; simp
      rw [pow_zero, hM, div_self hM₀.ne', one_mul, one_mul, hf]
      exact hstep0
    | succ i ih =>
      have hid := lemma36_part1 hq s (f i)
      have hsq_dot : dot q (fun y => (f i y) ^ 2) = dot q (f (i + 1)) := by
        unfold dot; refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [hfi_sq]
      rw [hsq_dot, hfi_sq] at hid
      have hvar_nn : 0 ≤ varDist q (f i) := varDist_nonneg hq (f i)
      have hsum_nn : 0 ≤ f i s + dot q (f i) := add_nonneg (hfi_bounds i s).1 (hdot_bounds i).1
      have hsum_le : f i s + dot q (f i) ≤ 2 * M i := by linarith [(hfi_bounds i s).2, (hdot_bounds i).2]
      have hrhs_nn : 0 ≤ (2 : ℝ) ^ i * (M i / M₀) * U₀ := by
        have : 0 ≤ M i := pow_nonneg hM₀.le _; positivity
      have hprod : (f i s + dot q (f i)) * (f i s - dot q (f i)) ≤
          (2 * M i) * ((2 : ℝ) ^ i * (M i / M₀) * U₀) := by
        by_cases hneg : f i s - dot q (f i) ≤ 0
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hsum_nn hneg)
            (mul_nonneg (by have : 0 ≤ M i := pow_nonneg hM₀.le _; linarith) hrhs_nn)
        · push_neg at hneg
          exact mul_le_mul hsum_le ih hneg.le (by have : 0 ≤ M i := pow_nonneg hM₀.le _; linarith)
      have hsimp : (2 * M i) * ((2 : ℝ) ^ i * (M i / M₀) * U₀) =
          (2 : ℝ) ^ (i + 1) * (M (i + 1) / M₀) * U₀ := by
        rw [← hMi_sq i, pow_succ]; ring
      linarith
  intro i
  refine ⟨hfirst i, ?_⟩
  have hid := lemma36_part1 hq s (f i)
  have hsq_dot : dot q (fun y => (f i y) ^ 2) = dot q (f (i + 1)) := by
    unfold dot; refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [hfi_sq]
  rw [hsq_dot, hfi_sq] at hid
  have hsum_nn : 0 ≤ f i s + dot q (f i) := add_nonneg (hfi_bounds i s).1 (hdot_bounds i).1
  have hsum_le : f i s + dot q (f i) ≤ 2 * M i := by linarith [(hfi_bounds i s).2, (hdot_bounds i).2]
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ i * (M i / M₀) * U₀ := by
    have : 0 ≤ M i := pow_nonneg hM₀.le _; positivity
  have hprod : (f i s + dot q (f i)) * (f i s - dot q (f i)) ≤
      (2 * M i) * ((2 : ℝ) ^ i * (M i / M₀) * U₀) := by
    by_cases hneg : f i s - dot q (f i) ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hsum_nn hneg)
        (mul_nonneg (by have : 0 ≤ M i := pow_nonneg hM₀.le _; linarith) hrhs_nn)
    · push_neg at hneg
      exact mul_le_mul hsum_le (hfirst i) hneg.le (by have : 0 ≤ M i := pow_nonneg hM₀.le _; linarith)
  have hsimp : (2 * M i) * ((2 : ℝ) ^ i * (M i / M₀) * U₀) =
      (2 : ℝ) ^ (i + 1) * (M (i + 1) / M₀) * U₀ := by
    rw [← hMi_sq i, pow_succ]; ring
  linarith

-- Iterated square root helpers (avoiding rpow entirely in Lemma 3.6 Part 3!)

noncomputable def iterSqrt : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => Real.sqrt (iterSqrt n x)

noncomputable def weightedGeo : ℕ → ℝ → ℝ → ℝ
  | 0, _, v => v
  | n + 1, u, v => Real.sqrt (u * weightedGeo n u v)

lemma iterSqrt_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ iterSqrt n x := by
  induction n with
  | zero => exact hx
  | succ _ _ => exact Real.sqrt_nonneg _

lemma iterSqrt_pow_two_pow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (iterSqrt n x) ^ (2 ^ n) = x := by
  induction n with
  | zero => simp [iterSqrt]
  | succ n ih =>
    rw [pow_succ', pow_mul]
    simp only [iterSqrt, Real.sq_sqrt (iterSqrt_nonneg n hx)]
    exact ih

lemma iterSqrt_le_of_le_pow {n : ℕ} {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ≤ c ^ (2 ^ n)) :
    iterSqrt n x ≤ c := by
  by_contra hgt; push_neg at hgt
  have hpow : c ^ (2 ^ n) < (iterSqrt n x) ^ (2 ^ n) :=
    pow_lt_pow_left₀ hgt hc (by positivity)
  rw [iterSqrt_pow_two_pow n hx] at hpow
  linarith

lemma iterSqrt_two_pow_le_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    iterSqrt n ((2 : ℝ) ^ n) ≤ Real.sqrt 2 := by
  have h2n : 2 * n ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h0 : n = 0
      · subst h0; norm_num
      · by_cases h1 : n = 1
        · subst h1; norm_num
        · have := ih (by omega)
          rw [pow_succ]; omega
  refine iterSqrt_le_of_le_pow (by positivity) (Real.sqrt_nonneg 2) ?_
  have hrhs : (Real.sqrt 2) ^ (2 ^ n) = (2 : ℝ) ^ (2 ^ (n - 1)) := by
    have heq : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [heq, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [hrhs]
  refine pow_le_pow_right₀ (by norm_num) ?_
  have heq : 2 * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

lemma weightedGeo_nonneg (n : ℕ) {u v : ℝ} (hv : 0 ≤ v) : 0 ≤ weightedGeo n u v := by
  induction n with
  | zero => exact hv
  | succ _ _ => exact Real.sqrt_nonneg _

lemma weightedGeo_mul_right (n : ℕ) {u c v : ℝ} (_hu : 0 ≤ u) (hc : 0 ≤ c) (_hv : 0 ≤ v) :
    weightedGeo n u (c * v) = iterSqrt n c * weightedGeo n u v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weightedGeo, iterSqrt, ih]
    rw [show u * (iterSqrt n c * weightedGeo n u v) = iterSqrt n c * (u * weightedGeo n u v) by ring,
      Real.sqrt_mul (iterSqrt_nonneg n hc)]

lemma weightedGeo_le_amgm (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    weightedGeo n u v ≤ (1 - (2 : ℝ)⁻¹ ^ n) * u + (2 : ℝ)⁻¹ ^ n * v := by
  induction n with
  | zero => simp [weightedGeo]
  | succ n ih =>
    simp only [weightedGeo]
    have ham : Real.sqrt (u * weightedGeo n u v) ≤ (u + weightedGeo n u v) / 2 := by
      have hsq : u * weightedGeo n u v ≤ ((u + weightedGeo n u v) / 2) ^ 2 := by
        nlinarith [sq_nonneg (u - weightedGeo n u v)]
      calc Real.sqrt (u * weightedGeo n u v)
          ≤ Real.sqrt (((u + weightedGeo n u v) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (u + weightedGeo n u v) / 2 := Real.sqrt_sq (by linarith [weightedGeo_nonneg n (u := u) hv])
    rw [pow_succ]
    linarith

lemma weightedGeo_le_mul_iterSqrt (n : ℕ) {β T : ℝ} (hβ : 1 ≤ β) (hT : 0 ≤ T) :
    weightedGeo n β T ≤ β * iterSqrt n T := by
  induction n with
  | zero =>
    simp only [weightedGeo, iterSqrt]
    exact le_mul_of_one_le_left hT hβ
  | succ n ih =>
    simp only [weightedGeo, iterSqrt]
    have h1 : β * weightedGeo n β T ≤ β ^ 2 * iterSqrt n T := by
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ β)
      nlinarith
    calc Real.sqrt (β * weightedGeo n β T)
        ≤ Real.sqrt (β ^ 2 * iterSqrt n T) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (β ^ 2) * Real.sqrt (iterSqrt n T) := Real.sqrt_mul (sq_nonneg β) _
      _ = β * Real.sqrt (iterSqrt n T) := by rw [Real.sqrt_sq (by linarith)]

lemma geom_half_sum_lt_one (I : ℕ) :
    ∑ i ∈ Finset.Ico 1 I, ((2 : ℝ)⁻¹ ^ i) ≤ 1 := by
  have hfull : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((2 : ℝ)⁻¹ ^ (i + 1)) = 1 - (2 : ℝ)⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  by_cases hI : 1 ≤ I
  · have hbij : ∑ i ∈ Finset.Ico 1 I, ((2 : ℝ)⁻¹ ^ i) =
        ∑ k ∈ Finset.range (I - 1), ((2 : ℝ)⁻¹ ^ (k + 1)) := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; dsimp only; rw [Finset.mem_range]; have hi' := Finset.mem_Ico.mp hi; omega
      · intro i₁ h1 i₂ h2 heq
        dsimp only at heq
        have h1' := Finset.mem_Ico.mp h1; have h2' := Finset.mem_Ico.mp h2; omega
      · intro k hk
        refine ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by have hk' := Finset.mem_range.mp hk; omega⟩, by simp⟩
      · intro i hi; dsimp only; have hi' := Finset.mem_Ico.mp hi; congr 1; omega
    rw [hbij, hfull]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (I - 1)]
  · have : Finset.Ico 1 I = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num

-- Lemma 3.6 Part 3: Algebraic recursion unwinding

theorem lemma36_part3 {I : ℕ} (hI : 1 ≤ I) {A B C₁ C₂ T : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hT : 1 ≤ T) (hβ : 1 ≤ C₂ ^ 2 * B) (hTpow : T ≤ (2 : ℝ) ^ (2 ^ I))
    (Y : ℕ → ℝ) (hY_nn : ∀ i ≤ I, 0 ≤ Y i) (hYI : Y I ≤ T)
    (hrec : ∀ i < I, Y i ≤ C₁ * (2 : ℝ) ^ i * A + C₂ * Real.sqrt (B * Y (i + 1))) :
    Y 0 ≤ (1 + Real.sqrt 2) * C₁ * A + (Real.sqrt 2 * (I : ℝ) + 2) * C₂ ^ 2 * B := by
  let β : ℝ := C₂ ^ 2 * B
  have hβ_nn : 0 ≤ β := by linarith
  have hrec' : ∀ i < I, Y i ≤ C₁ * (2 : ℝ) ^ i * A + Real.sqrt (β * Y (i + 1)) := by
    intro i hi
    have h1 := hrec i hi
    have h2 : C₂ * Real.sqrt (B * Y (i + 1)) = Real.sqrt (β * Y (i + 1)) := by
      dsimp only [β]
      rw [show C₂ ^ 2 * B * Y (i + 1) = C₂ ^ 2 * (B * Y (i + 1)) by ring,
        Real.sqrt_mul (sq_nonneg C₂), Real.sqrt_sq hC₂.le]
    linarith
  -- Downward unwinding by induction on k <= I
  have hunwind : ∀ k ≤ I,
      Y (I - k) ≤
        (∑ j ∈ Finset.range k, weightedGeo j β (C₁ * (2 : ℝ) ^ (I - k + j) * A)) +
        weightedGeo k β (Y I) := by
    intro k hk
    induction k with
    | zero => simp [weightedGeo]
    | succ k ih =>
      have hk_le : k ≤ I := Nat.le_of_succ_le hk
      have hidx : I - (k + 1) + 1 = I - k := by omega
      have hstep := hrec' (I - (k + 1)) (by omega)
      rw [hidx] at hstep
      have hih := ih hk_le
      have hsqrt_le : Real.sqrt (β * Y (I - k)) ≤
          (∑ j ∈ Finset.range k, weightedGeo (j + 1) β (C₁ * (2 : ℝ) ^ (I - k + j) * A)) +
          weightedGeo (k + 1) β (Y I) := by
        have hmul : β * Y (I - k) ≤
            (∑ j ∈ Finset.range k, β * weightedGeo j β (C₁ * (2 : ℝ) ^ (I - k + j) * A)) +
            β * weightedGeo k β (Y I) := by
          rw [← Finset.mul_sum, ← mul_add]
          exact mul_le_mul_of_nonneg_left hih hβ_nn
        have hsum_sqrt : ∀ (n : ℕ) (g : ℕ → ℝ), (∀ j < n, 0 ≤ g j) →
            Real.sqrt (∑ j ∈ Finset.range n, g j) ≤ ∑ j ∈ Finset.range n, Real.sqrt (g j) := by
          intro n g hg
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            exact le_trans (sqrt_add_le_add_sqrt
                (Finset.sum_nonneg fun j hj => hg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
                (hg n (Nat.lt_succ_self n)))
              (add_le_add_right (ihn fun j hj => hg j (Nat.lt_succ_of_lt hj)) _)
        calc Real.sqrt (β * Y (I - k))
            ≤ Real.sqrt ((∑ j ∈ Finset.range k, β * weightedGeo j β (C₁ * (2 : ℝ) ^ (I - k + j) * A)) +
                β * weightedGeo k β (Y I)) := Real.sqrt_le_sqrt hmul
          _ ≤ Real.sqrt (∑ j ∈ Finset.range k, β * weightedGeo j β (C₁ * (2 : ℝ) ^ (I - k + j) * A)) +
              Real.sqrt (β * weightedGeo k β (Y I)) :=
              sqrt_add_le_add_sqrt
                (Finset.sum_nonneg fun j _ => mul_nonneg hβ_nn (weightedGeo_nonneg j (by positivity)))
                (mul_nonneg hβ_nn (weightedGeo_nonneg k (hY_nn I le_rfl)))
          _ ≤ (∑ j ∈ Finset.range k, Real.sqrt (β * weightedGeo j β (C₁ * (2 : ℝ) ^ (I - k + j) * A))) +
              weightedGeo (k + 1) β (Y I) :=
              add_le_add_right (hsum_sqrt k _ fun j _ => mul_nonneg hβ_nn (weightedGeo_nonneg j (by positivity))) _
      have hshift : ∑ j ∈ Finset.range (k + 1), weightedGeo j β (C₁ * (2 : ℝ) ^ (I - (k + 1) + j) * A) =
          C₁ * (2 : ℝ) ^ (I - (k + 1)) * A +
          ∑ j ∈ Finset.range k, weightedGeo (j + 1) β (C₁ * (2 : ℝ) ^ (I - k + j) * A) := by
        rw [Finset.sum_range_succ']
        have hcongr : ∑ j ∈ Finset.range k, weightedGeo (j + 1) β (C₁ * (2 : ℝ) ^ (I - (k + 1) + (j + 1)) * A) =
            ∑ j ∈ Finset.range k, weightedGeo (j + 1) β (C₁ * (2 : ℝ) ^ (I - k + j) * A) :=
          Finset.sum_congr rfl fun j _ => by
            have heq : I - (k + 1) + (j + 1) = I - k + j := by omega
            rw [heq]
        rw [hcongr, Nat.add_zero, weightedGeo, add_comm]
      linarith
  have hY0 := hunwind I le_rfl
  simp only [Nat.sub_self, zero_add] at hY0
  -- Split j = 0 from j ∈ Ico 1 I
  have hsplit_sum : ∑ j ∈ Finset.range I, weightedGeo j β (C₁ * (2 : ℝ) ^ j * A) =
      C₁ * A + ∑ j ∈ Finset.Ico 1 I, weightedGeo j β (C₁ * (2 : ℝ) ^ j * A) := by
    have hIco : Finset.range I = insert 0 (Finset.Ico 1 I) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : (0 : ℕ) ∉ Finset.Ico 1 I := by simp
    rw [hIco, Finset.sum_insert hnot]
    simp [weightedGeo]
  -- Bound each j >= 1 summand by sqrt(2) * β + sqrt(2) * 2^{-j} * (C₁ A)
  have hterm : ∀ j ∈ Finset.Ico 1 I,
      weightedGeo j β (C₁ * (2 : ℝ) ^ j * A) ≤
        Real.sqrt 2 * β + Real.sqrt 2 * ((2 : ℝ)⁻¹ ^ j) * (C₁ * A) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hrew : C₁ * (2 : ℝ) ^ j * A = (2 : ℝ) ^ j * (C₁ * A) := by ring
    rw [hrew, weightedGeo_mul_right j hβ_nn (by positivity) (by positivity)]
    have h2le := iterSqrt_two_pow_le_sqrt_two hj1
    have ham := weightedGeo_le_amgm j hβ_nn (by positivity : 0 ≤ C₁ * A)
    have h1sub : (1 - (2 : ℝ)⁻¹ ^ j) * β ≤ β := by
      have : 0 ≤ (2 : ℝ)⁻¹ ^ j * β := by positivity
      linarith
    calc iterSqrt j ((2 : ℝ) ^ j) * weightedGeo j β (C₁ * A)
        ≤ Real.sqrt 2 * ((1 - (2 : ℝ)⁻¹ ^ j) * β + (2 : ℝ)⁻¹ ^ j * (C₁ * A)) :=
          mul_le_mul h2le ham (weightedGeo_nonneg j (by positivity)) (Real.sqrt_nonneg 2)
      _ ≤ Real.sqrt 2 * (β + (2 : ℝ)⁻¹ ^ j * (C₁ * A)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * β + Real.sqrt 2 * ((2 : ℝ)⁻¹ ^ j) * (C₁ * A) := by ring
  -- Bound the tail term weightedGeo I β (Y I) <= 2 * β
  have htail : weightedGeo I β (Y I) ≤ 2 * β := by
    have hmono : weightedGeo I β (Y I) ≤ weightedGeo I β T := by
      have hgen : ∀ n : ℕ, ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → weightedGeo n β x ≤ weightedGeo n β y := by
        intro n
        induction n with
        | zero => intro _ _ _ hxy; exact hxy
        | succ n ihn =>
          intro x y hx hxy
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ihn hx hxy) hβ_nn)
      exact hgen I (hY_nn I le_rfl) hYI
    have hsqrtT : iterSqrt I T ≤ 2 := iterSqrt_le_of_le_pow (by linarith) (by norm_num) hTpow
    calc weightedGeo I β (Y I)
        ≤ weightedGeo I β T := hmono
      _ ≤ β * iterSqrt I T := weightedGeo_le_mul_iterSqrt I hβ (by linarith)
      _ ≤ β * 2 := mul_le_mul_of_nonneg_left hsqrtT hβ_nn
      _ = 2 * β := by ring
  have hsum_le : ∑ j ∈ Finset.Ico 1 I, weightedGeo j β (C₁ * (2 : ℝ) ^ j * A) ≤
      Real.sqrt 2 * ((I : ℝ) - 1) * β + Real.sqrt 2 * (C₁ * A) := by
    calc ∑ j ∈ Finset.Ico 1 I, weightedGeo j β (C₁ * (2 : ℝ) ^ j * A)
        ≤ ∑ j ∈ Finset.Ico 1 I, (Real.sqrt 2 * β + Real.sqrt 2 * ((2 : ℝ)⁻¹ ^ j) * (C₁ * A)) :=
          Finset.sum_le_sum hterm
      _ = (∑ _j ∈ Finset.Ico 1 I, (Real.sqrt 2 * β)) +
          Real.sqrt 2 * (C₁ * A) * (∑ j ∈ Finset.Ico 1 I, ((2 : ℝ)⁻¹ ^ j)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ Real.sqrt 2 * ((I : ℝ) - 1) * β + Real.sqrt 2 * (C₁ * A) * 1 := by
          have hcard : ((Finset.Ico 1 I).card : ℝ) = (I : ℝ) - 1 := by
            rw [Nat.card_Ico, Nat.cast_sub hI, Nat.cast_one]
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          refine add_le_add (le_of_eq (by ring))
            (mul_le_mul_of_nonneg_left (geom_half_sum_lt_one I) (by positivity))
      _ = Real.sqrt 2 * ((I : ℝ) - 1) * β + Real.sqrt 2 * (C₁ * A) := by ring
  have hβ_drop : Real.sqrt 2 * ((I : ℝ) - 1) * β ≤ Real.sqrt 2 * (I : ℝ) * β := by
    have : 0 ≤ Real.sqrt 2 * β := by positivity
    linarith
  dsimp only [β] at hY0 hsplit_sum hsum_le htail hβ_drop
  linarith

-- Section 22: Post-tStar Quantities, Post-tStar Freedman Helper, and Lemma 3.7

noncomputable def postDV {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (tStar T : ℕ) : ℝ :=
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  ∑ u ∈ Finset.Ico tStar T,
    varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
      (smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u))

noncomputable def postDVtil {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (tStar T : ℕ) : ℝ :=
  postDV M hA K Rstar ω tStar T / Rstar ^ 2

noncomputable def postX {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (tStar T i : ℕ) : ℝ :=
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  ∑ u ∈ Finset.Ico tStar T,
    varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
      (smOvoPowSig hA M.s₀ M.r K Rstar i (stackHist M.s₀ alg ω u))

noncomputable def postY {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (tStar T i : ℕ) : ℝ :=
  postX M hA K Rstar ω tStar T i / smOvoM Rstar (i + 1)

def postI (T : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 (T + 4))

noncomputable def postEps {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (u : ℕ) : ℝ :=
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  let s := stackState M.s₀ alg ω u
  let a := stackAction M.s₀ alg ω u
  let h := stackHist M.s₀ alg ω u
  smOvoVtil hA M.s₀ M.r K Rstar h (.state s) - M.r s a -
    dot (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h)

noncomputable def postE {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (tStar T : ℕ) : ℝ :=
  ∑ u ∈ Finset.Ico tStar T, |postEps M hA K Rstar ω u|

noncomputable def postGap {S A : ℕ} (M : SignedSSP S A) (hreach : M.AllReach) (hA : 0 < A)
    (K : ℕ) (Rstar : ℝ) (ω : StackEnv S A) (tStar T : ℕ) : ℝ :=
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  ∑ u ∈ Finset.Ico tStar T, M.bellmanGap hreach hA (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)

noncomputable def postDDelta {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (tStar T : ℕ) : ℝ :=
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  ∑ u ∈ Finset.Ico tStar T,
    varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
      (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u))

noncomputable def postReg {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (tStar T : ℕ) : ℝ :=
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω tStar) (.state (stackState M.s₀ alg ω tStar)) +
    ((K - 1 - stackEpDone M.s₀ alg ω tStar : ℕ) : ℝ) * M.Vstar M.s₀ -
    ∑ u ∈ Finset.Ico tStar T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)

-- Helper: key properties of postI T = clog 2 (clog 2 (T + 4))
lemma postI_properties {S A K T : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    1 ≤ postI T ∧
    (T : ℝ) ≤ (2 : ℝ) ^ (2 ^ postI T) ∧
    ∀ i < postI T, 2 * Real.log ((i : ℝ) + 2) < iotaFn S A K (Nat.log 2 T) := by
  have hc1_ge3 : 3 ≤ Nat.clog 2 (T + 4) := by
    by_contra hlt; push_neg at hlt
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (T + 4)
    have h2 : 2 ^ Nat.clog 2 (T + 4) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hI_ge1 : 1 ≤ postI T := by
    unfold postI
    by_contra h0; push_neg at h0
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.clog 2 (T + 4))
    have : Nat.clog 2 (Nat.clog 2 (T + 4)) = 0 := by omega
    rw [this] at h1; omega
  have hT_le_pow : (T : ℝ) ≤ (2 : ℝ) ^ (2 ^ postI T) := by
    have h1 : T + 4 ≤ 2 ^ (Nat.clog 2 (T + 4)) := Nat.le_pow_clog (by norm_num : 1 < 2) (T + 4)
    have h2 : Nat.clog 2 (T + 4) ≤ 2 ^ postI T := Nat.le_pow_clog (by norm_num : 1 < 2) _
    have h3 : T ≤ 2 ^ (2 ^ postI T) := le_trans (by omega) (le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2))
    exact_mod_cast h3
  have hclog_le : ∀ n : ℕ, 5 ≤ n → Nat.clog 2 n ≤ n - 2 := by
    intro n hn
    have hpow : n ≤ 2 ^ (n - 2) := by
      have hgen : ∀ k : ℕ, k + 5 ≤ 2 ^ (k + 3) := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; omega
      have := hgen (n - 5)
      have h1 : n - 5 + 5 = n := by omega
      have h2 : n - 5 + 3 = n - 2 := by omega
      rwa [h1, h2] at this
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hpow
  have hI_le_c1 : postI T ≤ Nat.clog 2 (T + 4) := by
    unfold postI
    have hle : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.le_of_lt (Nat.lt_two_pow_self)
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (hle _)
  have hI_add2 : postI T + 2 ≤ T + 4 := by
    have := hclog_le (T + 4) (by omega); omega
  refine ⟨hI_ge1, hT_le_pow, fun i hi => ?_⟩
  let j_end := Nat.log 2 T
  have hT_lt : T < 2 ^ (j_end + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hi2_lt : (i : ℝ) + 2 < 2 * ((2 : ℝ) ^ j_end + 2) := by
    have hnat : i + 2 < 2 * (2 ^ j_end + 2) := by rw [pow_succ'] at hT_lt; omega
    exact_mod_cast hnat
  have hSAK1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) := by
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    nlinarith
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j_end + 2 := by positivity
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j_end + 2 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ j_end := one_le_pow₀ (by norm_num)
    linarith
  have hexp5 : (4 : ℝ) < Real.exp 5 := by
    have h := exp_neg_five_lt
    rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (Real.exp_pos 5) (by norm_num)] at h
    linarith
  have hsq_lt : ((i : ℝ) + 2) ^ 2 < Real.exp (iotaFn S A K j_end) := by
    have h1 : ((i : ℝ) + 2) ^ 2 < 4 * ((2 : ℝ) ^ j_end + 2) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hi2_lt (by positivity) (by norm_num : 2 ≠ 0)
      nlinarith
    have h2 : ((2 : ℝ) ^ j_end + 2) ^ 2 ≤ ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j_end + 2)) ^ 5 := by
      have hbase : (2 : ℝ) ^ j_end + 2 ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j_end + 2) :=
        le_mul_of_one_le_left h2j_pos.le hSAK1
      calc ((2 : ℝ) ^ j_end + 2) ^ 2
          ≤ ((2 : ℝ) ^ j_end + 2) ^ 5 := pow_le_pow_right₀ h2j_ge1 (by norm_num)
        _ ≤ ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j_end + 2)) ^ 5 := pow_le_pow_left₀ h2j_pos.le hbase 5
    have hexp_iota : Real.exp (iotaFn S A K j_end) =
        Real.exp 5 * ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j_end + 2)) ^ 5 := by
      unfold iotaFn
      rw [Real.exp_add, show 5 * Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j_end + 2)) =
        ((5 : ℕ) : ℝ) * Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ j_end + 2)) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity), mul_comm]
    rw [hexp_iota]
    nlinarith [mul_lt_mul_of_pos_right hexp5 (by positivity : (0 : ℝ) < ((2 : ℝ) ^ j_end + 2) ^ 2),
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos 5).le]
  have hlog_lt := Real.log_lt_log (by positivity : (0 : ℝ) < ((i : ℝ) + 2) ^ 2) hsq_lt
  rw [Real.log_pow, Real.log_exp] at hlog_lt
  simpa using hlog_lt

-- Helper: post-tStar martingale difference bound from smOvoGoodBlock at j_end and (if J >= 0) J + 1
lemma smOvo_post_mart_diff_le {S A : ℕ} (M : SignedSSP S A) (_hS : 1 ≤ S) (hA : 0 < A)
    {K : ℕ} (_hK : 1 ≤ K) {Rstar : ℝ}
    {ω : StackEnv S A} {T : ℕ}
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (_hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T)
    (ξ : ∀ u, (Fin S × ℕ × MultiHist S A u) → AugState S → ℝ)
    {B Vpost lam : ℝ} (hB : 0 ≤ B) (_hVpost : 0 ≤ Vpost) (hlam : 0 ≤ lam)
    (hvar_bound : ∀ u tr, dot (M.P tr.1 (smOvoDetLearner hA M.s₀ M.r K Rstar u tr.2.2 tr.1)) (fun y => (ξ u tr y) ^ 2) ≤ B ^ 2)
    (hvar_post : ∑ u ∈ Finset.Ico (smOvoTStar M hA K Rstar ω) T,
      dot (M.P (stackState M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u)
        (stackAction M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u))
        (fun y => (ξ u (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u) y) ^ 2) ≤ Vpost)
    (hgood_T : ω ∈ smOvoGoodBlock M hA K Rstar (Nat.log 2 T) →
      |stackMartSum M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ξ T ω| ≤
        2 * Real.sqrt (stackMartVar M M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ξ T ω * lam) + 2 * B * lam)
    (hgood_tStar : ∀ j : ℕ, 2 ^ j = smOvoTStar M hA K Rstar ω →
      j ≤ Nat.log 2 T → ω ∈ smOvoGoodBlock M hA K Rstar j →
      |stackMartSum M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ξ (smOvoTStar M hA K Rstar ω) ω| ≤
        2 * Real.sqrt (stackMartVar M M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ξ (smOvoTStar M hA K Rstar ω) ω * lam) +
          2 * B * lam) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let tStar := smOvoTStar M hA K Rstar ω
    |∑ u ∈ Finset.Ico tStar T, ξ u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u)| ≤
      4 * Real.sqrt ((Vpost + B ^ 2 * (tStar : ℝ)) * lam) + 4 * B * lam := by
  intro alg tStar
  have hsum_diff : ∑ u ∈ Finset.Ico tStar T, ξ u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) =
      stackMartSum M.s₀ alg ξ T ω - stackMartSum M.s₀ alg ξ tStar ω := by
    unfold stackMartSum
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun u => ξ u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) (Nat.le_of_lt hTgt)
    linarith
  have hVT_le : stackMartVar M M.s₀ alg ξ T ω ≤ Vpost + B ^ 2 * (tStar : ℝ) := by
    unfold stackMartVar
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hTgt)]
    have hpre : ∑ u ∈ Finset.range tStar,
        dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (fun y => (ξ u (stackTrace M.s₀ alg ω u) y) ^ 2) ≤ B ^ 2 * (tStar : ℝ) := by
      calc ∑ u ∈ Finset.range tStar, _
          ≤ ∑ _u ∈ Finset.range tStar, B ^ 2 := Finset.sum_le_sum fun u _ => hvar_bound u _
        _ = B ^ 2 * (tStar : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    linarith
  have hVtS_le : stackMartVar M M.s₀ alg ξ tStar ω ≤ stackMartVar M M.s₀ alg ξ T ω := by
    unfold stackMartVar
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_of_lt hTgt))
      (fun u _ _ => Finset.sum_nonneg fun y _ => mul_nonneg (M.P_nonneg _ _ _) (sq_nonneg _))
  -- Show j_end = Nat.log 2 T > J so goodBlock j_end holds
  have hgood_jend : ω ∈ smOvoGoodBlock M hA K Rstar (Nat.log 2 T) := by
    refine hgood_gt (Nat.log 2 T) ?_
    have htS_def : tStar = if 0 ≤ smOvoLastFail M hA K Rstar ω then 2 ^ ((smOvoLastFail M hA K Rstar ω).toNat + 1) else 0 := rfl
    split_ifs at htS_def with hJ
    · have hpow_le : 2 ^ ((smOvoLastFail M hA K Rstar ω).toNat + 1) ≤ T := by omega
      have hlog := Nat.le_log_of_pow_le (by norm_num) hpow_le
      omega
    · omega
  have hZT := hgood_T hgood_jend
  have hZT' : |stackMartSum M.s₀ alg ξ T ω| ≤
      2 * Real.sqrt ((Vpost + B ^ 2 * (tStar : ℝ)) * lam) + 2 * B * lam :=
    le_trans hZT (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hVT_le hlam)) (by norm_num)) _)
  have hZtS' : |stackMartSum M.s₀ alg ξ tStar ω| ≤
      2 * Real.sqrt ((Vpost + B ^ 2 * (tStar : ℝ)) * lam) + 2 * B * lam := by
    have htS_def : tStar = if 0 ≤ smOvoLastFail M hA K Rstar ω then 2 ^ ((smOvoLastFail M hA K Rstar ω).toNat + 1) else 0 := rfl
    split_ifs at htS_def with hJ
    · let j₀ := (smOvoLastFail M hA K Rstar ω).toNat + 1
      have hj₀_pow : 2 ^ j₀ ≤ T := by dsimp only [j₀]; omega
      have hj₀_le : j₀ ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by norm_num) hj₀_pow
      have hgood0 : ω ∈ smOvoGoodBlock M hA K Rstar j₀ := hgood_gt j₀ (by dsimp only [j₀]; omega)
      have hb := hgood_tStar j₀ htS_def.symm hj₀_le hgood0
      exact le_trans hb (add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_trans hVtS_le hVT_le) hlam)) (by norm_num)) _)
    · rw [htS_def]; simp only [stackMartSum, Finset.range_zero, Finset.sum_empty, abs_zero]
      positivity
  rw [hsum_diff]
  calc |stackMartSum M.s₀ alg ξ T ω - stackMartSum M.s₀ alg ξ tStar ω|
      ≤ |stackMartSum M.s₀ alg ξ T ω| + |stackMartSum M.s₀ alg ξ tStar ω| := abs_sub _ _
    _ ≤ _ := by linarith

-- Helper: episode-end count in Ico tStar (T - 1) equals K - 1 - stackEpDone tStar
lemma stack_ep_reset_card {S A : ℕ} (s₀ : Fin S) (alg : DetLearner S A) (ω : StackEnv S A)
    {K tStar T : ℕ} (hK : 1 ≤ K) (hTau : stackTau s₀ alg K ω = (T : ℕ∞)) (hTgt : tStar < T) :
    stackNext s₀ alg ω (T - 1) = .goal ∧
    ((Finset.Ico tStar (T - 1)).filter (fun u => stackNext s₀ alg ω u = .goal)).card =
      K - 1 - stackEpDone s₀ alg ω tStar ∧
    stackEpDone s₀ alg ω tStar < K := by
  have hiff := (stackTau_eq_coe_iff s₀ alg K ω T).mp hTau
  have hT1 : 1 ≤ T := by omega
  have hlt_prev : stackEpDone s₀ alg ω (T - 1) < K := hiff.2 (T - 1) (by omega)
  have hsucc_T : stackEpDone s₀ alg ω T =
      stackEpDone s₀ alg ω (T - 1) + if stackNext s₀ alg ω (T - 1) = .goal then 1 else 0 := by
    have : T = (T - 1) + 1 := by omega
    conv_lhs => rw [this]
    exact stackEpDone_succ s₀ alg ω (T - 1)
  have hlast_goal : stackNext s₀ alg ω (T - 1) = .goal := by
    by_contra hne; rw [if_neg hne, add_zero] at hsucc_T; omega
  have hep_prev : stackEpDone s₀ alg ω (T - 1) = K - 1 := by
    rw [if_pos hlast_goal] at hsucc_T; omega
  have hlt_tS : stackEpDone s₀ alg ω tStar < K := hiff.2 tStar hTgt
  -- General telescoping for card of goal-steps in Ico a (a + d)
  have hdiff : ∀ (d : ℕ),
      ((Finset.Ico tStar (tStar + d)).filter (fun u => stackNext s₀ alg ω u = .goal)).card =
        stackEpDone s₀ alg ω (tStar + d) - stackEpDone s₀ alg ω tStar := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hIco : Finset.Ico tStar (tStar + (d + 1)) = insert (tStar + d) (Finset.Ico tStar (tStar + d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : (tStar + d) ∉ (Finset.Ico tStar (tStar + d)).filter (fun u => stackNext s₀ alg ω u = .goal) := by simp
      have hmono : stackEpDone s₀ alg ω tStar ≤ stackEpDone s₀ alg ω (tStar + d) :=
        stackEpDone_mono s₀ alg ω (Nat.le_add_right tStar d)
      rw [hIco, Finset.filter_insert, show tStar + (d + 1) = (tStar + d) + 1 by omega, stackEpDone_succ]
      split_ifs with hg
      · rw [Finset.card_insert_of_notMem hnot, ih]; omega
      · rw [ih]; omega
  refine ⟨hlast_goal, ?_, hlt_tS⟩
  have hsub_eq : tStar + (T - 1 - tStar) = T - 1 := by omega
  have hd := hdiff (T - 1 - tStar)
  rw [hsub_eq, hep_prev] at hd
  exact hd

-- Clean point-bound helpers for smOvoVtil, smOvoSigtil, smOvoDelta

lemma smOvoVtil_abs_le {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) {Rstar : ℝ} (hR : 0 ≤ Rstar) {u : ℕ} (h : MultiHist S A u) (y : AugState S) :
    |smOvoVtil hA s₀ r K Rstar h y| ≤ Rstar := by
  cases y with
  | goal => simp [smOvoVtil, AugState.extZero, hR]
  | state s' =>
    unfold smOvoVtil AugState.extZero smOvoTripleOfHist
    exact (smOvoSelect_bounds hA s₀ r hR _ _ _ s').1

lemma smOvoSigtil_bounds {S A : ℕ} (hA : 0 < A) (s₀ : Fin S) (r : Fin S → Fin A → ℝ)
    (K : ℕ) {Rstar : ℝ} (hR : 0 ≤ Rstar) {u : ℕ} (h : MultiHist S A u) (y : AugState S) :
    0 ≤ smOvoSigtil hA s₀ r K Rstar h y ∧ smOvoSigtil hA s₀ r K Rstar h y ≤ Rstar ^ 2 := by
  cases y with
  | goal => simp [smOvoSigtil, AugState.extZero, sq_nonneg Rstar]
  | state s' =>
    unfold smOvoSigtil AugState.extZero smOvoTripleOfHist
    exact (smOvoSelect_bounds hA s₀ r hR _ _ _ s').2

lemma smOvoDelta_abs_le {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (hreach : M.AllReach)
    {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    (K : ℕ) {Rstar : ℝ} (hR : 0 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {u : ℕ} (h : MultiHist S A u) (y : AugState S) :
    |smOvoDelta M hA K Rstar h y| ≤ 2 * Rstar := by
  unfold smOvoDelta
  have h1 := smOvoVtil_abs_le hA M.s₀ M.r K hR h y
  have h2 : |AugState.extZero M.Vstar y| ≤ Rstar := by
    cases y with
    | goal => simp [AugState.extZero, hR]
    | state s' => exact le_trans (M.Rstar_ge_abs_Vstar hreach hA hopt s') hRstar
  exact le_trans (abs_sub _ _) (by linarith)

-- Clean standalone post-tStar martingale bounds for the 5 SM-OVO martingales

lemma smOvo_post_mart_Neg1 {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    ∑ u ∈ Finset.Ico tStar T, xiNeg1 M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) ≤
      Rstar ^ 2 * (4 * Real.sqrt (postY M hA K Rstar ω tStar T 0 * ι) +
        4 * Real.sqrt ((tStar : ℝ) * ι) + 4 * ι) := by
  intro alg tStar ι
  have hR_pos : 0 < Rstar := by linarith
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hX0_eq : postX M hA K Rstar ω tStar T 0 = Rstar ^ 4 * postY M hA K Rstar ω tStar T 0 := by
    unfold postY smOvoM
    have hR4 : (Rstar ^ 2) ^ (2 ^ 1) = Rstar ^ 4 := by ring
    rw [hR4]; field_simp [hR_pos.ne']
  have hvar_eq : ∀ u ∈ Finset.Ico tStar T,
      dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (fun y => (xiNeg1 M hA K Rstar u (stackTrace M.s₀ alg ω u) y) ^ 2) =
      varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoPowSig hA M.s₀ M.r K Rstar 0 (stackHist M.s₀ alg ω u)) := fun u hu => by
    have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
      (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
    unfold xiNeg1
    dsimp only [alg, stackState, stackAction, stackHist]
    rw [adaptedMartDiff_var_eq M (smOvoDetLearner hA M.s₀ M.r K Rstar) K (by norm_num), if_pos hltK]
    have hpow0 : smOvoPowSig hA M.s₀ M.r K Rstar 0 (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u).2.2 =
        smOvoSigtil hA M.s₀ M.r K Rstar (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u).2.2 :=
      funext fun y => by simp [smOvoPowSig]
    rw [hpow0]
  have hvar_bound : ∀ u tr,
      dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiNeg1 M hA K Rstar u tr y) ^ 2) ≤ (Rstar ^ 2) ^ 2 := by
    intro u tr
    have hbd : ∀ y, |xiNeg1 M hA K Rstar u tr y| ≤ Rstar ^ 2 :=
      adaptedMartDiff_bound M (smOvoDetLearner hA M.s₀ M.r K Rstar) K
        (lo := 0) (hi := Rstar ^ 2) (B := Rstar ^ 2) (by norm_num) (by linarith) (sq_nonneg Rstar) _
        (fun _ h y => smOvoSigtil_bounds hA M.s₀ M.r K hR_pos.le h y) u tr
    calc dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiNeg1 M hA K Rstar u tr y) ^ 2)
        ≤ ∑ y : AugState S, M.P tr.1 (alg u tr.2.2 tr.1) y * (Rstar ^ 2) ^ 2 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (by have := hbd y; nlinarith [sq_abs (xiNeg1 M hA K Rstar u tr y), abs_nonneg (xiNeg1 M hA K Rstar u tr y)])
            (M.P_nonneg _ _ _)
      _ = (Rstar ^ 2) ^ 2 := by rw [← Finset.sum_mul, M.P_sum, one_mul]
  have hX0_nn : 0 ≤ postX M hA K Rstar ω tStar T 0 :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hY0_nn : 0 ≤ postY M hA K Rstar ω tStar T 0 := by
    unfold postY smOvoM; exact div_nonneg hX0_nn (by positivity)
  have hfr := smOvo_post_mart_diff_le M hS hA hK hgood_gt hTau hTgt (xiNeg1 M hA K Rstar)
    (B := Rstar ^ 2) (Vpost := postX M hA K Rstar ω tStar T 0) (lam := ι)
    (sq_nonneg Rstar) hX0_nn hι_nn hvar_bound
    (by rw [Finset.sum_congr rfl hvar_eq]; rfl)
    (fun hg => by
      have hTmem : T ∈ Finset.Icc (2 ^ Nat.log 2 T) (2 ^ (Nat.log 2 T + 1)) :=
        Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) T)⟩
      exact le_of_lt (hg.2.2 T hTmem).2.2.2.1)
    (fun j hj hjle hg => by
      have hj' : 2 ^ j = tStar := hj
      have htmem : tStar ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)) :=
        Finset.mem_Icc.mpr ⟨by omega, by rw [← hj', pow_succ]; omega⟩
      have hb := le_of_lt (hg.2.2 tStar htmem).2.2.2.1
      have hι_j : iotaFn S A K j ≤ ι := iotaFn_mono hS hA hK hjle
      have hV_nn : 0 ≤ stackMartVar M M.s₀ alg (xiNeg1 M hA K Rstar) tStar ω :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (M.P_nonneg _ _ _) (sq_nonneg _)
      exact le_trans hb (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_j hV_nn)) (by norm_num))
        (mul_le_mul_of_nonneg_left hι_j (by positivity))))
  have hle_abs := le_abs_self (∑ u ∈ Finset.Ico tStar T,
    xiNeg1 M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u))
  have hsqrt_split : Real.sqrt ((postX M hA K Rstar ω tStar T 0 + (Rstar ^ 2) ^ 2 * (tStar : ℝ)) * ι) ≤
      Rstar ^ 2 * Real.sqrt (postY M hA K Rstar ω tStar T 0 * ι) +
      Rstar ^ 2 * Real.sqrt ((tStar : ℝ) * ι) := by
    rw [hX0_eq, show (Rstar ^ 4 * postY M hA K Rstar ω tStar T 0 + (Rstar ^ 2) ^ 2 * (tStar : ℝ)) * ι =
      (Rstar ^ 2) ^ 2 * (postY M hA K Rstar ω tStar T 0 * ι + (tStar : ℝ) * ι) by ring,
      Real.sqrt_mul (sq_nonneg (Rstar ^ 2)), Real.sqrt_sq (sq_nonneg Rstar)]
    have := sqrt_add_le_add_sqrt (mul_nonneg hY0_nn hι_nn) (mul_nonneg (Nat.cast_nonneg tStar) hι_nn)
    nlinarith [sq_nonneg Rstar]
  nlinarith

lemma smOvo_post_mart_Pow {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar)
    {ω : StackEnv S A} {T i : ℕ}
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T)
    (hi : i < postI T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    ∑ u ∈ Finset.Ico tStar T, xiPow M hA K Rstar i u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) ≤
      smOvoM Rstar (i + 1) * (4 * Real.sqrt 2 * Real.sqrt (ι * postY M hA K Rstar ω tStar T (i + 1)) +
        4 * Real.sqrt (2 * (tStar : ℝ) * ι) + 8 * ι) := by
  intro alg tStar ι
  have hR_pos : 0 < Rstar := by linarith
  have hT1 : 1 ≤ T := by omega
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hMi1_pos : 0 < smOvoM Rstar (i + 1) := by unfold smOvoM; positivity
  have hMi2_eq : smOvoM Rstar (i + 2) = (smOvoM Rstar (i + 1)) ^ 2 := by
    unfold smOvoM; rw [show 2 ^ (i + 2) = 2 ^ (i + 1) * 2 by rw [pow_succ], pow_mul]
  have hI_props := postI_properties (S := S) (A := A) (K := K) hS hA hK hT1
  have hlam_i_le : ι + 2 * Real.log ((i : ℝ) + 2) ≤ 2 * ι := by linarith [hI_props.2.2 i hi]
  have hvar_eq : ∀ u ∈ Finset.Ico tStar T,
      dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (fun y => (xiPow M hA K Rstar i u (stackTrace M.s₀ alg ω u) y) ^ 2) =
      varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u)) := fun u hu => by
    have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
      (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
    unfold xiPow
    dsimp only [alg, stackState, stackAction, stackHist]
    rw [adaptedMartDiff_var_eq M (smOvoDetLearner hA M.s₀ M.r K Rstar) K (by norm_num), if_pos hltK]
  have hvar_bound : ∀ u tr,
      dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiPow M hA K Rstar i u tr y) ^ 2) ≤
        (smOvoM Rstar (i + 1)) ^ 2 := by
    intro u tr
    have hbd : ∀ y, |xiPow M hA K Rstar i u tr y| ≤ smOvoM Rstar (i + 1) :=
      adaptedMartDiff_bound M (smOvoDetLearner hA M.s₀ M.r K Rstar) K
        (lo := 0) (hi := smOvoM Rstar (i + 1)) (B := smOvoM Rstar (i + 1))
        (by norm_num) (by linarith) hMi1_pos.le _
        (fun _ h y => by
          have hb := smOvoSigtil_bounds hA M.s₀ M.r K hR_pos.le h y
          exact ⟨pow_nonneg hb.1 _, pow_le_pow_left₀ hb.1 hb.2 _⟩) u tr
    calc dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiPow M hA K Rstar i u tr y) ^ 2)
        ≤ ∑ y : AugState S, M.P tr.1 (alg u tr.2.2 tr.1) y * (smOvoM Rstar (i + 1)) ^ 2 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (by have := hbd y; nlinarith [sq_abs (xiPow M hA K Rstar i u tr y), abs_nonneg (xiPow M hA K Rstar i u tr y)])
            (M.P_nonneg _ _ _)
      _ = (smOvoM Rstar (i + 1)) ^ 2 := by rw [← Finset.sum_mul, M.P_sum, one_mul]
  have hXi1_nn : 0 ≤ postX M hA K Rstar ω tStar T (i + 1) :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hYi1_nn : 0 ≤ postY M hA K Rstar ω tStar T (i + 1) :=
    div_nonneg hXi1_nn (by unfold smOvoM; positivity)
  have hfr := smOvo_post_mart_diff_le M hS hA hK hgood_gt hTau hTgt (xiPow M hA K Rstar i)
    (B := smOvoM Rstar (i + 1)) (Vpost := postX M hA K Rstar ω tStar T (i + 1)) (lam := 2 * ι)
    hMi1_pos.le hXi1_nn (by positivity) hvar_bound
    (by rw [Finset.sum_congr rfl hvar_eq]; rfl)
    (fun hg => by
      have hTmem : T ∈ Finset.Icc (2 ^ Nat.log 2 T) (2 ^ (Nat.log 2 T + 1)) :=
        Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) T)⟩
      have hb := le_of_lt ((hg.2.2 T hTmem).2.2.2.2 i)
      have hV_nn : 0 ≤ stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) T ω :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (M.P_nonneg _ _ _) (sq_nonneg _)
      exact le_trans hb (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlam_i_le hV_nn)) (by norm_num))
        (mul_le_mul_of_nonneg_left hlam_i_le (by positivity))))
    (fun j hj hjle hg => by
      have hj' : 2 ^ j = tStar := hj
      have htmem : tStar ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)) :=
        Finset.mem_Icc.mpr ⟨by omega, by rw [← hj', pow_succ]; omega⟩
      have hb := le_of_lt ((hg.2.2 tStar htmem).2.2.2.2 i)
      have hι_j : iotaFn S A K j + 2 * Real.log ((i : ℝ) + 2) ≤ 2 * ι :=
        le_trans (add_le_add_right (iotaFn_mono hS hA hK hjle) _) hlam_i_le
      have hV_nn : 0 ≤ stackMartVar M M.s₀ alg (xiPow M hA K Rstar i) tStar ω :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (M.P_nonneg _ _ _) (sq_nonneg _)
      exact le_trans hb (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_j hV_nn)) (by norm_num))
        (mul_le_mul_of_nonneg_left hι_j (by positivity))))
  have hXi1_eq : postX M hA K Rstar ω tStar T (i + 1) =
      (smOvoM Rstar (i + 1)) ^ 2 * postY M hA K Rstar ω tStar T (i + 1) := by
    unfold postY; rw [hMi2_eq]; field_simp [hMi1_pos.ne']
  have hsqrt_split : Real.sqrt ((postX M hA K Rstar ω tStar T (i + 1) + (smOvoM Rstar (i + 1)) ^ 2 * (tStar : ℝ)) * (2 * ι)) ≤
      smOvoM Rstar (i + 1) * (Real.sqrt 2 * Real.sqrt (ι * postY M hA K Rstar ω tStar T (i + 1)) +
        Real.sqrt (2 * (tStar : ℝ) * ι)) := by
    rw [hXi1_eq, show ((smOvoM Rstar (i + 1)) ^ 2 * postY M hA K Rstar ω tStar T (i + 1) +
        (smOvoM Rstar (i + 1)) ^ 2 * (tStar : ℝ)) * (2 * ι) =
      (smOvoM Rstar (i + 1)) ^ 2 * (2 * (ι * postY M hA K Rstar ω tStar T (i + 1)) +
        2 * (tStar : ℝ) * ι) by ring,
      Real.sqrt_mul (sq_nonneg (smOvoM Rstar (i + 1))), Real.sqrt_sq hMi1_pos.le]
    have hs := sqrt_add_le_add_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hι_nn hYi1_nn))
      (by positivity : 0 ≤ 2 * (tStar : ℝ) * ι)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hs
    exact mul_le_mul_of_nonneg_left hs hMi1_pos.le
  have hle_abs := le_abs_self (∑ u ∈ Finset.Ico tStar T,
    xiPow M hA K Rstar i u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u))
  nlinarith

lemma smOvo_post_mart_V {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    ∑ u ∈ Finset.Ico tStar T, xiV M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) ≤
      4 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
        8 * Rstar * Real.sqrt ((tStar : ℝ) * ι) + 8 * Rstar * ι := by
  intro alg tStar ι
  have hR_pos : 0 < Rstar := by linarith
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hDV_nn : 0 ≤ postDV M hA K Rstar ω tStar T :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hvar_eq : ∀ u ∈ Finset.Ico tStar T,
      dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (fun y => (xiV M hA K Rstar u (stackTrace M.s₀ alg ω u) y) ^ 2) =
      varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) := fun u hu => by
    have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
      (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
    unfold xiV
    dsimp only [alg, stackState, stackAction, stackHist]
    rw [adaptedMartDiff_var_eq M (smOvoDetLearner hA M.s₀ M.r K Rstar) K (by norm_num), if_pos hltK]
  have hvar_bound : ∀ u tr,
      dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiV M hA K Rstar u tr y) ^ 2) ≤ (2 * Rstar) ^ 2 := by
    intro u tr
    have hbd : ∀ y, |xiV M hA K Rstar u tr y| ≤ 2 * Rstar :=
      adaptedMartDiff_bound M (smOvoDetLearner hA M.s₀ M.r K Rstar) K
        (lo := -Rstar) (hi := Rstar) (B := 2 * Rstar) (by norm_num) (by linarith) (by positivity) _
        (fun _ h y => abs_le.mp (smOvoVtil_abs_le hA M.s₀ M.r K hR_pos.le h y)) u tr
    calc dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiV M hA K Rstar u tr y) ^ 2)
        ≤ ∑ y : AugState S, M.P tr.1 (alg u tr.2.2 tr.1) y * (2 * Rstar) ^ 2 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (by have := hbd y; nlinarith [sq_abs (xiV M hA K Rstar u tr y), abs_nonneg (xiV M hA K Rstar u tr y)])
            (M.P_nonneg _ _ _)
      _ = (2 * Rstar) ^ 2 := by rw [← Finset.sum_mul, M.P_sum, one_mul]
  have hfrV := smOvo_post_mart_diff_le M hS hA hK hgood_gt hTau hTgt (xiV M hA K Rstar)
    (B := 2 * Rstar) (Vpost := postDV M hA K Rstar ω tStar T) (lam := ι)
    (by positivity) hDV_nn hι_nn hvar_bound (by rw [Finset.sum_congr rfl hvar_eq]; rfl)
    (fun hg => by
      have hTmem : T ∈ Finset.Icc (2 ^ Nat.log 2 T) (2 ^ (Nat.log 2 T + 1)) :=
        Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) T)⟩
      exact le_of_lt (hg.2.2 T hTmem).1)
    (fun j hj hjle hg => by
      have hj' : 2 ^ j = tStar := hj
      have htmem : tStar ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)) :=
        Finset.mem_Icc.mpr ⟨by omega, by rw [← hj', pow_succ]; omega⟩
      have hb := le_of_lt (hg.2.2 tStar htmem).1
      have hι_j : iotaFn S A K j ≤ ι := iotaFn_mono hS hA hK hjle
      have hV_nn : 0 ≤ stackMartVar M M.s₀ alg (xiV M hA K Rstar) tStar ω :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (M.P_nonneg _ _ _) (sq_nonneg _)
      exact le_trans hb (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_j hV_nn)) (by norm_num))
        (mul_le_mul_of_nonneg_left hι_j (by positivity))))
  have hsqrt_V : Real.sqrt ((postDV M hA K Rstar ω tStar T + (2 * Rstar) ^ 2 * (tStar : ℝ)) * ι) ≤
      Real.sqrt (postDV M hA K Rstar ω tStar T * ι) + 2 * Rstar * Real.sqrt ((tStar : ℝ) * ι) := by
    rw [add_mul]
    refine le_trans (sqrt_add_le_add_sqrt (by positivity) (by positivity)) ?_
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg (2 * Rstar)), Real.sqrt_sq (by positivity)]
  have hZ_le := le_abs_self (∑ u ∈ Finset.Ico tStar T, xiV M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u))
  linarith

lemma smOvo_post_mart_Star {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    ∑ u ∈ Finset.Ico tStar T, xiStar M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) ≤
      6 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
        6 * Real.sqrt (postDDelta M hA K Rstar ω tStar T * ι) +
        8 * Rstar * Real.sqrt ((tStar : ℝ) * ι) + 8 * Rstar * ι := by
  intro alg tStar ι
  have hR_pos : 0 < Rstar := by linarith
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hDV_nn : 0 ≤ postDV M hA K Rstar ω tStar T :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hDDel_nn : 0 ≤ postDDelta M hA K Rstar ω tStar T :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hvar_post : ∑ u ∈ Finset.Ico tStar T,
      dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (fun y => (xiStar M hA K Rstar u (stackTrace M.s₀ alg ω u) y) ^ 2) ≤
      2 * postDV M hA K Rstar ω tStar T + 2 * postDDelta M hA K Rstar ω tStar T := by
    have hstep_v : ∀ u ∈ Finset.Ico tStar T,
        dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (fun y => (xiStar M hA K Rstar u (stackTrace M.s₀ alg ω u) y) ^ 2) ≤
        2 * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) +
        2 * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u)) := fun u hu => by
      have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
        (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
      unfold xiStar
      dsimp only [alg, stackState, stackAction, stackHist]
      rw [adaptedMartDiff_var_eq M (smOvoDetLearner hA M.s₀ M.r K Rstar) K (by norm_num), if_pos hltK]
      have hsub : AugState.extZero M.Vstar =
          fun y => smOvoVtil hA M.s₀ M.r K Rstar (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u).2.2 y -
            smOvoDelta M hA K Rstar (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u).2.2 y :=
        funext fun y => by unfold smOvoDelta; ring
      rw [hsub]; exact varDist_sub_le (M.P_isDist _ _) _ _
    calc ∑ u ∈ Finset.Ico tStar T, _
        ≤ ∑ u ∈ Finset.Ico tStar T, (2 * varDist _ _ + 2 * varDist _ _) := Finset.sum_le_sum hstep_v
      _ = 2 * postDV M hA K Rstar ω tStar T + 2 * postDDelta M hA K Rstar ω tStar T := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hvar_bound : ∀ u tr,
      dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiStar M hA K Rstar u tr y) ^ 2) ≤ (2 * Rstar) ^ 2 := by
    intro u tr
    have hbd : ∀ y, |xiStar M hA K Rstar u tr y| ≤ 2 * Rstar :=
      adaptedMartDiff_bound M (smOvoDetLearner hA M.s₀ M.r K Rstar) K
        (lo := -Rstar) (hi := Rstar) (B := 2 * Rstar) (by norm_num) (by linarith) (by positivity) _
        (fun _ _ y => by
          cases y with
          | goal => simp [AugState.extZero, hR_pos.le]
          | state s' => exact abs_le.mp (le_trans (M.Rstar_ge_abs_Vstar hreach hA hopt s') hRstar)) u tr
    calc dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiStar M hA K Rstar u tr y) ^ 2)
        ≤ ∑ y : AugState S, M.P tr.1 (alg u tr.2.2 tr.1) y * (2 * Rstar) ^ 2 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (by have := hbd y; nlinarith [sq_abs (xiStar M hA K Rstar u tr y), abs_nonneg (xiStar M hA K Rstar u tr y)])
            (M.P_nonneg _ _ _)
      _ = (2 * Rstar) ^ 2 := by rw [← Finset.sum_mul, M.P_sum, one_mul]
  have hfrS := smOvo_post_mart_diff_le M hS hA hK hgood_gt hTau hTgt (xiStar M hA K Rstar)
    (B := 2 * Rstar) (Vpost := 2 * postDV M hA K Rstar ω tStar T + 2 * postDDelta M hA K Rstar ω tStar T)
    (lam := ι) (by positivity) (by positivity) hι_nn hvar_bound hvar_post
    (fun hg => by
      have hTmem : T ∈ Finset.Icc (2 ^ Nat.log 2 T) (2 ^ (Nat.log 2 T + 1)) :=
        Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) T)⟩
      exact le_of_lt (hg.2.2 T hTmem).2.1)
    (fun j hj hjle hg => by
      have hj' : 2 ^ j = tStar := hj
      have htmem : tStar ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)) :=
        Finset.mem_Icc.mpr ⟨by omega, by rw [← hj', pow_succ]; omega⟩
      have hb := le_of_lt (hg.2.2 tStar htmem).2.1
      have hι_j : iotaFn S A K j ≤ ι := iotaFn_mono hS hA hK hjle
      have hV_nn : 0 ≤ stackMartVar M M.s₀ alg (xiStar M hA K Rstar) tStar ω :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (M.P_nonneg _ _ _) (sq_nonneg _)
      exact le_trans hb (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_j hV_nn)) (by norm_num))
        (mul_le_mul_of_nonneg_left hι_j (by positivity))))
  have hsqrt_S : 4 * Real.sqrt ((2 * postDV M hA K Rstar ω tStar T + 2 * postDDelta M hA K Rstar ω tStar T +
        (2 * Rstar) ^ 2 * (tStar : ℝ)) * ι) ≤
      6 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
      6 * Real.sqrt (postDDelta M hA K Rstar ω tStar T * ι) +
      8 * Rstar * Real.sqrt ((tStar : ℝ) * ι) := by
    have hs := sqrt_add3_le
      (by positivity : 0 ≤ 2 * (postDV M hA K Rstar ω tStar T * ι))
      (by positivity : 0 ≤ 2 * (postDDelta M hA K Rstar ω tStar T * ι))
      (by positivity : 0 ≤ (2 * Rstar) ^ 2 * ((tStar : ℝ) * ι))
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (sq_nonneg (2 * Rstar)), Real.sqrt_sq (by positivity)] at hs
    have h4s2 : 4 * Real.sqrt 2 ≤ 6 := by
      have : Real.sqrt 2 ≤ 3 / 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 3 / 2 := Real.sqrt_sq (by norm_num)
      linarith
    have hrew : (2 * postDV M hA K Rstar ω tStar T + 2 * postDDelta M hA K Rstar ω tStar T +
        (2 * Rstar) ^ 2 * (tStar : ℝ)) * ι =
        2 * (postDV M hA K Rstar ω tStar T * ι) + 2 * (postDDelta M hA K Rstar ω tStar T * ι) +
        (2 * Rstar) ^ 2 * ((tStar : ℝ) * ι) := by ring
    rw [hrew]
    nlinarith [Real.sqrt_nonneg (postDV M hA K Rstar ω tStar T * ι),
      Real.sqrt_nonneg (postDDelta M hA K Rstar ω tStar T * ι)]
  have hZ_le := le_abs_self (∑ u ∈ Finset.Ico tStar T, xiStar M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u))
  linarith

lemma smOvo_post_mart_Delta {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    ∑ u ∈ Finset.Ico tStar T, xiDelta M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) ≤
      16 * Rstar * Real.sqrt (postDDelta M hA K Rstar ω tStar T * ι) +
        16 * Rstar ^ 2 * Real.sqrt ((tStar : ℝ) * ι) + 16 * Rstar ^ 2 * ι := by
  intro alg tStar ι
  have hR_pos : 0 < Rstar := by linarith
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hDDel_nn : 0 ≤ postDDelta M hA K Rstar ω tStar T :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hvar_post : ∑ u ∈ Finset.Ico tStar T,
      dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (fun y => (xiDelta M hA K Rstar u (stackTrace M.s₀ alg ω u) y) ^ 2) ≤
      16 * Rstar ^ 2 * postDDelta M hA K Rstar ω tStar T := by
    have hstep_v : ∀ u ∈ Finset.Ico tStar T,
        dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (fun y => (xiDelta M hA K Rstar u (stackTrace M.s₀ alg ω u) y) ^ 2) ≤
        16 * Rstar ^ 2 * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u)) := fun u hu => by
      have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
        (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
      unfold xiDelta
      dsimp only [alg, stackState, stackAction, stackHist]
      rw [adaptedMartDiff_var_eq M (smOvoDetLearner hA M.s₀ M.r K Rstar) K (by norm_num), if_pos hltK]
      have h1 := varDist_sq_le_mul_varDist
        (M.P_isDist (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u).1
          (smOvoDetLearner hA M.s₀ M.r K Rstar u (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u).2.2
            (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u).1))
        (by positivity : 0 ≤ 2 * Rstar)
        (smOvoDelta M hA K Rstar (stackTrace M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u).2.2)
        (smOvoDelta_abs_le M hA hreach hopt K hR_pos.le hRstar _)
      linarith
    calc ∑ u ∈ Finset.Ico tStar T, _
        ≤ ∑ u ∈ Finset.Ico tStar T, (16 * Rstar ^ 2 * varDist _ _) := Finset.sum_le_sum hstep_v
      _ = 16 * Rstar ^ 2 * postDDelta M hA K Rstar ω tStar T := by rw [← Finset.mul_sum]; rfl
  have hvar_bound : ∀ u tr,
      dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiDelta M hA K Rstar u tr y) ^ 2) ≤ (4 * Rstar ^ 2) ^ 2 := by
    intro u tr
    have hbd : ∀ y, |xiDelta M hA K Rstar u tr y| ≤ 4 * Rstar ^ 2 :=
      adaptedMartDiff_bound M (smOvoDetLearner hA M.s₀ M.r K Rstar) K
        (lo := 0) (hi := 4 * Rstar ^ 2) (B := 4 * Rstar ^ 2) (by norm_num) (by linarith) (by positivity) _
        (fun _ h y => by
          have h1 := smOvoDelta_abs_le M hA hreach hopt K hR_pos.le hRstar h y
          exact ⟨sq_nonneg _, by nlinarith [sq_abs (smOvoDelta M hA K Rstar h y), abs_nonneg (smOvoDelta M hA K Rstar h y)]⟩) u tr
    calc dot (M.P tr.1 (alg u tr.2.2 tr.1)) (fun y => (xiDelta M hA K Rstar u tr y) ^ 2)
        ≤ ∑ y : AugState S, M.P tr.1 (alg u tr.2.2 tr.1) y * (4 * Rstar ^ 2) ^ 2 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (by have := hbd y; nlinarith [sq_abs (xiDelta M hA K Rstar u tr y), abs_nonneg (xiDelta M hA K Rstar u tr y)])
            (M.P_nonneg _ _ _)
      _ = (4 * Rstar ^ 2) ^ 2 := by rw [← Finset.sum_mul, M.P_sum, one_mul]
  have hfrD := smOvo_post_mart_diff_le M hS hA hK hgood_gt hTau hTgt (xiDelta M hA K Rstar)
    (B := 4 * Rstar ^ 2) (Vpost := 16 * Rstar ^ 2 * postDDelta M hA K Rstar ω tStar T) (lam := ι)
    (by positivity) (by positivity) hι_nn hvar_bound hvar_post
    (fun hg => by
      have hTmem : T ∈ Finset.Icc (2 ^ Nat.log 2 T) (2 ^ (Nat.log 2 T + 1)) :=
        Finset.mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) T)⟩
      exact le_of_lt (hg.2.2 T hTmem).2.2.1)
    (fun j hj hjle hg => by
      have hj' : 2 ^ j = tStar := hj
      have htmem : tStar ∈ Finset.Icc (2 ^ j) (2 ^ (j + 1)) :=
        Finset.mem_Icc.mpr ⟨by omega, by rw [← hj', pow_succ]; omega⟩
      have hb := le_of_lt (hg.2.2 tStar htmem).2.2.1
      have hι_j : iotaFn S A K j ≤ ι := iotaFn_mono hS hA hK hjle
      have hV_nn : 0 ≤ stackMartVar M M.s₀ alg (xiDelta M hA K Rstar) tStar ω :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (M.P_nonneg _ _ _) (sq_nonneg _)
      exact le_trans hb (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_j hV_nn)) (by norm_num))
        (mul_le_mul_of_nonneg_left hι_j (by positivity))))
  have hsqrt_D : Real.sqrt ((16 * Rstar ^ 2 * postDDelta M hA K Rstar ω tStar T +
        (4 * Rstar ^ 2) ^ 2 * (tStar : ℝ)) * ι) ≤
      4 * Rstar * Real.sqrt (postDDelta M hA K Rstar ω tStar T * ι) +
      4 * Rstar ^ 2 * Real.sqrt ((tStar : ℝ) * ι) := by
    rw [show (16 * Rstar ^ 2 * postDDelta M hA K Rstar ω tStar T + (4 * Rstar ^ 2) ^ 2 * (tStar : ℝ)) * ι =
      (4 * Rstar) ^ 2 * (postDDelta M hA K Rstar ω tStar T * ι) +
      (4 * Rstar ^ 2) ^ 2 * ((tStar : ℝ) * ι) by ring]
    refine le_trans (sqrt_add_le_add_sqrt (by positivity) (by positivity)) ?_
    rw [Real.sqrt_mul (sq_nonneg (4 * Rstar)), Real.sqrt_sq (by positivity),
      Real.sqrt_mul (sq_nonneg (4 * Rstar ^ 2)), Real.sqrt_sq (by positivity)]
  have hZ_le := le_abs_self (∑ u ∈ Finset.Ico tStar T, xiDelta M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u))
  linarith

-- Helper: extract post-tStar step feasibility + empirical concentration for any u ∈ Ico tStar T
lemma smOvo_post_step_info {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T u : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hu : u ∈ Finset.Ico (smOvoTStar M hA K Rstar ω) T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let u₀ := smOvoStart hA M.s₀ M.r K Rstar ω u
    let h₀ := stackHist M.s₀ alg ω u₀
    let s := stackState M.s₀ alg ω u
    let a := stackAction M.s₀ alg ω u
    let N₀ := histVisitCount h₀ s a
    let Phat₀ := histEmpDist h₀ s a
    let ι₀ := iotaFn S A K (smOvoBlockIdx u₀)
    let ι := iotaFn S A K (Nat.log 2 T)
    10 ≤ ι₀ ∧ ι₀ ≤ ι ∧
    (N₀ = 0 ∨ ∀ s' : AugState S, EventE1 (M.P s a) Phat₀ N₀ ι₀ s') ∧
    (N₀ = 0 ∨ (EventE2 (M.P s a) Phat₀ N₀ ι₀ Rstar (AugState.extZero M.Vstar) ∧
      EventE3 (M.P s a) Phat₀ N₀ ι₀ Rstar (AugState.extZero M.Vstar))) ∧
    smOvoFeasible M.r Rstar ι₀ (fun s' a' => histVisitCount h₀ s' a')
      (fun s' a' => histEmpDist h₀ s' a')
      (smOvoTripleOfHist hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)).1
      (smOvoTripleOfHist hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)).2.1
      (smOvoTripleOfHist hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)).2.2 ∧
    M.Vstar M.s₀ ≤ (smOvoTripleOfHist hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)).2.1 M.s₀ ∧
    a = (smOvoTripleOfHist hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)).1 s := by
  intro alg u₀ h₀ s a N₀ Phat₀ ι₀ ι
  rcases Finset.mem_Ico.mp hu with ⟨hu_ge, hu_lt⟩
  have hgood := (smOvo_post_block_good M hA K Rstar hev hgood_gt hu_ge).2
  have hι10 : 10 ≤ ι₀ := iotaFn_ge_ten hS hA hK _
  have hblk_le : smOvoBlockIdx u₀ ≤ Nat.log 2 T := by
    have hu₀_le : u₀ ≤ T := le_trans (smOvoStart_le hA M.s₀ M.r K Rstar ω u) (Nat.le_of_lt hu_lt)
    unfold smOvoBlockIdx
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.log_mono_right hu₀_le
  have hι_le : ι₀ ≤ ι := iotaFn_mono hS hA hK hblk_le
  have hPhat_eq : Phat₀ = empDist N₀ (stackSlice s a ω) :=
    histEmpDist_eq_empDist_stack M.s₀ alg ω s a u₀
  have hN_le : N₀ ≤ 2 ^ (smOvoBlockIdx u₀ + 1) :=
    le_trans (histVisitCount_le h₀ s a) (Nat.le_of_lt (lt_two_pow_blockIdx_succ u₀))
  have hE1 : N₀ = 0 ∨ ∀ s' : AugState S, EventE1 (M.P s a) Phat₀ N₀ ι₀ s' := by
    by_cases h0 : N₀ = 0
    · exact Or.inl h0
    · exact Or.inr fun s' => by rw [hPhat_eq]; exact hgood.1 s a s' N₀ (Nat.pos_of_ne_zero h0) hN_le
  have hE23 : N₀ = 0 ∨ (EventE2 (M.P s a) Phat₀ N₀ ι₀ Rstar (AugState.extZero M.Vstar) ∧
      EventE3 (M.P s a) Phat₀ N₀ ι₀ Rstar (AugState.extZero M.Vstar)) := by
    by_cases h0 : N₀ = 0
    · exact Or.inl h0
    · exact Or.inr (by rw [hPhat_eq]; exact hgood.2.1 s a N₀ (Nat.pos_of_ne_zero h0) hN_le)
  have h34 := lemma34_feasibility_optimism M hS hA hreach hopt hK hR hRstar hgood
  have hpref : histPrefix (stackHist M.s₀ alg ω u) u₀ (smOvoIntervalStart_le u _) = h₀ :=
    funext fun i => stackHist_prefix M.s₀ alg ω (smOvoStart_le hA M.s₀ M.r K Rstar ω u) i
  dsimp only at h34
  rw [hpref] at h34
  exact ⟨hι10, hι_le, hE1, hE23, h34.1, h34.2, rfl⟩

-- Lemma 3.7 Step 1 (pointwise): lower-C3 bound at a single post-tStar step u
lemma lemma37_step1_pointwise {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T u : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hu : u ∈ Finset.Ico (smOvoTStar M hA K Rstar ω) T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let ι := iotaFn S A K (Nat.log 2 T)
    let Splus : ℝ := (S : ℝ) + 1
    let s := stackState M.s₀ alg ω u
    let a := stackAction M.s₀ alg ω u
    let h := stackHist M.s₀ alg ω u
    let u₀ := smOvoStart hA M.s₀ M.r K Rstar ω u
    let nbar : ℝ := ((max (histVisitCount (stackHist M.s₀ alg ω u₀) s a) 1 : ℕ) : ℝ)
    (1 / 4) * varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) ≤
      (smOvoSigtil hA M.s₀ M.r K Rstar h (.state s) - smOvoSigtil hA M.s₀ M.r K Rstar h (stackNext M.s₀ alg ω u)) +
      xiNeg1 M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) +
      3 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι / nbar)) +
      21 * Splus * Rstar ^ 2 * (ι / nbar) := by
  intro alg ι Splus s a h u₀ nbar
  have hR_pos : 0 < Rstar := by linarith
  have hinfo := smOvo_post_step_info M hS hA hreach hopt hK hR hRstar hev hgood_gt hu
  rcases hinfo with ⟨hι0_10, hι0_le, hE1, _, hfeas, _, ha_eq⟩
  have hι0_1 : 1 ≤ iotaFn S A K (smOvoBlockIdx u₀) := by linarith
  have hnbar_pos : 0 < nbar := by dsimp only [nbar]; exact_mod_cast (show 0 < max _ 1 by omega)
  let h₀ := stackHist M.s₀ alg ω u₀
  let Phat₀ := histEmpDist h₀ s a
  let ι₀ := iotaFn S A K (smOvoBlockIdx u₀)
  have hV_abs : ∀ y, |smOvoVtil hA M.s₀ M.r K Rstar h y| ≤ Rstar :=
    smOvoVtil_abs_le hA M.s₀ M.r K hR_pos.le h
  have hSig_abs : ∀ y, |smOvoSigtil hA M.s₀ M.r K Rstar h y| ≤ Rstar ^ 2 := fun y => by
    have hb := smOvoSigtil_bounds hA M.s₀ M.r K hR_pos.le h y
    rw [abs_of_nonneg hb.1]; exact hb.2
  have hV_c := lemma31_part2_var_dot (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι0_1 hR_pos.le hE1 _ hV_abs
  have hSig_c := lemma31_part2_var_dot (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι0_1 (sq_nonneg Rstar) hE1 _ hSig_abs
  dsimp only at hV_c hSig_c
  have hC3_lo := (hfeas.2.2.2 s).1
  rw [← ha_eq] at hC3_lo
  change (1 / 2) * varDist Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h) -
      2 * Real.sqrt (Splus * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar) -
      8 * Splus * Rstar ^ 2 * ι₀ / nbar ≤
      smOvoSigtil hA M.s₀ M.r K Rstar h (.state s) - dot Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) at hC3_lo
  have h14 : (1 / 4) * varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) ≤
      (1 / 2) * varDist Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h) +
        3 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by
    have := hV_c.1
    have h3 : (1 / 4) * (12 * Splus * Rstar ^ 2 * ι₀ / nbar) = 3 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by ring
    linarith
  have hsqrt_Phat : 2 * Real.sqrt (Splus * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar) ≤
      2 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
        4 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by
    have hvar_nn : 0 ≤ varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) := varDist_nonneg (M.P_isDist s a) _
    have harg : Splus * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar ≤
        2 * (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
          (2 * Splus * Rstar ^ 2 * (ι₀ / nbar)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hSig_c.2.1 (by positivity : 0 ≤ Splus * (ι₀ / nbar))
      have hl : Splus * (ι₀ / nbar) * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) =
          Splus * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar := by ring
      have hr : Splus * (ι₀ / nbar) * (2 * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) +
          4 * Splus * (Rstar ^ 2) ^ 2 * ι₀ / nbar) =
          2 * (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
          (2 * Splus * Rstar ^ 2 * (ι₀ / nbar)) ^ 2 := by field_simp [hnbar_pos.ne']; ring
      linarith
    have hs := le_trans (Real.sqrt_le_sqrt harg) (sqrt_add_le_add_sqrt (by positivity) (sq_nonneg _))
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)] at hs
    linarith
  have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
    (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
  have hxi_eq : xiNeg1 M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) =
      smOvoSigtil hA M.s₀ M.r K Rstar h (stackNext M.s₀ alg ω u) -
        dot (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) := by
    unfold xiNeg1 adaptedMartDiff
    rw [if_pos hltK]
    dsimp only [alg, s, a, h, stackState, stackAction, stackHist]
    ring
  have hSig_dot : dot (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) -
      dot Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) ≤
      Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
        6 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by
    have h1 := (abs_le.mp hSig_c.2.2.1).1
    have h2 : Real.sqrt (2 * Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar) =
        Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) := by
      rw [show 2 * Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar =
        2 * (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : 6 * Splus * Rstar ^ 2 * ι₀ / nbar = 6 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by ring
    linarith
  have hι_div : ι₀ / nbar ≤ ι / nbar := div_le_div_of_nonneg_right hι0_le hnbar_pos.le
  have hsqrt_mono : Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) ≤
      Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι / nbar)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_div
      (mul_nonneg (by positivity) (varDist_nonneg (M.P_isDist s a) _)))
  have h8eq : 8 * Splus * Rstar ^ 2 * ι₀ / nbar = 8 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by ring
  have h21_le : 21 * Splus * Rstar ^ 2 * (ι₀ / nbar) ≤ 21 * Splus * Rstar ^ 2 * (ι / nbar) :=
    mul_le_mul_of_nonneg_left hι_div (by positivity)
  rw [hxi_eq]
  have h3s2_m : 3 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) ≤
      3 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι / nbar)) :=
    mul_le_mul_of_nonneg_left hsqrt_mono (by positivity)
  have h3s2 : 2 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
      Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) =
      3 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) := by ring
  have h11 : 3 * Splus * Rstar ^ 2 * (ι₀ / nbar) + 8 * Splus * Rstar ^ 2 * (ι₀ / nbar) +
      4 * Splus * Rstar ^ 2 * (ι₀ / nbar) + 6 * Splus * Rstar ^ 2 * (ι₀ / nbar) =
      21 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by ring
  linarith

-- Lemma 3.7 Step 1: Upper bound (3.1) on postDVtil in terms of sqrt(Y₀)
lemma lemma37_step1 {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let L := smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T ι
    let Msw : ℝ := (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
    let Splus : ℝ := (S : ℝ) + 1
    postDVtil M hA K Rstar ω tStar T ≤
      4 * ((K : ℝ) + Msw) + 16 * Real.sqrt ((tStar : ℝ) * ι) + 16 * ι + 84 * Splus * L +
      (16 * Real.sqrt ι + 12 * Real.sqrt 2 * Real.sqrt (Splus * L)) *
        Real.sqrt (postY M hA K Rstar ω tStar T 0) := by
  intro tStar ι L Msw Splus
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  have hR_pos : 0 < Rstar := by linarith
  have hι10 : 10 ≤ ι := iotaFn_ge_ten hS hA hK _
  have hι_nn : 0 ≤ ι := by linarith
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  -- Sum pointwise lower-C3 bound over u ∈ Ico tStar T
  have hsum_all := Finset.sum_le_sum fun u hu =>
    lemma37_step1_pointwise M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hu
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  -- Term 1: Sigtil telescoping <= Rstar^2 * (K + Msw)
  have htele_Sig : ∑ u ∈ Finset.Ico tStar T,
      (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u)) -
        smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) ≤
      Rstar ^ 2 * ((K : ℝ) + Msw) := by
    have hres := stack_ep_reset_card M.s₀ alg ω hK hTau hTgt
    have htele := smOvo_telescoping hA M.s₀ M.r K Rstar ω
      (fun u => smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u))
      (fun u => rfl)
      (fun u hs => by
        funext y; dsimp only [smOvoSigtil, alg]
        rw [smOvoTripleOfHist_depends_on_start hA M.s₀ M.r K Rstar ω hs])
      hTgt hres.1
    rw [htele]
    have hSig_b : ∀ u s', 0 ≤ smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (.state s') ∧
        smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (.state s') ≤ Rstar ^ 2 :=
      fun u s' => smOvoSigtil_bounds hA M.s₀ M.r K hR_pos.le _ (.state s')
    have h1 : smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω tStar) (.state (stackState M.s₀ alg ω tStar)) ≤ Rstar ^ 2 :=
      (hSig_b tStar _).2
    have h2 : ∑ u ∈ (Finset.Ico tStar (T - 1)).filter (fun u => stackNext M.s₀ alg ω u = .goal),
        smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω (u + 1)) (.state M.s₀) ≤
        ((K - 1 - stackEpDone M.s₀ alg ω tStar : ℕ) : ℝ) * Rstar ^ 2 := by
      calc ∑ u ∈ _, _ ≤ ∑ _u ∈ _, Rstar ^ 2 := Finset.sum_le_sum fun u _ => (hSig_b (u + 1) M.s₀).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hres.2.1]
    have h3 : ∑ u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω),
        (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω (u + 1)) (.state (stackState M.s₀ alg ω (u + 1))) -
          smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω (u + 1)))) ≤
        Msw * Rstar ^ 2 := by
      have hsub : (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω) ⊆
          (Finset.Ico tStar T).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.sub_le T 1))
      calc ∑ u ∈ _, _ ≤ ∑ _u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω), Rstar ^ 2 :=
            Finset.sum_le_sum fun u _ => by
              linarith [(hSig_b (u + 1) (stackState M.s₀ alg ω (u + 1))).2,
                (hSig_b u (stackState M.s₀ alg ω (u + 1))).1]
        _ ≤ ∑ _u ∈ (Finset.Ico tStar T).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω), Rstar ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg Rstar
        _ = Msw * Rstar ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    have hK_le : 1 + ((K - 1 - stackEpDone M.s₀ alg ω tStar : ℕ) : ℝ) ≤ (K : ℝ) := by
      have hnat : 1 + (K - 1 - stackEpDone M.s₀ alg ω tStar) ≤ K := by omega
      exact_mod_cast hnat
    nlinarith [sq_nonneg Rstar]
  -- Term 2: Martingale Z^{(-1)} via smOvo_post_mart_Neg1
  have hmart_Neg1 := smOvo_post_mart_Neg1 M hS hA hK hR hgood_gt hTau hTgt
  -- Term 3: Cauchy-Schwarz on the variance sum
  have hcs_Sig : ∑ u ∈ Finset.Ico tStar T,
      Real.sqrt (Splus * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) *
        (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
          (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ))) ≤
      Rstar ^ 2 * Real.sqrt (Splus * L) * Real.sqrt (postY M hA K Rstar ω tStar T 0) := by
    have hrew : ∀ u ∈ Finset.Ico tStar T,
        Real.sqrt (Splus * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) *
          (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
            (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ))) =
        Real.sqrt (varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoPowSig hA M.s₀ M.r K Rstar 0 (stackHist M.s₀ alg ω u)) *
          (Splus * (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
            (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)))) := fun u _ => by
      have hpow0 : smOvoPowSig hA M.s₀ M.r K Rstar 0 (stackHist M.s₀ alg ω u) =
          smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) := funext fun y => by simp [smOvoPowSig]
      rw [hpow0]; congr 1; ring
    rw [Finset.sum_congr rfl hrew]
    have hcs := finset_sum_sqrt_mul_le (Finset.Ico tStar T)
      (fun u => varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoPowSig hA M.s₀ M.r K Rstar 0 (stackHist M.s₀ alg ω u)))
      (fun u => Splus * (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
        (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)))
      (fun u _ => varDist_nonneg (M.P_isDist _ _) _)
      (fun u _ => by positivity)
    have hX0_eq : postX M hA K Rstar ω tStar T 0 = (Rstar ^ 2) ^ 2 * postY M hA K Rstar ω tStar T 0 := by
      unfold postY smOvoM
      have hR4 : (Rstar ^ 2) ^ (2 ^ 1) = (Rstar ^ 2) ^ 2 := by ring
      rw [hR4]; field_simp [hR_pos.ne']
    have hL_eq : ∑ u ∈ Finset.Ico tStar T,
        Splus * (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
          (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)) = Splus * L := by
      rw [← Finset.mul_sum]; rfl
    refine le_trans hcs ?_
    change Real.sqrt (postX M hA K Rstar ω tStar T 0 * _) ≤ _
    rw [hL_eq, hX0_eq, show (Rstar ^ 2) ^ 2 * postY M hA K Rstar ω tStar T 0 * (Splus * L) =
      (Rstar ^ 2) ^ 2 * (Splus * L) * postY M hA K Rstar ω tStar T 0 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg (Rstar ^ 2)), Real.sqrt_sq (sq_nonneg Rstar)]
  -- Combine all 4 terms, multiply by 4, and divide by Rstar^2!
  have hY0_nn : 0 ≤ postY M hA K Rstar ω tStar T 0 :=
    div_nonneg (Finset.sum_nonneg fun u _ => varDist_nonneg (M.P_isDist _ _) _) (by unfold smOvoM; positivity)
  have hsqrt_Y0 : Real.sqrt (postY M hA K Rstar ω tStar T 0 * ι) =
      Real.sqrt ι * Real.sqrt (postY M hA K Rstar ω tStar T 0) := by
    rw [mul_comm, Real.sqrt_mul hι_nn]
  dsimp only at hmart_Neg1
  rw [hsqrt_Y0] at hmart_Neg1
  have hcomb : (1 / 4) * postDV M hA K Rstar ω tStar T ≤
      Rstar ^ 2 * (((K : ℝ) + Msw) + 4 * Real.sqrt ((tStar : ℝ) * ι) + 4 * ι + 21 * Splus * L +
        (4 * Real.sqrt ι + 3 * Real.sqrt 2 * Real.sqrt (Splus * L)) *
          Real.sqrt (postY M hA K Rstar ω tStar T 0)) := by
    change (1 / 4) * postDV M hA K Rstar ω tStar T ≤
      (∑ u ∈ Finset.Ico tStar T,
        (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u)) -
          smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u))) +
      (∑ u ∈ Finset.Ico tStar T, xiNeg1 M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) +
      3 * Real.sqrt 2 * (∑ u ∈ Finset.Ico tStar T,
        Real.sqrt (Splus * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) *
          (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
            (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)))) +
      21 * Splus * Rstar ^ 2 * L at hsum_all
    change ∑ u ∈ Finset.Ico tStar T, xiNeg1 M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) ≤
      Rstar ^ 2 * (4 * (Real.sqrt ι * Real.sqrt (postY M hA K Rstar ω tStar T 0)) +
        4 * Real.sqrt ((tStar : ℝ) * ι) + 4 * ι) at hmart_Neg1
    have hLterm : 21 * Splus * Rstar ^ 2 * L = Rstar ^ 2 * (21 * Splus * L) := by ring
    have hCSmul : 3 * Real.sqrt 2 * (Rstar ^ 2 * Real.sqrt (Splus * L) * Real.sqrt (postY M hA K Rstar ω tStar T 0)) =
        Rstar ^ 2 * (3 * Real.sqrt 2 * Real.sqrt (Splus * L) * Real.sqrt (postY M hA K Rstar ω tStar T 0)) := by ring
    have hcs_m := mul_le_mul_of_nonneg_left hcs_Sig (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 2)
    linarith
  unfold postDVtil
  rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
  linarith

-- Step drift bound U₀(u) for Lemma 3.7 Step 2
noncomputable def postU0 {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (K : ℕ) (Rstar : ℝ)
    (ω : StackEnv S A) (T u : ℕ) : ℝ :=
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  let ι := iotaFn S A K (Nat.log 2 T)
  let Splus : ℝ := (S : ℝ) + 1
  let s := stackState M.s₀ alg ω u
  let a := stackAction M.s₀ alg ω u
  let h := stackHist M.s₀ alg ω u
  let u₀ := smOvoStart hA M.s₀ M.r K Rstar ω u
  let nbar : ℝ := ((max (histVisitCount (stackHist M.s₀ alg ω u₀) s a) 1 : ℕ) : ℝ)
  4 * varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) +
    3 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι / nbar)) +
    36 * Splus * Rstar ^ 2 * (ι / nbar)

lemma postU0_nonneg {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A) {K : ℕ} (hK : 1 ≤ K)
    (Rstar : ℝ) (ω : StackEnv S A) (T u : ℕ) : 0 ≤ postU0 M hA K Rstar ω T u := by
  unfold postU0
  have hι : 0 ≤ iotaFn S A K (Nat.log 2 T) := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have h1 := varDist_nonneg
    (M.P_isDist (stackState M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u)
      (stackAction M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u))
    (smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u))
  positivity

lemma lemma37_step2_drift {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T u : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hu : u ∈ Finset.Ico (smOvoTStar M hA K Rstar ω) T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u)) -
      dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) ≤ postU0 M hA K Rstar ω T u := by
  intro alg
  have hR_pos : 0 < Rstar := by linarith
  have hinfo := smOvo_post_step_info M hS hA hreach hopt hK hR hRstar hev hgood_gt hu
  rcases hinfo with ⟨hι0_10, hι0_le, hE1, _, hfeas, _, ha_eq⟩
  let s := stackState M.s₀ alg ω u
  let a := stackAction M.s₀ alg ω u
  let h := stackHist M.s₀ alg ω u
  let u₀ := smOvoStart hA M.s₀ M.r K Rstar ω u
  let h₀ := stackHist M.s₀ alg ω u₀
  let Phat₀ := histEmpDist h₀ s a
  let ι₀ := iotaFn S A K (smOvoBlockIdx u₀)
  let ι := iotaFn S A K (Nat.log 2 T)
  let Splus : ℝ := (S : ℝ) + 1
  let nbar : ℝ := ((max (histVisitCount h₀ s a) 1 : ℕ) : ℝ)
  have hι0_1 : 1 ≤ ι₀ := by linarith
  have hnbar_pos : 0 < nbar := by dsimp only [nbar]; exact_mod_cast (show 0 < max _ 1 by omega)
  have hV_abs : ∀ y, |smOvoVtil hA M.s₀ M.r K Rstar h y| ≤ Rstar :=
    smOvoVtil_abs_le hA M.s₀ M.r K hR_pos.le h
  have hSig_abs : ∀ y, |smOvoSigtil hA M.s₀ M.r K Rstar h y| ≤ Rstar ^ 2 := fun y => by
    have hb := smOvoSigtil_bounds hA M.s₀ M.r K hR_pos.le h y
    rw [abs_of_nonneg hb.1]; exact hb.2
  have hV_c := lemma31_part2_var_dot (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι0_1 hR_pos.le hE1 _ hV_abs
  have hSig_c := lemma31_part2_var_dot (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι0_1 (sq_nonneg Rstar) hE1 _ hSig_abs
  dsimp only at hV_c hSig_c
  have hC3_hi := (hfeas.2.2.2 s).2
  rw [← ha_eq] at hC3_hi
  change smOvoSigtil hA M.s₀ M.r K Rstar h (.state s) - dot Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) ≤
      2 * varDist Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h) +
      2 * Real.sqrt (Splus * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar) +
      18 * Splus * Rstar ^ 2 * ι₀ / nbar at hC3_hi
  have hsqrt_Phat : 2 * Real.sqrt (Splus * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar) ≤
      2 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
        4 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by
    have hvar_nn : 0 ≤ varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) := varDist_nonneg (M.P_isDist s a) _
    have harg : Splus * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar ≤
        2 * (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
          (2 * Splus * Rstar ^ 2 * (ι₀ / nbar)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hSig_c.2.1 (by positivity : 0 ≤ Splus * (ι₀ / nbar))
      have hl : Splus * (ι₀ / nbar) * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) =
          Splus * varDist Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar := by ring
      have hr : Splus * (ι₀ / nbar) * (2 * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) +
          4 * Splus * (Rstar ^ 2) ^ 2 * ι₀ / nbar) =
          2 * (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
          (2 * Splus * Rstar ^ 2 * (ι₀ / nbar)) ^ 2 := by field_simp [hnbar_pos.ne']; ring
      linarith
    have hs := le_trans (Real.sqrt_le_sqrt harg) (sqrt_add_le_add_sqrt (by positivity) (sq_nonneg _))
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)] at hs
    linarith
  have hSig_dot : dot Phat₀ (smOvoSigtil hA M.s₀ M.r K Rstar h) -
      dot (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) ≤
      Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
        6 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by
    have h1 := (abs_le.mp hSig_c.2.2.1).2
    have h2 : Real.sqrt (2 * Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar) =
        Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) := by
      rw [show 2 * Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar =
        2 * (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : 6 * Splus * Rstar ^ 2 * ι₀ / nbar = 6 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by ring
    linarith
  have hι_div : ι₀ / nbar ≤ ι / nbar := div_le_div_of_nonneg_right hι0_le hnbar_pos.le
  have hsqrt_mono : Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) ≤
      Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι / nbar)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_div
      (mul_nonneg (by positivity) (varDist_nonneg (M.P_isDist s a) _)))
  have h3s2_m : 3 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) ≤
      3 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι / nbar)) :=
    mul_le_mul_of_nonneg_left hsqrt_mono (by positivity)
  have h3s2 : 2 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
      Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) =
      3 * Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoSigtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) := by ring
  have h36 : 2 * (4 * Splus * Rstar ^ 2 * ι₀ / nbar) + 18 * Splus * Rstar ^ 2 * ι₀ / nbar +
      4 * Splus * Rstar ^ 2 * (ι₀ / nbar) + 6 * Splus * Rstar ^ 2 * (ι₀ / nbar) =
      36 * Splus * Rstar ^ 2 * (ι₀ / nbar) := by ring
  have h36_le : 36 * Splus * Rstar ^ 2 * (ι₀ / nbar) ≤ 36 * Splus * Rstar ^ 2 * (ι / nbar) :=
    mul_le_mul_of_nonneg_left hι_div (by positivity)
  have hV2 := hV_c.2.1
  unfold postU0
  linarith

-- Recursion step on postY i for Lemma 3.7 Step 2
lemma lemma37_step2_rec {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T i : ℕ} {A₀ : ℝ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T)
    (hsum_U₀ : (∑ u ∈ Finset.Ico (smOvoTStar M hA K Rstar ω) T, postU0 M hA K Rstar ω T u) / Rstar ^ 2 ≤ A₀)
    (hi : i < postI T) :
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let Msw : ℝ := (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
    let A₁ : ℝ := Msw + 4 * Real.sqrt (2 * (tStar : ℝ) * ι) + 8 * ι + 2 * A₀
    postY M hA K Rstar ω tStar T i ≤
      1 * (2 : ℝ) ^ i * A₁ + (4 * Real.sqrt 2) * Real.sqrt (ι * postY M hA K Rstar ω tStar T (i + 1)) := by
  intro tStar ι Msw A₁
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  have hR_pos : 0 < Rstar := by linarith
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hMi1_pos : 0 < smOvoM Rstar (i + 1) := by unfold smOvoM; positivity
  have hstep_i : ∀ u ∈ Finset.Ico tStar T,
      varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoPowSig hA M.s₀ M.r K Rstar i (stackHist M.s₀ alg ω u)) ≤
      (smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u) -
        smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u))) +
      xiPow M hA K Rstar i u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) +
      (2 : ℝ) ^ (i + 1) * (smOvoM Rstar (i + 1) / Rstar ^ 2) * postU0 M hA K Rstar ω T u := by
    intro u hu
    have h36 := (lemma36_part2 (M.P_isDist (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
      (.state (stackState M.s₀ alg ω u)) (sq_pos_of_pos hR_pos) (postU0_nonneg M hS hA hK Rstar ω T u)
      (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u))
      (fun y => smOvoSigtil_bounds hA M.s₀ M.r K hR_pos.le _ y)
      (lemma37_step2_drift M hS hA hreach hopt hK hR hRstar hev hgood_gt hu) i).2
    have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
      (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
    have hxi_eq : xiPow M hA K Rstar i u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) =
        dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u)) -
        smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u) := by
      unfold xiPow adaptedMartDiff; rw [if_pos hltK]
      dsimp only [alg, stackState, stackAction, stackHist]; ring
    rw [hxi_eq]
    change varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoPowSig hA M.s₀ M.r K Rstar i (stackHist M.s₀ alg ω u)) ≤
        (dot (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
            (smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u)) -
          smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u))) +
        (2 : ℝ) ^ (i + 1) * (smOvoM Rstar (i + 1) / Rstar ^ 2) * postU0 M hA K Rstar ω T u at h36
    linarith
  have hsum_i := Finset.sum_le_sum hstep_i
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_i
  have htele_f : ∑ u ∈ Finset.Ico tStar T,
      (smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u) -
        smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u))) ≤
      smOvoM Rstar (i + 1) * Msw := by
    have hres := stack_ep_reset_card M.s₀ alg ω hK hTau hTgt
    have hF_goal : ∀ u, smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) .goal = 0 := fun u => by
      unfold smOvoPowSig smOvoSigtil AugState.extZero
      exact zero_pow (by positivity)
    have htele := smOvo_telescoping hA M.s₀ M.r K Rstar ω
      (fun u => smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u))
      hF_goal
      (fun u hs => by
        funext y; dsimp only [smOvoPowSig, smOvoSigtil, alg]
        rw [smOvoTripleOfHist_depends_on_start hA M.s₀ M.r K Rstar ω hs])
      hTgt hres.1
    have hneg : ∑ u ∈ Finset.Ico tStar T,
        (smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u) -
          smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u))) =
        -(∑ u ∈ Finset.Ico tStar T,
          (smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u)) -
            smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hneg, htele]
    have hf_b : ∀ u s', 0 ≤ smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (.state s') ∧
        smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (.state s') ≤ smOvoM Rstar (i + 1) :=
      fun u s' => by
        have hb := smOvoSigtil_bounds hA M.s₀ M.r K hR_pos.le (stackHist M.s₀ alg ω u) (.state s')
        exact ⟨pow_nonneg hb.1 _, pow_le_pow_left₀ hb.1 hb.2 _⟩
    have hinit : 0 ≤ smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω tStar) (.state (stackState M.s₀ alg ω tStar)) :=
      (hf_b tStar _).1
    have hep : 0 ≤ ∑ u ∈ (Finset.Ico tStar (T - 1)).filter (fun u => stackNext M.s₀ alg ω u = .goal),
        smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω (u + 1)) (.state M.s₀) :=
      Finset.sum_nonneg fun u _ => (hf_b (u + 1) M.s₀).1
    have hsw : -(∑ u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω),
        (smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω (u + 1)) (.state (stackState M.s₀ alg ω (u + 1))) -
          smOvoPowSig hA M.s₀ M.r K Rstar (i + 1) (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω (u + 1))))) ≤
        smOvoM Rstar (i + 1) * Msw := by
      rw [← Finset.sum_neg_distrib]
      have hsub : (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω) ⊆
          (Finset.Ico tStar T).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.sub_le T 1))
      calc ∑ u ∈ _, _ ≤ ∑ _u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω),
            smOvoM Rstar (i + 1) :=
            Finset.sum_le_sum fun u _ => by
              linarith [(hf_b u (stackState M.s₀ alg ω (u + 1))).2,
                (hf_b (u + 1) (stackState M.s₀ alg ω (u + 1))).1]
        _ ≤ ∑ _u ∈ (Finset.Ico tStar T).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω), smOvoM Rstar (i + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hMi1_pos.le
        _ = smOvoM Rstar (i + 1) * Msw := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    linarith
  have hmart_i := smOvo_post_mart_Pow M hS hA hK hR hgood_gt hTau hTgt hi
  change ∑ u ∈ Finset.Ico tStar T, xiPow M hA K Rstar i u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) ≤
      smOvoM Rstar (i + 1) * (4 * Real.sqrt 2 * Real.sqrt (ι * postY M hA K Rstar ω tStar T (i + 1)) +
        4 * Real.sqrt (2 * (tStar : ℝ) * ι) + 8 * ι) at hmart_i
  change postX M hA K Rstar ω tStar T i / smOvoM Rstar (i + 1) ≤ _
  rw [div_le_iff₀ hMi1_pos]
  have hU_term : (2 : ℝ) ^ (i + 1) * (smOvoM Rstar (i + 1) / Rstar ^ 2) * ∑ u ∈ Finset.Ico tStar T, postU0 M hA K Rstar ω T u ≤
      smOvoM Rstar (i + 1) * ((2 : ℝ) ^ (i + 1) * A₀) := by
    have heq : (2 : ℝ) ^ (i + 1) * (smOvoM Rstar (i + 1) / Rstar ^ 2) * ∑ u ∈ Finset.Ico tStar T, postU0 M hA K Rstar ω T u =
        smOvoM Rstar (i + 1) * ((2 : ℝ) ^ (i + 1) * ((∑ u ∈ Finset.Ico tStar T, postU0 M hA K Rstar ω T u) / Rstar ^ 2)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_U₀ (by positivity)) hMi1_pos.le
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  have hA1_dom : Msw + 4 * Real.sqrt (2 * (tStar : ℝ) * ι) + 8 * ι + (2 : ℝ) ^ (i + 1) * A₀ ≤
      (2 : ℝ) ^ i * A₁ := by
    dsimp only [A₁]; rw [pow_succ]
    have hnn : 0 ≤ Msw + 4 * Real.sqrt (2 * (tStar : ℝ) * ι) + 8 * ι := by positivity
    nlinarith only [hpow_ge1, hnn]
  have hXi_bound : postX M hA K Rstar ω tStar T i ≤
      smOvoM Rstar (i + 1) * (Msw + 4 * Real.sqrt (2 * (tStar : ℝ) * ι) + 8 * ι + (2 : ℝ) ^ (i + 1) * A₀ +
        4 * Real.sqrt 2 * Real.sqrt (ι * postY M hA K Rstar ω tStar T (i + 1))) := by
    change postX M hA K Rstar ω tStar T i ≤ _ at hsum_i
    linarith
  have hmul_dom := mul_le_mul_of_nonneg_left hA1_dom hMi1_pos.le
  nlinarith only [hXi_bound, hmul_dom, hMi1_pos]

-- Lemma 3.7 Step 2: Upper bound (3.2) on postY 0 via upper side of (C3) and Lemma 3.6
lemma lemma37_step2 {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let L := smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T ι
    let Msw : ℝ := (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
    let Splus : ℝ := (S : ℝ) + 1
    postY M hA K Rstar ω tStar T 0 ≤
      39 * postDVtil M hA K Rstar ω tStar T + 5 * Msw + 28 * Real.sqrt ((tStar : ℝ) * ι) +
        (167 + 91 * (postI T : ℝ)) * ι + 768 * Splus * L := by
  intro tStar ι L Msw Splus
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  have hR_pos : 0 < Rstar := by linarith
  have hT1 : 1 ≤ T := by omega
  have hι10 : 10 ≤ ι := iotaFn_ge_ten hS hA hK _
  have hι_nn : 0 ≤ ι := by linarith
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  have hDV_nn : 0 ≤ postDVtil M hA K Rstar ω tStar T :=
    div_nonneg (Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _) (sq_nonneg Rstar)
  have hY_nn : ∀ i : ℕ, 0 ≤ postY M hA K Rstar ω tStar T i := fun i =>
    div_nonneg (Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _) (by unfold smOvoM; positivity)
  have hI_props := postI_properties (S := S) (A := A) (K := K) hS hA hK hT1
  -- Bound (∑ postU0 u) / Rstar^2 <= A₀
  let A₀ : ℝ := 4 * postDVtil M hA K Rstar ω tStar T +
    3 * Real.sqrt 2 * Real.sqrt (postY M hA K Rstar ω tStar T 0 * (Splus * L)) + 36 * Splus * L
  have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hsum_U₀ : (∑ u ∈ Finset.Ico tStar T, postU0 M hA K Rstar ω T u) / Rstar ^ 2 ≤ A₀ := by
    have hcs_U : ∑ u ∈ Finset.Ico tStar T,
        Real.sqrt (Splus * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) *
          (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
            (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ))) ≤
        Rstar ^ 2 * Real.sqrt (postY M hA K Rstar ω tStar T 0 * (Splus * L)) := by
      have hrew : ∀ u ∈ Finset.Ico tStar T,
          Real.sqrt (Splus * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
            (smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) *
            (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
              (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ))) =
          Real.sqrt (varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
            (smOvoPowSig hA M.s₀ M.r K Rstar 0 (stackHist M.s₀ alg ω u)) *
            (Splus * (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
              (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)))) := fun u _ => by
        have hpow0 : smOvoPowSig hA M.s₀ M.r K Rstar 0 (stackHist M.s₀ alg ω u) =
            smOvoSigtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) := funext fun y => by simp [smOvoPowSig]
        rw [hpow0]; congr 1; ring
      rw [Finset.sum_congr rfl hrew]
      have hcs := finset_sum_sqrt_mul_le (Finset.Ico tStar T)
        (fun u => varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoPowSig hA M.s₀ M.r K Rstar 0 (stackHist M.s₀ alg ω u)))
        (fun u => Splus * (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
          (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)))
        (fun u _ => varDist_nonneg (M.P_isDist _ _) _) (fun u _ => by positivity)
      have hX0_eq : postX M hA K Rstar ω tStar T 0 = (Rstar ^ 2) ^ 2 * postY M hA K Rstar ω tStar T 0 := by
        unfold postY smOvoM
        have hR4 : (Rstar ^ 2) ^ (2 ^ (0 + 1)) = (Rstar ^ 2) ^ 2 := by ring
        rw [hR4]; field_simp [hR_pos.ne']
      have hL_eq : ∑ u ∈ Finset.Ico tStar T,
          Splus * (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
            (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)) = Splus * L := by
        rw [← Finset.mul_sum]; rfl
      refine le_trans hcs ?_
      change Real.sqrt (postX M hA K Rstar ω tStar T 0 * _) ≤ _
      rw [hL_eq, hX0_eq, mul_assoc, Real.sqrt_mul (sq_nonneg (Rstar ^ 2)), Real.sqrt_sq (sq_nonneg Rstar)]
    rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
    unfold postU0; dsimp only [A₀]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hDV_eq : postDV M hA K Rstar ω tStar T = postDVtil M hA K Rstar ω tStar T * Rstar ^ 2 := by
      unfold postDVtil; field_simp [hR_pos.ne']
    change 4 * postDV M hA K Rstar ω tStar T + _ + 36 * Splus * Rstar ^ 2 * L ≤ _
    rw [hDV_eq]
    have hcs_m := mul_le_mul_of_nonneg_left hcs_U (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 2)
    linarith
  let A₁ : ℝ := Msw + 4 * Real.sqrt (2 * (tStar : ℝ) * ι) + 8 * ι + 2 * A₀
  have hA₁_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hrec_Y : ∀ i < postI T,
      postY M hA K Rstar ω tStar T i ≤
        1 * (2 : ℝ) ^ i * A₁ + (4 * Real.sqrt 2) * Real.sqrt (ι * postY M hA K Rstar ω tStar T (i + 1)) :=
    fun i hi => lemma37_step2_rec M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt hsum_U₀ hi
  -- Apply Lemma 3.6(3) with C₁ = 1, C₂ = 4*sqrt(2), A = A₁, B = ι, I = postI T
  have hYI_le : postY M hA K Rstar ω tStar T (postI T) ≤ (T : ℝ) := by
    unfold postY postX
    have hMI1_pos : 0 < smOvoM Rstar (postI T + 1) := by unfold smOvoM; positivity
    rw [div_le_iff₀ hMI1_pos]
    have hMI_sq : (smOvoM Rstar (postI T)) ^ 2 = smOvoM Rstar (postI T + 1) := by
      unfold smOvoM; rw [← pow_mul, ← pow_succ]
    calc ∑ u ∈ Finset.Ico tStar T, varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
            (smOvoPowSig hA M.s₀ M.r K Rstar (postI T) (stackHist M.s₀ alg ω u))
        ≤ ∑ _u ∈ Finset.Ico tStar T, smOvoM Rstar (postI T + 1) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← hMI_sq]
          refine varDist_le_sq_bound (M.P_isDist _ _) fun y => ?_
          have hb := smOvoSigtil_bounds hA M.s₀ M.r K hR_pos.le (stackHist M.s₀ alg ω u) y
          unfold smOvoPowSig smOvoM
          rw [abs_of_nonneg (pow_nonneg hb.1 _)]
          exact pow_le_pow_left₀ hb.1 hb.2 _
      _ = ((Finset.Ico tStar T).card : ℝ) * smOvoM Rstar (postI T + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T : ℝ) * smOvoM Rstar (postI T + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hMI1_pos.le
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le T tStar
  have hC2_sq : (4 * Real.sqrt 2) ^ 2 = 32 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h36 := lemma36_part3 hI_props.1 hA₁_nn hι_nn zero_lt_one (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)
    (by exact_mod_cast hT1) (by rw [hC2_sq]; linarith) hI_props.2.1
    (postY M hA K Rstar ω tStar T) (fun i _ => hY_nn i) hYI_le hrec_Y
  rw [mul_one, hC2_sq] at h36
  -- Self-bounding inequality Y₀ <= c + d * sqrt(Y₀) => Y₀ <= 2c + d^2
  have hsqrt_Y0_split : Real.sqrt (postY M hA K Rstar ω tStar T 0 * (Splus * L)) =
      Real.sqrt (Splus * L) * Real.sqrt (postY M hA K Rstar ω tStar T 0) := by
    rw [mul_comm, Real.sqrt_mul (by positivity)]
  have hsqrt_tS : Real.sqrt (2 * (tStar : ℝ) * ι) = Real.sqrt 2 * Real.sqrt ((tStar : ℝ) * ι) := by
    rw [show 2 * (tStar : ℝ) * ι = 2 * ((tStar : ℝ) * ι) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  let c : ℝ := (1 + Real.sqrt 2) * (Msw + 4 * Real.sqrt 2 * Real.sqrt ((tStar : ℝ) * ι) + 8 * ι +
    8 * postDVtil M hA K Rstar ω tStar T + 72 * Splus * L) + (Real.sqrt 2 * (postI T : ℝ) + 2) * 32 * ι
  let d : ℝ := (1 + Real.sqrt 2) * (6 * Real.sqrt 2 * Real.sqrt (Splus * L))
  have hself_in : postY M hA K Rstar ω tStar T 0 ≤ c + d * Real.sqrt (postY M hA K Rstar ω tStar T 0) := by
    dsimp only [A₁, A₀] at h36
    rw [hsqrt_Y0_split, hsqrt_tS] at h36
    dsimp only [c, d]; linarith
  have hself := sqrt_self_bound (hY_nn 0) (by dsimp only [d]; positivity) hself_in
  -- Tight numerical bound: sqrt(2) <= 1415 / 1000 (= 1.415)
  have hs2_le : Real.sqrt 2 ≤ 1415 / 1000 := by
    calc Real.sqrt 2 ≤ Real.sqrt ((1415 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1415 / 1000 := Real.sqrt_sq (by norm_num)
  have hd_sq : d ^ 2 = 72 * (3 + 2 * Real.sqrt 2) * (Splus * L) := by
    dsimp only [d]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Splus * L)]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show (1 + Real.sqrt 2) ^ 2 = 1 + 2 * Real.sqrt 2 + (Real.sqrt 2) ^ 2 by ring, hsq2]
    ring
  have h2c : 2 * c + d ^ 2 =
      16 * (1 + Real.sqrt 2) * postDVtil M hA K Rstar ω tStar T +
      2 * (1 + Real.sqrt 2) * Msw +
      8 * (2 + Real.sqrt 2) * Real.sqrt ((tStar : ℝ) * ι) +
      (16 * (1 + Real.sqrt 2) + 128 + 64 * Real.sqrt 2 * (postI T : ℝ)) * ι +
      (144 * (1 + Real.sqrt 2) + 72 * (3 + 2 * Real.sqrt 2)) * (Splus * L) := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc 2 * c + d ^ 2
        = 16 * (1 + Real.sqrt 2) * postDVtil M hA K Rstar ω tStar T +
          2 * (1 + Real.sqrt 2) * Msw +
          8 * ((Real.sqrt 2) ^ 2 + Real.sqrt 2) * Real.sqrt ((tStar : ℝ) * ι) +
          (16 * (1 + Real.sqrt 2) + 128 + 64 * Real.sqrt 2 * (postI T : ℝ)) * ι +
          (144 * (1 + Real.sqrt 2) + 72 * (3 + 2 * Real.sqrt 2)) * (Splus * L) := by
            rw [hd_sq]; dsimp only [c]; ring
      _ = _ := by rw [hsq2]
  rw [h2c] at hself
  have hcoef1 : 16 * (1 + Real.sqrt 2) ≤ 39 := by linarith
  have hcoef2 : 2 * (1 + Real.sqrt 2) ≤ 5 := by linarith
  have hcoef3 : 8 * (2 + Real.sqrt 2) ≤ 28 := by linarith
  have hcoef4 : 16 * (1 + Real.sqrt 2) + 128 ≤ 167 := by linarith
  have hcoef5 : 64 * Real.sqrt 2 ≤ 91 := by linarith
  have hcoef6 : 144 * (1 + Real.sqrt 2) + 72 * (3 + 2 * Real.sqrt 2) ≤ 768 := by linarith
  have hMsw_nn : 0 ≤ Msw := Nat.cast_nonneg _
  have hSL_nn : 0 ≤ Splus * L := by positivity
  have hrtS_nn : 0 ≤ Real.sqrt ((tStar : ℝ) * ι) := Real.sqrt_nonneg _
  have hI_nn : 0 ≤ (postI T : ℝ) := Nat.cast_nonneg _
  have hm1 := mul_le_mul_of_nonneg_right hcoef1 hDV_nn
  have hm2 := mul_le_mul_of_nonneg_right hcoef2 hMsw_nn
  have hm3 := mul_le_mul_of_nonneg_right hcoef3 hrtS_nn
  have hm4 := mul_le_mul_of_nonneg_right hcoef4 hι_nn
  have hm5 := mul_le_mul_of_nonneg_right hcoef5 (mul_nonneg hI_nn hι_nn)
  have hm6 := mul_le_mul_of_nonneg_right hcoef6 hSL_nn
  linarith

-- Lemma 3.7 (Complete): Coupling (3.1) and (3.2) to bound postDVtil
theorem lemma37_post_variance {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let L := smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T ι
    let Msw : ℝ := (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
    let Splus : ℝ := (S : ℝ) + 1
    postDVtil M hA K Rstar ω tStar T ≤
      6 * (K : ℝ) + 6 * Msw + 22 * Real.sqrt ((tStar : ℝ) * ι) +
        (26650 + (postI T : ℝ)) * ι + 30080 * Splus * L := by
  intro tStar ι L Msw Splus
  have h1 := lemma37_step1 M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
  have h2 := lemma37_step2 M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  have hY0_nn : 0 ≤ postY M hA K Rstar ω tStar T 0 :=
    div_nonneg (Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _) (by unfold smOvoM; positivity)
  let W : ℝ := 16 * Real.sqrt ι + 12 * Real.sqrt 2 * Real.sqrt (Splus * L)
  have hW_sq : W ^ 2 ≤ 512 * ι + 576 * (Splus * L) := by
    dsimp only [W]
    have hsq : (16 * Real.sqrt ι + 12 * Real.sqrt 2 * Real.sqrt (Splus * L)) ^ 2 ≤
        2 * (16 * Real.sqrt ι) ^ 2 + 2 * (12 * Real.sqrt 2 * Real.sqrt (Splus * L)) ^ 2 := by
      nlinarith [sq_nonneg (16 * Real.sqrt ι - 12 * Real.sqrt 2 * Real.sqrt (Splus * L))]
    rw [mul_pow, Real.sq_sqrt hι_nn, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : 0 ≤ Splus * L)] at hsq
    linarith
  have ham : W * Real.sqrt (postY M hA K Rstar ω tStar T 0) ≤
      (1 / 156 : ℝ) * postY M hA K Rstar ω tStar T 0 + 39 * W ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (postY M hA K Rstar ω tStar T 0) / 156 - W / 2) ^ 2 := sq_nonneg _
    have hr := Real.sq_sqrt hY0_nn
    -- Exact identity: (√Y / √78 - √78 * W)^2 >= 0 => 2 W √Y <= Y / 78 + 78 W^2
    have hsq2 : 0 ≤ (Real.sqrt (postY M hA K Rstar ω tStar T 0) - 78 * W) ^ 2 := sq_nonneg _
    nlinarith
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hMsw_nn : 0 ≤ Msw := Nat.cast_nonneg _
  have hrtS_nn : 0 ≤ Real.sqrt ((tStar : ℝ) * ι) := Real.sqrt_nonneg _
  have hI_nn : 0 ≤ (postI T : ℝ) := Nat.cast_nonneg _
  have hSL_nn : 0 ≤ Splus * L := by positivity
  have hIι_nn : 0 ≤ (postI T : ℝ) * ι := mul_nonneg hI_nn hι_nn
  dsimp only [W] at ham hW_sq
  linarith

-- Section 23: Lemma 3.8 (Sign-Free Variance Telescoping of Δ_m = Ṽ_m - V_star)

-- Step 1 of Lemma 3.8 (pointwise): bound |postEps u| at a single post-tStar step u
lemma lemma38_step1_pointwise {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T u : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hu : u ∈ Finset.Ico (smOvoTStar M hA K Rstar ω) T) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let ι := iotaFn S A K (Nat.log 2 T)
    let Splus : ℝ := (S : ℝ) + 1
    let s := stackState M.s₀ alg ω u
    let a := stackAction M.s₀ alg ω u
    let h := stackHist M.s₀ alg ω u
    let u₀ := smOvoStart hA M.s₀ M.r K Rstar ω u
    let nbar : ℝ := ((max (histVisitCount (stackHist M.s₀ alg ω u₀) s a) 1 : ℕ) : ℝ)
    |postEps M hA K Rstar ω u| ≤
      6 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι / nbar)) +
      3 * Real.sqrt (Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι / nbar)) +
      22 * Splus * Rstar * (ι / nbar) := by
  intro alg ι Splus s a h u₀ nbar
  have hR_pos : 0 < Rstar := by linarith
  have hSplus_ge2 : (2 : ℝ) ≤ Splus := by
    have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    dsimp only [Splus]; linarith
  have hinfo := smOvo_post_step_info M hS hA hreach hopt hK hR hRstar hev hgood_gt hu
  rcases hinfo with ⟨hι0_10, hι0_le, hE1, hE23, hfeas, _, ha_eq⟩
  let h₀ := stackHist M.s₀ alg ω u₀
  let Phat₀ := histEmpDist h₀ s a
  let ι₀ := iotaFn S A K (smOvoBlockIdx u₀)
  have hι0_1 : 1 ≤ ι₀ := by linarith
  have hnbar_pos : 0 < nbar := by dsimp only [nbar]; exact_mod_cast (show 0 < max _ 1 by omega)
  have hV_abs : ∀ y, |smOvoVtil hA M.s₀ M.r K Rstar h y| ≤ Rstar :=
    smOvoVtil_abs_le hA M.s₀ M.r K hR_pos.le h
  have hVstar_abs : ∀ y, |AugState.extZero M.Vstar y| ≤ Rstar := fun y => by
    cases y with
    | goal => simp [AugState.extZero]; linarith
    | state s' => exact le_trans (M.Rstar_ge_abs_Vstar hreach hA hopt s') hRstar
  have hDel_abs : ∀ y, |smOvoDelta M hA K Rstar h y| ≤ 2 * Rstar :=
    smOvoDelta_abs_le M hA hreach hopt K hR_pos.le hRstar h
  have hV_c := lemma31_part2_var_dot (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι0_1 hR_pos.le hE1 _ hV_abs
  have hDel_c := lemma31_part2_var_dot (M.P_isDist s a) (histEmpDist_isDist h₀ s a) hι0_1 (by positivity : 0 ≤ 2 * Rstar) hE1 _ hDel_abs
  dsimp only at hV_c hDel_c
  have hsplit_eps : postEps M hA K Rstar ω u =
      (smOvoVtil hA M.s₀ M.r K Rstar h (.state s) - M.r s a - dot Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h)) +
      (dot Phat₀ (AugState.extZero M.Vstar) - dot (M.P s a) (AugState.extZero M.Vstar)) +
      (dot Phat₀ (smOvoDelta M hA K Rstar h) - dot (M.P s a) (smOvoDelta M hA K Rstar h)) := by
    unfold postEps smOvoDelta dot
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have ht1 : |smOvoVtil hA M.s₀ M.r K Rstar h (.state s) - M.r s a - dot Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h)| ≤
      4 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
      (4 * Real.sqrt (2 * Splus) + 8) * Rstar * (ι₀ / nbar) := by
    have hC2 := hfeas.2.2.1 s
    rw [← ha_eq] at hC2
    change |smOvoVtil hA M.s₀ M.r K Rstar h (.state s) - M.r s a - dot Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h)| ≤
        2 * Real.sqrt 2 * Real.sqrt (varDist Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar) +
        8 * Rstar * ι₀ / nbar at hC2
    have harg : varDist Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar ≤
        2 * (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
          (2 * Real.sqrt Splus * Rstar * (ι₀ / nbar)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hV_c.2.1 (by positivity : 0 ≤ ι₀ / nbar)
      have hl : varDist Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar) =
          varDist Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h) * ι₀ / nbar := by ring
      have hr : (2 * varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) +
          4 * Splus * Rstar ^ 2 * ι₀ / nbar) * (ι₀ / nbar) =
          2 * (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
          (2 * Real.sqrt Splus * Rstar * (ι₀ / nbar)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Splus)]
        field_simp [hnbar_pos.ne']; ring
      linarith
    have hvarV_nn : 0 ≤ varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) := varDist_nonneg (M.P_isDist s a) _
    have hs := le_trans (Real.sqrt_le_sqrt harg) (sqrt_add_le_add_sqrt (by positivity) (sq_nonneg _))
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)] at hs
    have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2s : 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar))) =
        4 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) := by
      calc 2 * Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)))
          = 2 * (Real.sqrt 2) ^ 2 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) := by ring
        _ = 4 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) := by rw [hsq2]; ring
    have h2sS : 2 * Real.sqrt 2 * (2 * Real.sqrt Splus * Rstar * (ι₀ / nbar)) =
        4 * Real.sqrt (2 * Splus) * Rstar * (ι₀ / nbar) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have h8eq : 8 * Rstar * ι₀ / nbar = 8 * Rstar * (ι₀ / nbar) := by ring
    linarith
  have ht2 : |dot Phat₀ (AugState.extZero M.Vstar) - dot (M.P s a) (AugState.extZero M.Vstar)| ≤
      2 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
      2 * Real.sqrt (varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) +
      Rstar * (ι₀ / nbar) := by
    rcases hE23 with h0 | ⟨hE2, _⟩
    · have hn1 : nbar = 1 := by
        dsimp only [nbar]
        have h0' : histVisitCount (stackHist M.s₀ alg ω u₀) s a = 0 := h0
        rw [h0']; norm_num
      have hdot_b : ∀ {q : AugState S → ℝ}, IsDist q → |dot q (AugState.extZero M.Vstar)| ≤ Rstar := by
        intro q hq
        calc |dot q (AugState.extZero M.Vstar)| ≤ ∑ y : AugState S, |q y * AugState.extZero M.Vstar y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y : AugState S, q y * Rstar := Finset.sum_le_sum fun y _ => by
              rw [abs_mul, abs_of_nonneg (hq.1 y)]; exact mul_le_mul_of_nonneg_left (hVstar_abs y) (hq.1 y)
          _ = Rstar := by rw [← Finset.sum_mul, hq.2, one_mul]
      have h2R : |dot Phat₀ (AugState.extZero M.Vstar) - dot (M.P s a) (AugState.extZero M.Vstar)| ≤ 2 * Rstar :=
        le_trans (abs_sub _ _) (by linarith [hdot_b (histEmpDist_isDist h₀ s a), hdot_b (M.P_isDist s a)])
      rw [hn1, div_one]
      have hnn : 0 ≤ 2 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * ι₀) +
          2 * Real.sqrt (varDist (M.P s a) (smOvoDelta M hA K Rstar h) * ι₀) := by positivity
      nlinarith only [h2R, hι0_10, hR_pos, hnn]
    · dsimp only [EventE2] at hE2
      have hVstar_sub : AugState.extZero M.Vstar =
          fun y => smOvoVtil hA M.s₀ M.r K Rstar h y - smOvoDelta M hA K Rstar h y :=
        funext fun y => by unfold smOvoDelta; ring
      have hvar_split : varDist (M.P s a) (AugState.extZero M.Vstar) ≤
          2 * varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) +
          2 * varDist (M.P s a) (smOvoDelta M hA K Rstar h) := by
        rw [hVstar_sub]; exact varDist_sub_le (M.P_isDist s a) _ _
      have hsqrt_le : Real.sqrt (2 * varDist (M.P s a) (AugState.extZero M.Vstar) * ι₀ / nbar) ≤
          2 * Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
          2 * Real.sqrt (varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) := by
        have harg : 2 * varDist (M.P s a) (AugState.extZero M.Vstar) * ι₀ / nbar ≤
            4 * (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
            4 * (varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) := by
          have hm := mul_le_mul_of_nonneg_right hvar_split (by positivity : 0 ≤ 2 * (ι₀ / nbar))
          have h1 : 2 * varDist (M.P s a) (AugState.extZero M.Vstar) * ι₀ / nbar =
              varDist (M.P s a) (AugState.extZero M.Vstar) * (2 * (ι₀ / nbar)) := by ring
          have h2 : (2 * varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) +
              2 * varDist (M.P s a) (smOvoDelta M hA K Rstar h)) * (2 * (ι₀ / nbar)) =
              4 * (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) +
              4 * (varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) := by ring
          linarith
        have hs := le_trans (Real.sqrt_le_sqrt harg)
          (sqrt_add_le_add_sqrt
            (mul_nonneg (by norm_num) (mul_nonneg (varDist_nonneg (M.P_isDist s a) _) (by positivity)))
            (mul_nonneg (by norm_num) (mul_nonneg (varDist_nonneg (M.P_isDist s a) _) (by positivity))))
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
        exact hs
      have htail : 2 * Rstar * ι₀ / (3 * nbar) ≤ Rstar * (ι₀ / nbar) := by
        have : 2 * Rstar * ι₀ / (3 * nbar) = (2 / 3) * (Rstar * (ι₀ / nbar)) := by ring
        have hnn : 0 ≤ Rstar * (ι₀ / nbar) := by positivity
        linarith
      change |dot Phat₀ (AugState.extZero M.Vstar) - dot (M.P s a) (AugState.extZero M.Vstar)| ≤
        Real.sqrt (2 * varDist (M.P s a) (AugState.extZero M.Vstar) * ι₀ / nbar) + 2 * Rstar * ι₀ / (3 * nbar) at hE2
      linarith
  have ht3 : |dot Phat₀ (smOvoDelta M hA K Rstar h) - dot (M.P s a) (smOvoDelta M hA K Rstar h)| ≤
      Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) +
      12 * Splus * Rstar * (ι₀ / nbar) := by
    have h1 := hDel_c.2.2.1
    rw [show 2 * Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * ι₀ / nbar =
      2 * (Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h12 : 6 * Splus * (2 * Rstar) * ι₀ / nbar = 12 * Splus * Rstar * (ι₀ / nbar) := by ring
    linarith
  have hcoef_Del : 2 * Real.sqrt (varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) +
      Real.sqrt 2 * Real.sqrt (Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) ≤
      3 * Real.sqrt (Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) := by
    have hpull : Real.sqrt (Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) =
        Real.sqrt Splus * Real.sqrt (varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) := by
      rw [mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ Splus)]
    rw [hpull]
    have h2le : 2 + Real.sqrt 2 * Real.sqrt Splus ≤ 3 * Real.sqrt Splus := by
      have hs2 : Real.sqrt 2 ≤ Real.sqrt Splus := Real.sqrt_le_sqrt hSplus_ge2
      have hs2_lt : Real.sqrt 2 ≤ 3 / 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 3 / 2 := Real.sqrt_sq (by norm_num)
      have hsqS : 2 ≤ (Real.sqrt Splus) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; exact hSplus_ge2
      have hrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [hs2, hs2_lt, hsqS, hrt2, Real.sqrt_nonneg Splus, Real.sqrt_nonneg 2]
    have hmul := mul_le_mul_of_nonneg_right h2le (Real.sqrt_nonneg (varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)))
    linarith
  have hcoef_L : 4 * Real.sqrt (2 * Splus) + 8 + 1 + 12 * Splus ≤ 22 * Splus := by
    have hsq : Real.sqrt (2 * Splus) ≤ Splus := by
      calc Real.sqrt (2 * Splus) ≤ Real.sqrt (Splus ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hSplus_ge2])
        _ = Splus := Real.sqrt_sq (by positivity)
    linarith
  have hι_div : ι₀ / nbar ≤ ι / nbar := div_le_div_of_nonneg_right hι0_le hnbar_pos.le
  have hm1 : Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι₀ / nbar)) ≤
      Real.sqrt (varDist (M.P s a) (smOvoVtil hA M.s₀ M.r K Rstar h) * (ι / nbar)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_div (varDist_nonneg (M.P_isDist s a) _))
  have hm2 : Real.sqrt (Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι₀ / nbar)) ≤
      Real.sqrt (Splus * varDist (M.P s a) (smOvoDelta M hA K Rstar h) * (ι / nbar)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hι_div
      (mul_nonneg (by positivity) (varDist_nonneg (M.P_isDist s a) _)))
  have htri : |postEps M hA K Rstar ω u| ≤
      |smOvoVtil hA M.s₀ M.r K Rstar h (.state s) - M.r s a - dot Phat₀ (smOvoVtil hA M.s₀ M.r K Rstar h)| +
      |dot Phat₀ (AugState.extZero M.Vstar) - dot (M.P s a) (AugState.extZero M.Vstar)| +
      |dot Phat₀ (smOvoDelta M hA K Rstar h) - dot (M.P s a) (smOvoDelta M hA K Rstar h)| := by
    rw [hsplit_eps]
    exact le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
  have hRι_nn : 0 ≤ Rstar * (ι₀ / nbar) := by positivity
  linarith [mul_le_mul_of_nonneg_right hcoef_L hRι_nn,
    mul_le_mul_of_nonneg_left hι_div (by positivity : 0 ≤ 22 * Splus * Rstar)]

-- Step 1 of Lemma 3.8: Bounding postE in terms of sqrt(D_V * L) and sqrt(S+ * D_Delta * L)
lemma lemma38_step1 {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (_hTgt : smOvoTStar M hA K Rstar ω < T) :
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let L := smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T ι
    let Splus : ℝ := (S : ℝ) + 1
    postE M hA K Rstar ω tStar T ≤
      6 * Real.sqrt (postDV M hA K Rstar ω tStar T * L) +
      3 * Real.sqrt (Splus * postDDelta M hA K Rstar ω tStar T * L) +
      22 * Splus * Rstar * L := by
  intro tStar ι L Splus
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hsum := Finset.sum_le_sum (s := Finset.Ico tStar T) fun u hu =>
    lemma38_step1_pointwise M hS hA hreach hopt hK hR hRstar hev hgood_gt (T := T) hu
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change postE M hA K Rstar ω tStar T ≤
      6 * (∑ u ∈ Finset.Ico tStar T,
        Real.sqrt (varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) *
          (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
            (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)))) +
      3 * (∑ u ∈ Finset.Ico tStar T,
        Real.sqrt (Splus * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
          (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u)) *
          (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
            (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ)))) +
      22 * Splus * Rstar * L at hsum
  have hcs1 : ∑ u ∈ Finset.Ico tStar T,
      Real.sqrt (varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u)) *
        (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
          (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ))) ≤
      Real.sqrt (postDV M hA K Rstar ω tStar T * L) :=
    finset_sum_sqrt_mul_le (Finset.Ico tStar T) _ _ (fun _ _ => varDist_nonneg (M.P_isDist _ _) _)
      (fun _ _ => by positivity)
  have hcs2 : ∑ u ∈ Finset.Ico tStar T,
      Real.sqrt (Splus * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u)) *
        (ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
          (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ))) ≤
      Real.sqrt (Splus * postDDelta M hA K Rstar ω tStar T * L) := by
    have h := finset_sum_sqrt_mul_le (Finset.Ico tStar T)
      (fun u => Splus * varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u)))
      (fun u => ι / ((max (histVisitCount (stackHist M.s₀ alg ω (smOvoStart hA M.s₀ M.r K Rstar ω u))
        (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) 1 : ℕ) : ℝ))
      (fun _ _ => mul_nonneg (by positivity) (varDist_nonneg (M.P_isDist _ _) _))
      (fun _ _ => by positivity)
    rw [← Finset.mul_sum] at h
    exact h
  change postE M hA K Rstar ω tStar T ≤ _ at hsum
  linarith

-- Step 2 of Lemma 3.8: Bounding postReg (3.4) and postGap (3.5)
lemma lemma38_step2 {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let Msw : ℝ := (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
    postReg M hA K Rstar ω tStar T ≤
      postE M hA K Rstar ω tStar T + 4 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
        2 * Rstar * Msw + 8 * Rstar * Real.sqrt ((tStar : ℝ) * ι) + 8 * Rstar * ι ∧
    postGap M hreach hA K Rstar ω tStar T ≤
      postE M hA K Rstar ω tStar T + 10 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
        6 * Real.sqrt (postDDelta M hA K Rstar ω tStar T * ι) +
        2 * Rstar * Msw + 16 * Rstar * Real.sqrt ((tStar : ℝ) * ι) + 18 * Rstar * ι := by
  intro tStar ι Msw
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  have hR_pos : 0 < Rstar := by linarith
  have hι10 : 10 ≤ ι := iotaFn_ge_ten hS hA hK _
  have hι_nn : 0 ≤ ι := by linarith
  have hres := stack_ep_reset_card M.s₀ alg ω hK hTau hTgt
  have hDV_nn : 0 ≤ postDV M hA K Rstar ω tStar T :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hDDel_nn : 0 ≤ postDDelta M hA K Rstar ω tStar T :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  -- Part A: postReg bound (3.4) via Vtil telescoping + Freedman for Z^{(V)}
  have hreg_bound : postReg M hA K Rstar ω tStar T ≤
      postE M hA K Rstar ω tStar T + 4 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
        2 * Rstar * Msw + 8 * Rstar * Real.sqrt ((tStar : ℝ) * ι) + 8 * Rstar * ι := by
    have htele := smOvo_telescoping hA M.s₀ M.r K Rstar ω
      (fun u => smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u))
      (fun _ => rfl)
      (fun u hs => by
        funext y; dsimp only [smOvoVtil, alg]
        rw [smOvoTripleOfHist_depends_on_start hA M.s₀ M.r K Rstar ω hs])
      hTgt hres.1
    -- Every episode reset u ∈ Ico tStar (T - 1) has Vstar s₀ <= Vtil (u + 1) s₀ by Lemma 3.4!
    have hep_opt : ((K - 1 - stackEpDone M.s₀ alg ω tStar : ℕ) : ℝ) * M.Vstar M.s₀ ≤
        ∑ u ∈ (Finset.Ico tStar (T - 1)).filter (fun u => stackNext M.s₀ alg ω u = .goal),
          smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω (u + 1)) (.state M.s₀) := by
      rw [← hres.2.1, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu_ico := (Finset.mem_filter.mp hu).1
      have hu1_ico : u + 1 ∈ Finset.Ico tStar T :=
        Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hu_ico).1; omega,
          by have := (Finset.mem_Ico.mp hu_ico).2; omega⟩
      exact (smOvo_post_step_info M hS hA hreach hopt hK hR hRstar hev hgood_gt hu1_ico).2.2.2.2.2.1
    -- Switch terms bounded by 2 * Rstar * Msw
    have hsw_le : -(∑ u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω),
        (smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω (u + 1)) (.state (stackState M.s₀ alg ω (u + 1))) -
          smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω (u + 1))))) ≤
        2 * Rstar * Msw := by
      rw [← Finset.sum_neg_distrib]
      have hsub : (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω) ⊆
          (Finset.Ico tStar T).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.sub_le T 1))
      calc ∑ u ∈ _, _ ≤ ∑ _u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω), (2 * Rstar) :=
            Finset.sum_le_sum fun u _ => by
              have h1 := abs_le.mp (smOvoVtil_abs_le hA M.s₀ M.r K hR_pos.le (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω (u + 1))))
              have h2 := abs_le.mp (smOvoVtil_abs_le hA M.s₀ M.r K hR_pos.le (stackHist M.s₀ alg ω (u + 1)) (.state (stackState M.s₀ alg ω (u + 1))))
              linarith
        _ ≤ ∑ _u ∈ (Finset.Ico tStar T).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω), (2 * Rstar) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 2 * Rstar * Msw := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    -- Step decomposition: Vtil(s_u) - Vtil(s'_u) - r_u = postEps u + xiV u
    have hstep_dec : ∑ u ∈ Finset.Ico tStar T,
          (smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u)) -
            smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) -
          ∑ u ∈ Finset.Ico tStar T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u) =
        (∑ u ∈ Finset.Ico tStar T, postEps M hA K Rstar ω u) +
        (∑ u ∈ Finset.Ico tStar T, xiV M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
        (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
      unfold postEps xiV adaptedMartDiff; rw [if_pos hltK]
      dsimp only [alg, stackState, stackAction, stackHist]; ring
    -- Freedman bound on Z^{(V)}
    have hfrV := smOvo_post_mart_V M hS hA hK hR hgood_gt hTau hTgt
    have hE_le : ∑ u ∈ Finset.Ico tStar T, postEps M hA K Rstar ω u ≤ postE M hA K Rstar ω tStar T :=
      Finset.sum_le_sum fun u _ => le_abs_self _
    unfold postReg; linarith
  -- Part B: postGap bound (3.5) via Vstar telescoping + Freedman for Z^{(\star)}
  have hgap_bound : postGap M hreach hA K Rstar ω tStar T ≤
      postE M hA K Rstar ω tStar T + 10 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
        6 * Real.sqrt (postDDelta M hA K Rstar ω tStar T * ι) +
        2 * Rstar * Msw + 16 * Rstar * Real.sqrt ((tStar : ℝ) * ι) + 18 * Rstar * ι := by
    have htele := smOvo_telescoping hA M.s₀ M.r K Rstar ω
      (fun _ => AugState.extZero M.Vstar) (fun _ => rfl) (fun _ _ => rfl) hTgt hres.1
    simp only [sub_self, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at htele
    have hcard_eq : ((Finset.Ico tStar (T - 1)).filter (fun u => stackNext M.s₀ alg ω u = .goal)).card =
        K - 1 - stackEpDone M.s₀ alg ω tStar := hres.2.1
    rw [hcard_eq] at htele
    have hgap_step : ∀ u ∈ Finset.Ico tStar T,
        M.bellmanGap hreach hA (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u) =
        (AugState.extZero M.Vstar (.state (stackState M.s₀ alg ω u)) -
          AugState.extZero M.Vstar (stackNext M.s₀ alg ω u)) -
        M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u) +
        xiStar M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) := fun u hu => by
      have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
        (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
      have hVeq : M.bellmanFixedPoint hreach hA = M.Vstar :=
        funext fun s => ((M.prop11_exists_optimal hreach hA).choose_spec.2.1 s).symm
      unfold SignedSSP.bellmanGap xiStar adaptedMartDiff
      rw [if_pos hltK, hVeq]
      dsimp only [AugState.extZero, alg, stackState, stackAction, stackHist]; ring
    have hgap_eq : postGap M hreach hA K Rstar ω tStar T =
        M.Vstar (stackState M.s₀ alg ω tStar) +
        ((K - 1 - stackEpDone M.s₀ alg ω tStar : ℕ) : ℝ) * M.Vstar M.s₀ -
        (∑ u ∈ Finset.Ico tStar T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) +
        ∑ u ∈ Finset.Ico tStar T, xiStar M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) := by
      unfold postGap
      rw [Finset.sum_congr rfl hgap_step, Finset.sum_add_distrib, Finset.sum_sub_distrib, htele]
      dsimp only [AugState.extZero]
    have hdiff_init : M.Vstar (stackState M.s₀ alg ω tStar) -
        smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω tStar) (.state (stackState M.s₀ alg ω tStar)) ≤
        2 * Rstar := by
      have h1 := abs_le.mp (le_trans (M.Rstar_ge_abs_Vstar hreach hA hopt (stackState M.s₀ alg ω tStar)) hRstar)
      have h2 := abs_le.mp (smOvoVtil_abs_le hA M.s₀ M.r K hR_pos.le (stackHist M.s₀ alg ω tStar) (.state (stackState M.s₀ alg ω tStar)))
      linarith
    have hfrS := smOvo_post_mart_Star M hS hA hreach hopt hK hR hRstar hgood_gt hTau hTgt
    have h2R_le : 2 * Rstar ≤ 2 * Rstar * ι := by nlinarith
    unfold postReg at hreg_bound
    linarith
  exact ⟨hreg_bound, hgap_bound⟩

-- Step 3 of Lemma 3.8: Sign-free Delta variance telescoping bound (eq. 3.6)
lemma lemma38_step3_DDelta {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let Msw : ℝ := (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
    postDDelta M hA K Rstar ω tStar T ≤
      16 * Rstar * postE M hA K Rstar ω tStar T +
      80 * Rstar * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
      24 * Rstar ^ 2 * Msw +
      160 * Rstar ^ 2 * Real.sqrt ((tStar : ℝ) * ι) +
      1776 * Rstar ^ 2 * ι := by
  intro tStar ι Msw
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  have hR_pos : 0 < Rstar := by linarith
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hDDel_nn : 0 ≤ postDDelta M hA K Rstar ω tStar T :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hstep2 := lemma38_step2 M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
  have hDel_abs : ∀ u y, |smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) y| ≤ 2 * Rstar :=
    fun u y => smOvoDelta_abs_le M hA hreach hopt K hR_pos.le hRstar _ y
  have hDDel_step : ∀ u ∈ Finset.Ico tStar T,
      varDist (M.P (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
        (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u)) ≤
      ((smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) ^ 2 -
        (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u))) ^ 2) +
      xiDelta M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) +
      4 * Rstar * |postEps M hA K Rstar ω u| +
      4 * Rstar * M.bellmanGap hreach hA (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u) := by
    intro u hu
    let s := stackState M.s₀ alg ω u
    let a := stackAction M.s₀ alg ω u
    let h := stackHist M.s₀ alg ω u
    have hid := lemma36_part1 (M.P_isDist s a) (.state s) (smOvoDelta M hA K Rstar h)
    have hltK : (stackTrace M.s₀ alg ω u).2.1 < K :=
      (nat_lt_stackTau_iff M.s₀ alg K ω u).mp (by rw [hTau]; exact_mod_cast (Finset.mem_Ico.mp hu).2)
    have hxi_eq : xiDelta M hA K Rstar u (stackTrace M.s₀ alg ω u) (stackNext M.s₀ alg ω u) =
        dot (M.P s a) (fun y => (smOvoDelta M hA K Rstar h y) ^ 2) -
        (smOvoDelta M hA K Rstar h (stackNext M.s₀ alg ω u)) ^ 2 := by
      unfold xiDelta adaptedMartDiff; rw [if_pos hltK]
      dsimp only [alg, s, a, h, stackState, stackAction, stackHist]; ring
    have hcancel : smOvoDelta M hA K Rstar h (.state s) - dot (M.P s a) (smOvoDelta M hA K Rstar h) =
        postEps M hA K Rstar ω u - M.bellmanGap hreach hA s a := by
      have hVeq : M.bellmanFixedPoint hreach hA = M.Vstar :=
        funext fun s' => ((M.prop11_exists_optimal hreach hA).choose_spec.2.1 s').symm
      unfold postEps SignedSSP.bellmanGap smOvoDelta dot
      rw [hVeq]; simp_rw [mul_sub, Finset.sum_sub_distrib]; dsimp only [AugState.extZero]; ring
    have hsum_abs : |smOvoDelta M hA K Rstar h (.state s) + dot (M.P s a) (smOvoDelta M hA K Rstar h)| ≤ 4 * Rstar := by
      have hdot_b : |dot (M.P s a) (smOvoDelta M hA K Rstar h)| ≤ 2 * Rstar := by
        calc |dot (M.P s a) (smOvoDelta M hA K Rstar h)|
            ≤ ∑ y : AugState S, |M.P s a y * smOvoDelta M hA K Rstar h y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ y : AugState S, M.P s a y * (2 * Rstar) := Finset.sum_le_sum fun y _ => by
              rw [abs_mul, abs_of_nonneg (M.P_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_left (hDel_abs u y) (M.P_nonneg _ _ _)
          _ = 2 * Rstar := by rw [← Finset.sum_mul, M.P_sum, one_mul]
      exact le_trans (abs_add_le _ _) (by linarith [hDel_abs u (.state s)])
    have hgap_nn := M.bellmanGap_nonneg hreach hA s a
    have hdiff_abs : |smOvoDelta M hA K Rstar h (.state s) - dot (M.P s a) (smOvoDelta M hA K Rstar h)| ≤
        |postEps M hA K Rstar ω u| + M.bellmanGap hreach hA s a := by
      rw [hcancel]
      exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg hgap_nn])
    have hprod_le : (smOvoDelta M hA K Rstar h (.state s) + dot (M.P s a) (smOvoDelta M hA K Rstar h)) *
        (smOvoDelta M hA K Rstar h (.state s) - dot (M.P s a) (smOvoDelta M hA K Rstar h)) ≤
        4 * Rstar * (|postEps M hA K Rstar ω u| + M.bellmanGap hreach hA s a) := by
      calc _ ≤ |(smOvoDelta M hA K Rstar h (.state s) + dot (M.P s a) (smOvoDelta M hA K Rstar h)) *
              (smOvoDelta M hA K Rstar h (.state s) - dot (M.P s a) (smOvoDelta M hA K Rstar h))| := le_abs_self _
        _ = |smOvoDelta M hA K Rstar h (.state s) + dot (M.P s a) (smOvoDelta M hA K Rstar h)| *
              |smOvoDelta M hA K Rstar h (.state s) - dot (M.P s a) (smOvoDelta M hA K Rstar h)| := abs_mul _ _
        _ ≤ (4 * Rstar) * (|postEps M hA K Rstar ω u| + M.bellmanGap hreach hA s a) :=
            mul_le_mul hsum_abs hdiff_abs (abs_nonneg _) (by positivity)
    rw [hxi_eq]; linarith
  have hsum_Del := Finset.sum_le_sum hDDel_step
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_Del
  have htele_Del : ∑ u ∈ Finset.Ico tStar T,
      ((smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) ^ 2 -
        (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u))) ^ 2) ≤
      4 * Rstar ^ 2 * Msw := by
    have hres := stack_ep_reset_card M.s₀ alg ω hK hTau hTgt
    have htele := smOvo_telescoping hA M.s₀ M.r K Rstar ω
      (fun u y => (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) y) ^ 2)
      (fun u => by simp [smOvoDelta, smOvoVtil, AugState.extZero])
      (fun u hs => by
        funext y; dsimp only [smOvoDelta, smOvoVtil, alg]
        rw [smOvoTripleOfHist_depends_on_start hA M.s₀ M.r K Rstar ω hs])
      hTgt hres.1
    have hneg : ∑ u ∈ Finset.Ico tStar T,
        ((smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) ^ 2 -
          (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u))) ^ 2) =
        -(∑ u ∈ Finset.Ico tStar T,
          ((smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω u))) ^ 2 -
            (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (stackNext M.s₀ alg ω u)) ^ 2)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hneg, htele]
    have hsq_b : ∀ u s', (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (.state s')) ^ 2 ≤ 4 * Rstar ^ 2 :=
      fun u s' => by
        have hb := hDel_abs u (.state s')
        nlinarith [sq_abs (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (.state s')),
          abs_nonneg (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (.state s'))]
    have hsub : (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω) ⊆
        (Finset.Ico tStar T).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω) :=
      Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.sub_le T 1))
    have hsw : -(∑ u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω),
        ((smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω (u + 1)) (.state (stackState M.s₀ alg ω (u + 1)))) ^ 2 -
          (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω u) (.state (stackState M.s₀ alg ω (u + 1)))) ^ 2)) ≤
        4 * Rstar ^ 2 * Msw := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ u ∈ _, _ ≤ ∑ _u ∈ (Finset.Ico tStar (T - 1)).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω), (4 * Rstar ^ 2) :=
            Finset.sum_le_sum fun u _ => by linarith [hsq_b u (stackState M.s₀ alg ω (u + 1)), sq_nonneg (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω (u + 1)) (.state (stackState M.s₀ alg ω (u + 1))))]
        _ ≤ ∑ _u ∈ (Finset.Ico tStar T).filter (smOvoIsSwitch hA M.s₀ M.r K Rstar ω), (4 * Rstar ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 4 * Rstar ^ 2 * Msw := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    have hep : 0 ≤ ∑ u ∈ (Finset.Ico tStar (T - 1)).filter (fun u => stackNext M.s₀ alg ω u = .goal),
        (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω (u + 1)) (.state M.s₀)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [sq_nonneg (smOvoDelta M hA K Rstar (stackHist M.s₀ alg ω tStar) (.state (stackState M.s₀ alg ω tStar)))]
  have hmart_Del := smOvo_post_mart_Delta M hS hA hreach hopt hK hR hRstar hgood_gt hTau hTgt
  have hpre_D : postDDelta M hA K Rstar ω tStar T ≤
      8 * Rstar * postE M hA K Rstar ω tStar T +
      40 * Rstar * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
      40 * Rstar * Real.sqrt (postDDelta M hA K Rstar ω tStar T * ι) +
      12 * Rstar ^ 2 * Msw +
      80 * Rstar ^ 2 * Real.sqrt ((tStar : ℝ) * ι) +
      88 * Rstar ^ 2 * ι := by
    have h4g := mul_le_mul_of_nonneg_left hstep2.2 (by positivity : 0 ≤ 4 * Rstar)
    change postDDelta M hA K Rstar ω tStar T ≤ _ at hsum_Del
    change _ ≤ _ + 4 * Rstar * postE M hA K Rstar ω tStar T + 4 * Rstar * postGap M hreach hA K Rstar ω tStar T at hsum_Del
    linarith
  have ham_D : 40 * Rstar * Real.sqrt (postDDelta M hA K Rstar ω tStar T * ι) ≤
      (1 / 2) * postDDelta M hA K Rstar ω tStar T + 800 * Rstar ^ 2 * ι := by
    have hsq : 0 ≤ (Real.sqrt (postDDelta M hA K Rstar ω tStar T) - 40 * Rstar * Real.sqrt ι) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul hDDel_nn]
    have h1 := Real.sq_sqrt hDDel_nn
    have h2 := Real.sq_sqrt hι_nn
    nlinarith
  linarith

-- Pure-real algebraic closure for Step 4 of Lemma 3.8 (zero unfolding overhead!)
lemma lemma38_close_algebra {E DV DDel L Splus Rstar Msw rtS ι : ℝ}
    (hE : 0 ≤ E) (hDV : 0 ≤ DV) (hL : 0 ≤ L) (hS : 2 ≤ Splus)
    (hR : 0 < Rstar) (hMsw : 0 ≤ Msw) (hrtS : 0 ≤ rtS) (hι : 0 ≤ ι)
    (hstep1 : E ≤ 6 * Real.sqrt (DV * L) + 3 * Real.sqrt (Splus * DDel * L) + 22 * Splus * Rstar * L)
    (h36 : DDel ≤ 16 * Rstar * E + 80 * Rstar * Real.sqrt (DV * ι) +
      24 * Rstar ^ 2 * Msw + 160 * Rstar ^ 2 * rtS + 1776 * Rstar ^ 2 * ι) :
    E ≤ 14 * Real.sqrt (DV * L) + 1856 * Splus * Rstar * L + 186 * Splus * Rstar * ι +
      6 * Rstar * Msw + 12 * Rstar * rtS := by
  have hS_nn : 0 ≤ Splus := by linarith
  have hR_nn : 0 ≤ Rstar := hR.le
  have hSDelL : 3 * Real.sqrt (Splus * DDel * L) ≤
      (1 / 2) * E + Real.sqrt (DV * L) +
      (72 + 90 + 18 + 60 + 666) * Splus * Rstar * L +
      (90 * Splus + 6) * Rstar * ι + 3 * Rstar * Msw + 6 * Rstar * rtS := by
    have hmul := mul_le_mul_of_nonneg_left h36 (mul_nonneg hS_nn hL)
    have hrew_arg : Splus * DDel * L = Splus * L * DDel := by ring
    rw [hrew_arg]
    have hsplit5 : Real.sqrt (Splus * L * (16 * Rstar * E + 80 * Rstar * Real.sqrt (DV * ι) +
        24 * Rstar ^ 2 * Msw + 160 * Rstar ^ 2 * rtS + 1776 * Rstar ^ 2 * ι)) ≤
        Real.sqrt (16 * Splus * Rstar * L * E) +
        Real.sqrt (80 * Splus * Rstar * L * Real.sqrt (DV * ι)) +
        Real.sqrt (24 * Splus * Rstar ^ 2 * L * Msw) +
        Real.sqrt (160 * Splus * Rstar ^ 2 * L * rtS) +
        Real.sqrt (1776 * Splus * Rstar ^ 2 * L * ι) := by
      have heq : Splus * L * (16 * Rstar * E + 80 * Rstar * Real.sqrt (DV * ι) +
          24 * Rstar ^ 2 * Msw + 160 * Rstar ^ 2 * rtS + 1776 * Rstar ^ 2 * ι) =
          (16 * Splus * Rstar * L * E + 80 * Splus * Rstar * L * Real.sqrt (DV * ι) +
          24 * Splus * Rstar ^ 2 * L * Msw) +
          (160 * Splus * Rstar ^ 2 * L * rtS + 1776 * Splus * Rstar ^ 2 * L * ι) := by ring
      rw [heq]
      have h1 := sqrt_add_le_add_sqrt
        (by positivity : 0 ≤ 16 * Splus * Rstar * L * E + 80 * Splus * Rstar * L * Real.sqrt (DV * ι) +
          24 * Splus * Rstar ^ 2 * L * Msw)
        (by positivity : 0 ≤ 160 * Splus * Rstar ^ 2 * L * rtS + 1776 * Splus * Rstar ^ 2 * L * ι)
      have h2 := sqrt_add3_le
        (by positivity : 0 ≤ 16 * Splus * Rstar * L * E)
        (by positivity : 0 ≤ 80 * Splus * Rstar * L * Real.sqrt (DV * ι))
        (by positivity : 0 ≤ 24 * Splus * Rstar ^ 2 * L * Msw)
      have h3 := sqrt_add_le_add_sqrt
        (by positivity : 0 ≤ 160 * Splus * Rstar ^ 2 * L * rtS)
        (by positivity : 0 ≤ 1776 * Splus * Rstar ^ 2 * L * ι)
      linarith
    have ha1 : 3 * Real.sqrt (16 * Splus * Rstar * L * E) ≤
        (1 / 2) * E + 72 * Splus * Rstar * L := by
      have hsq : 0 ≤ (Real.sqrt E - 12 * Real.sqrt (Splus * Rstar * L)) ^ 2 := sq_nonneg _
      have hr1 := Real.sq_sqrt hE
      have hr2 := Real.sq_sqrt (by positivity : 0 ≤ Splus * Rstar * L)
      rw [show 16 * Splus * Rstar * L * E = 4 ^ 2 * (Splus * Rstar * L * E) by ring,
        Real.sqrt_mul (sq_nonneg 4), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by positivity : 0 ≤ Splus * Rstar * L)]
      nlinarith
    have ha2 : 3 * Real.sqrt (80 * Splus * Rstar * L * Real.sqrt (DV * ι)) ≤
        Real.sqrt (DV * L) + 90 * Splus * Rstar * L + 90 * Splus * Rstar * ι := by
      have hrew2 : 3 * Real.sqrt (80 * Splus * Rstar * L * Real.sqrt (DV * ι)) =
          Real.sqrt ((720 * (Splus * Rstar * Real.sqrt (L * ι))) * Real.sqrt (DV * L)) := by
        rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (sq_nonneg 3)]
        congr 1
        have hsqL : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL).symm
        rw [Real.sqrt_mul hDV ι, Real.sqrt_mul hL ι, Real.sqrt_mul hDV L]
        conv_lhs => rw [hsqL]
        ring
      rw [hrew2]
      have ham1 := amgm_sqrt_mul (a := Real.sqrt (DV * L))
        (b := 720 * (Splus * Rstar * Real.sqrt (L * ι))) (t := 2)
        (Real.sqrt_nonneg _) (by positivity) (by norm_num)
      rw [mul_comm] at ham1
      have ham2 := amgm_sqrt_mul (a := L) (b := ι) (t := 1) hL hι zero_lt_one
      have h180 : 180 * (Splus * Rstar * Real.sqrt (L * ι)) ≤
          90 * Splus * Rstar * L + 90 * Splus * Rstar * ι := by
        nlinarith [mul_le_mul_of_nonneg_left ham2 (by positivity : 0 ≤ 180 * Splus * Rstar)]
      linarith
    have ha3 : 3 * Real.sqrt (24 * Splus * Rstar ^ 2 * L * Msw) ≤
        18 * Splus * Rstar * L + 3 * Rstar * Msw := by
      have harg : (3 * Real.sqrt (24 * Splus * Rstar ^ 2 * L * Msw)) ^ 2 ≤
          (18 * Splus * Rstar * L + 3 * Rstar * Msw) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [sq_nonneg (18 * Splus * Rstar * L - 3 * Rstar * Msw)]
      have hnn : 0 ≤ 18 * Splus * Rstar * L + 3 * Rstar * Msw := by positivity
      have hnnL : 0 ≤ 3 * Real.sqrt (24 * Splus * Rstar ^ 2 * L * Msw) := by positivity
      nlinarith only [harg, hnn, hnnL]
    have ha4 : 3 * Real.sqrt (160 * Splus * Rstar ^ 2 * L * rtS) ≤
        60 * Splus * Rstar * L + 6 * Rstar * rtS := by
      have harg : (3 * Real.sqrt (160 * Splus * Rstar ^ 2 * L * rtS)) ^ 2 ≤
          (60 * Splus * Rstar * L + 6 * Rstar * rtS) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [sq_nonneg (60 * Splus * Rstar * L - 6 * Rstar * rtS)]
      have hnn : 0 ≤ 60 * Splus * Rstar * L + 6 * Rstar * rtS := by positivity
      have hnnL : 0 ≤ 3 * Real.sqrt (160 * Splus * Rstar ^ 2 * L * rtS) := by positivity
      nlinarith only [harg, hnn, hnnL]
    have ha5 : 3 * Real.sqrt (1776 * Splus * Rstar ^ 2 * L * ι) ≤
        666 * Splus * Rstar * L + 6 * Rstar * ι := by
      have harg : (3 * Real.sqrt (1776 * Splus * Rstar ^ 2 * L * ι)) ^ 2 ≤
          (666 * Splus * Rstar * L + 6 * Rstar * ι) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [sq_nonneg (666 * Splus * Rstar * L - 6 * Rstar * ι)]
      have hnn : 0 ≤ 666 * Splus * Rstar * L + 6 * Rstar * ι := by positivity
      have hnnL : 0 ≤ 3 * Real.sqrt (1776 * Splus * Rstar ^ 2 * L * ι) := by positivity
      nlinarith only [harg, hnn, hnnL]
    have hsqrt_mono := Real.sqrt_le_sqrt hmul
    linarith
  have h93 : (90 * Splus + 6) * Rstar * ι ≤ 93 * Splus * Rstar * ι := by
    have h1 : 90 * Splus + 6 ≤ 93 * Splus := by linarith
    have hRι : 0 ≤ Rstar * ι := mul_nonneg hR_nn hι
    nlinarith [mul_le_mul_of_nonneg_right h1 hRι]
  linarith

-- Step 4 of Lemma 3.8 (Complete): Closing the (E, D_Delta) system
theorem lemma38_eliminating_sqrt_S {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (hTgt : smOvoTStar M hA K Rstar ω < T) :
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let L := smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T ι
    let Msw : ℝ := (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
    let Splus : ℝ := (S : ℝ) + 1
    postE M hA K Rstar ω tStar T ≤
      14 * Real.sqrt (postDV M hA K Rstar ω tStar T * L) +
      1856 * Splus * Rstar * L + 186 * Splus * Rstar * ι +
      6 * Rstar * Msw + 12 * Rstar * Real.sqrt ((tStar : ℝ) * ι) ∧
    postReg M hA K Rstar ω tStar T ≤
      postE M hA K Rstar ω tStar T + 4 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
      2 * Rstar * Msw + 8 * Rstar * Real.sqrt ((tStar : ℝ) * ι) + 8 * Rstar * ι := by
  intro tStar ι L Msw Splus
  have hι_nn : 0 ≤ ι := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  have hSplus_ge2 : (2 : ℝ) ≤ Splus := by
    have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    dsimp only [Splus]; linarith
  have hDV_nn : 0 ≤ postDV M hA K Rstar ω tStar T :=
    Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _
  have hE_nn : 0 ≤ postE M hA K Rstar ω tStar T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hstep1 := lemma38_step1 M hS hA hreach hopt hK hR hRstar hev hgood_gt hTgt
  have hstep2 := lemma38_step2 M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
  have h36_Del := lemma38_step3_DDelta M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
  exact ⟨lemma38_close_algebra hE_nn hDV_nn hL_nn hSplus_ge2 (by linarith) (Nat.cast_nonneg _)
    (Real.sqrt_nonneg _) hι_nn hstep1 h36_Del, hstep2.1⟩

end FrontierRL.SignedSSP387

-- ===== Stage5_Theorem2.lean =====
namespace FrontierRL.SignedSSP387

-- Section 24: Logarithmic Factor Lambda(x), Elementary Bounds, and Tangent-Line Concavity

noncomputable def lambdaFn (S A K : ℕ) (x : ℝ) : ℝ :=
  Real.log (Real.exp 6 + 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * x)

noncomputable def lambdaMax {S A : ℕ} (M : SignedSSP S A) (K : ℕ) : ℝ :=
  lambdaFn S A K ((K : ℝ) * M.Tmax)

lemma lambdaMax_eq {S A : ℕ} (M : SignedSSP S A) (K : ℕ) :
    lambdaMax M K = Real.log (Real.exp 6 + 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) ^ 2 * M.Tmax) := by
  unfold lambdaMax lambdaFn; congr 1; ring

lemma lambdaFn_ge_six (S A K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    6 ≤ lambdaFn S A K x := by
  unfold lambdaFn
  calc (6 : ℝ) = Real.log (Real.exp 6) := (Real.log_exp 6).symm
    _ ≤ Real.log (Real.exp 6 + 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * x) :=
      Real.log_le_log (Real.exp_pos 6) (by linarith [show (0 : ℝ) ≤ 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * x by positivity])

lemma lambdaFn_mono (S A K : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    lambdaFn S A K x ≤ lambdaFn S A K y := by
  unfold lambdaFn
  have hpos : 0 < Real.exp 6 + 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * x :=
    add_pos_of_pos_of_nonneg (Real.exp_pos 6) (by positivity)
  exact Real.log_le_log hpos (add_le_add_left (mul_le_mul_of_nonneg_left hxy (by positivity)) _)

lemma iotaFn_le_six_lambda {S A K T : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    iotaFn S A K (Nat.log 2 T) ≤ 6 * lambdaFn S A K (T : ℝ) := by
  have hpow : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 (by omega)
  have h2_le : (2 : ℝ) ^ Nat.log 2 T + 2 ≤ 3 * (T : ℝ) := by
    have hnat : 2 ^ Nat.log 2 T + 2 ≤ 3 * T := by omega
    exact_mod_cast hnat
  have hSAK_pos : (0 : ℝ) < (S : ℝ) * (A : ℝ) * (K : ℝ) := by
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    positivity
  have harg_le : (S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ Nat.log 2 T + 2) ≤
      Real.exp 6 + 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (T : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left h2_le hSAK_pos.le
    have h2 : (S : ℝ) * (A : ℝ) * (K : ℝ) * (3 * (T : ℝ)) = 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (T : ℝ) := by ring
    linarith [Real.exp_pos 6]
  have hlog : Real.log ((S : ℝ) * (A : ℝ) * (K : ℝ) * ((2 : ℝ) ^ Nat.log 2 T + 2)) ≤ lambdaFn S A K (T : ℝ) :=
    Real.log_le_log (mul_pos hSAK_pos (by positivity)) harg_le
  have h6 : 6 ≤ lambdaFn S A K (T : ℝ) := lambdaFn_ge_six S A K (Nat.cast_nonneg T)
  unfold iotaFn; linarith

lemma one_add_log_le_lambda {S A K T : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    1 + Real.log (T : ℝ) ≤ lambdaFn S A K (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hSAK1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) := by
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
    nlinarith
  have harg : Real.exp 1 * (T : ℝ) ≤ Real.exp 6 + 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (T : ℝ) := by
    have h1 : Real.exp 1 * (T : ℝ) ≤ 3 * (T : ℝ) := mul_le_mul_of_nonneg_right exp_one_lt_three.le hT_pos.le
    have h2 : 3 * (T : ℝ) ≤ 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (T : ℝ) := by
      have := mul_le_mul_of_nonneg_right hSAK1 (by positivity : (0 : ℝ) ≤ 3 * (T : ℝ))
      linarith
    linarith [Real.exp_pos 6]
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos 1) hT_pos) harg
  rw [Real.log_mul (Real.exp_pos 1).ne' hT_pos.ne', Real.log_exp] at hlog
  exact hlog

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      linarith [exp_one_lt_three]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp
  rw [Real.log_exp] at h
  linarith

lemma one_add_log2_le_two_lambda {S A K T : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    1 + Real.log (T : ℝ) / Real.log 2 ≤ 2 * lambdaFn S A K (T : ℝ) := by
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  have hdiv : Real.log (T : ℝ) / Real.log 2 ≤ 2 * Real.log (T : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := by linarith [half_le_log_two]
    rw [div_le_iff₀ hlog2_pos]
    nlinarith [half_le_log_two]
  have h1 := one_add_log_le_lambda hS hA hK hT
  linarith

lemma postI_le_lambda {S A K T : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    (postI T : ℝ) ≤ lambdaFn S A K (T : ℝ) := by
  by_cases hI6 : postI T ≤ 6
  · exact le_trans (by exact_mod_cast hI6) (lambdaFn_ge_six S A K (Nat.cast_nonneg T))
  · push_neg at hI6
    let I := postI T
    let c1 := Nat.clog 2 (T + 4)
    have hI7 : 7 ≤ I := hI6
    have hc1_gt : 2 ^ (I - 1) < c1 := by
      by_contra hle; push_neg at hle
      have hclog : I ≤ I - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hT4_gt : 2 ^ (2 ^ (I - 1)) < T + 4 := by
      by_contra hle; push_neg at hle
      have hclog : c1 ≤ 2 ^ (I - 1) := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hlin : ∀ n : ℕ, 7 ≤ n → 2 * n + 3 ≤ 2 ^ (n - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h7 : n < 7
        · have : n = 6 := by omega
          subst this; norm_num
        · have hprev := ih (by omega)
          have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
          rw [hsub, pow_succ]; omega
    have hpow_le : 2 ^ (2 * I + 3) ≤ 2 ^ (2 ^ (I - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (hlin I hI7)
    have h3_le_4 : 3 ^ I ≤ 4 ^ I := Nat.pow_le_pow_left (by norm_num) I
    have h2_eq : 2 ^ (2 * I + 3) = 8 * 4 ^ I := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h5T : 5 * 3 ^ I < 5 * T := by
      have hT4 : T + 4 ≤ 5 * T := by omega
      omega
    have h3T : 3 ^ I ≤ T := by omega
    have hSAK1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) := by
      have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
      have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
      have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hSA : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
      nlinarith
    have hexp_lt : Real.exp (I : ℝ) ≤ Real.exp 6 + 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (T : ℝ) := by
      have h1 : Real.exp (I : ℝ) = (Real.exp 1) ^ I := by rw [← Real.exp_nat_mul, mul_one]
      have h2 : (Real.exp 1) ^ I ≤ (3 : ℝ) ^ I := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_three.le I
      have h3 : (3 : ℝ) ^ I ≤ (T : ℝ) := by exact_mod_cast h3T
      have h4 : (T : ℝ) ≤ 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_right hSAK1 (Nat.cast_nonneg T)
        linarith [Nat.cast_nonneg (α := ℝ) T]
      linarith [Real.exp_pos 6]
    have hlog := Real.log_le_log (Real.exp_pos (I : ℝ)) hexp_lt
    rwa [Real.log_exp] at hlog

-- Antitonicity of (log t)^m / t on [exp 6, ∞) for m <= 3
lemma antitoneOn_log_pow_div (m : ℕ) (hm : m ≤ 3) :
    AntitoneOn (fun t : ℝ => (Real.log t) ^ m / t) (Set.Ici (Real.exp 6)) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · cases m with
    | zero =>
      simp only [pow_zero]
      exact one_div_le_one_div_of_le (lt_of_lt_of_le (Real.exp_pos 6) hu) huv
    | succ k =>
      have hderiv : ∀ t ∈ Set.Icc u v,
          HasDerivAt (fun x => (Real.log x) ^ (k + 1) / x)
            (((Real.log t) ^ k * ((k + 1 : ℝ) - Real.log t)) / t ^ 2) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 6) (le_trans hu ht.1)
        have hd1 : HasDerivAt (fun x => (Real.log x) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (Real.log t) ^ k * t⁻¹) t :=
          (Real.hasDerivAt_log ht_pos.ne').pow (k + 1)
        have hd2 := hd1.div (hasDerivAt_id t) ht_pos.ne'
        convert hd2 using 1
        dsimp only [id]
        field_simp [ht_pos.ne']
        push_cast; ring
      have hcont : ContinuousOn (fun x => (Real.log x) ^ (k + 1) / x) (Set.Icc u v) :=
        fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo u v,
          HasDerivAt (fun x => (Real.log x) ^ (k + 1) / x)
            (((Real.log t) ^ k * ((k + 1 : ℝ) - Real.log t)) / t ^ 2) t :=
        fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => (Real.log x) ^ (k + 1) / x)
        (fun t => ((Real.log t) ^ k * ((k + 1 : ℝ) - Real.log t)) / t ^ 2) hlt hcont hdiff
      have hξ_ge : Real.exp 6 ≤ ξ := le_trans hu hξ.1.le
      have hlog_ge6 : 6 ≤ Real.log ξ := by
        rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hξ_ge
      have hk_le : (k + 1 : ℝ) ≤ 3 := by exact_mod_cast hm
      have hnum_nonpos : (Real.log ξ) ^ k * ((k + 1 : ℝ) - Real.log ξ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) k) (by linarith)
      have hderiv_nonpos : ((Real.log ξ) ^ k * ((k + 1 : ℝ) - Real.log ξ)) / ξ ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum_nonpos (sq_nonneg ξ)
      rw [hslope] at hderiv_nonpos
      have hvsub : 0 < v - u := sub_pos.mpr hlt
      have := (div_nonpos_iff.mp hderiv_nonpos)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

-- Global tangent-line concavity inequality for (lambdaFn S A K x)^p, 1 <= p <= 4
lemma lambdaFn_pow_tangent {S A K p : ℕ} (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K)
    (hp1 : 1 ≤ p) (hp4 : p ≤ 4) {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 ≤ μ) :
    let c : ℝ := 3 * (S : ℝ) * (A : ℝ) * (K : ℝ)
    let slope : ℝ := (p : ℝ) * (lambdaFn S A K μ) ^ (p - 1) * (c / (Real.exp 6 + c * μ))
    0 ≤ slope ∧
    (lambdaFn S A K x) ^ p ≤ (lambdaFn S A K μ) ^ p + slope * (x - μ) := by
  intro c slope
  have hc_pos : 0 < c := by
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    dsimp only [c]; positivity
  have h6μ : 6 ≤ lambdaFn S A K μ := lambdaFn_ge_six S A K hμ
  have hslope_nn : 0 ≤ slope := by
    dsimp only [slope]
    have hden : 0 < Real.exp 6 + c * μ := add_pos_of_pos_of_nonneg (Real.exp_pos 6) (mul_nonneg hc_pos.le hμ)
    have hlog_nn : 0 ≤ lambdaFn S A K μ := by linarith
    positivity
  refine ⟨hslope_nn, ?_⟩
  let g : ℝ → ℝ := fun t => (lambdaFn S A K t) ^ p
  let g' : ℝ → ℝ := fun t => (p : ℝ) * (lambdaFn S A K t) ^ (p - 1) * (c / (Real.exp 6 + c * t))
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t := by
    intro t ht
    have harg_pos : 0 < Real.exp 6 + c * t := add_pos_of_pos_of_nonneg (Real.exp_pos 6) (mul_nonneg hc_pos.le ht)
    have hd_lin : HasDerivAt (fun y => Real.exp 6 + c * y) c t := by
      have h1 := (hasDerivAt_id t).const_mul c
      convert (hasDerivAt_const t (Real.exp 6)).add h1 using 1
      ring
    have hd_log : HasDerivAt (lambdaFn S A K) (c / (Real.exp 6 + c * t)) t := by
      have h1 := hd_lin.log harg_pos.ne'
      convert h1 using 1
    have hd_pow := hd_log.pow p
    simpa [g, g', mul_assoc] using hd_pow
  have hg'_anti : AntitoneOn g' (Set.Ici 0) := by
    intro u hu v hv huv
    have hanti := antitoneOn_log_pow_div (p - 1) (by omega)
    have hu_ge : Real.exp 6 ≤ Real.exp 6 + c * u := le_add_of_nonneg_right (mul_nonneg hc_pos.le hu)
    have hv_ge : Real.exp 6 ≤ Real.exp 6 + c * v := le_add_of_nonneg_right (mul_nonneg hc_pos.le hv)
    have huv_arg : Real.exp 6 + c * u ≤ Real.exp 6 + c * v :=
      add_le_add_left (mul_le_mul_of_nonneg_left huv hc_pos.le) _
    have hstep := hanti hu_ge hv_ge huv_arg
    dsimp only [g', lambdaFn]
    have hpc : 0 ≤ (p : ℝ) * c := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstep hpc
    have heq : ∀ t, (p : ℝ) * c * (Real.log (Real.exp 6 + c * t) ^ (p - 1) / (Real.exp 6 + c * t)) =
        (p : ℝ) * Real.log (Real.exp 6 + 3 * (S : ℝ) * (A : ℝ) * (K : ℝ) * t) ^ (p - 1) * (c / (Real.exp 6 + c * t)) := by
      intro t; dsimp only [c]; ring
    rw [heq u, heq v] at hmul
    exact hmul
  rcases lt_trichotomy x μ with hlt | rfl | hgt
  · have hcont : ContinuousOn g (Set.Icc x μ) :=
      fun t ht => (hg_deriv t (le_trans hx ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x μ, HasDerivAt g (g' t) t :=
      fun t ht => hg_deriv t (le_trans hx ht.1.le)
    obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdiff
    have hanti_ξ : g' μ ≤ g' ξ := hg'_anti (le_trans hx hξ.1.le) hμ hξ.2.le
    have hpos : 0 < μ - x := sub_pos.mpr hlt
    have hdiff_eq : g μ - g x = g' ξ * (μ - x) := by
      rw [hslope_eq, div_mul_cancel₀ _ hpos.ne']
    have hmul : g' μ * (μ - x) ≤ g' ξ * (μ - x) := mul_le_mul_of_nonneg_right hanti_ξ hpos.le
    dsimp only [g, g', slope] at hdiff_eq hmul
    linarith
  · simp
  · have hcont : ContinuousOn g (Set.Icc μ x) :=
      fun t ht => (hg_deriv t (le_trans hμ ht.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo μ x, HasDerivAt g (g' t) t :=
      fun t ht => hg_deriv t (le_trans hμ ht.1.le)
    obtain ⟨ξ, hξ, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont hdiff
    have hanti_ξ : g' ξ ≤ g' μ := hg'_anti hμ (le_trans hμ hξ.1.le) hξ.1.le
    have hpos : 0 < x - μ := sub_pos.mpr hgt
    have hdiff_eq : g x - g μ = g' ξ * (x - μ) := by
      rw [hslope_eq, div_mul_cancel₀ _ hpos.ne']
    have hmul : g' ξ * (x - μ) ≤ g' μ * (x - μ) := mul_le_mul_of_nonneg_right hanti_ξ hpos.le
    dsimp only [g, g', slope] at hdiff_eq hmul
    linarith

lemma measurable_stackTau_toNat {S A : ℕ} (M : SignedSSP S A) (alg : DetLearner S A) (K : ℕ) :
    Measurable (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) := by
  have hmeas_eq : ∀ k : ℕ, MeasurableSet {ω : StackEnv S A | stackTau M.s₀ alg K ω = (k : ℕ∞)} := fun k => by
    have heq : {ω : StackEnv S A | stackTau M.s₀ alg K ω = (k : ℕ∞)} =
        ((fun ω => stackTrace M.s₀ alg ω k) ⁻¹' {tr | K ≤ tr.2.1}) ∩
          ⋂ u ∈ Finset.range k, ((fun ω => stackTrace M.s₀ alg ω u) ⁻¹' {tr | tr.2.1 < K}) := by
      ext ω; simp [stackTau_eq_coe_iff, stackEpDone]
    rw [heq]
    exact (measurable_stackTrace M.s₀ alg k MeasurableSet.of_discrete).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
        measurable_stackTrace M.s₀ alg u MeasurableSet.of_discrete)
  intro U _
  have hpre : (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) ⁻¹' U =
      ⋃ k ∈ U, (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) ⁻¹' {k} := by ext ω; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable U) fun k _ => ?_
  by_cases hk0 : k = 0
  · subst hk0
    have heq : (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) ⁻¹' {0} =
        {ω | stackTau M.s₀ alg K ω = (0 : ℕ∞)} ∪ (⋃ t : ℕ, {ω | stackTau M.s₀ alg K ω = (t : ℕ∞)})ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_setOf_eq,
        Set.mem_compl_iff, Set.mem_iUnion]
      cases stackTau M.s₀ alg K ω <;> simp
    rw [heq]; exact (hmeas_eq 0).union (MeasurableSet.iUnion hmeas_eq).compl
  · have heq : (fun ω : StackEnv S A => (stackTau M.s₀ alg K ω).toNat) ⁻¹' {k} =
        {ω | stackTau M.s₀ alg K ω = (k : ℕ∞)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      cases stackTau M.s₀ alg K ω with
      | top => simp [Ne.symm hk0]
      | coe m => simp
    rw [heq]; exact hmeas_eq k

-- Jensen's inequality + integrability for (lambdaFn S A K (stackTau.toNat))^p (1 <= p <= 4)
lemma expectation_lambdaFn_pow_le {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) (alg : DetLearner S A) {K p : ℕ} (hK : 1 ≤ K) (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    Integrable (fun ω => (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ p) M.stackMeasure ∧
    ∫ ω, (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ p ∂M.stackMeasure ≤
      (lambdaMax M K) ^ p := by
  have hT_int := integrable_stackTau_toNat M hreach hA alg K
  have hTmax_nn : 0 ≤ (K : ℝ) * M.Tmax :=
    mul_nonneg (Nat.cast_nonneg K) (le_trans zero_le_one (M.Tmax_bounds hreach hA).1)
  let μ : ℝ := (K : ℝ) * M.Tmax
  let c : ℝ := 3 * (S : ℝ) * (A : ℝ) * (K : ℝ)
  let slope : ℝ := (p : ℝ) * (lambdaFn S A K μ) ^ (p - 1) * (c / (Real.exp 6 + c * μ))
  have htan : ∀ ω : StackEnv S A,
      0 ≤ slope ∧
      (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ p ≤
        (lambdaFn S A K μ) ^ p + slope * (((stackTau M.s₀ alg K ω).toNat : ℝ) - μ) :=
    fun ω => lambdaFn_pow_tangent hS hA hK hp1 hp4 (Nat.cast_nonneg _) hTmax_nn
  have hslope_nn : 0 ≤ slope := (lambdaFn_pow_tangent hS hA hK hp1 hp4 le_rfl hTmax_nn).1
  have hmeas_g : Measurable (fun ω : StackEnv S A => (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ p) :=
    (Measurable.of_discrete (f := fun n : ℕ => (lambdaFn S A K (n : ℝ)) ^ p)).comp
      (measurable_stackTau_toNat M alg K)
  have hint_sub : Integrable (fun ω => ((stackTau M.s₀ alg K ω).toNat : ℝ) - μ) M.stackMeasure :=
    hT_int.1.sub (integrable_const μ)
  have hdom_int : Integrable (fun ω => (lambdaFn S A K μ) ^ p +
      slope * (((stackTau M.s₀ alg K ω).toNat : ℝ) - μ)) M.stackMeasure :=
    (integrable_const _).add (hint_sub.const_mul slope)
  have hint_g : Integrable (fun ω => (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ p) M.stackMeasure := by
    refine hdom_int.mono' hmeas_g.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ p :=
      pow_nonneg (by linarith [lambdaFn_ge_six S A K (Nat.cast_nonneg (stackTau M.s₀ alg K ω).toNat)]) p
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (htan ω).2
  refine ⟨hint_g, ?_⟩
  have hle := integral_mono hint_g hdom_int (fun ω => (htan ω).2)
  rw [integral_add (integrable_const _) (hint_sub.const_mul slope),
    integral_const_mul, integral_sub hT_int.1 (integrable_const _),
    integral_const, integral_const] at hle
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle
  have hdiff_nonpos : (∫ ω, ((stackTau M.s₀ alg K ω).toNat : ℝ) ∂M.stackMeasure) - μ ≤ 0 :=
    sub_nonpos.mpr hT_int.2
  have hprod_nonpos : slope * ((∫ ω, ((stackTau M.s₀ alg K ω).toNat : ℝ) ∂M.stackMeasure) - μ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hslope_nn hdiff_nonpos
  unfold lambdaMax
  linarith

-- Section 25: Pathwise Regret Split (3.7) and Simplification (3.8)

lemma smOvo_pathwise_split {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞)) :
    let J := smOvoLastFail M hA K Rstar ω
    let tStar := smOvoTStar M hA K Rstar ω
    1 ≤ T ∧
    stackRegret M (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω ≤
      (if 0 ≤ J then (K : ℝ) * Rstar + (2 : ℝ) ^ (J.toNat + 2) + 2 * Rstar else 0) +
      (if tStar < T then postReg M hA K Rstar ω tStar T else 0) := by
  intro J tStar
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  have hR_pos : 0 < Rstar := by linarith
  have hV0_abs : |M.Vstar M.s₀| ≤ Rstar := le_trans (M.Rstar_ge_abs_Vstar hreach hA hopt M.s₀) hRstar
  have hV0_le : M.Vstar M.s₀ ≤ Rstar := (abs_le.mp hV0_abs).2
  have hiff := (stackTau_eq_coe_iff M.s₀ alg K ω T).mp hTau
  have hT1 : 1 ≤ T := by
    by_contra h0; have hT0 : T = 0 := by omega
    rw [hT0] at hiff
    have : stackEpDone M.s₀ alg ω 0 = 0 := rfl
    omega
  refine ⟨hT1, ?_⟩
  have hreg_eq : stackRegret M alg K ω =
      (K : ℝ) * M.Vstar M.s₀ - ∑ u ∈ Finset.range T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u) := by
    unfold stackRegret stackReturn
    rw [hTau]; simp only [ENat.coe_ne_top, ↓reduceIte, ENat.toNat_coe]
  by_cases hJ : 0 ≤ J
  · rw [if_pos hJ]
    have htStar_eq : tStar = 2 ^ (J.toNat + 1) := by dsimp only [tStar, smOvoTStar, J]; rw [if_pos hJ]
    by_cases hTgt : tStar < T
    · rw [if_pos hTgt]
      have hres := stack_ep_reset_card M.s₀ alg ω hK hTau hTgt
      have hk_lt : stackEpDone M.s₀ alg ω tStar < K := hres.2.2
      have hK_split : (K : ℝ) = (stackEpDone M.s₀ alg ω tStar : ℝ) + 1 +
          ((K - 1 - stackEpDone M.s₀ alg ω tStar : ℕ) : ℝ) := by
        have hnat : K = stackEpDone M.s₀ alg ω tStar + 1 + (K - 1 - stackEpDone M.s₀ alg ω tStar) := by omega
        exact_mod_cast hnat
      have hsum_split : ∑ u ∈ Finset.range T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u) =
          (∑ u ∈ Finset.range tStar, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) +
          (∑ u ∈ Finset.Ico tStar T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) :=
        (Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hTgt)).symm
      have hpre_r : -(∑ u ∈ Finset.range tStar, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) ≤
          (tStar : ℝ) := by
        calc -(∑ u ∈ Finset.range tStar, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
            ≤ |∑ u ∈ Finset.range tStar, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)| := neg_le_abs _
          _ ≤ ∑ u ∈ Finset.range tStar, |M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ Finset.range tStar, (1 : ℝ) := Finset.sum_le_sum fun _ _ => M.r_bound _ _
          _ = (tStar : ℝ) := by simp
      have hpre_V : (stackEpDone M.s₀ alg ω tStar : ℝ) * M.Vstar M.s₀ ≤ (K : ℝ) * Rstar := by
        have hk_le : (stackEpDone M.s₀ alg ω tStar : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_lt hk_lt)
        calc (stackEpDone M.s₀ alg ω tStar : ℝ) * M.Vstar M.s₀
            ≤ (stackEpDone M.s₀ alg ω tStar : ℝ) * Rstar :=
              mul_le_mul_of_nonneg_left hV0_le (Nat.cast_nonneg _)
          _ ≤ (K : ℝ) * Rstar := mul_le_mul_of_nonneg_right hk_le hR_pos.le
      have hmid_V : M.Vstar M.s₀ -
          smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω tStar) (.state (stackState M.s₀ alg ω tStar)) ≤
          2 * Rstar := by
        have hv := abs_le.mp (smOvoVtil_abs_le hA M.s₀ M.r K hR_pos.le (stackHist M.s₀ alg ω tStar) (.state (stackState M.s₀ alg ω tStar)))
        linarith
      have htStar_le : (tStar : ℝ) ≤ (2 : ℝ) ^ (J.toNat + 2) := by
        have hnat : tStar ≤ 2 ^ (J.toNat + 2) := by
          rw [htStar_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hnat
      rw [hreg_eq]
      conv_lhs => rw [hK_split, hsum_split]
      unfold postReg; dsimp only [alg] at *; linarith
    · rw [if_neg hTgt, add_zero]
      have hT_le : T ≤ tStar := Nat.le_of_not_lt hTgt
      have hr_le : -(∑ u ∈ Finset.range T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)) ≤ (T : ℝ) := by
        calc -(∑ u ∈ Finset.range T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u))
            ≤ |∑ u ∈ Finset.range T, M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)| := neg_le_abs _
          _ ≤ ∑ u ∈ Finset.range T, |M.r (stackState M.s₀ alg ω u) (stackAction M.s₀ alg ω u)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun _ _ => M.r_bound _ _
          _ = (T : ℝ) := by simp
      have hKV : (K : ℝ) * M.Vstar M.s₀ ≤ (K : ℝ) * Rstar :=
        mul_le_mul_of_nonneg_left hV0_le (Nat.cast_nonneg K)
      have hT_pow : (T : ℝ) ≤ (2 : ℝ) ^ (J.toNat + 2) := by
        have hnat : T ≤ 2 ^ (J.toNat + 2) :=
          le_trans hT_le (by rw [htStar_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast hnat
      rw [hreg_eq]; linarith
  · rw [if_neg hJ, zero_add]
    have htStar_eq : tStar = 0 := by dsimp only [tStar, smOvoTStar, J]; rw [if_neg hJ]
    have hTgt : tStar < T := by omega
    rw [if_pos hTgt]
    have h0mem : 0 ∈ Finset.Ico (smOvoTStar M hA K Rstar ω) T :=
      Finset.mem_Ico.mpr ⟨by change tStar ≤ 0; omega, by omega⟩
    have hopt0 := (smOvo_post_step_info M hS hA hreach hopt hK hR hRstar hev hgood_gt h0mem).2.2.2.2.2.1
    have hVtil0 : M.Vstar M.s₀ ≤
        smOvoVtil hA M.s₀ M.r K Rstar (stackHist M.s₀ alg ω 0) (.state (stackState M.s₀ alg ω 0)) := hopt0
    have hK_eq : (K : ℝ) = 1 + ((K - 1 - stackEpDone M.s₀ alg ω 0 : ℕ) : ℝ) := by
      have h0 : stackEpDone M.s₀ alg ω 0 = 0 := rfl
      rw [h0, Nat.sub_zero]
      have hnat : K = 1 + (K - 1) := by omega
      exact_mod_cast hnat
    have hIco_eq : Finset.Ico 0 T = Finset.range T := by
      ext u; simp
    rw [hreg_eq, htStar_eq]
    unfold postReg; dsimp only [alg]
    rw [hIco_eq]
    have hKM : (K : ℝ) * M.Vstar M.s₀ = M.Vstar M.s₀ + ((K - 1 - stackEpDone M.s₀ alg ω 0 : ℕ) : ℝ) * M.Vstar M.s₀ := by
      rw [hK_eq]; ring
    linarith

-- Pure-real algebraic simplification of postReg in terms of Λ(T)
lemma smOvo_postReg_algebra {S A K Rstar lam DVtil L Msw ι tStar I PReg E : ℝ}
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 1 ≤ K) (hR : 1 ≤ Rstar) (hlam : 6 ≤ lam)
    (hDVtil_nn : 0 ≤ DVtil) (hL_nn : 0 ≤ L) (_hMsw_nn : 0 ≤ Msw)
    (hι_nn : 0 ≤ ι) (htStar_nn : 0 ≤ tStar) (_hI_nn : 0 ≤ I)
    (htStar_01 : tStar = 0 ∨ 1 ≤ tStar)
    (hι_le : ι ≤ 6 * lam) (hI_le : I ≤ lam)
    (hL_le : L ≤ 12 * S * A * lam ^ 2) (hMsw_le : Msw ≤ 4 * S * A * lam)
    (h37 : DVtil ≤ 6 * K + 6 * Msw + 22 * Real.sqrt (tStar * ι) + (26650 + I) * ι + 30080 * (S + 1) * L)
    (h38E : E ≤ 14 * Real.sqrt (DVtil * Rstar ^ 2 * L) + 1856 * (S + 1) * Rstar * L +
      186 * (S + 1) * Rstar * ι + 6 * Rstar * Msw + 12 * Rstar * Real.sqrt (tStar * ι))
    (h38R : PReg ≤ E + 4 * Real.sqrt (DVtil * Rstar ^ 2 * ι) + 2 * Rstar * Msw +
      8 * Rstar * Real.sqrt (tStar * ι) + 8 * Rstar * ι) :
    PReg ≤ 130 * Rstar * Real.sqrt (S * A * K) * lam +
      100000 * Rstar * S ^ 2 * A * lam ^ 2 +
      440 * Rstar * Real.sqrt (S * A) * Real.sqrt tStar * lam ^ 2 := by
  have hS_pos : 0 < S := by linarith
  have hA_pos : 0 < A := by linarith
  have hK_pos : 0 < K := by linarith
  have hR_pos : 0 < Rstar := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hSA1 : 1 ≤ S * A := by nlinarith only [hS, hA]
  have hS2A1 : 1 ≤ S ^ 2 * A := by nlinarith only [hS, hSA1]
  have hSplus_le : S + 1 ≤ 2 * S := by linarith
  have hSL_le : (S + 1) * L ≤ 24 * S ^ 2 * A * lam ^ 2 := by
    calc (S + 1) * L ≤ (2 * S) * (12 * S * A * lam ^ 2) := mul_le_mul hSplus_le hL_le hL_nn (by positivity)
      _ = 24 * S ^ 2 * A * lam ^ 2 := by ring
  -- Simplify Lemma 3.7: DVtil <= 6*K + 748580 * S^2 * A * lam^2 + 54 * sqrt(tStar * lam)
  have hDVtil_le : DVtil ≤ 6 * K + 748580 * S ^ 2 * A * lam ^ 2 + 54 * Real.sqrt (tStar * lam) := by
    have h6M : 6 * Msw ≤ 4 * S ^ 2 * A * lam ^ 2 := by
      have h1 : 6 * Msw ≤ 24 * S * A * lam := by linarith
      have h2 : 24 * S * A * lam ≤ 4 * S * A * lam ^ 2 := by
        have hl : 24 * lam ≤ 4 * lam ^ 2 := by nlinarith only [hlam]
        have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ S * A)
        linarith
      have h3 : 4 * S * A * lam ^ 2 ≤ 4 * S ^ 2 * A * lam ^ 2 := by
        have hS2 : S ≤ S ^ 2 := by nlinarith only [hS]
        have hm := mul_le_mul_of_nonneg_right hS2 (by positivity : 0 ≤ 4 * A * lam ^ 2)
        linarith
      linarith
    have hIι : (26650 + I) * ι ≤ 26656 * S ^ 2 * A * lam ^ 2 := by
      have h1 : (26650 + I) * ι ≤ (26650 + lam) * (6 * lam) :=
        mul_le_mul (by linarith) hι_le hι_nn (by positivity)
      have h2 : (26650 + lam) * (6 * lam) ≤ 26656 * lam ^ 2 := by nlinarith only [hlam]
      have h3 : 26656 * lam ^ 2 ≤ 26656 * S ^ 2 * A * lam ^ 2 := by
        have := mul_le_mul_of_nonneg_right hS2A1 (by positivity : 0 ≤ 26656 * lam ^ 2)
        linarith
      linarith
    have h22 : 22 * Real.sqrt (tStar * ι) ≤ 54 * Real.sqrt (tStar * lam) := by
      have h1 : Real.sqrt (tStar * ι) ≤ Real.sqrt 6 * Real.sqrt (tStar * lam) := by
        calc Real.sqrt (tStar * ι) ≤ Real.sqrt (6 * (tStar * lam)) :=
              Real.sqrt_le_sqrt (by nlinarith only [hι_le, htStar_nn])
          _ = Real.sqrt 6 * Real.sqrt (tStar * lam) := Real.sqrt_mul (by norm_num) _
      have h22_6 : 22 * Real.sqrt 6 ≤ 54 := by
        have hsq : (22 * Real.sqrt 6) ^ 2 ≤ 54 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg 6]
      nlinarith only [h1, h22_6, Real.sqrt_nonneg (tStar * lam)]
    linarith
  -- Pull Rstar out of sqrt(DVtil * Rstar^2 * X) and split sqrt(DVtil) into 3 pieces
  have hsqrt_DV : Real.sqrt DVtil ≤ Real.sqrt (6 * K) +
      Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) + Real.sqrt (54 * Real.sqrt (tStar * lam)) := by
    refine le_trans (Real.sqrt_le_sqrt hDVtil_le) ?_
    exact sqrt_add3_le (by positivity) (by positivity) (by positivity)
  have hsqrt_L : Real.sqrt L ≤ Real.sqrt (12 * S * A * lam ^ 2) := Real.sqrt_le_sqrt hL_le
  have hsqrt_ι : Real.sqrt ι ≤ Real.sqrt (6 * lam) := Real.sqrt_le_sqrt hι_le
  have hDV_L : Real.sqrt (DVtil * Rstar ^ 2 * L) = Rstar * Real.sqrt DVtil * Real.sqrt L := by
    rw [show DVtil * Rstar ^ 2 * L = Rstar ^ 2 * (DVtil * L) by ring,
      Real.sqrt_mul (sq_nonneg Rstar), Real.sqrt_sq hR_pos.le, Real.sqrt_mul hDVtil_nn L]; ring
  have hDV_ι : Real.sqrt (DVtil * Rstar ^ 2 * ι) = Rstar * Real.sqrt DVtil * Real.sqrt ι := by
    rw [show DVtil * Rstar ^ 2 * ι = Rstar ^ 2 * (DVtil * ι) by ring,
      Real.sqrt_mul (sq_nonneg Rstar), Real.sqrt_sq hR_pos.le, Real.sqrt_mul hDVtil_nn ι]; ring
  -- Group 1: Leading K terms <= 130 * Rstar * sqrt(S A K) * lam
  have hg1 : 14 * Rstar * (Real.sqrt (6 * K) * Real.sqrt (12 * S * A * lam ^ 2)) +
      4 * Rstar * (Real.sqrt (6 * K) * Real.sqrt (6 * lam)) ≤
      130 * Rstar * Real.sqrt (S * A * K) * lam := by
    have h1a : Real.sqrt (6 * K) * Real.sqrt (12 * S * A * lam ^ 2) =
        Real.sqrt 72 * Real.sqrt (S * A * K) * lam := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 6 * K),
        show 6 * K * (12 * S * A * lam ^ 2) = 72 * (S * A * K) * lam ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 72),
        Real.sqrt_sq hlam_pos.le]
    have h1b : 14 * Real.sqrt 72 ≤ 120 := by
      have hsq : (14 * Real.sqrt 72) ^ 2 ≤ 120 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 72]
    have h2a : 4 * (Real.sqrt (6 * K) * Real.sqrt (6 * lam)) ≤ 10 * Real.sqrt (S * A * K) * lam := by
      have hrew : Real.sqrt (6 * K) * Real.sqrt (6 * lam) = 6 * Real.sqrt K * Real.sqrt lam := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
        have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
        calc Real.sqrt 6 * Real.sqrt K * (Real.sqrt 6 * Real.sqrt lam)
            = (Real.sqrt 6) ^ 2 * Real.sqrt K * Real.sqrt lam := by ring
          _ = 6 * Real.sqrt K * Real.sqrt lam := by rw [hsq6]
      have hK_le : Real.sqrt K ≤ Real.sqrt (S * A * K) :=
        Real.sqrt_le_sqrt (by nlinarith only [hSA1, hK_pos])
      have hlam_sq : 24 * Real.sqrt lam ≤ 10 * lam := by
        have hsq : (24 * Real.sqrt lam) ^ 2 ≤ (10 * lam) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlam_pos.le]; nlinarith only [hlam]
        nlinarith only [hsq, Real.sqrt_nonneg lam, hlam_pos]
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left hlam_sq (Real.sqrt_nonneg K)
      have h2 := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ 10 * lam)
      linarith
    rw [h1a]
    have h1m := mul_le_mul_of_nonneg_right h1b (by positivity : 0 ≤ Rstar * Real.sqrt (S * A * K) * lam)
    have h2m := mul_le_mul_of_nonneg_left h2a hR_pos.le
    linarith
  -- Group 2: Lower-order S^2 A terms <= 100000 * Rstar * S^2 * A * lam^2
  have hg2 : 14 * Rstar * (Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) * Real.sqrt (12 * S * A * lam ^ 2)) +
      4 * Rstar * (Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) * Real.sqrt (6 * lam)) +
      1856 * (S + 1) * Rstar * L + (186 * (S + 1) + 8) * Rstar * ι + 8 * Rstar * Msw ≤
      100000 * Rstar * S ^ 2 * A * lam ^ 2 := by
    -- Subterm 2a: <= 41961 * Rstar * S^2 * A * lam^2
    have ht2a : 14 * (Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) * Real.sqrt (12 * S * A * lam ^ 2)) ≤
        41961 * S ^ 2 * A * lam ^ 2 := by
      have hsq : (14 * (Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) * Real.sqrt (12 * S * A * lam ^ 2))) ^ 2 ≤
          (41961 * S ^ 2 * A * lam ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hS3 : S ^ 3 ≤ S ^ 4 := by
          have : S ^ 3 * 1 ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left hS (by positivity)
          linarith
        have hcoef : (14 : ℝ) ^ 2 * 748580 * 12 ≤ 41961 ^ 2 := by norm_num
        have h1 : (14 : ℝ) ^ 2 * (748580 * S ^ 2 * A * lam ^ 2 * (12 * S * A * lam ^ 2)) =
            ((14 : ℝ) ^ 2 * 748580 * 12) * (S ^ 3 * (A ^ 2 * lam ^ 4)) := by ring
        have h2 : (41961 * S ^ 2 * A * lam ^ 2) ^ 2 = 41961 ^ 2 * (S ^ 4 * (A ^ 2 * lam ^ 4)) := by ring
        rw [h1, h2]
        exact mul_le_mul hcoef (mul_le_mul_of_nonneg_right hS3 (by positivity)) (by positivity) (by positivity)
      have hnn1 : 0 ≤ 14 * (Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) * Real.sqrt (12 * S * A * lam ^ 2)) := by positivity
      have hnn2 : 0 ≤ 41961 * S ^ 2 * A * lam ^ 2 := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    -- Subterm 2b: <= 3461 * Rstar * S^2 * A * lam^2
    have ht2b : 4 * (Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) * Real.sqrt (6 * lam)) ≤
        3461 * S ^ 2 * A * lam ^ 2 := by
      have hsq : (4 * (Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) * Real.sqrt (6 * lam))) ^ 2 ≤
          (3461 * S ^ 2 * A * lam ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hS2 : S ^ 2 ≤ S ^ 4 := by
          have : 1 ≤ S ^ 2 := by nlinarith only [hS]
          nlinarith only [this, sq_nonneg S]
        have hA2 : A ≤ A ^ 2 := by nlinarith only [hA]
        have h6lam : 6 * lam ^ 3 ≤ lam ^ 4 := by nlinarith only [hlam, pow_nonneg hlam_pos.le 3]
        have hcoef : (4 : ℝ) ^ 2 * 748580 ≤ 3461 ^ 2 := by norm_num
        have h1 : (4 : ℝ) ^ 2 * (748580 * S ^ 2 * A * lam ^ 2 * (6 * lam)) =
            ((4 : ℝ) ^ 2 * 748580) * (S ^ 2 * A * (6 * lam ^ 3)) := by ring
        have h2 : (3461 * S ^ 2 * A * lam ^ 2) ^ 2 = 3461 ^ 2 * (S ^ 4 * A ^ 2 * lam ^ 4) := by ring
        rw [h1, h2]
        have hprod : S ^ 2 * A * (6 * lam ^ 3) ≤ S ^ 4 * A ^ 2 * lam ^ 4 := by
          have hSA_le : S ^ 2 * A ≤ S ^ 4 * A ^ 2 :=
            mul_le_mul hS2 hA2 hA_pos.le (by positivity)
          exact mul_le_mul hSA_le h6lam (by positivity) (by positivity)
        exact mul_le_mul hcoef hprod (by positivity) (by positivity)
      have hnn1 : 0 ≤ 4 * (Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) * Real.sqrt (6 * lam)) := by positivity
      have hnn2 : 0 ≤ 3461 * S ^ 2 * A * lam ^ 2 := by positivity
      nlinarith only [hsq, hnn1, hnn2]
    -- Subterm 2c: 1856 * (S + 1) * Rstar * L <= 44544 * Rstar * S^2 * A * lam^2
    have ht2c : 1856 * (S + 1) * Rstar * L ≤ 44544 * Rstar * S ^ 2 * A * lam ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hSL_le (by positivity : 0 ≤ 1856 * Rstar)
      linarith
    -- Subterm 2d: (186 * (S + 1) + 8) * Rstar * ι <= 380 * Rstar * S^2 * A * lam^2
    have ht2d : (186 * (S + 1) + 8) * Rstar * ι ≤ 380 * Rstar * S ^ 2 * A * lam ^ 2 := by
      have h1 : 186 * (S + 1) + 8 ≤ 380 * S := by linarith
      have h2 : (186 * (S + 1) + 8) * ι ≤ 380 * S * (6 * lam) :=
        mul_le_mul h1 hι_le hι_nn (by positivity)
      have h3 : 380 * S * (6 * lam) ≤ 380 * S ^ 2 * A * lam ^ 2 := by
        have hS_le : S ≤ S ^ 2 * A := by nlinarith only [hS, hA]
        have h6l : 6 * lam ≤ lam ^ 2 := by nlinarith only [hlam]
        have hm := mul_le_mul hS_le h6l (by positivity) (by positivity)
        linarith
      have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h3) hR_pos.le
      linarith
    -- Subterm 2e: 8 * Rstar * Msw <= 6 * Rstar * S^2 * A * lam^2
    have ht2e : 8 * Rstar * Msw ≤ 6 * Rstar * S ^ 2 * A * lam ^ 2 := by
      have h1 : 8 * Msw ≤ 32 * S * A * lam := by linarith
      have h2 : 32 * S * A * lam ≤ 6 * S ^ 2 * A * lam ^ 2 := by
        have hS_le : S ≤ S ^ 2 := by nlinarith only [hS]
        have h32 : 32 * lam ≤ 6 * lam ^ 2 := by nlinarith only [hlam]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right hS_le hA_pos.le) h32 (by positivity) (by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hR_pos.le
      linarith
    have hm2a := mul_le_mul_of_nonneg_left ht2a hR_pos.le
    have hm2b := mul_le_mul_of_nonneg_left ht2b hR_pos.le
    have hpos_term : 0 ≤ Rstar * S ^ 2 * A * lam ^ 2 := by positivity
    linarith
  -- Group 3: Failure-time tStar terms <= 440 * Rstar * sqrt(S A) * sqrt(tStar) * lam^2
  have hg3 : 14 * Rstar * (Real.sqrt (54 * Real.sqrt (tStar * lam)) * Real.sqrt (12 * S * A * lam ^ 2)) +
      4 * Rstar * (Real.sqrt (54 * Real.sqrt (tStar * lam)) * Real.sqrt (6 * lam)) +
      20 * Rstar * Real.sqrt (tStar * ι) ≤
      440 * Rstar * Real.sqrt (S * A) * Real.sqrt tStar * lam ^ 2 := by
    have h4th_le : Real.sqrt (Real.sqrt tStar) ≤ Real.sqrt tStar := by
      rcases htStar_01 with h0 | h1
      · rw [h0]; simp
      · have hrt1 : 1 ≤ Real.sqrt tStar := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
        have hsq : (Real.sqrt (Real.sqrt tStar)) ^ 2 ≤ (Real.sqrt tStar) ^ 2 := by
          rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; nlinarith only [hrt1]
        nlinarith only [hsq, Real.sqrt_nonneg (Real.sqrt tStar), Real.sqrt_nonneg tStar]
    have hlam4_le : Real.sqrt (Real.sqrt lam) ≤ lam := by
      have h1 : Real.sqrt lam ≤ lam := by
        have hsq : (Real.sqrt lam) ^ 2 ≤ lam ^ 2 := by rw [Real.sq_sqrt hlam_pos.le]; nlinarith only [hlam]
        nlinarith only [hsq, Real.sqrt_nonneg lam, hlam_pos]
      have h2 : Real.sqrt (Real.sqrt lam) ≤ Real.sqrt lam := by
        have hge1 : 1 ≤ Real.sqrt lam := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
        have hsq : (Real.sqrt (Real.sqrt lam)) ^ 2 ≤ (Real.sqrt lam) ^ 2 := by
          rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; nlinarith only [hge1]
        nlinarith only [hsq, Real.sqrt_nonneg (Real.sqrt lam), Real.sqrt_nonneg lam]
      linarith
    have hrt_factor : Real.sqrt (54 * Real.sqrt (tStar * lam)) ≤
        Real.sqrt 54 * Real.sqrt tStar * Real.sqrt (Real.sqrt lam) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 54), Real.sqrt_mul htStar_nn lam,
        Real.sqrt_mul (Real.sqrt_nonneg tStar) (Real.sqrt lam)]
      have hm := mul_le_mul_of_nonneg_left h4th_le (Real.sqrt_nonneg 54)
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (Real.sqrt lam))
      linarith
    -- Subterm 3a: <= 357 * Rstar * sqrt(S A) * sqrt(tStar) * lam^2
    have ht3a : 14 * (Real.sqrt (54 * Real.sqrt (tStar * lam)) * Real.sqrt (12 * S * A * lam ^ 2)) ≤
        357 * Real.sqrt (S * A) * Real.sqrt tStar * lam ^ 2 := by
      have h12 : Real.sqrt (12 * S * A * lam ^ 2) = Real.sqrt 12 * Real.sqrt (S * A) * lam := by
        rw [show 12 * S * A * lam ^ 2 = 12 * (S * A) * lam ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12), Real.sqrt_sq hlam_pos.le]
      have h54_12 : 14 * (Real.sqrt 54 * Real.sqrt 12) ≤ 357 := by
        have hsq : (14 * (Real.sqrt 54 * Real.sqrt 12)) ^ 2 ≤ 357 ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg 54) (Real.sqrt_nonneg 12)]
      rw [h12]
      have h1 := mul_le_mul_of_nonneg_right hrt_factor (by positivity : 0 ≤ Real.sqrt 12 * Real.sqrt (S * A) * lam)
      have h2 := mul_le_mul_of_nonneg_left hlam4_le (by positivity : 0 ≤ Real.sqrt 54 * Real.sqrt tStar * (Real.sqrt 12 * Real.sqrt (S * A) * lam))
      have h3 := mul_le_mul_of_nonneg_right h54_12 (by positivity : 0 ≤ Real.sqrt (S * A) * Real.sqrt tStar * lam ^ 2)
      have heq1 : Real.sqrt 54 * Real.sqrt tStar * Real.sqrt (Real.sqrt lam) * (Real.sqrt 12 * Real.sqrt (S * A) * lam) =
          Real.sqrt 54 * Real.sqrt tStar * (Real.sqrt 12 * Real.sqrt (S * A) * lam) * Real.sqrt (Real.sqrt lam) := by ring
      have heq2 : Real.sqrt 54 * Real.sqrt tStar * (Real.sqrt 12 * Real.sqrt (S * A) * lam) * lam =
          (Real.sqrt 54 * Real.sqrt 12) * (Real.sqrt (S * A) * Real.sqrt tStar * lam ^ 2) := by ring
      linarith
    -- Subterm 3b: <= 72 * Rstar * sqrt(S A) * sqrt(tStar) * lam^2
    have ht3b : 4 * (Real.sqrt (54 * Real.sqrt (tStar * lam)) * Real.sqrt (6 * lam)) ≤
        72 * Real.sqrt (S * A) * Real.sqrt tStar * lam ^ 2 := by
      have h6 : Real.sqrt (6 * lam) = Real.sqrt 6 * Real.sqrt lam := Real.sqrt_mul (by norm_num) _
      have h54_6 : 4 * (Real.sqrt 54 * Real.sqrt 6) = 72 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 54), show (54 : ℝ) * 6 = 18 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; norm_num
      have hlam_p : Real.sqrt (Real.sqrt lam) * Real.sqrt lam ≤ lam ^ 2 := by
        have hrt_le : Real.sqrt lam ≤ lam := by
          have hsq : (Real.sqrt lam) ^ 2 ≤ lam ^ 2 := by rw [Real.sq_sqrt hlam_pos.le]; nlinarith only [hlam]
          nlinarith only [hsq, Real.sqrt_nonneg lam, hlam_pos]
        exact le_trans (mul_le_mul hlam4_le hrt_le (Real.sqrt_nonneg lam) hlam_pos.le) (by rw [sq])
      have hSA_ge1 : 1 ≤ Real.sqrt (S * A) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hSA1
      rw [h6]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrt_factor
        (by positivity : 0 ≤ Real.sqrt 6 * Real.sqrt lam)) (by norm_num : (0 : ℝ) ≤ 4)
      have h2 := mul_le_mul_of_nonneg_left hlam_p (by positivity : 0 ≤ 4 * (Real.sqrt 54 * Real.sqrt 6) * Real.sqrt tStar)
      have h3 := mul_le_mul_of_nonneg_right hSA_ge1 (by positivity : 0 ≤ 72 * Real.sqrt tStar * lam ^ 2)
      have heq1 : 4 * (Real.sqrt 54 * Real.sqrt tStar * Real.sqrt (Real.sqrt lam) * (Real.sqrt 6 * Real.sqrt lam)) =
          4 * (Real.sqrt 54 * Real.sqrt 6) * Real.sqrt tStar * (Real.sqrt (Real.sqrt lam) * Real.sqrt lam) := by ring
      rw [h54_6] at h2 heq1
      linarith
    -- Subterm 3c: 20 * sqrt(tStar * ι) <= 9 * sqrt(S A) * sqrt(tStar) * lam^2
    have ht3c : 20 * Real.sqrt (tStar * ι) ≤ 9 * Real.sqrt (S * A) * Real.sqrt tStar * lam ^ 2 := by
      have h1 : 20 * Real.sqrt (tStar * ι) ≤ 20 * Real.sqrt 6 * Real.sqrt tStar * Real.sqrt lam := by
        have hle : tStar * ι ≤ 6 * tStar * lam := by nlinarith only [hι_le, htStar_nn]
        calc 20 * Real.sqrt (tStar * ι) ≤ 20 * Real.sqrt (6 * tStar * lam) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)
          _ = 20 * (Real.sqrt 6 * Real.sqrt tStar * Real.sqrt lam) := by
              rw [Real.sqrt_mul (by positivity : 0 ≤ 6 * tStar), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
          _ = 20 * Real.sqrt 6 * Real.sqrt tStar * Real.sqrt lam := by ring
      have h20 : 20 * Real.sqrt 6 * Real.sqrt lam ≤ 9 * lam ^ 2 := by
        have hsq : (20 * Real.sqrt 6 * Real.sqrt lam) ^ 2 ≤ (9 * lam ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hlam_pos.le]
          have hlam3 : 216 ≤ lam ^ 3 := by
            have h2 : 36 ≤ lam ^ 2 := by nlinarith only [hlam]
            nlinarith only [hlam, h2]
          have h1 : 2400 * lam ≤ 81 * (216 * lam) := by linarith
          have h2 : 81 * (216 * lam) ≤ 81 * (lam ^ 3 * lam) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam3 hlam_pos.le) (by norm_num)
          linarith [show (20 : ℝ) ^ 2 * 6 * lam = 2400 * lam by ring,
            show (9 * lam ^ 2) ^ 2 = 81 * (lam ^ 3 * lam) by ring]
        nlinarith only [hsq, Real.sqrt_nonneg 6, Real.sqrt_nonneg lam, sq_nonneg lam]
      have hSA_ge1 : 1 ≤ Real.sqrt (S * A) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hSA1
      have hcomm : 20 * Real.sqrt 6 * Real.sqrt tStar * Real.sqrt lam =
          20 * Real.sqrt 6 * Real.sqrt lam * Real.sqrt tStar := by ring
      have h2 := mul_le_mul_of_nonneg_right h20 (Real.sqrt_nonneg tStar)
      have h3 := mul_le_mul_of_nonneg_right hSA_ge1 (by positivity : 0 ≤ 9 * Real.sqrt tStar * lam ^ 2)
      linarith
    have hm3a := mul_le_mul_of_nonneg_left ht3a hR_pos.le
    have hm3b := mul_le_mul_of_nonneg_left ht3b hR_pos.le
    have hm3c := mul_le_mul_of_nonneg_left ht3c hR_pos.le
    have hpos3 : 0 ≤ Rstar * Real.sqrt (S * A) * Real.sqrt tStar * lam ^ 2 := by positivity
    linarith
  -- Combine all 3 groups into h38E and h38R!
  rw [hDV_L] at h38E
  rw [hDV_ι] at h38R
  have hprodL : Real.sqrt DVtil * Real.sqrt L ≤
      (Real.sqrt (6 * K) + Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) + Real.sqrt (54 * Real.sqrt (tStar * lam))) *
      Real.sqrt (12 * S * A * lam ^ 2) :=
    mul_le_mul hsqrt_DV hsqrt_L (Real.sqrt_nonneg L) (by positivity)
  have hprodι : Real.sqrt DVtil * Real.sqrt ι ≤
      (Real.sqrt (6 * K) + Real.sqrt (748580 * S ^ 2 * A * lam ^ 2) + Real.sqrt (54 * Real.sqrt (tStar * lam))) *
      Real.sqrt (6 * lam) :=
    mul_le_mul hsqrt_DV hsqrt_ι (Real.sqrt_nonneg ι) (by positivity)
  have h14m := mul_le_mul_of_nonneg_left hprodL (by positivity : 0 ≤ 14 * Rstar)
  have h4m := mul_le_mul_of_nonneg_left hprodι (by positivity : 0 ≤ 4 * Rstar)
  linarith

-- Complete pathwise inequality (3.8)
theorem smOvo_pathwise_bound {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (hev : smOvoEventuallyGood M hA K Rstar ω)
    (hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞)) :
    let J := smOvoLastFail M hA K Rstar ω
    let tStar := smOvoTStar M hA K Rstar ω
    let lam := lambdaFn S A K (T : ℝ)
    stackRegret M (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω ≤
      130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lam +
      100000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * lam ^ 2 +
      440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) *
        (if 0 ≤ J then Real.sqrt (tStar : ℝ) * lam ^ 2 else 0) +
      (if 0 ≤ J then (K : ℝ) * Rstar + (2 : ℝ) ^ (J.toNat + 2) + 2 * Rstar else 0) := by
  intro J tStar lam
  have hsplit := smOvo_pathwise_split M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau
  dsimp only at hsplit
  have hT1 : 1 ≤ T := hsplit.1
  have hlam6 : 6 ≤ lam := lambdaFn_ge_six S A K (Nat.cast_nonneg T)
  have hR_pos : 0 < Rstar := by linarith
  by_cases hTgt : tStar < T
  · rw [if_pos hTgt] at hsplit
    have h35 := lemma35_harmonic_and_switches hA M.s₀ M.r K Rstar ω hT1 (tStar := tStar)
      (ι := iotaFn S A K (Nat.log 2 T)) (by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)])
    have h37 := lemma37_post_variance M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
    have h38 := lemma38_eliminating_sqrt_S M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hι_le : iotaFn S A K (Nat.log 2 T) ≤ 6 * lam := iotaFn_le_six_lambda hS hA hK hT1
    have hI_le : (postI T : ℝ) ≤ lam := postI_le_lambda hS hA hK hT1
    have hL_le : smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T (iotaFn S A K (Nat.log 2 T)) ≤
        12 * (S : ℝ) * (A : ℝ) * lam ^ 2 := by
      have hlog := one_add_log_le_lambda hS hA hK hT1
      have hlog_nn : 0 ≤ 1 + Real.log (T : ℝ) := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hT1))
      calc smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T (iotaFn S A K (Nat.log 2 T))
          ≤ 2 * (S : ℝ) * (A : ℝ) * iotaFn S A K (Nat.log 2 T) * (1 + Real.log (T : ℝ)) := h35.1
        _ ≤ 2 * (S : ℝ) * (A : ℝ) * (6 * lam) * lam := by
            have hm1 := mul_le_mul hι_le hlog hlog_nn (by linarith)
            have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 2 * (S : ℝ) * (A : ℝ))
            linarith
        _ = 12 * (S : ℝ) * (A : ℝ) * lam ^ 2 := by ring
    have hMsw_le : (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ) ≤ 4 * (S : ℝ) * (A : ℝ) * lam := by
      have hlog2 := one_add_log2_le_two_lambda hS hA hK hT1
      have hSA1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith
      have hlog2_nn : 0 ≤ 1 + Real.log (T : ℝ) / Real.log 2 :=
        add_nonneg zero_le_one (div_nonneg (Real.log_nonneg (by exact_mod_cast hT1)) (by linarith [half_le_log_two]))
      calc (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
          ≤ ((S : ℝ) * (A : ℝ) + 1) * (1 + Real.log (T : ℝ) / Real.log 2) := h35.2
        _ ≤ (2 * (S : ℝ) * (A : ℝ)) * (2 * lam) := mul_le_mul (by linarith) hlog2 hlog2_nn (by positivity)
        _ = 4 * (S : ℝ) * (A : ℝ) * lam := by ring
    have htStar_01 : (tStar : ℝ) = 0 ∨ 1 ≤ (tStar : ℝ) := by
      dsimp only [tStar, smOvoTStar]
      split_ifs
      · right; exact_mod_cast (show 1 ≤ 2 ^ (J.toNat + 1) from Nat.one_le_two_pow)
      · left; simp
    have hDV_eq : postDV M hA K Rstar ω tStar T = postDVtil M hA K Rstar ω tStar T * Rstar ^ 2 := by
      unfold postDVtil; field_simp [hR_pos.ne']
    have hDVtil_nn : 0 ≤ postDVtil M hA K Rstar ω tStar T :=
      div_nonneg (Finset.sum_nonneg fun _ _ => varDist_nonneg (M.P_isDist _ _) _) (sq_nonneg Rstar)
    have hL_nn : 0 ≤ smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T (iotaFn S A K (Nat.log 2 T)) :=
      Finset.sum_nonneg fun _ _ => by
        have : 0 ≤ iotaFn S A K (Nat.log 2 T) := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
        positivity
    dsimp only at h37 h38
    rw [hDV_eq] at h38
    have halg := smOvo_postReg_algebra hS1 hA1 hK1 hR hlam6 hDVtil_nn hL_nn (Nat.cast_nonneg _)
      (by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      htStar_01 hι_le hI_le hL_le hMsw_le h37 h38.1 h38.2
    have ht_ind : Real.sqrt (tStar : ℝ) * lam ^ 2 =
        if 0 ≤ J then Real.sqrt (tStar : ℝ) * lam ^ 2 else 0 := by
      by_cases hJ : 0 ≤ J
      · rw [if_pos hJ]
      · rw [if_neg hJ]
        have : tStar = 0 := by dsimp only [tStar, smOvoTStar, J]; rw [if_neg hJ]
        rw [this]; simp
    have hrew_t : 440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * Real.sqrt (tStar : ℝ) * lam ^ 2 =
        440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * (if 0 ≤ J then Real.sqrt (tStar : ℝ) * lam ^ 2 else 0) := by
      rw [← ht_ind]; ring
    linarith [hsplit.2]
  · rw [if_neg hTgt, add_zero] at hsplit
    have h1 : 0 ≤ 130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lam := by positivity
    have h2 : 0 ≤ 100000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * lam ^ 2 := by positivity
    have h3 : 0 ≤ 440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) *
        (if 0 ≤ J then Real.sqrt (tStar : ℝ) * lam ^ 2 else 0) := by
      split_ifs <;> positivity
    linarith [hsplit.2]

-- Section 26: Failure-Time Tail Expectations, Theorem 2, and Corollary 2A

-- Helper: pairwise disjoint measurable decomposition of {smOvoEventuallyGood ∧ 0 ≤ J}
lemma smOvo_bad_tail_integrals {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar) :
    let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
    let H₁ : StackEnv S A → ℝ := fun ω =>
      open Classical in
      if smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω then
        (K : ℝ) * Rstar + (2 : ℝ) ^ ((smOvoLastFail M hA K Rstar ω).toNat + 2) + 2 * Rstar
      else 0
    let H₂ : StackEnv S A → ℝ := fun ω =>
      open Classical in
      if smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω then
        Real.sqrt (smOvoTStar M hA K Rstar ω : ℝ) *
          (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2
      else 0
    Integrable H₁ M.stackMeasure ∧
    ∫ ω, H₁ ω ∂M.stackMeasure ≤ Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 ∧
    Integrable H₂ M.stackMeasure ∧
    440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * (∫ ω, H₂ ω ∂M.stackMeasure) ≤
      1250 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 := by
  classical
  intro alg H₁ H₂
  have hbc := lemma33_borel_cantelli M hS hA hreach hopt hK hR hRstar
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hR_pos : 0 < Rstar := by linarith
  have hSA1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) := by nlinarith only [hS1, hA1]
  have hSAK1 : (1 : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) := by nlinarith only [hSA1, hK1]
  have hTmax_nn : 0 ≤ (K : ℝ) * M.Tmax :=
    mul_nonneg (Nat.cast_nonneg K) (le_trans zero_le_one (M.Tmax_bounds hreach hA).1)
  have hLmax6 : 6 ≤ lambdaMax M K := lambdaFn_ge_six S A K hTmax_nn
  have hLmax_pos : 0 < lambdaMax M K := by linarith
  let Ev : ℕ → Set (StackEnv S A) := fun j =>
    {ω | smOvoEventuallyGood M hA K Rstar ω ∧ smOvoLastFail M hA K Rstar ω = (j : ℤ)}
  have hEv_meas : ∀ j, MeasurableSet (Ev j) := hbc.2.2.1
  have hEv_prob : ∀ j, M.stackMeasure (Ev j) ≤
      ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3) := hbc.2.2.2
  -- Part 1: H₁ measurability, integrability, and expectation <= 9 * Rstar <= Rstar * S^2 * A * Lmax^2
  have hH1_nn : ∀ ω, 0 ≤ H₁ ω := fun ω => by dsimp only [H₁]; split_ifs <;> positivity
  have hH1_tsum : ∀ ω, ENNReal.ofReal (H₁ ω) =
      ∑' j : ℕ, Set.indicator (Ev j)
        (fun _ => ENNReal.ofReal ((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar)) ω := fun ω => by
    dsimp only [H₁]
    by_cases h : smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω
    · rw [if_pos h]
      let j₀ := (smOvoLastFail M hA K Rstar ω).toNat
      have hj₀_eq : smOvoLastFail M hA K Rstar ω = (j₀ : ℤ) := (Int.toNat_of_nonneg h.2).symm
      rw [tsum_eq_single j₀]
      · rw [Set.indicator_of_mem (show ω ∈ Ev j₀ from ⟨h.1, hj₀_eq⟩)]
      · intro j hj
        rw [Set.indicator_of_notMem]
        intro hmem; exact hj (Int.ofNat.inj (hmem.2.symm.trans hj₀_eq))
    · rw [if_neg h, ENNReal.ofReal_zero]
      have hall0 : ∀ j : ℕ, Set.indicator (Ev j)
          (fun _ => ENNReal.ofReal ((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar)) ω = 0 :=
        fun j => Set.indicator_of_notMem (fun hmem => h ⟨hmem.1, by rw [hmem.2]; exact Int.natCast_nonneg j⟩) _
      simp_rw [hall0]; exact tsum_zero.symm
  have hH1_meas : Measurable H₁ := by
    have htend : ∀ ω, Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
        Set.indicator (Ev j) (fun _ => (K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar) ω)
        atTop (nhds (H₁ ω)) := fun ω => by
      by_cases h : smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω
      · let j₀ := (smOvoLastFail M hA K Rstar ω).toNat
        have hj₀_eq : smOvoLastFail M hA K Rstar ω = (j₀ : ℤ) := (Int.toNat_of_nonneg h.2).symm
        refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun N hN => ?_
        rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem (show ω ∈ Ev j₀ from ⟨h.1, hj₀_eq⟩)]; dsimp only [H₁]; rw [if_pos h]
        · intro j _ hj; rw [Set.indicator_of_notMem]
          intro hmem; exact hj (Int.ofNat.inj (hmem.2.symm.trans hj₀_eq))
        · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
        have : ∀ j, Set.indicator (Ev j) (fun _ => (K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar) ω = 0 :=
          fun j => Set.indicator_of_notMem (fun hmem => h ⟨hmem.1, by rw [hmem.2]; exact Int.natCast_nonneg j⟩) _
        simp_rw [this]; rw [Finset.sum_const_zero]; dsimp only [H₁]; rw [if_neg h]
    exact measurable_of_tendsto_metrizable
      (fun N => Finset.measurable_sum _ fun j _ => measurable_const.indicator (hEv_meas j))
      (tendsto_pi_nhds.mpr htend)
  have hH1_lint : ∫⁻ ω, ENNReal.ofReal (H₁ ω) ∂M.stackMeasure ≤ ENNReal.ofReal (9 * Rstar) := by
    have hfun : (fun ω => ENNReal.ofReal (H₁ ω)) = fun ω => ∑' j : ℕ,
        Set.indicator (Ev j) (fun _ => ENNReal.ofReal ((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar)) ω :=
      funext hH1_tsum
    rw [hfun, lintegral_tsum (fun j => (measurable_const.indicator (hEv_meas j)).aemeasurable)]
    have hterm : ∀ j : ℕ,
        ∫⁻ ω, Set.indicator (Ev j) (fun _ => ENNReal.ofReal ((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar)) ω ∂M.stackMeasure ≤
        ENNReal.ofReal (3 * Rstar * (1 / 8 : ℝ) ^ j + 4 * Rstar * (1 / 4 : ℝ) ^ j) := by
      intro j
      rw [lintegral_indicator (hEv_meas j), lintegral_const, Measure.restrict_apply_univ]
      calc ENNReal.ofReal ((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar) * M.stackMeasure (Ev j)
          ≤ ENNReal.ofReal ((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar) *
            ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3) :=
            mul_le_mul_left' (hEv_prob j) _
        _ = ENNReal.ofReal (((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar) /
              ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_one_div]
        _ ≤ ENNReal.ofReal (3 * Rstar * (1 / 8 : ℝ) ^ j + 4 * Rstar * (1 / 4 : ℝ) ^ j) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h2j3 : ((2 : ℝ) ^ j) ^ 3 = (8 : ℝ) ^ j := by
              rw [← pow_mul, mul_comm j 3, pow_mul]; norm_num
            have h2j2 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
              rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
            have hnum : (K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar ≤
                3 * (K : ℝ) * Rstar + 4 * Rstar * (2 : ℝ) ^ j := by
              have h2p : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
              nlinarith only [hK1, hR, h2p, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
            have hK_le_SAK3 : (K : ℝ) ≤ ((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 := by
              have h1 : (K : ℝ) ≤ (S : ℝ) * (A : ℝ) * (K : ℝ) := by nlinarith only [hSA1, hK1]
              have h2 : (S : ℝ) * (A : ℝ) * (K : ℝ) ≤ ((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 := by
                have hsq : 1 ≤ ((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 2 := one_le_pow₀ hSAK1
                nlinarith only [hSAK1, hsq]
              linarith
            have h1_le_SAK3 : (1 : ℝ) ≤ ((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 := one_le_pow₀ hSAK1
            have hden : ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3 =
                ((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 * (8 : ℝ) ^ j := by rw [mul_pow, h2j3]
            have hterm1 : 3 * (K : ℝ) * Rstar / (((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 * (8 : ℝ) ^ j) ≤
                3 * Rstar * (1 / 8 : ℝ) ^ j := by
              rw [one_div_pow, show 3 * Rstar * (1 / (8 : ℝ) ^ j) = 3 * Rstar / (8 : ℝ) ^ j by ring,
                div_le_div_iff₀ (by positivity) (by positivity)]
              have hm := mul_le_mul_of_nonneg_right hK_le_SAK3 (by positivity : 0 ≤ 3 * Rstar * (8 : ℝ) ^ j)
              linarith
            have hterm2 : 4 * Rstar * (2 : ℝ) ^ j / (((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 * (8 : ℝ) ^ j) ≤
                4 * Rstar * (1 / 4 : ℝ) ^ j := by
              have h8eq : (8 : ℝ) ^ j = (2 : ℝ) ^ j * (4 : ℝ) ^ j := by rw [← mul_pow]; norm_num
              rw [h8eq, one_div_pow, show 4 * Rstar * (1 / (4 : ℝ) ^ j) = 4 * Rstar / (4 : ℝ) ^ j by ring,
                div_le_div_iff₀ (by positivity) (by positivity)]
              have hm := mul_le_mul_of_nonneg_right h1_le_SAK3 (by positivity : 0 ≤ 4 * Rstar * ((2 : ℝ) ^ j * (4 : ℝ) ^ j))
              linarith
            rw [hden]
            calc ((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar) / (((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 * (8 : ℝ) ^ j)
                ≤ (3 * (K : ℝ) * Rstar + 4 * Rstar * (2 : ℝ) ^ j) / (((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 * (8 : ℝ) ^ j) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = 3 * (K : ℝ) * Rstar / (((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 * (8 : ℝ) ^ j) +
                  4 * Rstar * (2 : ℝ) ^ j / (((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 * (8 : ℝ) ^ j) := add_div _ _ _
              _ ≤ _ := add_le_add hterm1 hterm2
    have hsum1 : Summable (fun j : ℕ => 3 * Rstar * (1 / 8 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum2 : Summable (fun j : ℕ => 4 * Rstar * (1 / 4 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_val : ∑' j : ℕ, (3 * Rstar * (1 / 8 : ℝ) ^ j + 4 * Rstar * (1 / 4 : ℝ) ^ j) =
        (24 / 7 + 16 / 3 : ℝ) * Rstar := by
      rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    calc ∑' j : ℕ, ∫⁻ ω, Set.indicator (Ev j)
            (fun _ => ENNReal.ofReal ((K : ℝ) * Rstar + (2 : ℝ) ^ (j + 2) + 2 * Rstar)) ω ∂M.stackMeasure
        ≤ ∑' j : ℕ, ENNReal.ofReal (3 * Rstar * (1 / 8 : ℝ) ^ j + 4 * Rstar * (1 / 4 : ℝ) ^ j) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' j : ℕ, (3 * Rstar * (1 / 8 : ℝ) ^ j + 4 * Rstar * (1 / 4 : ℝ) ^ j)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum1.add hsum2)).symm
      _ = ENNReal.ofReal ((24 / 7 + 16 / 3 : ℝ) * Rstar) := by rw [hsum_val]
      _ ≤ ENNReal.ofReal (9 * Rstar) := ENNReal.ofReal_le_ofReal (by linarith)
  have hH1_int : Integrable H₁ M.stackMeasure := by
    refine ⟨hH1_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ ω, ‖H₁ ω‖ₑ = ENNReal.ofReal (H₁ ω) := fun ω => Real.enorm_eq_ofReal (hH1_nn ω)
    simp_rw [heq]
    exact lt_of_le_of_lt hH1_lint ENNReal.ofReal_lt_top
  have hH1_exp : ∫ ω, H₁ ω ∂M.stackMeasure ≤ Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hH1_nn) hH1_meas.aestronglyMeasurable]
    have h9 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH1_lint
    rw [ENNReal.toReal_ofReal (by positivity)] at h9
    have hS2A : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith only [hS1, hSA1]
    have hL2 : (36 : ℝ) ≤ (lambdaMax M K) ^ 2 := by nlinarith only [hLmax6]
    have hbound : 9 * Rstar ≤ Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 := by
      have hm := mul_le_mul hS2A hL2 (by norm_num) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm hR_pos.le
      linarith
    linarith
  -- Part 2: H₂ via explicit AM-GM parameter t_j (Cauchy-Schwarz without MemLp!)
  have hH2_nn : ∀ ω, 0 ≤ H₂ ω := fun ω => by dsimp only [H₂]; split_ifs <;> positivity
  have hL4 := expectation_lambdaFn_pow_le M hS hA hreach alg hK (p := 4) (by norm_num) (by norm_num)
  have hL4_lint : ∫⁻ ω, ENNReal.ofReal ((lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4) ∂M.stackMeasure ≤
      ENNReal.ofReal ((lambdaMax M K) ^ 4) := by
    have hnn : ∀ ω, 0 ≤ (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4 := fun ω =>
      pow_nonneg (by linarith [lambdaFn_ge_six S A K (Nat.cast_nonneg ((stackTau M.s₀ alg K ω).toNat))]) 4
    have heq := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hL4.1.aestronglyMeasurable
    have hne : ∫⁻ ω, ENNReal.ofReal ((lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4) ∂M.stackMeasure ≠ ⊤ := by
      have hfin := hL4.1.2
      rw [HasFiniteIntegral] at hfin
      have hen : ∀ ω, ENNReal.ofReal ((lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4) =
          ‖(lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4‖ₑ :=
        fun ω => (Real.enorm_eq_ofReal (hnn ω)).symm
      simp_rw [hen]; exact hfin.ne
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal (by rw [← heq]; exact hL4.2)
  have hH2_tsum : ∀ ω, ENNReal.ofReal (H₂ ω) =
      ∑' j : ℕ, Set.indicator (Ev j)
        (fun ω' => ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (j + 1)) *
          (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2)) ω := fun ω => by
    dsimp only [H₂]
    by_cases h : smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω
    · rw [if_pos h]
      let j₀ := (smOvoLastFail M hA K Rstar ω).toNat
      have hj₀_eq : smOvoLastFail M hA K Rstar ω = (j₀ : ℤ) := (Int.toNat_of_nonneg h.2).symm
      have htStar_eq : (smOvoTStar M hA K Rstar ω : ℝ) = (2 : ℝ) ^ (j₀ + 1) := by
        unfold smOvoTStar; rw [if_pos h.2]; push_cast; rfl
      rw [tsum_eq_single j₀]
      · rw [Set.indicator_of_mem (show ω ∈ Ev j₀ from ⟨h.1, hj₀_eq⟩), htStar_eq]
      · intro j hj; rw [Set.indicator_of_notMem]
        intro hmem; exact hj (Int.ofNat.inj (hmem.2.symm.trans hj₀_eq))
    · rw [if_neg h, ENNReal.ofReal_zero]
      have hall0 : ∀ j : ℕ, Set.indicator (Ev j)
          (fun ω' => ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (j + 1)) *
            (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2)) ω = 0 :=
        fun j => Set.indicator_of_notMem (fun hmem => h ⟨hmem.1, by rw [hmem.2]; exact Int.natCast_nonneg j⟩) _
      simp_rw [hall0]; exact tsum_zero.symm
  have hmeas_lam2 : Measurable (fun ω : StackEnv S A => (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2) :=
    (Measurable.of_discrete (f := fun n : ℕ => (lambdaFn S A K (n : ℝ)) ^ 2)).comp
      (measurable_stackTau_toNat M alg K)
  have hH2_meas : Measurable H₂ := by
    have htend : ∀ ω, Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
        Set.indicator (Ev j) (fun ω' => Real.sqrt ((2 : ℝ) ^ (j + 1)) *
          (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2) ω)
        atTop (nhds (H₂ ω)) := fun ω => by
      by_cases h : smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω
      · let j₀ := (smOvoLastFail M hA K Rstar ω).toNat
        have hj₀_eq : smOvoLastFail M hA K Rstar ω = (j₀ : ℤ) := (Int.toNat_of_nonneg h.2).symm
        have htStar_eq : (smOvoTStar M hA K Rstar ω : ℝ) = (2 : ℝ) ^ (j₀ + 1) := by
          unfold smOvoTStar; rw [if_pos h.2]; push_cast; rfl
        refine tendsto_atTop_of_eventually_const (i₀ := j₀ + 1) fun N hN => ?_
        rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem (show ω ∈ Ev j₀ from ⟨h.1, hj₀_eq⟩)]; dsimp only [H₂]; rw [if_pos h, htStar_eq]
        · intro j _ hj; rw [Set.indicator_of_notMem]
          intro hmem; exact hj (Int.ofNat.inj (hmem.2.symm.trans hj₀_eq))
        · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
        have : ∀ j, Set.indicator (Ev j) (fun ω' => Real.sqrt ((2 : ℝ) ^ (j + 1)) *
            (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2) ω = 0 :=
          fun j => Set.indicator_of_notMem (fun hmem => h ⟨hmem.1, by rw [hmem.2]; exact Int.natCast_nonneg j⟩) _
        simp_rw [this]; rw [Finset.sum_const_zero]; dsimp only [H₂]; rw [if_neg h]
    exact measurable_of_tendsto_metrizable
      (fun N => Finset.measurable_sum _ fun j _ => (hmeas_lam2.const_mul _).indicator (hEv_meas j))
      (tendsto_pi_nhds.mpr htend)
  let denom32 : ℝ := ((S : ℝ) * (A : ℝ) * (K : ℝ)) * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ))
  have hdenom32_pos : 0 < denom32 := by dsimp only [denom32]; positivity
  have hH2_lint : ∫⁻ ω, ENNReal.ofReal (H₂ ω) ∂M.stackMeasure ≤
      ENNReal.ofReal ((2 * Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2) := by
    have hfun : (fun ω => ENNReal.ofReal (H₂ ω)) = fun ω => ∑' j : ℕ,
        Set.indicator (Ev j) (fun ω' => ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (j + 1)) *
          (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2)) ω := funext hH2_tsum
    rw [hfun, lintegral_tsum (fun j => ((hmeas_lam2.const_mul _).ennreal_ofReal.indicator (hEv_meas j)).aemeasurable)]
    have hterm : ∀ j : ℕ,
        ∫⁻ ω, Set.indicator (Ev j) (fun ω' => ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (j + 1)) *
          (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2)) ω ∂M.stackMeasure ≤
        ENNReal.ofReal ((Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2 * (1 / 2 : ℝ) ^ j) := by
      intro j
      -- Explicit positive AM-GM parameter t_j = (sqrt(2) / (denom32 * 2^j)) / Lmax^2
      let tj : ℝ := (Real.sqrt 2 / (denom32 * (2 : ℝ) ^ j)) / (lambdaMax M K) ^ 2
      have htj_pos : 0 < tj := by dsimp only [tj]; positivity
      have ham_pt : ∀ ω : StackEnv S A,
          Set.indicator (Ev j) (fun ω' => ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (j + 1)) *
            (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2)) ω ≤
          ENNReal.ofReal (tj / 2) * ENNReal.ofReal ((lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4) +
          Set.indicator (Ev j) (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / (2 * tj))) ω := by
        intro ω
        by_cases hm : ω ∈ Ev j
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          let L2 := (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2
          have hL4_eq : (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4 = L2 ^ 2 := by
            dsimp only [L2]; ring
          rw [hL4_eq]
          have hsq : 0 ≤ (Real.sqrt (tj / 2) * L2 - Real.sqrt ((2 : ℝ) ^ (j + 1) / (2 * tj))) ^ 2 := sq_nonneg _
          have h1 : (Real.sqrt (tj / 2) * L2) ^ 2 = (tj / 2) * L2 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h2 : (Real.sqrt ((2 : ℝ) ^ (j + 1) / (2 * tj))) ^ 2 = (2 : ℝ) ^ (j + 1) / (2 * tj) :=
            Real.sq_sqrt (by positivity)
          have h3 : 2 * (Real.sqrt (tj / 2) * L2) * Real.sqrt ((2 : ℝ) ^ (j + 1) / (2 * tj)) =
              Real.sqrt ((2 : ℝ) ^ (j + 1)) * L2 := by
            have hm_rt : Real.sqrt (tj / 2) * Real.sqrt ((2 : ℝ) ^ (j + 1) / (2 * tj)) =
                Real.sqrt ((2 : ℝ) ^ (j + 1)) / 2 := by
              rw [← Real.sqrt_mul (by positivity),
                show (tj / 2) * ((2 : ℝ) ^ (j + 1) / (2 * tj)) = (2 : ℝ) ^ (j + 1) / 4 by
                  field_simp [htj_pos.ne']; ring,
                Real.sqrt_div (by positivity),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            calc 2 * (Real.sqrt (tj / 2) * L2) * Real.sqrt ((2 : ℝ) ^ (j + 1) / (2 * tj))
                = 2 * (Real.sqrt (tj / 2) * Real.sqrt ((2 : ℝ) ^ (j + 1) / (2 * tj))) * L2 := by ring
              _ = 2 * (Real.sqrt ((2 : ℝ) ^ (j + 1)) / 2) * L2 := by rw [hm_rt]
              _ = Real.sqrt ((2 : ℝ) ^ (j + 1)) * L2 := by ring
          nlinarith only [hsq, h1, h2, h3]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]; exact zero_le _
      have hmeas_L4 : Measurable (fun ω : StackEnv S A =>
          ENNReal.ofReal ((lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4)) :=
        ((Measurable.of_discrete (f := fun n : ℕ => (lambdaFn S A K (n : ℝ)) ^ 4)).comp
          (measurable_stackTau_toNat M alg K)).ennreal_ofReal
      have hcalc : (tj / 2) * (lambdaMax M K) ^ 4 +
          ((2 : ℝ) ^ (j + 1) / (2 * tj)) * (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3) =
          (Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2 * (1 / 2 : ℝ) ^ j := by
        have hsq_denom : denom32 ^ 2 = ((S : ℝ) * (A : ℝ) * (K : ℝ)) ^ 3 := by
          dsimp only [denom32]
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h2pow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
        have hhalf : (1 / 2 : ℝ) ^ j = 1 / (2 : ℝ) ^ j := one_div_pow _ _
        have htermA : (tj / 2) * (lambdaMax M K) ^ 4 =
            (Real.sqrt 2 / (2 * denom32 * (2 : ℝ) ^ j)) * (lambdaMax M K) ^ 2 := by
          dsimp only [tj]; field_simp [hLmax_pos.ne', hdenom32_pos.ne']
        have htermB : ((2 : ℝ) ^ (j + 1) / (2 * tj)) * (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3) =
            (Real.sqrt 2 / (2 * denom32 * (2 : ℝ) ^ j)) * (lambdaMax M K) ^ 2 := by
          rw [mul_pow, ← hsq_denom, h2pow]
          dsimp only [tj]
          have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [hLmax_pos.ne', hdenom32_pos.ne', hrt2_ne, h2j_ne]
          exact hsq2.symm
        rw [htermA, htermB, hhalf]; field_simp [hdenom32_pos.ne']; ring
      calc ∫⁻ ω, Set.indicator (Ev j) (fun ω' => ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (j + 1)) *
              (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2)) ω ∂M.stackMeasure
          ≤ ∫⁻ ω, (ENNReal.ofReal (tj / 2) * ENNReal.ofReal ((lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4) +
              Set.indicator (Ev j) (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / (2 * tj))) ω) ∂M.stackMeasure :=
            lintegral_mono ham_pt
        _ = ENNReal.ofReal (tj / 2) *
              (∫⁻ ω, ENNReal.ofReal ((lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 4) ∂M.stackMeasure) +
            ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / (2 * tj)) * M.stackMeasure (Ev j) := by
            rw [lintegral_add_left (hmeas_L4.const_mul _), lintegral_const_mul _ hmeas_L4,
              lintegral_indicator (hEv_meas j), lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (tj / 2) * ENNReal.ofReal ((lambdaMax M K) ^ 4) +
            ENNReal.ofReal ((2 : ℝ) ^ (j + 1) / (2 * tj)) *
              ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3) :=
            add_le_add (mul_le_mul_left' hL4_lint _) (mul_le_mul_left' (hEv_prob j) _)
        _ = ENNReal.ofReal ((tj / 2) * (lambdaMax M K) ^ 4 +
              ((2 : ℝ) ^ (j + 1) / (2 * tj)) * (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal ((Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2 * (1 / 2 : ℝ) ^ j) := by rw [hcalc]
    have hsum_h : Summable (fun j : ℕ => (Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2 * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_v : ∑' j : ℕ, (Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2 * (1 / 2 : ℝ) ^ j =
        (2 * Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    calc ∑' j : ℕ, ∫⁻ ω, Set.indicator (Ev j) (fun ω' => ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (j + 1)) *
            (lambdaFn S A K ((stackTau M.s₀ alg K ω').toNat : ℝ)) ^ 2)) ω ∂M.stackMeasure
        ≤ ∑' j : ℕ, ENNReal.ofReal ((Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2 * (1 / 2 : ℝ) ^ j) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' j : ℕ, (Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2 * (1 / 2 : ℝ) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_h).symm
      _ = ENNReal.ofReal ((2 * Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2) := by rw [hsum_v]
  have hH2_int : Integrable H₂ M.stackMeasure := by
    refine ⟨hH2_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∀ ω, ‖H₂ ω‖ₑ = ENNReal.ofReal (H₂ ω) := fun ω => Real.enorm_eq_ofReal (hH2_nn ω)
    simp_rw [heq]
    exact lt_of_le_of_lt hH2_lint ENNReal.ofReal_lt_top
  have hH2_exp : 440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * (∫ ω, H₂ ω ∂M.stackMeasure) ≤
      1250 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hH2_nn) hH2_meas.aestronglyMeasurable]
    have h2b := ENNReal.toReal_mono ENNReal.ofReal_ne_top hH2_lint
    rw [ENNReal.toReal_ofReal (by positivity)] at h2b
    have hcoef_le : 440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * ((2 * Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2) ≤
        1250 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 := by
      have hrtSA_le : Real.sqrt ((S : ℝ) * (A : ℝ)) ≤ denom32 := by
        dsimp only [denom32]
        have h1 : Real.sqrt ((S : ℝ) * (A : ℝ)) ≤ Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith only [hSA1, hK1])
        exact le_trans h1 (le_mul_of_one_le_left (Real.sqrt_nonneg _) hSAK1)
      have hdiv_le : Real.sqrt ((S : ℝ) * (A : ℝ)) / denom32 ≤ 1 :=
        (div_le_one hdenom32_pos).mpr hrtSA_le
      have h880 : 880 * Real.sqrt 2 ≤ 1250 := by
        have hsq : (880 * Real.sqrt 2) ^ 2 ≤ 1250 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg 2]
      have hS2A : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (A : ℝ) := by nlinarith only [hS1, hSA1]
      have hrew : 440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * ((2 * Real.sqrt 2 / denom32) * (lambdaMax M K) ^ 2) =
          (880 * Real.sqrt 2) * (Real.sqrt ((S : ℝ) * (A : ℝ)) / denom32) * (Rstar * (lambdaMax M K) ^ 2) := by ring
      rw [hrew]
      have h1 : (880 * Real.sqrt 2) * (Real.sqrt ((S : ℝ) * (A : ℝ)) / denom32) ≤ 1250 * 1 :=
        mul_le_mul h880 hdiv_le (by positivity) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Rstar * (lambdaMax M K) ^ 2)
      have h3 := mul_le_mul_of_nonneg_left hS2A (by positivity : 0 ≤ 1250 * Rstar * (lambdaMax M K) ^ 2)
      linarith
    have hm := mul_le_mul_of_nonneg_left h2b (by positivity : 0 ≤ 440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)))
    linarith
  exact ⟨hH1_int, hH1_exp, hH2_int, hH2_exp⟩

-- Theorem 2: Expected Regret Upper Bound of SM-OVO
theorem theorem_2_smOvo_upper_bound {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar) :
    expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK Rstar hR) K ≤
      130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K +
      102000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 := by
  classical
  let alg := smOvoDetLearner hA M.s₀ M.r K Rstar
  -- Reduce expRegret of smOvoLearner (= alg.toRand) to stackMeasure integral of stackRegret
  have hred : expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK Rstar hR) K =
      ∫ ω, stackRegret M alg K ω ∂M.stackMeasure := by
    have hrand : smOvoLearner S A hA M.s₀ M.r M.r_bound K hK Rstar hR = alg.toRand := rfl
    rw [hrand, M.expRegret_eq_integral_det hreach hA alg.toRand K]
    change ∫ _ω₀ : PUnit.{1}, expRegretDet M alg K ∂(Measure.dirac PUnit.unit) = _
    rw [integral_dirac]
    exact (stackReturn_eq_expRegretDet M hreach hA alg K).2.symm
  rw [hred]
  have hint_reg := (stackReturn_eq_expRegretDet M hreach hA alg K).1
  have hL1 := expectation_lambdaFn_pow_le M hS hA hreach alg hK (p := 1) (by norm_num) (by norm_num)
  have hL2 := expectation_lambdaFn_pow_le M hS hA hreach alg hK (p := 2) (by norm_num) (by norm_num)
  have htail := smOvo_bad_tail_integrals M hS hA hreach hopt hK hR hRstar
  have hbc := lemma33_borel_cantelli M hS hA hreach hopt hK hR hRstar
  have htau_ae := stackTau_ae_ne_top M hreach hA alg K
  let H₁ : StackEnv S A → ℝ := fun ω =>
    if smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω then
      (K : ℝ) * Rstar + (2 : ℝ) ^ ((smOvoLastFail M hA K Rstar ω).toNat + 2) + 2 * Rstar
    else 0
  let H₂ : StackEnv S A → ℝ := fun ω =>
    if smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω then
      Real.sqrt (smOvoTStar M hA K Rstar ω : ℝ) *
        (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2
    else 0
  let RHS : StackEnv S A → ℝ := fun ω =>
    130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) *
      lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ) +
    100000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) *
      (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2 +
    440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * H₂ ω +
    H₁ ω
  have hL1_int : Integrable (fun ω => lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) M.stackMeasure := by
    simpa [pow_one] using hL1.1
  have hL1_le : ∫ ω, lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ) ∂M.stackMeasure ≤ lambdaMax M K := by
    simpa [pow_one] using hL1.2
  have hint_c1 : Integrable (fun ω => 130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) *
      lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) M.stackMeasure := hL1_int.const_mul _
  have hint_c2 : Integrable (fun ω => 100000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) *
      (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2) M.stackMeasure := hL2.1.const_mul _
  have hint_c3 : Integrable (fun ω => 440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * H₂ ω) M.stackMeasure :=
    htail.2.2.1.const_mul _
  have hint_H1 : Integrable H₁ M.stackMeasure := htail.1
  have hint_12 : Integrable (fun ω => 130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) *
      lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ) +
      100000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) *
        (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2) M.stackMeasure :=
    hint_c1.add hint_c2
  have hint_123 : Integrable (fun ω => 130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) *
      lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ) +
      100000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) *
        (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2 +
      440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * H₂ ω) M.stackMeasure :=
    hint_12.add hint_c3
  have hint_RHS : Integrable RHS M.stackMeasure := hint_123.add hint_H1
  have hae_le : ∀ᵐ ω ∂M.stackMeasure, stackRegret M alg K ω ≤ RHS ω := by
    filter_upwards [htau_ae, hbc.1] with ω htau hev
    have hTau_eq : stackTau M.s₀ alg K ω = ((stackTau M.s₀ alg K ω).toNat : ℕ∞) :=
      (ENat.coe_toNat htau).symm
    have hpw := smOvo_pathwise_bound M hS hA hreach hopt hK hR hRstar hev (hbc.2.1 ω hev) hTau_eq
    dsimp only [RHS, H₁, H₂]
    by_cases hJ : 0 ≤ smOvoLastFail M hA K Rstar ω
    · have hcond : smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω := ⟨hev, hJ⟩
      rw [if_pos hcond, if_pos hcond]
      dsimp only at hpw
      rw [if_pos hJ, if_pos hJ] at hpw
      exact hpw
    · have hcond : ¬ (smOvoEventuallyGood M hA K Rstar ω ∧ 0 ≤ smOvoLastFail M hA K Rstar ω) :=
        fun h => hJ h.2
      rw [if_neg hcond, if_neg hcond]
      dsimp only at hpw
      rw [if_neg hJ, if_neg hJ] at hpw
      exact hpw
  have hint_le := integral_mono_ae hint_reg hint_RHS hae_le
  have hRHS_eq : ∫ ω, RHS ω ∂M.stackMeasure =
      130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) *
        (∫ ω, lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ) ∂M.stackMeasure) +
      100000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) *
        (∫ ω, (lambdaFn S A K ((stackTau M.s₀ alg K ω).toNat : ℝ)) ^ 2 ∂M.stackMeasure) +
      440 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ)) * (∫ ω, H₂ ω ∂M.stackMeasure) +
      (∫ ω, H₁ ω ∂M.stackMeasure) := by
    dsimp only [RHS]
    rw [integral_add hint_123 hint_H1, integral_add hint_12 hint_c3, integral_add hint_c1 hint_c2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hRHS_eq] at hint_le
  have hR_pos : 0 < Rstar := by linarith
  have hm1 := mul_le_mul_of_nonneg_left hL1_le (by positivity : 0 ≤ 130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)))
  have hm2 := mul_le_mul_of_nonneg_left hL2.2 (by positivity : 0 ≤ 100000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ))
  have hpos_L2 : 0 ≤ Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 := by positivity
  linarith [htail.2.1, htail.2.2.2]

-- Exact question.json specialization with Rstar = M.Rstar π_star and |Vstar s₀| >= 1
theorem theorem_2_exact_Rstar {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hadm : M.Admissible) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) :
    let hR := M.one_le_Rstar hadm hA hopt
    expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK (M.Rstar π_star) hR) K ≤
      130 * M.Rstar π_star * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K +
      102000 * M.Rstar π_star * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 :=
  theorem_2_smOvo_upper_bound M hS hA hadm.1 hopt hK (M.one_le_Rstar hadm hA hopt) le_rfl

-- Corollary 2A: Pure O~(Rstar * sqrt(SAK)) beyond burn-in and fixed-(S, A) bound for all K >= 1
theorem corollary_2A {S A : ℕ} (M : SignedSSP S A) (hS : 1 ≤ S) (hA : 0 < A)
    (hreach : M.AllReach) {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (hRstar : M.Rstar π_star ≤ Rstar) :
    ((S : ℝ) ^ 3 * (A : ℝ) * (lambdaMax M K) ^ 2 ≤ (K : ℝ) →
      expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK Rstar hR) K ≤
        102130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K) ∧
    expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK Rstar hR) K ≤
      (130 * Real.sqrt ((S : ℝ) * (A : ℝ)) + 102000 * (S : ℝ) ^ 2 * (A : ℝ)) *
        Rstar * Real.sqrt (K : ℝ) * (lambdaMax M K) ^ 2 := by
  have h2 := theorem_2_smOvo_upper_bound M hS hA hreach hopt hK hR hRstar
  have hTmax_nn : 0 ≤ (K : ℝ) * M.Tmax :=
    mul_nonneg (Nat.cast_nonneg K) (le_trans zero_le_one (M.Tmax_bounds hreach hA).1)
  have hLmax6 : 6 ≤ lambdaMax M K := lambdaFn_ge_six S A K hTmax_nn
  have hLmax_pos : 0 < lambdaMax M K := by linarith
  have hR_pos : 0 < Rstar := by linarith
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  constructor
  · intro hburn
    have hburn_sq : (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 ≤
        Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K := by
      have h1 : ((S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2) ^ 2 ≤
          (Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K) ^ 2 := by
        conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hburn (by positivity : 0 ≤ (S : ℝ) * (A : ℝ) * (lambdaMax M K) ^ 2)
        linarith [show ((S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2) ^ 2 =
          (S : ℝ) * (A : ℝ) * (lambdaMax M K) ^ 2 * ((S : ℝ) ^ 3 * (A : ℝ) * (lambdaMax M K) ^ 2) by ring,
          show (S : ℝ) * (A : ℝ) * (K : ℝ) * (lambdaMax M K) ^ 2 =
          (S : ℝ) * (A : ℝ) * (lambdaMax M K) ^ 2 * (K : ℝ) by ring]
      nlinarith only [h1, show 0 ≤ (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 by positivity,
        show 0 ≤ Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K by positivity]
    have hm := mul_le_mul_of_nonneg_left hburn_sq (by positivity : 0 ≤ 102000 * Rstar)
    linarith
  · have hrt_split : Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) =
        Real.sqrt ((S : ℝ) * (A : ℝ)) * Real.sqrt (K : ℝ) :=
      Real.sqrt_mul (by positivity) _
    have hL_le : lambdaMax M K ≤ (lambdaMax M K) ^ 2 := by nlinarith only [hLmax6]
    have h1_le_rtK : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hK1
    have ht1 : 130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K ≤
        130 * Real.sqrt ((S : ℝ) * (A : ℝ)) * Rstar * Real.sqrt (K : ℝ) * (lambdaMax M K) ^ 2 := by
      rw [hrt_split]
      have hm := mul_le_mul_of_nonneg_left hL_le
        (by positivity : 0 ≤ 130 * Rstar * (Real.sqrt ((S : ℝ) * (A : ℝ)) * Real.sqrt (K : ℝ)))
      linarith
    have ht2 : 102000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 ≤
        102000 * (S : ℝ) ^ 2 * (A : ℝ) * Rstar * Real.sqrt (K : ℝ) * (lambdaMax M K) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1_le_rtK
        (by positivity : 0 ≤ 102000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2)
      linarith
    linarith

end FrontierRL.SignedSSP387

-- ===== Stage6_Certificate.lean =====
namespace FrontierRL.SignedSSP387.Certificate

-- Target 1: Proposition 1.1 (Structural Sign-Free Characterization)

def structuralCharacterization : Prop :=
  ∀ {S A : ℕ} (M : SignedSSP S A) (hA : 0 < A) (_hreach : M.AllReach),
    M.Rmax ≤ Real.sqrt 108 * M.Tmax ∧
    (∀ (π : StatDetPolicy S A),
      let V : Fin S → ℝ := fun s => epValue M π.toDet s
      let W : Fin S → ℝ := fun s => epSecondMoment M π.toDet s
      let Sig : Fin S → ℝ := fun s => W s - (V s) ^ 2
      (∀ s : Fin S, 0 ≤ Sig s) ∧
      (∀ s : Fin S, V s = M.r s (π s) + dot (M.P s (π s)) (AugState.extZero V)) ∧
      (∀ s : Fin S, W s = (M.r s (π s)) ^ 2 +
        2 * M.r s (π s) * dot (M.P s (π s)) (AugState.extZero V) +
        dot (M.P s (π s)) (AugState.extZero W)) ∧
      (∀ s : Fin S, Sig s = varDist (M.P s (π s)) (AugState.extZero V) +
        dot (M.P s (π s)) (AugState.extZero Sig))) ∧
    (∃ π_star : StatDetPolicy S A,
      M.IsOptimalPolicy π_star ∧
      (∀ s : Fin S, M.Vstar s = M.bellmanOp hA M.Vstar s) ∧
      (∀ s : Fin S, |M.Vstar s| ≤ M.Rstar π_star) ∧
      (M.Admissible → 1 ≤ M.Rstar π_star))

theorem checkedStructuralCharacterization : structuralCharacterization := by
  intro S A M hA hreach
  refine ⟨M.Rmax_le_sqrt108_Tmax hreach hA,
    fun π => M.prop11_bellman_stationary hreach hA π, ?_⟩
  obtain ⟨π_star, hopt, _, hbell⟩ := M.prop11_exists_optimal hreach hA
  exact ⟨π_star, hopt, hbell, fun s => M.Rstar_ge_abs_Vstar hreach hA hopt s,
    fun hadm => M.one_le_Rstar hadm hA hopt⟩

-- Target 2: Theorem 1A (Single-State Action-Scaling Lower Bound)

def singleStateLowerBound : Prop :=
  ∀ (A : ℕ) (hA : 2 ≤ A) (Rstar : ℝ) (hR : 1 ≤ Rstar)
    (K : ℕ) (_hK : 1 ≤ K) (alg : RandLearner.{0} 1 A),
    (∀ a_star : Fin A,
      let M := singleStateMDP A hA Rstar hR a_star
      let π_star : StatDetPolicy 1 A := fun _ => a_star
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧ M.Rstar π_star = Rstar ∧
      M.Tmax ≤ 2 * (A : ℝ) * Rstar ∧ M.Rmax ≤ 2 * Real.sqrt 2 * (A : ℝ) * Rstar) ∧
    (Rstar = 1 → ∃ a_star : Fin A,
      (3 / 8 : ℝ) * ((A / 2 : ℕ) : ℝ) ≤
        expRegret (singleStateMDP A hA Rstar hR a_star) alg K) ∧
    (1 < Rstar → Rstar < Real.sqrt 6 → ∃ a_star : Fin A,
      (3 / 8 : ℝ) * ((A / 2 : ℕ) : ℝ) - 1 ≤
        expRegret (singleStateMDP A hA Rstar hR a_star) alg K) ∧
    (Real.sqrt 6 ≤ Rstar → 8 ≤ A → ∃ a_star : Fin A,
      let p := geomParam Rstar
      (3 / (4 * Real.exp 1)) * ((Nat.floor ((A : ℝ) / (2 * p)) : ℝ) + 1) - 1 / p ≤
        expRegret (singleStateMDP A hA Rstar hR a_star) alg K ∧
      (3 * (A : ℝ) / (8 * Real.exp 1) - 1) * (Rstar / Real.sqrt 2) ≤
        (3 / (4 * Real.exp 1)) * ((Nat.floor ((A : ℝ) / (2 * p)) : ℝ) + 1) - 1 / p)

theorem checkedSingleStateLowerBound : singleStateLowerBound :=
  fun A hA Rstar hR K hK alg => theorem_1A.{0} A hA Rstar hR K hK alg

-- Target 3: Theorem 1B (Alternating Lock State-Action Lower Bound)

def alternatingLockLowerBound : Prop :=
  ∀ (S : ℕ) (hS : 3 ≤ S) (A : ℕ) (hA : 2 ≤ A) (K : ℕ) (_hK : 1 ≤ K)
    (alg : RandLearner.{0} S A),
    (∀ a_star : Fin (lockL S) → Fin A,
      let M := lockMDP S hS A hA a_star
      let π_star := lockOptPol S A hA a_star
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧
      M.Vstar M.s₀ = 1 ∧ M.Rstar π_star = 1 ∧
      M.Tmax ≤ 4 * (lockL S : ℝ) * (lockM S A : ℝ) + 2 * (lockL S : ℝ) + 1 ∧
      M.Rmax ≤ Real.sqrt 108 * M.Tmax) ∧
    (∃ a_star : Fin (lockL S) → Fin A,
      (3 / 8 : ℝ) * (lockL S : ℝ) * ((A : ℝ) - 1) ≤
        expRegret (lockMDP S hS A hA a_star) alg K)

theorem checkedAlternatingLockLowerBound : alternatingLockLowerBound :=
  fun S hS A hA K hK alg => theorem_1B.{0} S hS A hA K hK alg

-- Target 4: Corollary 1C (All-K Disproof of Pure O~(R_star * sqrt(SAK)))

def allKDisproof : Prop :=
  ∀ (alg : UniversalLearner.{0}) (C p : ℝ), 0 < C → 0 < p →
    (∃ (A : ℕ) (_hA : 2 ≤ A) (M : SignedSSP 1 A) (π_star : StatDetPolicy 1 A),
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧ M.Rstar π_star = 1 ∧
      C * (1 + Real.log (1 * (A : ℝ) * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p *
        M.Rstar π_star * Real.sqrt (1 * (A : ℝ) * 1) <
      expRegret M (alg 1 A (by omega) M.s₀ M.r M.r_bound 1 le_rfl 1 le_rfl) 1) ∧
    (∃ (S : ℕ) (_hS : 3 ≤ S) (M : SignedSSP S 2) (π_star : StatDetPolicy S 2),
      M.Admissible ∧ M.IsOptimalPolicy π_star ∧ M.Rstar π_star = 1 ∧
      C * (1 + Real.log ((S : ℝ) * 2 * 1 * M.Rstar π_star * M.Rmax * M.Tmax)) ^ p *
        M.Rstar π_star * Real.sqrt ((S : ℝ) * 2 * 1) <
      expRegret M (alg S 2 (by omega) M.s₀ M.r M.r_bound 1 le_rfl 1 le_rfl) 1)

theorem checkedAllKDisproof : allKDisproof :=
  fun alg C p hC hp => corollary_1C.{0} alg C p hC hp

-- Target 5: Concentration, Stack Coupling, Block Borel-Cantelli, and Feasibility/Optimism (Lemmas 3.1-3.4)

def concentrationAndFeasibility : Prop :=
  (∀ {S A : ℕ} (M : SignedSSP S A) (_hreach : M.AllReach) (_hA : 0 < A) (alg : DetLearner S A) (K : ℕ),
    Integrable (stackRegret M alg K) M.stackMeasure ∧
    ∫ ω, stackRegret M alg K ω ∂M.stackMeasure = expRegretDet M alg K) ∧
  (∀ {S A : ℕ} (M : SignedSSP S A) (_hS : 1 ≤ S) (hA : 0 < A) (_hreach : M.AllReach)
    {π_star : StatDetPolicy S A} (_hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (_hK : 1 ≤ K) {Rstar : ℝ} (_hR : 1 ≤ Rstar) (_hRstar : M.Rstar π_star ≤ Rstar),
    (∀ᵐ ω ∂M.stackMeasure, smOvoEventuallyGood M hA K Rstar ω) ∧
    (∀ j : ℕ, M.stackMeasure {ω | smOvoEventuallyGood M hA K Rstar ω ∧ smOvoLastFail M hA K Rstar ω = (j : ℤ)} ≤
      ENNReal.ofReal (1 / ((S : ℝ) * (A : ℝ) * (K : ℝ) * (2 : ℝ) ^ j) ^ 3)) ∧
    (∀ {ω : StackEnv S A} {u : ℕ},
      ω ∈ smOvoGoodBlock M hA K Rstar (smOvoBlockIdx (smOvoStart hA M.s₀ M.r K Rstar ω u)) →
      let h := stackHist M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) ω u
      let u₀ := smOvoIntervalStart u h
      let h₀ := histPrefix h u₀ (smOvoIntervalStart_le u h)
      let ι₀ := iotaFn S A K (smOvoBlockIdx u₀)
      smOvoFeasible M.r Rstar ι₀ (fun s a => histVisitCount h₀ s a) (fun s a => histEmpDist h₀ s a)
        (smOvoTripleOfHist hA M.s₀ M.r K Rstar h).1
        (smOvoTripleOfHist hA M.s₀ M.r K Rstar h).2.1
        (smOvoTripleOfHist hA M.s₀ M.r K Rstar h).2.2 ∧
      M.Vstar M.s₀ ≤ (smOvoTripleOfHist hA M.s₀ M.r K Rstar h).2.1 M.s₀))

theorem checkedConcentrationAndFeasibility : concentrationAndFeasibility := by
  refine ⟨fun M hreach hA alg K => stackReturn_eq_expRegretDet M hreach hA alg K,
    fun M hS hA hreach π_star hopt K hK Rstar hR hRstar => ?_⟩
  have hbc := lemma33_borel_cantelli M hS hA hreach hopt hK hR hRstar
  exact ⟨hbc.1, hbc.2.2.2, fun hgood =>
    lemma34_feasibility_optimism M hS hA hreach hopt hK hR hRstar hgood⟩

-- Target 6: Harmonic, Higher-Order Variance, and Sign-Free Delta Telescoping Bounds (Lemmas 3.5-3.8)

def varianceAndDeltaBounds : Prop :=
  (∀ {S A : ℕ} (M : SignedSSP S A) (_hS : 1 ≤ S) (hA : 0 < A) (_hreach : M.AllReach)
    {π_star : StatDetPolicy S A} (_hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (_hK : 1 ≤ K) {Rstar : ℝ} (_hR : 1 ≤ Rstar) (_hRstar : M.Rstar π_star ≤ Rstar)
    {ω : StackEnv S A} {T : ℕ}
    (_hev : smOvoEventuallyGood M hA K Rstar ω)
    (_hgood_gt : ∀ j : ℕ, smOvoLastFail M hA K Rstar ω < (j : ℤ) → ω ∈ smOvoGoodBlock M hA K Rstar j)
    (_hTau : stackTau M.s₀ (smOvoDetLearner hA M.s₀ M.r K Rstar) K ω = (T : ℕ∞))
    (_hTgt : smOvoTStar M hA K Rstar ω < T),
    let tStar := smOvoTStar M hA K Rstar ω
    let ι := iotaFn S A K (Nat.log 2 T)
    let L := smOvoHarmonic hA M.s₀ M.r K Rstar ω tStar T ι
    let Msw : ℝ := (smOvoSwitchCount hA M.s₀ M.r K Rstar ω tStar T : ℝ)
    let Splus : ℝ := (S : ℝ) + 1
    L ≤ 2 * (S : ℝ) * (A : ℝ) * ι * (1 + Real.log (T : ℝ)) ∧
    Msw ≤ ((S : ℝ) * (A : ℝ) + 1) * (1 + Real.log (T : ℝ) / Real.log 2) ∧
    postDVtil M hA K Rstar ω tStar T ≤
      6 * (K : ℝ) + 6 * Msw + 22 * Real.sqrt ((tStar : ℝ) * ι) +
        (26650 + (postI T : ℝ)) * ι + 30080 * Splus * L ∧
    postE M hA K Rstar ω tStar T ≤
      14 * Real.sqrt (postDV M hA K Rstar ω tStar T * L) +
      1856 * Splus * Rstar * L + 186 * Splus * Rstar * ι +
      6 * Rstar * Msw + 12 * Rstar * Real.sqrt ((tStar : ℝ) * ι) ∧
    postReg M hA K Rstar ω tStar T ≤
      postE M hA K Rstar ω tStar T + 4 * Real.sqrt (postDV M hA K Rstar ω tStar T * ι) +
      2 * Rstar * Msw + 8 * Rstar * Real.sqrt ((tStar : ℝ) * ι) + 8 * Rstar * ι)

theorem checkedVarianceAndDeltaBounds : varianceAndDeltaBounds := by
  intro S A M hS hA hreach π_star hopt K hK Rstar hR hRstar ω T hev hgood_gt hTau hTgt
  have hT1 : 1 ≤ T := by omega
  have hι_nn : 0 ≤ iotaFn S A K (Nat.log 2 T) := by linarith [iotaFn_ge_ten hS hA hK (Nat.log 2 T)]
  have h35 := lemma35_harmonic_and_switches hA M.s₀ M.r K Rstar ω hT1 hι_nn
    (tStar := smOvoTStar M hA K Rstar ω)
  have h37 := lemma37_post_variance M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
  have h38 := lemma38_eliminating_sqrt_S M hS hA hreach hopt hK hR hRstar hev hgood_gt hTau hTgt
  exact ⟨h35.1, h35.2, h37, h38.1, h38.2⟩

-- Target 7: Theorem 2 & Corollary 2A (SM-OVO Sharp Expected Regret Upper Bound)

def smOvoUpperBound : Prop :=
  (∀ {S A : ℕ} (M : SignedSSP S A) (_hS : 1 ≤ S) (hA : 0 < A) (hadm : M.Admissible)
    {π_star : StatDetPolicy S A} (hopt : M.IsOptimalPolicy π_star) {K : ℕ} (hK : 1 ≤ K),
    let hR := M.one_le_Rstar hadm hA hopt
    expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK (M.Rstar π_star) hR) K ≤
      130 * M.Rstar π_star * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K +
      102000 * M.Rstar π_star * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2) ∧
  (∀ {S A : ℕ} (M : SignedSSP S A) (_hS : 1 ≤ S) (hA : 0 < A) (_hreach : M.AllReach)
    {π_star : StatDetPolicy S A} (_hopt : M.IsOptimalPolicy π_star)
    {K : ℕ} (hK : 1 ≤ K) {Rstar : ℝ} (hR : 1 ≤ Rstar) (_hRstar : M.Rstar π_star ≤ Rstar),
    expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK Rstar hR) K ≤
      130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K +
      102000 * Rstar * (S : ℝ) ^ 2 * (A : ℝ) * (lambdaMax M K) ^ 2 ∧
    ((S : ℝ) ^ 3 * (A : ℝ) * (lambdaMax M K) ^ 2 ≤ (K : ℝ) →
      expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK Rstar hR) K ≤
        102130 * Rstar * Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) * lambdaMax M K) ∧
    expRegret M (smOvoLearner S A hA M.s₀ M.r M.r_bound K hK Rstar hR) K ≤
      (130 * Real.sqrt ((S : ℝ) * (A : ℝ)) + 102000 * (S : ℝ) ^ 2 * (A : ℝ)) *
        Rstar * Real.sqrt (K : ℝ) * (lambdaMax M K) ^ 2)

theorem checkedSMOVOUpperBound : smOvoUpperBound := by
  refine ⟨fun M hS hA hadm π_star hopt K hK => theorem_2_exact_Rstar M hS hA hadm hopt hK,
    fun M hS hA hreach π_star hopt K hK Rstar hR hRstar => ?_⟩
  have h2 := theorem_2_smOvo_upper_bound M hS hA hreach hopt hK hR hRstar
  have h2A := corollary_2A M hS hA hreach hopt hK hR hRstar
  exact ⟨h2, h2A.1, h2A.2⟩

end FrontierRL.SignedSSP387.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.SignedSSP387.Certificate.structuralCharacterization := FrontierRL.SignedSSP387.Certificate.checkedStructuralCharacterization
#print axioms FrontierRL.SignedSSP387.Certificate.checkedStructuralCharacterization
example : FrontierRL.SignedSSP387.Certificate.singleStateLowerBound := FrontierRL.SignedSSP387.Certificate.checkedSingleStateLowerBound
#print axioms FrontierRL.SignedSSP387.Certificate.checkedSingleStateLowerBound
example : FrontierRL.SignedSSP387.Certificate.alternatingLockLowerBound := FrontierRL.SignedSSP387.Certificate.checkedAlternatingLockLowerBound
#print axioms FrontierRL.SignedSSP387.Certificate.checkedAlternatingLockLowerBound
example : FrontierRL.SignedSSP387.Certificate.allKDisproof := FrontierRL.SignedSSP387.Certificate.checkedAllKDisproof
#print axioms FrontierRL.SignedSSP387.Certificate.checkedAllKDisproof
example : FrontierRL.SignedSSP387.Certificate.concentrationAndFeasibility := FrontierRL.SignedSSP387.Certificate.checkedConcentrationAndFeasibility
#print axioms FrontierRL.SignedSSP387.Certificate.checkedConcentrationAndFeasibility
example : FrontierRL.SignedSSP387.Certificate.varianceAndDeltaBounds := FrontierRL.SignedSSP387.Certificate.checkedVarianceAndDeltaBounds
#print axioms FrontierRL.SignedSSP387.Certificate.checkedVarianceAndDeltaBounds
example : FrontierRL.SignedSSP387.Certificate.smOvoUpperBound := FrontierRL.SignedSSP387.Certificate.checkedSMOVOUpperBound
#print axioms FrontierRL.SignedSSP387.Certificate.checkedSMOVOUpperBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false

-- Stage1_Model
namespace FrontierRL.StructuredArms330

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

noncomputable section

-- Section 1: Euclidean Vectors, Inner Products, and Fixed Action Sets X(d, K)

abbrev Vec (d : ℕ) : Type := Fin d → ℝ

def dot {d : ℕ} (x θ : Vec d) : ℝ := ∑ i : Fin d, x i * θ i

lemma dot_comm {d : ℕ} (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_sub_left {d : ℕ} (x y θ : Vec d) : dot (x - y) θ = dot x θ - dot y θ := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp [sub_mul]

lemma dot_sub_right {d : ℕ} (x θ₁ θ₂ : Vec d) : dot x (θ₁ - θ₂) = dot x θ₁ - dot x θ₂ := by
  rw [dot_comm, dot_sub_left, dot_comm θ₁, dot_comm θ₂]

lemma dot_smul_left {d : ℕ} (c : ℝ) (x θ : Vec d) : dot (c • x) θ = c * dot x θ := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]

lemma dot_smul_right {d : ℕ} (c : ℝ) (x θ : Vec d) : dot x (c • θ) = c * dot x θ := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_neg_right {d : ℕ} (x θ : Vec d) : dot x (-θ) = -dot x θ := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp

lemma dot_zero_right {d : ℕ} (x : Vec d) : dot x 0 = 0 := by simp [dot]

lemma dot_single_left {d : ℕ} (i : Fin d) (c : ℝ) (θ : Vec d) : dot (Pi.single i c) θ = c * θ i := by
  unfold dot
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun hi => False.elim (hi (Finset.mem_univ i)))]
  simp

lemma dot_single_right {d : ℕ} (x : Vec d) (i : Fin d) (c : ℝ) : dot x (Pi.single i c) = x i * c := by
  rw [dot_comm, dot_single_left, mul_comm]

lemma dot_self_nonneg {d : ℕ} (x : Vec d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma dot_self_eq_sum_sq {d : ℕ} (x : Vec d) : dot x x = ∑ i : Fin d, (x i) ^ 2 :=
  Finset.sum_congr rfl fun _ _ => (sq _).symm

lemma sq_dot_le_mul_self {d : ℕ} (x y : Vec d) : (dot x y) ^ 2 ≤ dot x x * dot y y := by
  rw [dot_self_eq_sum_sq, dot_self_eq_sum_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma abs_dot_le_sqrt_mul {d : ℕ} (x y : Vec d) : |dot x y| ≤ Real.sqrt (dot x x) * Real.sqrt (dot y y) := by
  rw [← Real.sqrt_mul (dot_self_nonneg x), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_dot_le_mul_self x y)

lemma measurable_dot {d : ℕ} : Measurable (fun p : Vec d × Vec d => dot p.1 p.2) :=
  Finset.measurable_sum Finset.univ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)

structure ActionSet (d K : ℕ) where
  arms : Finset (Vec d)
  card_eq : arms.card = K
  span_eq_top : Submodule.span ℝ (arms : Set (Vec d)) = ⊤

abbrev ActionSet.Arm {d K : ℕ} (X : ActionSet d K) : Type :=
  { x : Vec d // x ∈ X.arms }

instance {d K : ℕ} (X : ActionSet d K) : Fintype X.Arm := inferInstance
instance {d K : ℕ} (X : ActionSet d K) : DecidableEq X.Arm := inferInstance
instance {d K : ℕ} (X : ActionSet d K) : DiscreteMeasurableSpace X.Arm :=
  ⟨fun s => (Set.toFinite s).measurableSet⟩

lemma ActionSet.card_arm {d K : ℕ} (X : ActionSet d K) : Fintype.card X.Arm = K := by
  rw [Fintype.card_coe, X.card_eq]

lemma ActionSet.nonempty_arm {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) : Nonempty X.Arm := by
  have hpos : 0 < X.arms.card := by
    rw [X.card_eq]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨x, hx⟩⟩

lemma ActionSet.univ_nonempty {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) :
    (Finset.univ : Finset X.Arm).Nonempty := by
  haveI := X.nonempty_arm hK
  exact Finset.univ_nonempty

lemma span_eq_top_of_scaled_basis {d : ℕ} {S : Set (Vec d)} {c : ℝ} (hc : c ≠ 0)
    (hmem : ∀ i : Fin d, c • (Pi.single i (1 : ℝ) : Vec d) ∈ S) :
    Submodule.span ℝ S = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin d, (v i / c) • (c • (Pi.single i (1 : ℝ) : Vec d)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, div_mul_cancel₀ _ hc]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem i))

-- Section 2: Deterministic Policies and Stationary Rademacher Cube Distributions

def prefixBits {T : ℕ} (y : Fin T → Bool) (k : ℕ) (hk : k ≤ T) : Fin k → Bool :=
  fun s => y ⟨s.1, lt_of_lt_of_le s.2 hk⟩

structure DetPolicy {d K : ℕ} (X : ActionSet d K) (T : ℕ) where
  act : (t : Fin T) → (Fin t.1 → Bool) → X.Arm

def trajAct {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    (y : Fin T → Bool) (t : Fin T) : X.Arm :=
  π.act t (prefixBits y t.1 (le_of_lt t.2))

def radVal (b : Bool) : ℝ := if b then 1 else -1

def radStep (b : Bool) (m : ℝ) : ℝ := (1 + radVal b * m) / 2

lemma radStep_true (m : ℝ) : radStep true m = (1 + m) / 2 := by simp [radStep, radVal]
lemma radStep_false (m : ℝ) : radStep false m = (1 - m) / 2 := by simp [radStep, radVal]; ring
lemma radStep_add_bool (m : ℝ) : radStep true m + radStep false m = 1 := by rw [radStep_true, radStep_false]; ring
lemma sum_radStep_bool (m : ℝ) : ∑ b : Bool, radStep b m = 1 := by rw [Fintype.sum_bool, radStep_add_bool]

lemma radStep_ge_quarter {m : ℝ} (hm : |m| ≤ 1 / 2) (b : Bool) : (1 / 4 : ℝ) ≤ radStep b m := by
  have h1 := abs_le.mp hm
  cases b
  · rw [radStep_false]; linarith
  · rw [radStep_true]; linarith

lemma radStep_pos {m : ℝ} (hm : |m| ≤ 1 / 2) (b : Bool) : 0 < radStep b m :=
  lt_of_lt_of_le (by norm_num) (radStep_ge_quarter hm b)

def radProb {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (θ : Vec d) (y : Fin T → Bool) : ℝ :=
  ∏ t : Fin T, radStep (y t) (dot (trajAct π y t).1 θ)

def radProbPrefix {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (θ : Vec d)
    (k : ℕ) (hk : k ≤ T) (u : Fin k → Bool) : ℝ :=
  ∏ t : Fin k, radStep (u t) (dot (π.act ⟨t.1, lt_of_lt_of_le t.2 hk⟩ (fun s : Fin t.1 => u ⟨s.1, lt_trans s.2 t.2⟩)).1 θ)

lemma radProb_ge_quarter_pow {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    {θ : Vec d} (hθ : ∀ x ∈ X.arms, |dot x θ| ≤ 1 / 2) (y : Fin T → Bool) : (1 / 4 : ℝ) ^ T ≤ radProb π θ y := by
  rw [show (1 / 4 : ℝ) ^ T = ∏ _t : Fin T, (1 / 4 : ℝ) by simp]
  exact Finset.prod_le_prod (fun _ _ => by norm_num) fun t _ => radStep_ge_quarter (hθ _ (trajAct π y t).2) (y t)

lemma radProb_pos {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    {θ : Vec d} (hθ : ∀ x ∈ X.arms, |dot x θ| ≤ 1 / 2) (y : Fin T → Bool) : 0 < radProb π θ y :=
  lt_of_lt_of_le (by positivity) (radProb_ge_quarter_pow π hθ y)

lemma radProbPrefix_pos {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    {θ : Vec d} (hθ : ∀ x ∈ X.arms, |dot x θ| ≤ 1 / 2) (k : ℕ) (hk : k ≤ T) (u : Fin k → Bool) :
    0 < radProbPrefix π θ k hk u :=
  Finset.prod_pos fun t _ => radStep_pos (hθ _ (π.act _ _).2) (u t)

lemma radProbPrefix_zero {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (θ : Vec d) (u : Fin 0 → Bool) :
    radProbPrefix π θ 0 (Nat.zero_le T) u = 1 := by simp [radProbPrefix]

lemma snoc_eq_iff {α : Type*} {k : ℕ} (f g : Fin k → α) (a b : α) :
    Fin.snoc (α := fun _ => α) f a = Fin.snoc (α := fun _ => α) g b ↔ f = g ∧ a = b :=
  ⟨fun h => ⟨funext fun i => by simpa using congrFun h i.castSucc, by simpa using congrFun h (Fin.last k)⟩,
   fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

lemma radProbPrefix_succ {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    (θ : Vec d) {k : ℕ} (hk : k + 1 ≤ T) (u : Fin k → Bool) (b : Bool) :
    radProbPrefix π θ (k + 1) hk (Fin.snoc u b) =
      radProbPrefix π θ k (Nat.le_of_succ_le hk) u * radStep b (dot (π.act ⟨k, hk⟩ u).1 θ) := by
  unfold radProbPrefix; rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    have hpre : (fun s : Fin t.1 => Fin.snoc (α := fun _ => Bool) u b ⟨s.1, lt_trans s.2 t.castSucc.2⟩) =
        fun s : Fin t.1 => u ⟨s.1, lt_trans s.2 t.2⟩ :=
      funext fun s => Fin.snoc_castSucc (α := fun _ => Bool) (x := b) (p := u) ⟨s.1, lt_trans s.2 t.2⟩
    simp only [Fin.coe_castSucc, Fin.snoc_castSucc, hpre]
  · have hpre : (fun s : Fin k => Fin.snoc (α := fun _ => Bool) u b ⟨s.1, lt_trans s.2 (Nat.lt_succ_self k)⟩) = u :=
      funext fun s => Fin.snoc_castSucc (α := fun _ => Bool) (x := b) (p := u) s
    simp only [Fin.val_last, Fin.snoc_last, hpre]

lemma prefixBits_succ_eq_snoc {T k : ℕ} (hk : k + 1 ≤ T) (y : Fin T → Bool) :
    prefixBits y (k + 1) hk = Fin.snoc (prefixBits y k (Nat.le_of_succ_le hk)) (y ⟨k, hk⟩) :=
  funext fun s => Fin.lastCases (by simp [prefixBits]) (fun _ => by simp [prefixBits]) s

lemma sum_radProb_cylinder {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (θ : Vec d) :
    ∀ (rem k : ℕ) (hk : k + rem = T) (u : Fin k → Bool),
      ∑ y : Fin T → Bool, (if prefixBits y k (by omega) = u then radProb π θ y else 0) = radProbPrefix π θ k (by omega) u
  | 0, k, hk, u => by
    subst hk
    simp_rw [show ∀ y : Fin k → Bool, prefixBits y k (le_refl k) = y from fun _ => funext fun _ => rfl]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  | rem + 1, k, hk, u => by
    have hk1 : k + 1 ≤ T := by omega
    have hsplit : ∀ y : Fin T → Bool,
        (if prefixBits y k (by omega) = u then radProb π θ y else 0) =
        (if prefixBits y (k + 1) hk1 = Fin.snoc u true then radProb π θ y else 0) +
        (if prefixBits y (k + 1) hk1 = Fin.snoc u false then radProb π θ y else 0) := fun y => by
      rw [prefixBits_succ_eq_snoc hk1 y]
      by_cases hpre : prefixBits y k (Nat.le_of_succ_le hk1) = u
      · rw [hpre]; cases y ⟨k, hk1⟩ <;> simp [Fin.snoc_inj]
      · simp [hpre]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, sum_radProb_cylinder π θ rem (k + 1) (by omega),
        sum_radProb_cylinder π θ rem (k + 1) (by omega), radProbPrefix_succ π θ hk1,
        radProbPrefix_succ π θ hk1, ← mul_add, radStep_add_bool, mul_one]

lemma sum_radProb_eq_one {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (θ : Vec d) :
    ∑ y : Fin T → Bool, radProb π θ y = 1 := by
  have h := sum_radProb_cylinder π θ T 0 (Nat.zero_add T) Fin.elim0
  simp only [show ∀ y : Fin T → Bool, prefixBits y 0 (Nat.zero_le T) = Fin.elim0 from fun _ => funext fun i => Fin.elim0 i, ↓reduceIte] at h
  rw [h, radProbPrefix_zero]

lemma sum_radProb_mul_prefix_fn {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    (θ : Vec d) (k : ℕ) (hk : k ≤ T) (f : (Fin k → Bool) → ℝ) :
    ∑ y : Fin T → Bool, radProb π θ y * f (prefixBits y k hk) = ∑ u : Fin k → Bool, radProbPrefix π θ k hk u * f u := by
  have hpart : ∑ y, radProb π θ y * f (prefixBits y k hk) = ∑ u, ∑ y, if prefixBits y k hk = u then radProb π θ y * f u else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_ite_eq Finset.univ (prefixBits y k hk)]; simp
  rw [hpart]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hmul : (∑ y, if prefixBits y k hk = u then radProb π θ y * f u else 0) =
      (∑ y, if prefixBits y k hk = u then radProb π θ y else 0) * f u := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hmul, sum_radProb_cylinder π θ (T - k) k (by omega) u]

lemma sum_radProb_mul_step_fn {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    (θ : Vec d) (s : Fin T) (g : (Fin s.1 → Bool) → Bool → ℝ) :
    ∑ y : Fin T → Bool, radProb π θ y * g (prefixBits y s.1 (le_of_lt s.2)) (y s) =
      ∑ y : Fin T → Bool, radProb π θ y * (∑ b : Bool, radStep b (dot (trajAct π y s).1 θ) * g (prefixBits y s.1 (le_of_lt s.2)) b) := by
  have hs1 : s.1 + 1 ≤ T := s.2
  let f1 : (Fin (s.1 + 1) → Bool) → ℝ := fun v => g (fun i : Fin s.1 => v i.castSucc) (v (Fin.last s.1))
  simp_rw [show ∀ y : Fin T → Bool, g (prefixBits y s.1 (le_of_lt s.2)) (y s) = f1 (prefixBits y (s.1 + 1) hs1) from fun _ => rfl]
  rw [sum_radProb_mul_prefix_fn π θ (s.1 + 1) hs1 f1, ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (s.1 + 1) => Bool)),
      Fintype.sum_prod_type, Finset.sum_comm]
  have hRHS : ∑ u : Fin s.1 → Bool, ∑ b : Bool, radProbPrefix π θ (s.1 + 1) hs1 (Fin.snoc u b) * f1 (Fin.snoc u b) =
      ∑ u : Fin s.1 → Bool, radProbPrefix π θ s.1 (le_of_lt s.2) u * (∑ b : Bool, radStep b (dot (π.act s u).1 θ) * g u b) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [radProbPrefix_succ π θ hs1 u b, show f1 (Fin.snoc u b) = g u b by simp only [f1, Fin.snoc_castSucc, Fin.snoc_last]]; ring
  exact hRHS.trans (sum_radProb_mul_prefix_fn π θ s.1 (le_of_lt s.2) _).symm

def detExp {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (θ : Vec d)
    (f : (Fin T → Bool) → ℝ) : ℝ :=
  ∑ y : Fin T → Bool, radProb π θ y * f y

def detLossDiff {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (θ : Vec d)
    (xStar : X.Arm) : ℝ :=
  detExp π θ (fun y => ∑ t : Fin T, dot ((trajAct π y t).1 - xStar.1) θ)

-- Section 3: General Adaptive Environments and Randomized Policies

abbrev FullHist {d K : ℕ} (X : ActionSet d K) (t : ℕ) : Type :=
  Fin t → Vec d × X.Arm × ℝ

abbrev ObsHist {d K : ℕ} (X : ActionSet d K) (t : ℕ) : Type :=
  Fin t → X.Arm × ℝ

def obsOfFull {d K t : ℕ} {X : ActionSet d K} (H : FullHist X t) : ObsHist X t :=
  fun s => ((H s).2.1, (H s).2.2)

lemma measurable_obsOfFull {d K t : ℕ} {X : ActionSet d K} :
    Measurable (@obsOfFull d K t X) := by
  refine measurable_pi_lambda (@obsOfFull d K t X) fun s => ?_
  have hs : Measurable (fun H : FullHist X t => H s) := measurable_pi_apply s
  exact (measurable_fst.comp (measurable_snd.comp hs)).prodMk
    (measurable_snd.comp (measurable_snd.comp hs))

lemma measurable_finSnoc {α : Type*} [MeasurableSpace α] {k : ℕ} :
    Measurable (fun p : (Fin k → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2) := by
  refine measurable_pi_lambda (fun p : (Fin k → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2) fun i => ?_
  refine Fin.lastCases ?_ ?_ i
  · simpa [Fin.snoc_last] using measurable_snd
  · intro j
    simpa [Fin.snoc_castSucc] using (measurable_pi_apply j).comp measurable_fst

def kernelComap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel β γ) (f : α → β) (hf : Measurable f) : Kernel α γ where
  toFun a := κ (f a)
  measurable' := κ.measurable.comp hf

instance {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel β γ) [IsMarkovKernel κ] (f : α → β) (hf : Measurable f) :
    IsMarkovKernel (kernelComap κ f hf) :=
  ⟨fun a => inferInstanceAs (IsProbabilityMeasure (κ (f a)))⟩

structure ValidEnv {d K : ℕ} (X : ActionSet d K) (T : ℕ) where
  lossKernel : (t : Fin T) → Kernel (FullHist X t.1) (Vec d)
  lossMarkov : ∀ t, IsMarkovKernel (lossKernel t)
  lossBounded : ∀ t H, ∀ᵐ θ ∂(lossKernel t H), ∀ x ∈ X.arms, |dot x θ| ≤ 1
  fbKernel : (t : Fin T) → Kernel (FullHist X t.1 × Vec d × X.Arm) ℝ
  fbMarkov : ∀ t, IsMarkovKernel (fbKernel t)
  fbBounded : ∀ t H θ x, (∀ a ∈ X.arms, |dot a θ| ≤ 1) →
    ∀ᵐ y ∂(fbKernel t (H, θ, x)), y ∈ Set.Icc (-1 : ℝ) 1
  fbMean : ∀ t H θ x, (∀ a ∈ X.arms, |dot a θ| ≤ 1) →
    ∫ y, y ∂(fbKernel t (H, θ, x)) = dot x.1 θ

instance {d K T : ℕ} {X : ActionSet d K} (env : ValidEnv X T) (t : Fin T) :
    IsMarkovKernel (env.lossKernel t) := env.lossMarkov t

instance {d K T : ℕ} {X : ActionSet d K} (env : ValidEnv X T) (t : Fin T) :
    IsMarkovKernel (env.fbKernel t) := env.fbMarkov t

instance {d K T : ℕ} {X : ActionSet d K} (env : ValidEnv X T) (t : Fin T) (H : FullHist X t.1) :
    IsProbabilityMeasure (env.lossKernel t H) :=
  (env.lossMarkov t).isProbabilityMeasure H

instance {d K T : ℕ} {X : ActionSet d K} (env : ValidEnv X T) (t : Fin T)
    (p : FullHist X t.1 × Vec d × X.Arm) :
    IsProbabilityMeasure (env.fbKernel t p) :=
  (env.fbMarkov t).isProbabilityMeasure p

def clampUnit (m : ℝ) : ℝ := max (-1 : ℝ) (min 1 m)

lemma clampUnit_mem (m : ℝ) : clampUnit m ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold clampUnit
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma clampUnit_eq_self {m : ℝ} (hm : |m| ≤ 1) : clampUnit m = m := by
  have h := abs_le.mp hm
  unfold clampUnit
  rw [min_eq_right h.2, max_eq_right h.1]

def radMeasure (m : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 + clampUnit m) / 2) • Measure.dirac (1 : ℝ) +
  ENNReal.ofReal ((1 - clampUnit m) / 2) • Measure.dirac (-1 : ℝ)

lemma radMeasure_isProb (m : ℝ) : IsProbabilityMeasure (radMeasure m) := by
  have hc := clampUnit_mem m
  constructor
  simp only [radMeasure, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add (by linarith [hc.1]) (by linarith [hc.2])]
  have h1 : (1 + clampUnit m) / 2 + (1 - clampUnit m) / 2 = 1 := by ring
  rw [h1, ENNReal.ofReal_one]

lemma measurable_radMeasure : Measurable radMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hclamp : Measurable clampUnit :=
    measurable_const.max (measurable_const.min measurable_id)
  have h1 : Measurable fun m => ENNReal.ofReal ((1 + clampUnit m) / 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add hclamp).div_const 2)
  have h2 : Measurable fun m => ENNReal.ofReal ((1 - clampUnit m) / 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub hclamp).div_const 2)
  simpa [radMeasure] using
    (h1.mul_const (Measure.dirac (1 : ℝ) s)).add (h2.mul_const (Measure.dirac (-1 : ℝ) s))

lemma integral_radMeasure (m : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(radMeasure m) =
      ((1 + clampUnit m) / 2) * f 1 + ((1 - clampUnit m) / 2) * f (-1) := by
  have hc := clampUnit_mem m
  have hi1 : Integrable f (ENNReal.ofReal ((1 + clampUnit m) / 2) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal ((1 - clampUnit m) / 2) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [radMeasure, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
  rw [ENNReal.toReal_ofReal (by linarith [hc.1]), ENNReal.toReal_ofReal (by linarith [hc.2])]
  simp [smul_eq_mul]

lemma radMeasure_ae_Icc (m : ℝ) : ∀ᵐ y ∂(radMeasure m), y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff]
  simp [radMeasure]

lemma ae_dirac_of_pred {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a : α} {p : α → Prop} (hp : p a) : ∀ᵐ x ∂(Measure.dirac a), p x := by
  rw [ae_iff]
  refine measure_mono_null (t := ({a} : Set α)ᶜ) ?_ (by simp)
  intro x hx hxa
  have heq : x = a := Set.mem_singleton_iff.mp hxa
  exact hx (heq ▸ hp)

def rademacherEnv {d K : ℕ} (X : ActionSet d K) (T : ℕ) (θ : Vec d)
    (hθ : ∀ x ∈ X.arms, |dot x θ| ≤ 1) : ValidEnv X T where
  lossKernel t := Kernel.const (FullHist X t.1) (Measure.dirac θ)
  lossMarkov _ := inferInstance
  lossBounded t H := by
    simp only [Kernel.const_apply]
    exact ae_dirac_of_pred hθ
  fbKernel t :=
    { toFun := fun p => radMeasure (dot p.2.2.1 p.2.1)
      measurable' := measurable_radMeasure.comp
        (measurable_dot.comp
          ((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_fst.comp measurable_snd))) }
  fbMarkov t := ⟨fun p => radMeasure_isProb _⟩
  fbBounded t H θ' x _ := radMeasure_ae_Icc _
  fbMean t H θ' x hθ' := by
    change ∫ y, y ∂(radMeasure (dot x.1 θ')) = dot x.1 θ'
    rw [integral_radMeasure, clampUnit_eq_self (hθ' x.1 x.2)]
    ring

def exactLossEnv {d K : ℕ} (X : ActionSet d K) (T : ℕ) (θ : Fin T → Vec d)
    (hθ : ∀ t, ∀ x ∈ X.arms, |dot x (θ t)| ≤ 1) : ValidEnv X T where
  lossKernel t := Kernel.const (FullHist X t.1) (Measure.dirac (θ t))
  lossMarkov _ := inferInstance
  lossBounded t H := by
    simp only [Kernel.const_apply]
    exact ae_dirac_of_pred (hθ t)
  fbKernel t :=
    Kernel.deterministic (fun p : FullHist X t.1 × Vec d × X.Arm => clampUnit (dot p.2.2.1 p.2.1))
      ((measurable_const.max (measurable_const.min measurable_id)).comp
        (measurable_dot.comp
          ((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_fst.comp measurable_snd))))
  fbMarkov _ := inferInstance
  fbBounded t H θ' x _ := by
    simp only [Kernel.deterministic_apply]
    exact ae_dirac_of_pred (clampUnit_mem _)
  fbMean t H θ' x hθ' := by
    simp only [Kernel.deterministic_apply, integral_dirac]
    exact clampUnit_eq_self (hθ' x.1 x.2)

structure BehavioralPolicy {d K : ℕ} (X : ActionSet d K) (T : ℕ) where
  prob : (t : Fin T) → ObsHist X t.1 → X.Arm → ℝ
  nonneg : ∀ t h a, 0 ≤ prob t h a
  sum_one : ∀ t h, ∑ a : X.Arm, prob t h a = 1
  measurable : ∀ t a, Measurable (fun h => prob t h a)

structure RandomSeedPolicy.{u} {d K : ℕ} (X : ActionSet d K) (T : ℕ) where
  Seed : Type u
  mSeed : MeasurableSpace Seed
  ν : Measure Seed
  probSeed : IsProbabilityMeasure ν
  act : Seed → (t : Fin T) → ObsHist X t.1 → X.Arm
  measurable : ∀ t, Measurable (fun p : Seed × ObsHist X t.1 => act p.1 t p.2)

attribute [instance] RandomSeedPolicy.mSeed RandomSeedPolicy.probSeed

structure Policy.{u} {d K : ℕ} (X : ActionSet d K) (T : ℕ) where
  Seed : Type u
  mSeed : MeasurableSpace Seed
  ν : Measure Seed
  probSeed : IsProbabilityMeasure ν
  prob : Seed → (t : Fin T) → ObsHist X t.1 → X.Arm → ℝ
  nonneg : ∀ ξ t h a, 0 ≤ prob ξ t h a
  sum_one : ∀ ξ t h, ∑ a : X.Arm, prob ξ t h a = 1
  measurable : ∀ t a, Measurable (fun p : Seed × ObsHist X t.1 => prob p.1 t p.2 a)

attribute [instance] Policy.mSeed Policy.probSeed

def Policy.atSeed.{u} {d K T : ℕ} {X : ActionSet d K} (π : Policy.{u} X T) (ξ : π.Seed) :
    BehavioralPolicy X T where
  prob t h a := π.prob ξ t h a
  nonneg t h a := π.nonneg ξ t h a
  sum_one t h := π.sum_one ξ t h
  measurable t a := (π.measurable t a).comp (measurable_const.prodMk measurable_id)

def BehavioralPolicy.toPolicy.{u} {d K T : ℕ} {X : ActionSet d K}
    (π : BehavioralPolicy X T) : Policy.{u} X T where
  Seed := PUnit.{u + 1}
  mSeed := ⊤
  ν := Measure.dirac PUnit.unit
  probSeed := inferInstance
  prob _ := π.prob
  nonneg _ := π.nonneg
  sum_one _ := π.sum_one
  measurable t a := (π.measurable t a).comp measurable_snd

def RandomSeedPolicy.toPolicy.{u} {d K T : ℕ} {X : ActionSet d K}
    (π : RandomSeedPolicy.{u} X T) : Policy.{u} X T where
  Seed := π.Seed
  mSeed := π.mSeed
  ν := π.ν
  probSeed := π.probSeed
  prob ξ t h a := if π.act ξ t h = a then 1 else 0
  nonneg _ _ _ _ := by split_ifs <;> norm_num
  sum_one ξ t h := by simp
  measurable t a := by
    have hm : MeasurableSet { p : π.Seed × ObsHist X t.1 | π.act p.1 t p.2 = a } :=
      (π.measurable t) (MeasurableSet.singleton a)
    exact measurable_const.ite hm measurable_const

def constBehavioralPolicy {d K : ℕ} (X : ActionSet d K) (T : ℕ) (a0 : X.Arm) :
    BehavioralPolicy X T where
  prob _ _ a := if a = a0 then 1 else 0
  nonneg _ _ _ := by split_ifs <;> norm_num
  sum_one _ _ := by simp
  measurable _ _ := measurable_const

-- Section 4: Exact Backwards-Recursion Expected Regret and Minimax Definitions

def valBack {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T)
    (env : ValidEnv X T) (xStar : X.Arm) :
    (rem k : ℕ) → (hk : k + rem = T) → FullHist X k → ℝ
  | 0, _, _, _ => 0
  | rem + 1, k, hk, H =>
    let t : Fin T := ⟨k, by omega⟩
    ∫ θ, ∑ a : X.Arm, π.prob t (obsOfFull H) a *
      (dot (a.1 - xStar.1) θ +
        ∫ y, valBack π env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y))
          ∂(env.fbKernel t (H, θ, a)))
      ∂(env.lossKernel t H)

lemma norm_integral_le_of_ae_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  by_cases hi : Integrable f μ
  · calc |∫ x, f x ∂μ|
        = ‖∫ x, f x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
      _ ≤ ∫ _x, C ∂μ := by
        refine integral_mono_ae hi.norm (integrable_const C) ?_
        filter_upwards [hf] with x hx
        simpa [Real.norm_eq_abs] using hx
      _ = C := by simp
  · rw [integral_undef hi, abs_zero]
    exact hC

lemma abs_valBack_le {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T)
    (env : ValidEnv X T) (xStar : X.Arm) :
    ∀ (rem k : ℕ) (hk : k + rem = T) (H : FullHist X k), |valBack π env xStar rem k hk H| ≤ 2 * (rem : ℝ)
  | 0, _, _, _ => by simp [valBack]
  | rem + 1, k, hk, H => by
    dsimp only [valBack]
    let t : Fin T := ⟨k, by omega⟩
    haveI : IsProbabilityMeasure (env.lossKernel t H) := (env.lossMarkov t).isProbabilityMeasure H
    refine norm_integral_le_of_ae_bound (by positivity) ?_
    filter_upwards [env.lossBounded t H] with θ hθ
    have hsum : |∑ a : X.Arm, π.prob t (obsOfFull H) a *
        (dot (a.1 - xStar.1) θ + ∫ y, valBack π env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂(env.fbKernel t (H, θ, a)))| ≤
        ∑ a : X.Arm, π.prob t (obsOfFull H) a * (2 * ((rem + 1 : ℕ) : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      haveI : IsProbabilityMeasure (env.fbKernel t (H, θ, a)) := (env.fbMarkov t).isProbabilityMeasure (H, θ, a)
      rw [abs_mul, abs_of_nonneg (π.nonneg _ _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (π.nonneg _ _ _)
      have hdot : |dot (a.1 - xStar.1) θ| ≤ 2 := by rw [dot_sub_left]; linarith [abs_sub (dot a.1 θ) (dot xStar.1 θ), hθ a.1 a.2, hθ xStar.1 xStar.2]
      have hnext : |∫ y, valBack π env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂(env.fbKernel t (H, θ, a))| ≤ 2 * (rem : ℝ) :=
        norm_integral_le_of_ae_bound (by positivity) (Filter.Eventually.of_forall fun y => abs_valBack_le π env xStar rem (k + 1) _ _)
      calc |dot (a.1 - xStar.1) θ + _| ≤ |dot (a.1 - xStar.1) θ| + |_| := abs_add_le _ _
        _ ≤ 2 + 2 * (rem : ℝ) := add_le_add hdot hnext
        _ = 2 * ((rem + 1 : ℕ) : ℝ) := by push_cast; ring
    rwa [← Finset.sum_mul, π.sum_one, one_mul] at hsum

lemma measurable_valBack_policy.{u} {d K T : ℕ} {X : ActionSet d K}
    (π : Policy.{u} X T) (env : ValidEnv X T) (xStar : X.Arm) :
    ∀ (rem k : ℕ) (hk : k + rem = T),
      Measurable (fun p : π.Seed × FullHist X k => valBack (π.atSeed p.1) env xStar rem k hk p.2)
  | 0, _, _ => measurable_const
  | rem + 1, k, hk => by
    let t : Fin T := ⟨k, by omega⟩
    haveI : IsMarkovKernel (env.lossKernel t) := env.lossMarkov t
    haveI : IsMarkovKernel (env.fbKernel t) := env.fbMarkov t
    have ih := measurable_valBack_policy π env xStar rem (k + 1) (by omega)
    have hfb : ∀ a : X.Arm, Measurable (fun q : (π.Seed × FullHist X k) × Vec d =>
        ∫ y, valBack (π.atSeed q.1.1) env xStar rem (k + 1) (by omega) (Fin.snoc q.1.2 (q.2, a, y)) ∂(env.fbKernel t (q.1.2, q.2, a))) := fun a => by
      let κ : Kernel ((π.Seed × FullHist X k) × Vec d) ℝ :=
        kernelComap (env.fbKernel t) (fun q => (q.1.2, q.2, a)) ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
      have harg : Measurable (Function.uncurry (fun (q : (π.Seed × FullHist X k) × Vec d) (y : ℝ) =>
          valBack (π.atSeed q.1.1) env xStar rem (k + 1) (by omega) (Fin.snoc (α := fun _ => Vec d × X.Arm × ℝ) q.1.2 (q.2, a, y)))) :=
        ih.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_finSnoc.comp
          ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk ((measurable_snd.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))))
      exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ) harg.stronglyMeasurable).measurable
    have hbody : Measurable (Function.uncurry (fun (p : π.Seed × FullHist X k) (θ : Vec d) =>
        ∑ a : X.Arm, π.prob p.1 t (obsOfFull p.2) a * (dot (a.1 - xStar.1) θ +
          ∫ y, valBack (π.atSeed p.1) env xStar rem (k + 1) (by omega) (Fin.snoc (α := fun _ => Vec d × X.Arm × ℝ) p.2 (θ, a, y)) ∂(env.fbKernel t (p.2, θ, a))))) :=
      Finset.measurable_sum Finset.univ fun a _ =>
        ((π.measurable t a).comp ((measurable_fst.comp measurable_fst).prodMk (measurable_obsOfFull.comp (measurable_snd.comp measurable_fst)))).mul
          ((measurable_dot.comp (measurable_const.prodMk measurable_snd)).add (hfb a))
    let κL : Kernel (π.Seed × FullHist X k) (Vec d) := kernelComap (env.lossKernel t) Prod.snd measurable_snd
    exact (StronglyMeasurable.integral_kernel_prod_right (κ := κL) hbody.stronglyMeasurable).measurable

def expectedLossDiff.{u} {d K T : ℕ} {X : ActionSet d K}
    (π : Policy.{u} X T) (env : ValidEnv X T) (xStar : X.Arm) : ℝ :=
  ∫ ξ, valBack (π.atSeed ξ) env xStar T 0 (Nat.zero_add T) Fin.elim0 ∂π.ν

lemma integrable_valBack_seed.{u} {d K T : ℕ} {X : ActionSet d K}
    (π : Policy.{u} X T) (env : ValidEnv X T) (xStar : X.Arm) :
    Integrable (fun ξ => valBack (π.atSeed ξ) env xStar T 0 (Nat.zero_add T) Fin.elim0) π.ν := by
  have hm : Measurable (fun ξ => valBack (π.atSeed ξ) env xStar T 0 (Nat.zero_add T) Fin.elim0) :=
    (measurable_valBack_policy π env xStar T 0 (Nat.zero_add T)).comp
      (measurable_id.prodMk measurable_const)
  refine Integrable.of_bound hm.aestronglyMeasurable (2 * (T : ℝ)) ?_
  exact Filter.Eventually.of_forall fun ξ => by
    rw [Real.norm_eq_abs]
    exact abs_valBack_le (π.atSeed ξ) env xStar T 0 (Nat.zero_add T) Fin.elim0

lemma abs_expectedLossDiff_le.{u} {d K T : ℕ} {X : ActionSet d K}
    (π : Policy.{u} X T) (env : ValidEnv X T) (xStar : X.Arm) :
    |expectedLossDiff π env xStar| ≤ 2 * (T : ℝ) := by
  refine norm_integral_le_of_ae_bound (by positivity) ?_
  exact Filter.Eventually.of_forall fun ξ =>
    abs_valBack_le (π.atSeed ξ) env xStar T 0 (Nat.zero_add T) Fin.elim0

def regret.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) (env : ValidEnv X T) : ℝ :=
  Finset.univ.sup' (X.univ_nonempty hK) (fun x => expectedLossDiff π env x)

lemma expectedLossDiff_le_regret.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) (env : ValidEnv X T) (xStar : X.Arm) :
    expectedLossDiff π env xStar ≤ regret hK π env :=
  Finset.le_sup' (fun x => expectedLossDiff π env x) (Finset.mem_univ xStar)

lemma regret_le_two_mul_T.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) (env : ValidEnv X T) :
    regret hK π env ≤ 2 * (T : ℝ) := by
  unfold regret
  refine Finset.sup'_le _ _ fun x _ => ?_
  exact (le_abs_self _).trans (abs_expectedLossDiff_le π env x)

lemma valBack_zero_env {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T)
    (xStar : X.Arm) :
    ∀ (rem k : ℕ) (hk : k + rem = T) (H : FullHist X k),
      valBack π (rademacherEnv X T 0 (fun _ _ => by simp [dot])) xStar rem k hk H = 0
  | 0, _, _, _ => rfl
  | rem + 1, k, hk, H => by
    let env0 := rademacherEnv X T 0 (fun _ _ => by simp [dot])
    change ∫ θ, ∑ a : X.Arm, π.prob ⟨k, by omega⟩ (obsOfFull H) a *
      (dot (a.1 - xStar.1) θ +
        ∫ y, valBack π env0 xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y))
          ∂(env0.fbKernel ⟨k, by omega⟩ (H, θ, a))) ∂(Measure.dirac (0 : Vec d)) = 0
    rw [integral_dirac]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ∀ y : ℝ, valBack π env0 xStar rem (k + 1) (by omega) (Fin.snoc H (0, a, y)) = 0 :=
      fun y => valBack_zero_env π xStar rem (k + 1) (by omega) _
    simp [dot_zero_right, h0]

lemma regret_zero_env.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) :
    regret hK π (rademacherEnv X T 0 (fun _ _ => by simp [dot])) = 0 := by
  have h0 : ∀ x : X.Arm,
      expectedLossDiff π (rademacherEnv X T 0 (fun _ _ => by simp [dot])) x = 0 := by
    intro x
    unfold expectedLossDiff
    simp [valBack_zero_env]
  unfold regret
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun x _ => (h0 x).le
  · obtain ⟨x0, hx0⟩ := X.univ_nonempty hK
    calc (0 : ℝ) = expectedLossDiff π (rademacherEnv X T 0 (fun _ _ => by simp [dot])) x0 :=
            (h0 x0).symm
      _ ≤ _ := Finset.le_sup' _ hx0

def worstCaseRegret.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) : ℝ :=
  sSup { r : ℝ | ∃ env : ValidEnv X T, r = regret hK π env }

lemma worstCaseRegret_bddAbove.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) :
    BddAbove { r : ℝ | ∃ env : ValidEnv X T, r = regret hK π env } :=
  ⟨2 * (T : ℝ), by rintro r ⟨env, rfl⟩; exact regret_le_two_mul_T hK π env⟩

lemma regret_le_worstCaseRegret.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) (env : ValidEnv X T) :
    regret hK π env ≤ worstCaseRegret hK π :=
  le_csSup (worstCaseRegret_bddAbove hK π) ⟨env, rfl⟩

lemma worstCaseRegret_nonneg.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) :
    0 ≤ worstCaseRegret hK π := by
  rw [← regret_zero_env hK π]
  exact regret_le_worstCaseRegret hK π _

lemma worstCaseRegret_le.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    (π : Policy.{u} X T) :
    worstCaseRegret hK π ≤ 2 * (T : ℝ) := by
  refine csSup_le ⟨_, ⟨rademacherEnv X T 0 (fun _ _ => by simp [dot]), rfl⟩⟩ ?_
  rintro r ⟨env, rfl⟩
  exact regret_le_two_mul_T hK π env

def minimaxRegret.{u} {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) (T : ℕ) : ℝ :=
  sInf { w : ℝ | ∃ π : Policy.{u} X T, w = worstCaseRegret hK π }

lemma minimaxRegret_nonempty.{u} {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) (T : ℕ) :
    { w : ℝ | ∃ π : Policy.{u} X T, w = worstCaseRegret hK π }.Nonempty := by
  obtain ⟨a0⟩ := X.nonempty_arm hK
  exact ⟨_, ⟨BehavioralPolicy.toPolicy.{u} (constBehavioralPolicy X T a0), rfl⟩⟩

lemma minimaxRegret_bddBelow.{u} {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) (T : ℕ) :
    BddBelow { w : ℝ | ∃ π : Policy.{u} X T, w = worstCaseRegret hK π } :=
  ⟨0, by rintro w ⟨π, rfl⟩; exact worstCaseRegret_nonneg hK π⟩

lemma minimaxRegret_le_worstCase.{u} {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) (T : ℕ)
    (π : Policy.{u} X T) :
    minimaxRegret.{u} hK X T ≤ worstCaseRegret hK π :=
  csInf_le (minimaxRegret_bddBelow.{u} hK X T) ⟨π, rfl⟩

lemma le_minimaxRegret.{u} {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) (T : ℕ) {L : ℝ}
    (hL : ∀ π : Policy.{u} X T, L ≤ worstCaseRegret hK π) :
    L ≤ minimaxRegret.{u} hK X T := by
  refine le_csInf (minimaxRegret_nonempty.{u} hK X T) ?_
  rintro w ⟨π, rfl⟩
  exact hL π

lemma minimaxRegret_le_two_mul_T.{u} {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) (T : ℕ) :
    minimaxRegret.{u} hK X T ≤ 2 * (T : ℝ) := by
  obtain ⟨a0⟩ := X.nonempty_arm hK
  exact (minimaxRegret_le_worstCase.{u} hK X T
    (BehavioralPolicy.toPolicy.{u} (constBehavioralPolicy X T a0))).trans (worstCaseRegret_le hK _)

def minimaxSup.{u} (d K : ℕ) (hK : 1 ≤ K) (T : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ X : ActionSet d K, v = minimaxRegret.{u} hK X T }

lemma minimaxSup_bddAbove.{u} (d K : ℕ) (hK : 1 ≤ K) (T : ℕ) :
    BddAbove { v : ℝ | ∃ X : ActionSet d K, v = minimaxRegret.{u} hK X T } :=
  ⟨2 * (T : ℝ), by rintro v ⟨X, rfl⟩; exact minimaxRegret_le_two_mul_T.{u} hK X T⟩

lemma minimaxRegret_le_minimaxSup.{u} {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) (T : ℕ) :
    minimaxRegret.{u} hK X T ≤ minimaxSup.{u} d K hK T :=
  le_csSup (minimaxSup_bddAbove.{u} d K hK T) ⟨X, rfl⟩

-- Section 5: Kuhn's Reduction for Behavioral Policies & Lemma 1 (Yao Reduction)

def obsOfRad {d K t : ℕ} {X : ActionSet d K} (h : Fin t → X.Arm × Bool) : ObsHist X t :=
  fun s => ((h s).1, radVal (h s).2)

def fullOfRad {d K t : ℕ} {X : ActionSet d K} (θ : Vec d) (h : Fin t → X.Arm × Bool) :
    FullHist X t :=
  fun s => (θ, (h s).1, radVal (h s).2)

lemma obsOfFull_fullOfRad {d K t : ℕ} {X : ActionSet d K} (θ : Vec d)
    (h : Fin t → X.Arm × Bool) :
    obsOfFull (fullOfRad θ h) = obsOfRad h := rfl

lemma snoc_fullOfRad {d K t : ℕ} {X : ActionSet d K} (θ : Vec d)
    (h : Fin t → X.Arm × Bool) (a : X.Arm) (b : Bool) :
    Fin.snoc (fullOfRad θ h) (θ, a, radVal b) = fullOfRad θ (Fin.snoc h (a, b)) := by
  funext s
  refine Fin.lastCases ?_ ?_ s
  · simp [fullOfRad]
  · intro i
    simp [fullOfRad]

def prefixTraj {d K T : ℕ} {X : ActionSet d K} (τ : Fin T → X.Arm × Bool)
    (k : ℕ) (hk : k ≤ T) : Fin k → X.Arm × Bool :=
  fun s => τ ⟨s.1, lt_of_lt_of_le s.2 hk⟩

def behavProb {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T) (θ : Vec d)
    (τ : Fin T → X.Arm × Bool) : ℝ :=
  ∏ t : Fin T,
    π.prob t (obsOfRad (prefixTraj τ t.1 (le_of_lt t.2))) (τ t).1 *
      radStep (τ t).2 (dot (τ t).1.1 θ)

def behavProbFrom {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T) (θ : Vec d)
    (k : ℕ) (τ : Fin T → X.Arm × Bool) : ℝ :=
  ∏ t : Fin T, if k ≤ t.1 then
    π.prob t (obsOfRad (prefixTraj τ t.1 (le_of_lt t.2))) (τ t).1 *
      radStep (τ t).2 (dot (τ t).1.1 θ) else 1

lemma prefixTraj_succ_eq_snoc {d K T k : ℕ} {X : ActionSet d K} (hk : k + 1 ≤ T)
    (τ : Fin T → X.Arm × Bool) :
    prefixTraj τ (k + 1) hk = Fin.snoc (prefixTraj τ k (Nat.le_of_succ_le hk)) (τ ⟨k, hk⟩) := by
  funext s
  refine Fin.lastCases ?_ ?_ s
  · simp [prefixTraj]
  · intro i
    simp [prefixTraj]

private lemma behavProbFrom_split {d K T k : ℕ} {X : ActionSet d K}
    (π : BehavioralPolicy X T) (θ : Vec d) (hk1 : k + 1 ≤ T)
    (h : Fin k → X.Arm × Bool) (τ : Fin T → X.Arm × Bool)
    (hpre : prefixTraj τ k (Nat.le_of_succ_le hk1) = h) :
    (π.prob ⟨k, hk1⟩ (obsOfRad h) (τ ⟨k, hk1⟩).1 * radStep (τ ⟨k, hk1⟩).2 (dot (τ ⟨k, hk1⟩).1.1 θ)) *
      behavProbFrom π θ (k + 1) τ = behavProbFrom π θ k τ := by
  unfold behavProbFrom
  have hsplit : ∀ t : Fin T,
      (if k ≤ t.1 then π.prob t (obsOfRad (prefixTraj τ t.1 (le_of_lt t.2))) (τ t).1 *
          radStep (τ t).2 (dot (τ t).1.1 θ) else 1) =
      (if t = ⟨k, hk1⟩ then π.prob ⟨k, hk1⟩ (obsOfRad h) (τ ⟨k, hk1⟩).1 *
          radStep (τ ⟨k, hk1⟩).2 (dot (τ ⟨k, hk1⟩).1.1 θ) else 1) *
      (if k + 1 ≤ t.1 then π.prob t (obsOfRad (prefixTraj τ t.1 (le_of_lt t.2))) (τ t).1 *
          radStep (τ t).2 (dot (τ t).1.1 θ) else 1) := fun t => by
    by_cases htk : t = ⟨k, hk1⟩
    · subst htk; simp [hpre]
    · have hne : t.1 ≠ k := fun heq => htk (Fin.ext heq)
      by_cases hle : k ≤ t.1
      · simp [htk, hle, show k + 1 ≤ t.1 by omega]
      · simp [htk, hle, show ¬ (k + 1 ≤ t.1) by omega]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma sum_behavProbFrom_cylinder {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T)
    (θ : Vec d) :
    ∀ (rem k : ℕ) (hk : k + rem = T) (h : Fin k → X.Arm × Bool),
      ∑ τ : Fin T → X.Arm × Bool,
        (if prefixTraj τ k (by omega) = h then behavProbFrom π θ k τ else 0) = 1
  | 0, k, hk, h => by
    subst hk
    simp_rw [show ∀ τ : Fin k → X.Arm × Bool, prefixTraj τ k (le_refl k) = τ from fun _ => funext fun _ => rfl]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, behavProbFrom]
    exact Finset.prod_eq_one fun t _ => by simp
  | rem + 1, k, hk, h => by
    have hk1 : k + 1 ≤ T := by omega
    let stepW : X.Arm × Bool → ℝ := fun p => π.prob ⟨k, hk1⟩ (obsOfRad h) p.1 * radStep p.2 (dot p.1.1 θ)
    have hpart : ∀ τ : Fin T → X.Arm × Bool,
        (if prefixTraj τ k (by omega) = h then behavProbFrom π θ k τ else 0) =
        ∑ p : X.Arm × Bool,
          if prefixTraj τ (k + 1) hk1 = Fin.snoc h p then stepW p * behavProbFrom π θ (k + 1) τ else 0 := fun τ => by
      rw [prefixTraj_succ_eq_snoc hk1 τ]
      by_cases hpre : prefixTraj τ k (Nat.le_of_succ_le hk1) = h
      · rw [hpre, if_pos rfl]
        have hsing : ∀ p : X.Arm × Bool,
            (Fin.snoc (α := fun _ => X.Arm × Bool) h (τ ⟨k, hk1⟩) = Fin.snoc (α := fun _ => X.Arm × Bool) h p) ↔
              p = τ ⟨k, hk1⟩ := fun p => by rw [snoc_eq_iff]; exact ⟨fun ⟨_, h2⟩ => h2.symm, fun h2 => ⟨rfl, h2.symm⟩⟩
        simp_rw [hsing]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (behavProbFrom_split π θ hk1 h τ hpre).symm
      · rw [if_neg hpre]
        exact (Finset.sum_eq_zero fun p _ => if_neg fun heq => hpre ((snoc_eq_iff _ _ _ _).mp heq).1).symm
    simp_rw [hpart]; rw [Finset.sum_comm]
    have hinner : ∀ p : X.Arm × Bool,
        (∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h p then stepW p * behavProbFrom π θ (k + 1) τ else 0) =
          stepW p := fun p => by
      have hmul : (∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h p then stepW p * behavProbFrom π θ (k + 1) τ else 0) =
          stepW p * ∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h p then behavProbFrom π θ (k + 1) τ else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hmul, sum_behavProbFrom_cylinder π θ rem (k + 1) (by omega) (Fin.snoc h p), mul_one]
    simp_rw [hinner]; rw [Fintype.sum_prod_type]
    have hb : ∀ a : X.Arm, ∑ b : Bool, stepW (a, b) = π.prob ⟨k, hk1⟩ (obsOfRad h) a := fun a => by
      dsimp only [stepW]; rw [← Finset.mul_sum, sum_radStep_bool, mul_one]
    simp_rw [hb]; exact π.sum_one ⟨k, hk1⟩ (obsOfRad h)

lemma valBack_rademacherEnv_eq_sum {d K T : ℕ} {X : ActionSet d K}
    (π : BehavioralPolicy X T) (θ : Vec d) (hθ : ∀ x ∈ X.arms, |dot x θ| ≤ 1)
    (xStar : X.Arm) :
    ∀ (rem k : ℕ) (hk : k + rem = T) (h : Fin k → X.Arm × Bool),
      valBack π (rademacherEnv X T θ hθ) xStar rem k hk (fullOfRad θ h) =
        ∑ τ : Fin T → X.Arm × Bool,
          if prefixTraj τ k (by omega) = h then
            behavProbFrom π θ k τ * ∑ t : Fin T, if k ≤ t.1 then dot ((τ t).1.1 - xStar.1) θ else 0
          else 0
  | 0, k, hk, h => by
    subst hk; simp only [valBack]
    refine (Finset.sum_eq_zero fun τ _ => ?_).symm
    split_ifs
    · simp [fun t : Fin k => Nat.not_le_of_lt t.2]
    · rfl
  | rem + 1, k, hk, h => by
    have hk1 : k + 1 ≤ T := by omega
    let envR := rademacherEnv X T θ hθ
    let tail : (Fin T → X.Arm × Bool) → ℝ := fun τ => ∑ t : Fin T, if k + 1 ≤ t.1 then dot ((τ t).1.1 - xStar.1) θ else 0
    change ∫ θ', ∑ a : X.Arm, π.prob ⟨k, hk1⟩ (obsOfRad h) a *
      (dot (a.1 - xStar.1) θ' + ∫ y, valBack π envR xStar rem (k + 1) (by omega)
        (Fin.snoc (fullOfRad θ h) (θ', a, y)) ∂(radMeasure (dot a.1 θ'))) ∂(Measure.dirac θ) = _
    rw [integral_dirac]
    have hstep : ∀ a : X.Arm,
        ∫ y, valBack π envR xStar rem (k + 1) (by omega) (Fin.snoc (fullOfRad θ h) (θ, a, y)) ∂(radMeasure (dot a.1 θ)) =
        ∑ b : Bool, radStep b (dot a.1 θ) *
          valBack π envR xStar rem (k + 1) (by omega) (fullOfRad θ (Fin.snoc h (a, b))) := fun a => by
      rw [integral_radMeasure, clampUnit_eq_self (hθ a.1 a.2), Fintype.sum_bool, radStep_true, radStep_false]
      have hs1 : Fin.snoc (fullOfRad θ h) (θ, a, (1 : ℝ)) = fullOfRad θ (Fin.snoc h (a, true)) := snoc_fullOfRad θ h a true
      have hs2 : Fin.snoc (fullOfRad θ h) (θ, a, (-1 : ℝ)) = fullOfRad θ (Fin.snoc h (a, false)) := snoc_fullOfRad θ h a false
      rw [hs1, hs2]
    simp_rw [hstep]
    have hih : ∀ a b, valBack π envR xStar rem (k + 1) (by omega) (fullOfRad θ (Fin.snoc h (a, b))) =
        ∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h (a, b) then behavProbFrom π θ (k + 1) τ * tail τ else 0 :=
      fun a b => valBack_rademacherEnv_eq_sum π θ hθ xStar rem (k + 1) (by omega) (Fin.snoc h (a, b))
    simp_rw [hih]
    have hLHS : ∑ a : X.Arm, π.prob ⟨k, hk1⟩ (obsOfRad h) a *
        (dot (a.1 - xStar.1) θ + ∑ b : Bool, radStep b (dot a.1 θ) *
          ∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h (a, b) then behavProbFrom π θ (k + 1) τ * tail τ else 0) =
        ∑ p : X.Arm × Bool, ∑ τ,
          if prefixTraj τ (k + 1) hk1 = Fin.snoc h p then
            (π.prob ⟨k, hk1⟩ (obsOfRad h) p.1 * radStep p.2 (dot p.1.1 θ)) *
              behavProbFrom π θ (k + 1) τ * (dot (p.1.1 - xStar.1) θ + tail τ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : dot (a.1 - xStar.1) θ = ∑ b : Bool, radStep b (dot a.1 θ) *
          ∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h (a, b) then behavProbFrom π θ (k + 1) τ * dot (a.1 - xStar.1) θ else 0 := by
        have hcyl : ∀ b : Bool,
            (∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h (a, b) then behavProbFrom π θ (k + 1) τ * dot (a.1 - xStar.1) θ else 0) =
            dot (a.1 - xStar.1) θ := fun b => by
          have : (∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h (a, b) then behavProbFrom π θ (k + 1) τ * dot (a.1 - xStar.1) θ else 0) =
              (∑ τ, if prefixTraj τ (k + 1) hk1 = Fin.snoc h (a, b) then behavProbFrom π θ (k + 1) τ else 0) * dot (a.1 - xStar.1) θ := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          rw [this, sum_behavProbFrom_cylinder π θ rem (k + 1) (by omega) (Fin.snoc h (a, b)), one_mul]
        simp_rw [hcyl]; rw [← Finset.sum_mul, sum_radStep_bool, one_mul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [prefixTraj_succ_eq_snoc hk1 τ]
    by_cases hpre : prefixTraj τ k (Nat.le_of_succ_le hk1) = h
    · rw [hpre, if_pos rfl]
      have hsing : ∀ p : X.Arm × Bool,
          (Fin.snoc (α := fun _ => X.Arm × Bool) h (τ ⟨k, hk1⟩) = Fin.snoc (α := fun _ => X.Arm × Bool) h p) ↔
            p = τ ⟨k, hk1⟩ := fun p => by rw [snoc_eq_iff]; exact ⟨fun ⟨_, h2⟩ => h2.symm, fun h2 => ⟨rfl, h2.symm⟩⟩
      simp_rw [hsing]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum : dot ((τ ⟨k, hk1⟩).1.1 - xStar.1) θ + tail τ =
          ∑ t : Fin T, if k ≤ t.1 then dot ((τ t).1.1 - xStar.1) θ else 0 := by
        have hsplit : ∀ t : Fin T, (if k ≤ t.1 then dot ((τ t).1.1 - xStar.1) θ else 0) =
            (if t = ⟨k, hk1⟩ then dot ((τ ⟨k, hk1⟩).1.1 - xStar.1) θ else 0) +
            (if k + 1 ≤ t.1 then dot ((τ t).1.1 - xStar.1) θ else 0) := fun t => by
          by_cases htk : t = ⟨k, hk1⟩
          · subst htk; simp
          · have hne : t.1 ≠ k := fun heq => htk (Fin.ext heq)
            by_cases hle : k ≤ t.1
            · simp [htk, hle, show k + 1 ≤ t.1 by omega]
            · simp [htk, hle, show ¬ (k + 1 ≤ t.1) by omega]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [behavProbFrom_split π θ hk1 h τ hpre, hsum]
    · rw [if_neg hpre]
      exact Finset.sum_eq_zero fun p _ => if_neg fun heq => hpre ((snoc_eq_iff _ _ _ _).mp heq).1

-- Kuhn's theorem: finite product distribution over pure strategies equals behavioral rollout
abbrev PureNode {d K : ℕ} (X : ActionSet d K) (T : ℕ) : Type :=
  Σ t : Fin T, (Fin t.1 → X.Arm × Bool)

abbrev PureStrat {d K : ℕ} (X : ActionSet d K) (T : ℕ) : Type :=
  PureNode X T → X.Arm

def pureWeight {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T)
    (s : PureStrat X T) : ℝ :=
  ∏ u : PureNode X T, π.prob u.1 (obsOfRad u.2) (s u)

lemma pureWeight_nonneg {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T)
    (s : PureStrat X T) : 0 ≤ pureWeight π s :=
  Finset.prod_nonneg fun u _ => π.nonneg u.1 (obsOfRad u.2) (s u)

lemma sum_pureWeight {d K T : ℕ} {X : ActionSet d K} (π : BehavioralPolicy X T) :
    ∑ s : PureStrat X T, pureWeight π s = 1 := by
  unfold pureWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun u _ => π.sum_one u.1 (obsOfRad u.2)

def pureHist {d K T : ℕ} {X : ActionSet d K} (s : PureStrat X T) :
    (k : ℕ) → (hk : k ≤ T) → (Fin k → Bool) → (Fin k → X.Arm × Bool)
  | 0, _, _ => Fin.elim0
  | k + 1, hk, u =>
    let uPre : Fin k → Bool := fun i => u i.castSucc
    let hPre : Fin k → X.Arm × Bool := pureHist s k (Nat.le_of_succ_le hk) uPre
    Fin.snoc hPre (s ⟨⟨k, hk⟩, hPre⟩, u (Fin.last k))

def detOfPure {d K T : ℕ} {X : ActionSet d K} (s : PureStrat X T) : DetPolicy X T where
  act t u := s ⟨t, pureHist s t.1 (le_of_lt t.2) u⟩

def pureTraj {d K T : ℕ} {X : ActionSet d K} (s : PureStrat X T) (y : Fin T → Bool) :
    Fin T → X.Arm × Bool :=
  fun t => (trajAct (detOfPure s) y t, y t)

lemma pureHist_eq_prefixTraj {d K T : ℕ} {X : ActionSet d K} (s : PureStrat X T)
    (y : Fin T → Bool) :
    ∀ (k : ℕ) (hk : k ≤ T),
      pureHist s k hk (prefixBits y k hk) = prefixTraj (pureTraj s y) k hk
  | 0, _ => by funext i; exact Fin.elim0 i
  | k + 1, hk => by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [pureHist, Fin.snoc_last, prefixTraj, pureTraj, trajAct, detOfPure,
        prefixBits, Fin.val_last, Fin.coe_castSucc]
      rfl
    · intro j
      have ih := pureHist_eq_prefixTraj s y k (Nat.le_of_succ_le hk)
      have h1 : (fun i : Fin k => prefixBits y (k + 1) hk i.castSucc) =
          prefixBits y k (Nat.le_of_succ_le hk) := by funext m; rfl
      simp only [pureHist, Fin.snoc_castSucc, h1, ih, prefixTraj, Fin.coe_castSucc]

lemma pureTraj_eq_iff {d K T : ℕ} {X : ActionSet d K} (s : PureStrat X T)
    (τ : Fin T → X.Arm × Bool) :
    pureTraj s (fun t => (τ t).2) = τ ↔
      ∀ t : Fin T, s ⟨t, prefixTraj τ t.1 (le_of_lt t.2)⟩ = (τ t).1 := by
  constructor
  · intro hτ t
    have ht := congrFun hτ t
    have h1 : (pureTraj s (fun t => (τ t).2) t).1 = (τ t).1 := congrArg Prod.fst ht
    simpa only [pureTraj, trajAct, detOfPure, pureHist_eq_prefixTraj, hτ] using h1
  · intro hact
    have hpre : ∀ (k : ℕ) (hk : k ≤ T),
        prefixTraj (pureTraj s (fun t => (τ t).2)) k hk = prefixTraj τ k hk := by
      intro k hk
      induction k with
      | zero => funext i; exact Fin.elim0 i
      | succ k ih =>
        funext i
        refine Fin.lastCases ?_ ?_ i
        · have ih' := ih (Nat.le_of_succ_le hk)
          apply Prod.ext
          · simp only [prefixTraj, pureTraj, trajAct, detOfPure, Fin.val_last]
            rw [pureHist_eq_prefixTraj s (fun t => (τ t).2) k (Nat.le_of_succ_le hk), ih']
            exact hact ⟨k, hk⟩
          · rfl
        · intro j
          have := congrFun (ih (Nat.le_of_succ_le hk)) j
          simpa [prefixTraj, Fin.coe_castSucc] using this
    funext t
    have := congrFun (hpre T (le_refl T)) t
    simpa [prefixTraj] using this

lemma sum_pureWeight_eq_behav {d K T : ℕ} {X : ActionSet d K}
    (π : BehavioralPolicy X T) (τ : Fin T → X.Arm × Bool) :
    ∑ s : PureStrat X T,
      (if pureTraj s (fun t => (τ t).2) = τ then pureWeight π s else 0) =
      ∏ t : Fin T, π.prob t (obsOfRad (prefixTraj τ t.1 (le_of_lt t.2))) (τ t).1 := by
  let f : PureNode X T → X.Arm → ℝ := fun u a =>
    π.prob u.1 (obsOfRad u.2) a *
      (if u.2 = prefixTraj τ u.1.1 (le_of_lt u.1.2) then
        (if a = (τ u.1).1 then 1 else 0) else 1)
  have hterm : ∀ s : PureStrat X T,
      (if pureTraj s (fun t => (τ t).2) = τ then pureWeight π s else 0) =
        ∏ u : PureNode X T, f u (s u) := by
    intro s
    by_cases hs : pureTraj s (fun t => (τ t).2) = τ
    · rw [if_pos hs]
      have hs' := (pureTraj_eq_iff s τ).mp hs
      unfold pureWeight
      refine Finset.prod_congr rfl fun u _ => ?_
      dsimp only [f]
      split_ifs with h1 h2
      · ring
      · exfalso
        cases u with
        | mk t u2 =>
          dsimp only at h1 h2
          rw [h1] at h2
          exact h2 (hs' t)
      · ring
    · rw [if_neg hs]
      have hs' : ¬ ∀ t : Fin T, s ⟨t, prefixTraj τ t.1 (le_of_lt t.2)⟩ = (τ t).1 :=
        fun h => hs ((pureTraj_eq_iff s τ).mpr h)
      push_neg at hs'
      obtain ⟨t, ht⟩ := hs'
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨t, prefixTraj τ t.1 (le_of_lt t.2)⟩ : PureNode X T)) ?_
      simp [f, ht]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  let g : PureNode X T → ℝ := fun u =>
    if u.2 = prefixTraj τ u.1.1 (le_of_lt u.1.2) then
      π.prob u.1 (obsOfRad u.2) (τ u.1).1 else 1
  have hsum : ∀ u : PureNode X T, ∑ a : X.Arm, f u a = g u := by
    intro u
    dsimp only [f, g]
    split_ifs with hu
    · have : ∀ a : X.Arm, π.prob u.1 (obsOfRad u.2) a * (if a = (τ u.1).1 then 1 else 0) =
          if a = (τ u.1).1 then π.prob u.1 (obsOfRad u.2) a else 0 := fun a => by
        split_ifs <;> ring
      simp_rw [this]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp_rw [mul_one]
      exact π.sum_one u.1 (obsOfRad u.2)
  simp_rw [hsum]
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun t _ => ?_
  dsimp only [g]
  rw [Finset.prod_ite_eq' Finset.univ (prefixTraj τ t.1 (le_of_lt t.2))]
  simp

lemma behavioral_kuhn_rademacher {d K T : ℕ} {X : ActionSet d K}
    (π : BehavioralPolicy X T) (θ : Vec d) (hθ : ∀ x ∈ X.arms, |dot x θ| ≤ 1)
    (xStar : X.Arm) :
    valBack π (rademacherEnv X T θ hθ) xStar T 0 (Nat.zero_add T) Fin.elim0 =
      ∑ s : PureStrat X T, pureWeight π s * detLossDiff (detOfPure s) θ xStar := by
  have h1 := valBack_rademacherEnv_eq_sum π θ hθ xStar T 0 (Nat.zero_add T) Fin.elim0
  simp only [show ∀ τ : Fin T → X.Arm × Bool, prefixTraj τ 0 (Nat.zero_le T) = Fin.elim0 from
      fun _ => funext fun i => Fin.elim0 i, ↓reduceIte, Nat.zero_le,
      show ∀ τ : Fin T → X.Arm × Bool, behavProbFrom π θ 0 τ = behavProb π θ τ from
        fun _ => by simp [behavProbFrom, behavProb],
      show fullOfRad θ (Fin.elim0 : Fin 0 → X.Arm × Bool) = Fin.elim0 from funext fun i => Fin.elim0 i] at h1
  rw [h1]
  let val : (Fin T → X.Arm × Bool) → ℝ := fun τ =>
    (∏ t : Fin T, radStep (τ t).2 (dot (τ t).1.1 θ)) * ∑ t : Fin T, dot ((τ t).1.1 - xStar.1) θ
  have hRHS : ∀ s : PureStrat X T,
      detLossDiff (detOfPure s) θ xStar = ∑ τ, if pureTraj s (fun t => (τ t).2) = τ then val τ else 0 := fun s => by
    unfold detLossDiff detExp radProb
    have hpart : ∀ y : Fin T → Bool,
        (∏ t : Fin T, radStep (y t) (dot (trajAct (detOfPure s) y t).1 θ)) *
          (∑ t : Fin T, dot ((trajAct (detOfPure s) y t).1 - xStar.1) θ) =
        ∑ τ, if pureTraj s y = τ then val τ else 0 := fun y => by
      rw [Finset.sum_ite_eq Finset.univ (pureTraj s y)]; simp [val, pureTraj]
    simp_rw [hpart]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have huniq : ∀ y : Fin T → Bool, pureTraj s y = τ ↔ y = (fun t => (τ t).2) ∧ pureTraj s (fun t => (τ t).2) = τ := fun y =>
      ⟨fun h => by
          have hy : y = fun t => (τ t).2 := funext fun t => by simpa [pureTraj] using congrArg Prod.snd (congrFun h t)
          exact ⟨hy, hy ▸ h⟩,
       fun ⟨rfl, h⟩ => h⟩
    by_cases hp : pureTraj s (fun t => (τ t).2) = τ
    · rw [if_pos hp]
      have ht : ∀ y, (if pureTraj s y = τ then val τ else 0) = if y = (fun t => (τ t).2) then val τ else 0 := fun y => by
        by_cases hy : y = fun t => (τ t).2
        · subst hy; rw [if_pos hp, if_pos rfl]
        · rw [if_neg (fun heq => hy ((huniq y).mp heq).1), if_neg hy]
      simp_rw [ht]; rw [Finset.sum_ite_eq' Finset.univ (fun t => (τ t).2), if_pos (Finset.mem_univ _)]
    · rw [if_neg hp]; exact Finset.sum_eq_zero fun y _ => if_neg fun heq => hp ((huniq y).mp heq).2
  have hRHS2 : ∑ s, pureWeight π s * detLossDiff (detOfPure s) θ xStar =
      ∑ s, ∑ τ, pureWeight π s * (if pureTraj s (fun t => (τ t).2) = τ then val τ else 0) :=
    Finset.sum_congr rfl fun s _ => by rw [hRHS s, Finset.mul_sum]
  rw [hRHS2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hfac : (∑ s, pureWeight π s * (if pureTraj s (fun t => (τ t).2) = τ then val τ else 0)) =
      (∑ s, if pureTraj s (fun t => (τ t).2) = τ then pureWeight π s else 0) * val τ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hfac, sum_pureWeight_eq_behav π τ]
  unfold behavProb; dsimp only [val]; rw [Finset.prod_mul_distrib, mul_assoc]

theorem lemma1_behavioral_reduction {d K T : ℕ} {X : ActionSet d K}
    {J : Type*} [Fintype J] (μ : J → ℝ)
    (θ : J → Vec d) (hθ : ∀ j, ∀ x ∈ X.arms, |dot x (θ j)| ≤ 1 / 2)
    (xStar : J → X.Arm) (L : ℝ)
    (hdet : ∀ π : DetPolicy X T, L ≤ ∑ j : J, μ j * detLossDiff π (θ j) (xStar j))
    (π : BehavioralPolicy X T) :
    L ≤ ∑ j : J, μ j * valBack π (rademacherEnv X T (θ j) (fun x hx => le_trans (hθ j x hx) (by norm_num)))
        (xStar j) T 0 (Nat.zero_add T) Fin.elim0 := by
  simp_rw [fun j => behavioral_kuhn_rademacher π (θ j) (fun x hx => le_trans (hθ j x hx) (by norm_num)) (xStar j), Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ s : PureStrat X T, ∑ j : J, μ j * (pureWeight π s * detLossDiff (detOfPure s) (θ j) (xStar j)) =
      pureWeight π s * ∑ j : J, μ j * detLossDiff (detOfPure s) (θ j) (xStar j) := fun s => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1]
  calc L = ∑ s : PureStrat X T, pureWeight π s * L := by rw [← Finset.sum_mul, sum_pureWeight, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hdet (detOfPure s)) (pureWeight_nonneg π s)

theorem lemma1_yao_reduction.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    {J : Type*} [Fintype J] (μ : J → ℝ) (hμ_nonneg : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j : J, μ j = 1)
    (θ : J → Vec d) (hθ : ∀ j, ∀ x ∈ X.arms, |dot x (θ j)| ≤ 1 / 2)
    (xStar : J → X.Arm) (L : ℝ)
    (hdet : ∀ π : DetPolicy X T, L ≤ ∑ j : J, μ j * detLossDiff π (θ j) (xStar j))
    (π : Policy.{u} X T) : L ≤ worstCaseRegret hK π := by
  let envJ : J → ValidEnv X T := fun j => rademacherEnv X T (θ j) (fun x hx => le_trans (hθ j x hx) (by norm_num))
  have hint : ∀ j : J, Integrable (fun ξ => μ j * valBack (π.atSeed ξ) (envJ j) (xStar j) T 0 (Nat.zero_add T) Fin.elim0) π.ν :=
    fun j => (integrable_valBack_seed π (envJ j) (xStar j)).const_mul (μ j)
  have havg : L ≤ ∑ j : J, μ j * expectedLossDiff π (envJ j) (xStar j) := by
    have hsum_int : ∑ j : J, μ j * expectedLossDiff π (envJ j) (xStar j) =
        ∫ ξ, ∑ j : J, μ j * valBack (π.atSeed ξ) (envJ j) (xStar j) T 0 (Nat.zero_add T) Fin.elim0 ∂π.ν := by
      rw [integral_finset_sum Finset.univ (fun j _ => hint j)]
      exact Finset.sum_congr rfl fun j _ => by unfold expectedLossDiff; rw [integral_const_mul]
    rw [hsum_int, show L = ∫ _ξ, L ∂π.ν by simp]
    exact integral_mono (integrable_const L) (integrable_finset_sum Finset.univ (fun j _ => hint j)) fun ξ =>
      lemma1_behavioral_reduction μ θ hθ xStar L hdet (π.atSeed ξ)
  calc L ≤ ∑ j : J, μ j * expectedLossDiff π (envJ j) (xStar j) := havg
    _ ≤ ∑ j : J, μ j * regret hK π (envJ j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (expectedLossDiff_le_regret hK π (envJ j) (xStar j)) (hμ_nonneg j)
    _ ≤ ∑ j : J, μ j * worstCaseRegret hK π :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (regret_le_worstCaseRegret hK π (envJ j)) (hμ_nonneg j)
    _ = worstCaseRegret hK π := by rw [← Finset.sum_mul, hμ_sum, one_mul]

theorem lemma1_minimax_reduction.{u} {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K}
    {J : Type*} [Fintype J] (μ : J → ℝ) (hμ_nonneg : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j : J, μ j = 1)
    (θ : J → Vec d) (hθ : ∀ j, ∀ x ∈ X.arms, |dot x (θ j)| ≤ 1 / 2)
    (xStar : J → X.Arm) (L : ℝ)
    (hdet : ∀ π : DetPolicy X T, L ≤ ∑ j : J, μ j * detLossDiff π (θ j) (xStar j)) :
    L ≤ minimaxRegret.{u} hK X T :=
  le_minimaxRegret.{u} hK X T fun π => lemma1_yao_reduction.{u} hK μ hμ_nonneg hμ_sum θ hθ xStar L hdet π

def scaledLoss (y : ℝ) : ℝ := max 0 (min 1 ((y + 1) / 2))
lemma scaledLoss_mem (y : ℝ) : 0 ≤ scaledLoss y ∧ scaledLoss y ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma scaledLoss_eq_of_Icc {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : scaledLoss y = (y + 1) / 2 := by
  unfold scaledLoss; rw [min_eq_right (by linarith [hy.2]), max_eq_right (by linarith [hy.1])]

lemma exp_neg_le_quad {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 - s + s ^ 2 / 2) - Real.exp (-s)) (t - 1 + Real.exp (-t)) t := fun t => by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa [sq, two_mul] using (hasDerivAt_id t).mul (hasDerivAt_id t)
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add (hsq.div_const 2) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg using 1; ring
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn (fun t : ℝ => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hd t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have h0 := hmono Set.left_mem_Ici hz hz
  simp only [neg_zero, Real.exp_zero] at h0; linarith

def exp3Weights {d K : ℕ} (X : ActionSet d K) (η : ℝ) : (k : ℕ) → ObsHist X k → X.Arm → ℝ
  | 0, _ => fun _ => 1
  | k + 1, h =>
    let wPre := exp3Weights X η k (fun i => h i.castSucc)
    let W := ∑ b : X.Arm, wPre b
    fun a => if a = (h (Fin.last k)).1 then wPre a * Real.exp (-η * scaledLoss (h (Fin.last k)).2 / (wPre a / W)) else wPre a

lemma exp3Weights_pos {d K : ℕ} (X : ActionSet d K) (η : ℝ) : ∀ (k : ℕ) (h : ObsHist X k) (a : X.Arm), 0 < exp3Weights X η k h a
  | 0, _, _ => by simp [exp3Weights]
  | k + 1, h, a => by
    dsimp only [exp3Weights]; split_ifs
    · exact mul_pos (exp3Weights_pos X η k _ a) (Real.exp_pos _)
    · exact exp3Weights_pos X η k _ a

lemma measurable_exp3Weights {d K : ℕ} (X : ActionSet d K) (η : ℝ) :
    ∀ (k : ℕ) (a : X.Arm), Measurable (fun h : ObsHist X k => exp3Weights X η k h a)
  | 0, _ => measurable_const
  | k + 1, a => by
    have hpre : ∀ b : X.Arm, Measurable (fun h : ObsHist X (k + 1) => exp3Weights X η k (fun i => h i.castSucc) b) :=
      fun b => (measurable_exp3Weights X η k b).comp (measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc)
    have hW := Finset.measurable_sum Finset.univ fun b _ => hpre b
    have hy : Measurable (fun h : ObsHist X (k + 1) => scaledLoss (h (Fin.last k)).2) :=
      measurable_const.max (measurable_const.min (((measurable_snd.comp (measurable_pi_apply (Fin.last k))).add measurable_const).div_const 2))
    have hset : MeasurableSet { h : ObsHist X (k + 1) | a = (h (Fin.last k)).1 } := by
      rw [show { h : ObsHist X (k + 1) | a = (h (Fin.last k)).1 } = (fun h : ObsHist X (k + 1) => (h (Fin.last k)).1) ⁻¹' {a} by ext h; simp [eq_comm]]
      exact (measurable_fst.comp (measurable_pi_apply (Fin.last k))) (MeasurableSet.singleton a)
    exact ((hpre a).mul (Real.measurable_exp.comp ((measurable_const.mul hy).div ((hpre a).div hW)))).ite hset (hpre a)

def exp3Policy {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) (T : ℕ) (η : ℝ) :
    BehavioralPolicy X T where
  prob t h a := exp3Weights X η t.1 h a / ∑ b : X.Arm, exp3Weights X η t.1 h b
  nonneg t h a := div_nonneg (exp3Weights_pos X η t.1 h a).le
    (Finset.sum_nonneg fun b _ => (exp3Weights_pos X η t.1 h b).le)
  sum_one t h := by
    rw [← Finset.sum_div]
    have hpos : 0 < ∑ b : X.Arm, exp3Weights X η t.1 h b := by
      obtain ⟨b0, hb0⟩ := X.univ_nonempty hK
      exact Finset.sum_pos (fun b _ => exp3Weights_pos X η t.1 h b) ⟨b0, hb0⟩
    exact div_self hpos.ne'
  measurable t a :=
    (measurable_exp3Weights X η t.1 a).div
      (Finset.measurable_sum Finset.univ fun b _ => measurable_exp3Weights X η t.1 b)

def exp3Potential {d K : ℕ} (X : ActionSet d K) (η : ℝ) (xStar : X.Arm)
    (k : ℕ) (h : ObsHist X k) : ℝ :=
  (2 / η) * (Real.log (∑ b : X.Arm, exp3Weights X η k h b) - Real.log (exp3Weights X η k h xStar))

lemma exp3Potential_nonneg {d K : ℕ} (X : ActionSet d K) {η : ℝ} (hη : 0 < η)
    (xStar : X.Arm) (k : ℕ) (h : ObsHist X k) :
    0 ≤ exp3Potential X η xStar k h := by
  unfold exp3Potential
  refine mul_nonneg (by positivity) ?_
  have hw := exp3Weights_pos X η k h xStar
  have hle : exp3Weights X η k h xStar ≤ ∑ b : X.Arm, exp3Weights X η k h b :=
    Finset.single_le_sum (fun b _ => (exp3Weights_pos X η k h b).le) (Finset.mem_univ xStar)
  linarith [Real.log_le_log hw hle]

lemma exp3_step_potential_bound {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K)
    {η : ℝ} (hη : 0 < η) (xStar : X.Arm) (k : ℕ) (h : ObsHist X k) (a : X.Arm) (y : ℝ) :
    let w := exp3Weights X η k h
    let W := ∑ b : X.Arm, w b
    let p := w a / W
    exp3Potential X η xStar (k + 1) (Fin.snoc h (a, y)) - exp3Potential X η xStar k h ≤
      -2 * scaledLoss y + η / p + (if a = xStar then 2 * scaledLoss y / p else 0) := by
  dsimp only
  set w := exp3Weights X η k h
  set W := ∑ b : X.Arm, w b
  set p := w a / W
  have hwa : 0 < w a := exp3Weights_pos X η k h a
  have hW : 0 < W := by
    obtain ⟨b0, hb0⟩ := X.univ_nonempty hK
    exact Finset.sum_pos (fun b _ => exp3Weights_pos X η k h b) ⟨b0, hb0⟩
  have hp : 0 < p := div_pos hwa hW
  have hℓ := scaledLoss_mem y
  have hwNext : ∀ b : X.Arm, exp3Weights X η (k + 1) (Fin.snoc (α := fun _ => X.Arm × ℝ) h (a, y)) b =
      if b = a then w a * Real.exp (-η * scaledLoss y / p) else w b := fun b => by
    have hpre : (fun i : Fin k => Fin.snoc (α := fun _ => X.Arm × ℝ) h (a, y) i.castSucc) = h := funext fun i => by simp
    simp only [exp3Weights, hpre, Fin.snoc_last]
    split_ifs with hb
    · subst hb; rfl
    · rfl
  have hWNext : ∑ b : X.Arm, exp3Weights X η (k + 1) (Fin.snoc (α := fun _ => X.Arm × ℝ) h (a, y)) b =
      W * (1 + p * (Real.exp (-η * scaledLoss y / p) - 1)) := by
    simp_rw [hwNext]
    have hdiff : ∑ b : X.Arm, (if b = a then w a * Real.exp (-η * scaledLoss y / p) else w b) - W =
        w a * (Real.exp (-η * scaledLoss y / p) - 1) := by
      dsimp only [W]; rw [← Finset.sum_sub_distrib]
      have ht : ∀ b, (if b = a then w a * Real.exp (-η * scaledLoss y / p) else w b) - w b =
          if b = a then w a * (Real.exp (-η * scaledLoss y / p) - 1) else 0 := fun b => by
        split_ifs with hb
        · subst hb; ring
        · ring
      simp_rw [ht]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hWp : W * p = w a := mul_div_cancel₀ (w a) hW.ne'
    rw [show W * (1 + p * (Real.exp (-η * scaledLoss y / p) - 1)) = W + (W * p) * (Real.exp (-η * scaledLoss y / p) - 1) by ring, hWp]
    linarith [hdiff]
  have hWNext_pos : 0 < ∑ b : X.Arm, exp3Weights X η (k + 1) (Fin.snoc h (a, y)) b := by
    obtain ⟨b0, hb0⟩ := X.univ_nonempty hK
    exact Finset.sum_pos (fun b _ => exp3Weights_pos X η (k + 1) _ b) ⟨b0, hb0⟩
  have hratio_pos : 0 < 1 + p * (Real.exp (-η * scaledLoss y / p) - 1) := by nlinarith [hWNext, hWNext_pos, hW]
  have hlogW : Real.log (∑ b : X.Arm, exp3Weights X η (k + 1) (Fin.snoc h (a, y)) b) - Real.log W ≤
      -η * scaledLoss y + η ^ 2 / (2 * p) := by
    rw [hWNext, Real.log_mul hW.ne' hratio_pos.ne']
    have hlog1 := Real.log_le_sub_one_of_pos hratio_pos
    have hexp := exp_neg_le_quad (div_nonneg (mul_nonneg hη.le hℓ.1) hp.le)
    rw [show -(η * scaledLoss y / p) = -η * scaledLoss y / p by ring] at hexp
    have h1 := mul_le_mul_of_nonneg_left (by linarith : Real.exp (-η * scaledLoss y / p) - 1 ≤ -(η * scaledLoss y / p) + (η * scaledLoss y / p) ^ 2 / 2) hp.le
    have h2 : p * (-(η * scaledLoss y / p) + (η * scaledLoss y / p) ^ 2 / 2) = -η * scaledLoss y + (η ^ 2 / (2 * p)) * (scaledLoss y) ^ 2 := by
      field_simp [hp.ne']
    have h3 : (η ^ 2 / (2 * p)) * (scaledLoss y) ^ 2 ≤ η ^ 2 / (2 * p) := by
      nlinarith [div_nonneg (sq_nonneg η) (by positivity : (0 : ℝ) ≤ 2 * p), show (scaledLoss y) ^ 2 ≤ 1 by nlinarith [hℓ.1, hℓ.2]]
    linarith
  have hlogx : Real.log (exp3Weights X η (k + 1) (Fin.snoc h (a, y)) xStar) - Real.log (w xStar) =
      if a = xStar then -η * scaledLoss y / p else 0 := by
    rw [hwNext xStar]
    by_cases hax : a = xStar
    · subst hax; simp only [↓reduceIte]; rw [Real.log_mul hwa.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    · simp [hax, Ne.symm hax]
  unfold exp3Potential
  have hcomb : (2 / η) * ((Real.log (∑ b : X.Arm, exp3Weights X η (k + 1) (Fin.snoc h (a, y)) b) - Real.log W) -
      (Real.log (exp3Weights X η (k + 1) (Fin.snoc h (a, y)) xStar) - Real.log (w xStar))) ≤
      -2 * scaledLoss y + η / p + (if a = xStar then 2 * scaledLoss y / p else 0) := by
    rw [hlogx]
    split_ifs with hax
    · linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hlogW (-η * scaledLoss y / p)) (show (0 : ℝ) ≤ 2 / η by positivity),
        show (2 / η) * (-η * scaledLoss y + η ^ 2 / (2 * p) - (-η * scaledLoss y / p)) = -2 * scaledLoss y + η / p + 2 * scaledLoss y / p by field_simp [hη.ne', hp.ne']; ring]
    · linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hlogW 0) (show (0 : ℝ) ≤ 2 / η by positivity),
        show (2 / η) * (-η * scaledLoss y + η ^ 2 / (2 * p) - 0) = -2 * scaledLoss y + η / p + 0 by field_simp [hη.ne', hp.ne']; ring]
  linarith

lemma exp3_valBack_le {d K T : ℕ} (hK : 1 ≤ K) (X : ActionSet d K)
    {η : ℝ} (hη : 0 < η) (env : ValidEnv X T) (xStar : X.Arm) :
    ∀ (rem k : ℕ) (hk : k + rem = T) (H : FullHist X k),
      valBack (exp3Policy hK X T η) env xStar rem k hk H ≤
        exp3Potential X η xStar k (obsOfFull H) + η * (K : ℝ) * (rem : ℝ)
  | 0, k, _, H => by
    simp only [valBack, Nat.cast_zero, mul_zero, add_zero]
    exact exp3Potential_nonneg X hη xStar k (obsOfFull H)
  | rem + 1, k, hk, H => by
    dsimp only [valBack]
    let πE := exp3Policy hK X T η
    let t : Fin T := ⟨k, by omega⟩
    haveI : IsMarkovKernel (env.lossKernel t) := env.lossMarkov t
    haveI : IsMarkovKernel (env.fbKernel t) := env.fbMarkov t
    haveI : IsProbabilityMeasure (env.lossKernel t H) := (env.lossMarkov t).isProbabilityMeasure H
    let h := obsOfFull H
    let p : X.Arm → ℝ := fun a => πE.prob t h a
    let Φ : ℝ := exp3Potential X η xStar k h + η * (K : ℝ) * (rem : ℝ)
    have hconst : exp3Potential X η xStar k h + η * (K : ℝ) * ((rem + 1 : ℕ) : ℝ) =
        ∫ _θ, (exp3Potential X η xStar k h + η * (K : ℝ) * ((rem + 1 : ℕ) : ℝ)) ∂(env.lossKernel t H) := by simp
    rw [hconst]
    have hvb_m := measurable_valBack_policy (BehavioralPolicy.toPolicy.{0} πE) env xStar rem (k + 1) (by omega)
    have hmBody : Measurable (fun θ : Vec d => ∑ a : X.Arm, p a * (dot (a.1 - xStar.1) θ +
        ∫ y, valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂(env.fbKernel t (H, θ, a)))) := by
      refine Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul ((measurable_dot.comp (measurable_const.prodMk measurable_id)).add ?_)
      have harg : Measurable (Function.uncurry (fun (θ : Vec d) (y : ℝ) =>
          valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc (α := fun _ => Vec d × X.Arm × ℝ) H (θ, a, y)))) :=
        hvb_m.comp ((measurable_const (a := PUnit.unit)).prodMk (measurable_finSnoc.comp
          (measurable_const.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))))
      let κ : Kernel (Vec d) ℝ := kernelComap (env.fbKernel t) (fun θ => (H, θ, a)) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ) harg.stronglyMeasurable).measurable
    have hintBody : Integrable (fun θ : Vec d => ∑ a : X.Arm, p a * (dot (a.1 - xStar.1) θ +
        ∫ y, valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂(env.fbKernel t (H, θ, a)))) (env.lossKernel t H) := by
      refine Integrable.of_bound hmBody.aestronglyMeasurable (2 * ((rem + 1 : ℕ) : ℝ)) ?_
      filter_upwards [env.lossBounded t H] with θ hθ
      rw [Real.norm_eq_abs]
      have hle : |∑ a : X.Arm, p a * (dot (a.1 - xStar.1) θ +
          ∫ y, valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂(env.fbKernel t (H, θ, a)))| ≤
          ∑ a : X.Arm, p a * (2 * ((rem + 1 : ℕ) : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [abs_mul, abs_of_nonneg (πE.nonneg t h a)]
        refine mul_le_mul_of_nonneg_left ?_ (πE.nonneg t h a)
        have hdot : |dot (a.1 - xStar.1) θ| ≤ 2 := by
          rw [dot_sub_left]; linarith [abs_sub (dot a.1 θ) (dot xStar.1 θ), hθ a.1 a.2, hθ xStar.1 xStar.2]
        have hnext : |∫ y, valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂(env.fbKernel t (H, θ, a))| ≤ 2 * (rem : ℝ) :=
          norm_integral_le_of_ae_bound (by positivity) (Filter.Eventually.of_forall fun y => abs_valBack_le _ _ _ _ _ _ _)
        calc |dot (a.1 - xStar.1) θ + _| ≤ |dot (a.1 - xStar.1) θ| + |_| := abs_add_le _ _
          _ ≤ 2 + 2 * (rem : ℝ) := add_le_add hdot hnext
          _ = 2 * ((rem + 1 : ℕ) : ℝ) := by push_cast; ring
      rwa [← Finset.sum_mul, πE.sum_one t h, one_mul] at hle
    refine integral_mono_ae hintBody (integrable_const _) ?_
    filter_upwards [env.lossBounded t H] with θ hθ
    have haBound : ∀ a : X.Arm,
        ∫ y, valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂(env.fbKernel t (H, θ, a)) ≤
        Φ + (-(dot a.1 θ + 1) + η / p a + (if a = xStar then (dot xStar.1 θ + 1) / p xStar else 0)) := fun a => by
      let μ := env.fbKernel t (H, θ, a)
      haveI : IsProbabilityMeasure μ := (env.fbMarkov t).isProbabilityMeasure (H, θ, a)
      have hvb_int : Integrable (fun y => valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y))) μ :=
        Integrable.of_bound (hvb_m.comp ((measurable_const (a := PUnit.unit)).prodMk (measurable_finSnoc.comp
          (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))))).aestronglyMeasurable
          (2 * (rem : ℝ)) (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_valBack_le _ _ _ _ _ _ _)
      have hℓ_int : Integrable scaledLoss μ :=
        Integrable.of_bound (measurable_const.max (measurable_const.min ((measurable_id.add measurable_const).div_const 2))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (scaledLoss_mem y).1]; exact (scaledLoss_mem y).2)
      have hℓ_mean : ∫ y, scaledLoss y ∂μ = (dot a.1 θ + 1) / 2 := by
        rw [integral_congr_ae (by filter_upwards [env.fbBounded t H θ a hθ] with y hy; exact scaledLoss_eq_of_Icc hy)]
        have hy_int : Integrable (fun y : ℝ => y) μ := Integrable.of_bound measurable_id.aestronglyMeasurable 1
          (by filter_upwards [env.fbBounded t H θ a hθ] with y hy; rw [Real.norm_eq_abs, abs_le]; exact hy)
        rw [integral_div, integral_add hy_int (integrable_const 1), env.fbMean t H θ a hθ]; simp
      have hite_int : Integrable (fun y : ℝ => if a = xStar then 2 * scaledLoss y / p a else 0) μ := by
        split_ifs
        · exact (hℓ_int.const_mul 2).div_const _
        · exact integrable_const 0
      have hInt1 : Integrable (fun y : ℝ => -2 * scaledLoss y + η / p a) μ := (hℓ_int.const_mul (-2)).add (integrable_const _)
      have hInt2 : Integrable (fun y : ℝ => (-2 * scaledLoss y + η / p a) + (if a = xStar then 2 * scaledLoss y / p a else 0)) μ :=
        hInt1.add hite_int
      let rhs : ℝ → ℝ := fun y => Φ + ((-2 * scaledLoss y + η / p a) + (if a = xStar then 2 * scaledLoss y / p a else 0))
      have hmono : ∫ y, valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂μ ≤ ∫ y, rhs y ∂μ := by
        refine integral_mono hvb_int ((integrable_const Φ).add hInt2) fun y => ?_
        have ih := exp3_valBack_le hK X hη env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y))
        rw [show obsOfFull (Fin.snoc H (θ, a, y)) = Fin.snoc h (a, y) from
            funext fun i => Fin.lastCases (by simp [obsOfFull, h]) (fun j => by simp [obsOfFull, h]) i] at ih
        have hstep := exp3_step_potential_bound hK X hη xStar k h a y
        dsimp only [rhs, Φ, p, πE, exp3Policy] at *; linarith
      refine hmono.trans_eq ?_
      change ∫ y, (Φ + ((-2 * scaledLoss y + η / p a) + (if a = xStar then 2 * scaledLoss y / p a else 0))) ∂μ = _
      rw [integral_add (integrable_const _) hInt2, integral_add hInt1 hite_int,
          integral_add (hℓ_int.const_mul (-2)) (integrable_const _), integral_const_mul, hℓ_mean]
      simp only [integral_const, measureReal_univ_eq_one, one_smul]
      split_ifs with hax
      · subst hax; rw [integral_div, integral_const_mul, hℓ_mean]; ring
      · simp only [integral_zero]; ring
    calc ∑ a : X.Arm, p a * (dot (a.1 - xStar.1) θ +
            ∫ y, valBack πE env xStar rem (k + 1) (by omega) (Fin.snoc H (θ, a, y)) ∂(env.fbKernel t (H, θ, a)))
        ≤ ∑ a : X.Arm, p a * (dot (a.1 - xStar.1) θ +
            (Φ + (-(dot a.1 θ + 1) + η / p a + (if a = xStar then (dot xStar.1 θ + 1) / p xStar else 0)))) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (add_le_add_left (haBound a) _) (πE.nonneg t h a)
      _ = exp3Potential X η xStar k h + η * (K : ℝ) * ((rem + 1 : ℕ) : ℝ) := by
          have hp_pos : ∀ a : X.Arm, 0 < p a := fun a => by
            obtain ⟨b0, hb0⟩ := X.univ_nonempty hK
            exact div_pos (exp3Weights_pos X η k h a) (Finset.sum_pos (fun b _ => exp3Weights_pos X η k h b) ⟨b0, hb0⟩)
          have hterm : ∀ a : X.Arm,
              p a * (dot (a.1 - xStar.1) θ + (Φ + (-(dot a.1 θ + 1) + η / p a +
                (if a = xStar then (dot xStar.1 θ + 1) / p xStar else 0)))) =
              p a * (Φ - dot xStar.1 θ - 1) + η + (if a = xStar then dot xStar.1 θ + 1 else 0) := fun a => by
            rw [dot_sub_left]
            have hpa : p a * (η / p a) = η := mul_div_cancel₀ η (hp_pos a).ne'
            split_ifs with hax
            · subst hax; linear_combination hpa + mul_div_cancel₀ (dot a.1 θ + 1) (hp_pos a).ne'
            · linear_combination hpa
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, πE.sum_one t h, one_mul,
              Finset.sum_const, Finset.card_univ, X.card_arm, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ xStar]
          simp only [Finset.mem_univ, ↓reduceIte, Φ]; push_cast; ring

theorem exp3_minimax_upper_bound.{u} {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) {T : ℕ} (hT : 1 ≤ T) :
    minimaxRegret.{u} hK X T ≤ 2 * Real.sqrt (2 * (K : ℝ) * max 1 (Real.log (K : ℝ))) * Real.sqrt (T : ℝ) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  let L0 : ℝ := max 1 (Real.log (K : ℝ))
  have hlog : 0 < L0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let η : ℝ := Real.sqrt (2 * L0 / ((K : ℝ) * (T : ℝ)))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  refine (minimaxRegret_le_worstCase.{u} hK X T (BehavioralPolicy.toPolicy.{u} (exp3Policy hK X T η))).trans <|
    csSup_le ⟨_, ⟨rademacherEnv X T 0 (fun _ _ => by simp [dot]), rfl⟩⟩ ?_
  rintro r ⟨env, rfl⟩
  refine Finset.sup'_le _ _ fun xStar _ => ?_
  rw [show expectedLossDiff (BehavioralPolicy.toPolicy.{u} (exp3Policy hK X T η)) env xStar =
      valBack (exp3Policy hK X T η) env xStar T 0 (Nat.zero_add T) Fin.elim0 by simp [expectedLossDiff, BehavioralPolicy.toPolicy, Policy.atSeed]]
  have hbound := exp3_valBack_le hK X hη env xStar T 0 (Nat.zero_add T) Fin.elim0
  rw [show exp3Potential X η xStar 0 (obsOfFull (Fin.elim0 : FullHist X 0)) = (2 / η) * Real.log (K : ℝ) by
    unfold exp3Potential; simp [exp3Weights, X.card_eq]] at hbound
  have h1 : (2 / η) * Real.log (K : ℝ) + η * (K : ℝ) * (T : ℝ) ≤ (2 / η) * L0 + η * (K : ℝ) * (T : ℝ) := by
    nlinarith [le_max_right (1 : ℝ) (Real.log (K : ℝ)), show (0 : ℝ) ≤ 2 / η by positivity]
  have h2 : (2 / η) * L0 + η * (K : ℝ) * (T : ℝ) = 2 * Real.sqrt (2 * (K : ℝ) * L0) * Real.sqrt (T : ℝ) := by
    have hsq : ((2 / η) * L0 + η * (K : ℝ) * (T : ℝ)) ^ 2 = (2 * Real.sqrt (2 * (K : ℝ) * L0) * Real.sqrt (T : ℝ)) ^ 2 := by
      rw [show ((2 / η) * L0 + η * (K : ℝ) * (T : ℝ)) ^ 2 = 4 * L0 ^ 2 / η ^ 2 + 4 * L0 * (K : ℝ) * (T : ℝ) + η ^ 2 * (K : ℝ) ^ 2 * (T : ℝ) ^ 2 by field_simp [hη.ne']; ring,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * L0 / ((K : ℝ) * (T : ℝ))),
          show (2 * Real.sqrt (2 * (K : ℝ) * L0) * Real.sqrt (T : ℝ)) ^ 2 = 4 * (2 * (K : ℝ) * L0) * (T : ℝ) by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring]
      field_simp [hKpos.ne', hTpos.ne', hlog.ne']; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 / η) * L0 + η * (K : ℝ) * (T : ℝ)),
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (2 * (K : ℝ) * L0) * Real.sqrt (T : ℝ)), hsq]
  linarith

theorem minimaxSup_div_sqrt_le.{u} {d K : ℕ} (hK : 1 ≤ K)
    (hne : Nonempty (ActionSet d K)) {T : ℕ} (hT : 1 ≤ T) :
    minimaxSup.{u} d K hK T / Real.sqrt (T : ℝ) ≤
      2 * Real.sqrt (2 * (K : ℝ) * max 1 (Real.log (K : ℝ))) := by
  have hsqrt : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hT)
  rw [div_le_iff₀ hsqrt]
  obtain ⟨X0⟩ := hne
  refine csSup_le ⟨_, ⟨X0, rfl⟩⟩ ?_
  rintro v ⟨X, rfl⟩
  exact exp3_minimax_upper_bound.{u} hK X hT

end

end FrontierRL.StructuredArms330

-- Stage2_InfoTheory
namespace FrontierRL.StructuredArms330

open Finset
open scoped BigOperators

noncomputable section

-- Section 1: KL Divergence, Binary KL, and Rademacher KL Definitions

def klTerm (a b : ℝ) : ℝ :=
  if a = 0 then 0 else a * Real.log (a / b)

def klDiv {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : ℝ :=
  ∑ i : ι, klTerm (P i) (Q i)

def binKL (p q : ℝ) : ℝ :=
  klTerm p q + klTerm (1 - p) (1 - q)

def radKL (a b : ℝ) : ℝ :=
  binKL ((1 + a) / 2) ((1 + b) / 2)

lemma klTerm_zero_left (b : ℝ) : klTerm 0 b = 0 := by
  simp [klTerm]

lemma klTerm_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    klTerm a b = a * Real.log (a / b) := by
  simp [klTerm, ha.ne']

lemma klTerm_eq_sub_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    klTerm a b = a * Real.log a - a * Real.log b := by
  by_cases h0 : a = 0
  · subst h0; simp [klTerm]
  · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    rw [klTerm_of_pos hpos, Real.log_div hpos.ne' hb.ne']
    ring

lemma binKL_eq_sum_log {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binKL p q =
      p * Real.log p - p * Real.log q +
        (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
  unfold binKL
  rw [klTerm_eq_sub_log hp0 hq0, klTerm_eq_sub_log (by linarith) (by linarith)]
  ring

lemma radKL_eq_sum_bool {a b : ℝ} (ha : |a| ≤ 1 / 2) :
    radKL a b = ∑ x : Bool, radStep x a * Real.log (radStep x a / radStep x b) := by
  have ht : 0 < (1 + a) / 2 := by
    have := radStep_pos ha true
    rwa [radStep_true] at this
  have hf : 0 < (1 - a) / 2 := by
    have := radStep_pos ha false
    rwa [radStep_false] at this
  rw [Fintype.sum_bool, radStep_true, radStep_false, radStep_true, radStep_false]
  unfold radKL binKL
  have h1 : 1 - (1 + a) / 2 = (1 - a) / 2 := by ring
  have h2 : 1 - (1 + b) / 2 = (1 - b) / 2 := by ring
  rw [h1, h2, klTerm_of_pos ht, klTerm_of_pos hf]

-- Section 2: Lemma 2 (Log-Sum Inequality, Data Processing, Joint Convexity)

theorem lemma2a_log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    klTerm (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, klTerm (a i) (b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  by_cases hA0 : A = 0
  · rw [hA0, klTerm_zero_left]
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0
    rw [Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, klTerm_zero_left]]
  · have hA_pos : 0 < A := lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hA0)
    have hex : ∃ i ∈ s, 0 < a i := by
      by_contra h; push_neg at h
      exact hA0 (Finset.sum_eq_zero fun i hi => le_antisymm (h i hi) (ha i hi))
    obtain ⟨i0, hi0, hai0⟩ := hex
    have hbi0 : 0 < b i0 := lt_of_le_of_ne (hb i0 hi0) fun h0 => by linarith [hab i0 hi0 h0.symm]
    have hB_pos : 0 < B := lt_of_lt_of_le hbi0 (Finset.single_le_sum hb hi0)
    have hterm : ∀ i ∈ s, a i * Real.log (A / B) - klTerm (a i) (b i) ≤ (A / B) * b i - a i := fun i hi => by
      by_cases hai : a i = 0
      · rw [hai, klTerm_zero_left]; linarith [mul_nonneg (div_nonneg hA_pos.le hB_pos.le) (hb i hi)]
      · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
        have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i hi) fun h0 => hai (hab i hi h0.symm)
        rw [klTerm_of_pos hai_pos]
        have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < b i * A / (a i * B))) hai_pos.le
        have hLHS : a i * Real.log (b i * A / (a i * B)) = a i * Real.log (A / B) - a i * Real.log (a i / b i) := by
          rw [show b i * A / (a i * B) = (A / B) / (a i / b i) by field_simp [hai_pos.ne', hbi_pos.ne', hA_pos.ne', hB_pos.ne'],
              Real.log_div (div_pos hA_pos hB_pos).ne' (div_pos hai_pos hbi_pos).ne']; ring
        have hRHS : a i * (b i * A / (a i * B) - 1) = (A / B) * b i - a i := by field_simp [hai_pos.ne', hB_pos.ne']
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        div_mul_cancel₀ A hB_pos.ne', sub_self] at hsum
    rw [klTerm_of_pos hA_pos]; linarith

lemma klDiv_nonneg {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP_nonneg : ∀ i, 0 ≤ P i) (hQ_nonneg : ∀ i, 0 ≤ Q i)
    (hP_sum : ∑ i : ι, P i = 1) (hQ_sum : ∑ i : ι, Q i = 1) (hPQ : ∀ i, Q i = 0 → P i = 0) :
    0 ≤ klDiv P Q := by
  have h := lemma2a_log_sum_ineq Finset.univ P Q (fun i _ => hP_nonneg i) (fun i _ => hQ_nonneg i) (fun i _ => hPQ i)
  rw [hP_sum, hQ_sum, show klTerm 1 1 = 0 by simp [klTerm]] at h; exact h

theorem lemma2b_data_processing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : ι → ℝ} (hP_pos : ∀ i, 0 < P i) (hQ_pos : ∀ i, 0 < Q i)
    (hP_sum : ∑ i : ι, P i = 1) (hQ_sum : ∑ i : ι, Q i = 1) (E : Finset ι) :
    binKL (∑ i ∈ E, P i) (∑ i ∈ E, Q i) ≤ klDiv P Q := by
  have h1 := lemma2a_log_sum_ineq E P Q (fun i _ => (hP_pos i).le) (fun i _ => (hQ_pos i).le) (fun i _ h0 => False.elim ((hQ_pos i).ne' h0))
  have h2 := lemma2a_log_sum_ineq Eᶜ P Q (fun i _ => (hP_pos i).le) (fun i _ => (hQ_pos i).le) (fun i _ h0 => False.elim ((hQ_pos i).ne' h0))
  have hPEc : ∑ i ∈ Eᶜ, P i = 1 - ∑ i ∈ E, P i := by linarith [Finset.sum_add_sum_compl E P]
  have hQEc : ∑ i ∈ Eᶜ, Q i = 1 - ∑ i ∈ E, Q i := by linarith [Finset.sum_add_sum_compl E Q]
  have hsplit := Finset.sum_add_sum_compl E (fun i => klTerm (P i) (Q i))
  unfold binKL klDiv; rw [← hPEc, ← hQEc]; linarith

theorem lemma2c_binKL_convex {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (h0 : ∀ i, q i = 0 → p i = 0) (h1 : ∀ i, q i = 1 → p i = 1) :
    binKL ((∑ i : Fin n, p i) / (n : ℝ)) ((∑ i : Fin n, q i) / (n : ℝ)) ≤ (∑ i : Fin n, binKL (p i) (q i)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hscale : ∀ x y : ℝ, klTerm (x / (n : ℝ)) (y / (n : ℝ)) = klTerm x y / (n : ℝ) := fun x y => by
    unfold klTerm
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, div_ne_zero hx hn_pos.ne', ↓reduceIte, div_div_div_cancel_right₀ hn_pos.ne']; ring
  have hA := lemma2a_log_sum_ineq Finset.univ (fun i : Fin n => p i / (n : ℝ)) (fun i : Fin n => q i / (n : ℝ))
    (fun i _ => div_nonneg (hp i).1 hn_pos.le) (fun i _ => div_nonneg (hq i).1 hn_pos.le)
    (fun i _ hqi => by simp [h0 i ((div_eq_zero_iff.mp hqi).resolve_right hn_pos.ne')])
  have hB := lemma2a_log_sum_ineq Finset.univ (fun i : Fin n => (1 - p i) / (n : ℝ)) (fun i : Fin n => (1 - q i) / (n : ℝ))
    (fun i _ => div_nonneg (by linarith [(hp i).2]) hn_pos.le) (fun i _ => div_nonneg (by linarith [(hq i).2]) hn_pos.le)
    (fun i _ hqi => by have := (div_eq_zero_iff.mp hqi).resolve_right hn_pos.ne'; simp [h1 i (by linarith)])
  have hsub1 : ∀ f : Fin n → ℝ, ∑ i : Fin n, (1 - f i) / (n : ℝ) = 1 - (∑ i : Fin n, f i) / (n : ℝ) := fun f => by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self hn_pos.ne']
  rw [← Finset.sum_div, ← Finset.sum_div] at hA
  rw [hsub1 p, hsub1 q] at hB
  simp_rw [hscale, ← Finset.sum_div] at hA hB
  unfold binKL; rw [Finset.sum_add_distrib, add_div, hscale]; linarith

theorem lemma3a_binKL_ge_mul_log_inv_sub_log_two {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log (1 / q) - Real.log 2 ≤ binKL p q := by
  have h := lemma2a_log_sum_ineq (Finset.univ : Finset Bool) (fun b => if b then p else 1 - p) (fun _ => (1 / 2 : ℝ))
    (fun b _ => by cases b <;> simp <;> linarith) (fun _ _ => by norm_num) (fun _ _ h0 => by norm_num at h0)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at h
  rw [show p + (1 - p) = 1 by ring, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, show klTerm 1 1 = 0 by simp [klTerm],
      klTerm_eq_sub_log hp0 (by norm_num : (0 : ℝ) < 1 / 2), klTerm_eq_sub_log (by linarith) (by norm_num : (0 : ℝ) < 1 / 2),
      one_div, Real.log_inv] at h
  have hnonneg : 0 ≤ -(1 - p) * Real.log (1 - q) := by nlinarith [Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - q) (by linarith : 1 - q ≤ 1)]
  rw [binKL_eq_sum_log hp0 hp1 hq0 hq1, one_div, Real.log_inv]; linarith

theorem lemma3b_binKL_ge_two_mul_sq {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ binKL p q := by
  let f : ℝ → ℝ := fun x => x * Real.log x - x * Real.log q + (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - q) - 2 * (x - q) ^ 2
  let f' : ℝ → ℝ := fun x => Real.log x - Real.log q - Real.log (1 - x) + Real.log (1 - q) - 4 * (x - q)
  have hf_cont : Continuous f :=
    (((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
      ((continuous_const.sub continuous_id).mul continuous_const)).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x hx => by
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      convert (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0) using 1; simp only [id_eq]; field_simp [hx0]
    have h3 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
      have hb : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by convert (Real.hasDerivAt_log hx1).comp x ha using 1; ring
      convert ha.mul hb using 1; field_simp [hx1]; ring
    have h5 : HasDerivAt (fun t : ℝ => 2 * (t - q) ^ 2) (4 * (x - q)) x := by
      have hs : HasDerivAt (fun t : ℝ => t - q) 1 x := by convert (hasDerivAt_id x).sub (hasDerivAt_const x q) using 1; ring
      have hsq : HasDerivAt (fun t : ℝ => (t - q) ^ 2) (2 * (x - q)) x := by
        rw [show (fun t : ℝ => (t - q) ^ 2) = (fun t : ℝ => t - q) * (fun t : ℝ => t - q) from funext fun _ => sq _]
        convert hs.mul hs using 1; ring
      convert hsq.const_mul 2 using 1; ring
    convert (((h1.sub (by simpa using (hasDerivAt_id x).mul_const (Real.log q))).add h3).sub
      (by simpa using ha.mul_const (Real.log (1 - q)))).sub h5 using 1
    dsimp only [f']; ring
  have hf'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' ((1 - 2 * x) ^ 2 / (x * (1 - x))) x := fun x hx => by
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by convert (Real.hasDerivAt_log hx1).comp x ha using 1; ring
    have h3 : HasDerivAt (fun t : ℝ => 4 * (t - q)) 4 x := by
      have hs : HasDerivAt (fun t : ℝ => t - q) 1 x := by convert (hasDerivAt_id x).sub (hasDerivAt_const x q) using 1; ring
      simpa using hs.const_mul 4
    convert ((((by simpa [one_div] using Real.hasDerivAt_log hx0 : HasDerivAt (fun t : ℝ => Real.log t) (1 / x) x).sub
      (hasDerivAt_const x (Real.log q))).sub h2).add (hasDerivAt_const x (Real.log (1 - q)))).sub h3 using 1
    field_simp [hx0, hx1]; ring
  have hf'_mono : MonotoneOn f' (Set.Ioo 0 1) := monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    (fun x hx => (hf'_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf'_deriv x (by simpa [interior_Ioo] using hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using hx
      rw [(hf'_deriv x hx').deriv]; exact div_nonneg (sq_nonneg _) (mul_nonneg hx'.1.le (by linarith [hx'.2])))
  have hf'q : f' q = 0 := by simp [f']
  have hfq : f q = 0 := by simp [f]
  have hfp_nonneg : 0 ≤ f p := by
    by_cases hpq : q ≤ p
    · have hmono : MonotoneOn f (Set.Icc q 1) := monotoneOn_of_deriv_nonneg (convex_Icc q 1) hf_cont.continuousOn
        (fun x hx => (hf_deriv x (by rw [interior_Icc] at hx; exact ⟨lt_trans hq0 hx.1, hx.2⟩)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hq0 hx.1, hx.2⟩
          rw [(hf_deriv x hx').deriv, ← hf'q]; exact hf'_mono ⟨hq0, hq1⟩ hx' hx.1.le)
      rw [← hfq]; exact hmono ⟨le_rfl, hq1.le⟩ ⟨hpq, hp1⟩ hpq
    · have hanti : AntitoneOn f (Set.Icc 0 q) := antitoneOn_of_deriv_nonpos (convex_Icc 0 q) hf_cont.continuousOn
        (fun x hx => (hf_deriv x (by rw [interior_Icc] at hx; exact ⟨hx.1, lt_trans hx.2 hq1⟩)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx; have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hq1⟩
          rw [(hf_deriv x hx').deriv, ← hf'q]; exact hf'_mono hx' ⟨hq0, hq1⟩ hx.2.le)
      rw [← hfq]; exact hanti ⟨hp0, le_of_not_ge hpq⟩ ⟨hq0.le, le_rfl⟩ (le_of_not_ge hpq)
  dsimp only [f] at hfp_nonneg; rw [binKL_eq_sum_log hp0 hp1 hq0 hq1]; linarith

theorem lemma3c_pinsker_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P Q : Ω → ℝ} (hP_pos : ∀ ω, 0 < P ω) (hQ_pos : ∀ ω, 0 < Q ω)
    (hP_sum : ∑ ω : Ω, P ω = 1) (hQ_sum : ∑ ω : Ω, Q ω = 1)
    (Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) :
    |∑ ω : Ω, P ω * Z ω - ∑ ω : Ω, Q ω * Z ω| ≤ Real.sqrt ((1 / 2 : ℝ) * klDiv P Q) := by
  have hone_side : ∀ W : Ω → ℝ, (∀ ω, 0 ≤ W ω ∧ W ω ≤ 1) →
      ∑ ω : Ω, P ω * W ω - ∑ ω : Ω, Q ω * W ω ≤ Real.sqrt ((1 / 2 : ℝ) * klDiv P Q) := fun W hW => by
    let E : Finset Ω := Finset.univ.filter (fun ω => Q ω < P ω)
    have hleE : ∑ ω : Ω, P ω * W ω - ∑ ω : Ω, Q ω * W ω ≤ ∑ ω ∈ E, P ω - ∑ ω ∈ E, Q ω := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum (g := fun ω => if ω ∈ E then P ω - Q ω else 0) fun ω _ => ?_).trans (by simp)
      dsimp only
      rw [show P ω * W ω - Q ω * W ω = (P ω - Q ω) * W ω by ring]
      by_cases hω : ω ∈ E
      · rw [if_pos hω]; have := (Finset.mem_filter.mp hω).2; nlinarith [(hW ω).2]
      · rw [if_neg hω]; have : ¬ Q ω < P ω := fun h => hω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h⟩); nlinarith [(hW ω).1]
    refine hleE.trans ?_
    by_cases hE0 : E = ∅
    · rw [hE0]; simp [Real.sqrt_nonneg]
    · by_cases hE1 : E = Finset.univ
      · rw [hE1, hP_sum, hQ_sum, sub_self]; exact Real.sqrt_nonneg _
      · have hEcne : Eᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hE1 <| by
          ext ω; simp only [Finset.mem_univ, iff_true]; by_contra hnot
          have : ω ∈ Eᶜ := Finset.mem_compl.mpr hnot; rw [h] at this; exact Finset.notMem_empty ω this
        have hQE_pos : 0 < ∑ ω ∈ E, Q ω := Finset.sum_pos (fun ω _ => hQ_pos ω) (Finset.nonempty_iff_ne_empty.mpr hE0)
        have hQE_lt1 : ∑ ω ∈ E, Q ω < 1 := by linarith [Finset.sum_add_sum_compl E Q, Finset.sum_pos (fun ω _ => hQ_pos ω) hEcne]
        have hPE_0 : 0 ≤ ∑ ω ∈ E, P ω := Finset.sum_nonneg fun ω _ => (hP_pos ω).le
        have hPE_1 : ∑ ω ∈ E, P ω ≤ 1 := by linarith [Finset.sum_add_sum_compl E P, Finset.sum_nonneg fun ω (_ : ω ∈ Eᶜ) => (hP_pos ω).le]
        have hsq : (∑ ω ∈ E, P ω - ∑ ω ∈ E, Q ω) ^ 2 ≤ (1 / 2 : ℝ) * klDiv P Q := by
          linarith [lemma3b_binKL_ge_two_mul_sq hPE_0 hPE_1 hQE_pos hQE_lt1, lemma2b_data_processing hP_pos hQ_pos hP_sum hQ_sum E]
        exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  rw [abs_le]
  refine ⟨?_, hone_side Z hZ⟩
  have h2 := hone_side (fun ω => 1 - Z ω) (fun ω => ⟨by linarith [(hZ ω).2], by linarith [(hZ ω).1]⟩)
  have hP1 : ∑ ω : Ω, P ω * (1 - Z ω) = 1 - ∑ ω : Ω, P ω * Z ω := by simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hP_sum]
  have hQ1 : ∑ ω : Ω, Q ω * (1 - Z ω) = 1 - ∑ ω : Ω, Q ω * Z ω := by simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hQ_sum]
  linarith

theorem lemma4_radKL_le_four_thirds_sq {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    radKL a b ≤ (4 / 3 : ℝ) * (a - b) ^ 2 := by
  have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
  set p := (1 + a) / 2; set q := (1 + b) / 2
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hp1_pos : 0 < 1 - p := by dsimp only [p]; linarith
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hq1_pos : 0 < 1 - q := by dsimp only [q]; linarith
  unfold radKL binKL; rw [klTerm_of_pos hp_pos, klTerm_of_pos hp1_pos]
  have hstep : p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)) hp_pos.le,
               mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp1_pos hq1_pos)) hp1_pos.le]
  have halg : p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) = (a - b) ^ 2 / (1 - b ^ 2) := by
    have hb1 : 1 + b ≠ 0 := by linarith [hb'.1]
    have hb2 : 1 - b ≠ 0 := by linarith [hb'.2]
    have h1b_ne : 1 - b ^ 2 ≠ 0 := by rw [show 1 - b ^ 2 = (1 + b) * (1 - b) by ring]; exact mul_ne_zero hb1 hb2
    rw [show 1 - q = (1 - b) / 2 by dsimp only [q]; ring, show 1 - p = (1 - a) / 2 by dsimp only [p]; ring]
    dsimp only [p, q]; field_simp [hb1, hb2, h1b_ne]; ring
  have hden : (3 / 4 : ℝ) ≤ 1 - b ^ 2 := by nlinarith [hb'.1, hb'.2]
  have hfin : (a - b) ^ 2 / (1 - b ^ 2) ≤ (4 / 3 : ℝ) * (a - b) ^ 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - b ^ 2)]; nlinarith [sq_nonneg (a - b)]
  exact hstep.trans (halg.le.trans hfin)

-- Section 4: KL Chain Rule for Deterministic Policies (Used in Theorem A)

lemma klDiv_radProb_eq {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    {θ₀ θ₁ : Vec d} (hθ₀ : ∀ x ∈ X.arms, |dot x θ₀| ≤ 1 / 2) (hθ₁ : ∀ x ∈ X.arms, |dot x θ₁| ≤ 1 / 2) :
    klDiv (radProb π θ₀) (radProb π θ₁) =
      ∑ s : Fin T, detExp π θ₀ (fun y => radKL (dot (trajAct π y s).1 θ₀) (dot (trajAct π y s).1 θ₁)) := by
  unfold klDiv
  have hlog_prod : ∀ y : Fin T → Bool, klTerm (radProb π θ₀ y) (radProb π θ₁ y) =
      radProb π θ₀ y * ∑ s : Fin T, Real.log (radStep (y s) (dot (trajAct π y s).1 θ₀) / radStep (y s) (dot (trajAct π y s).1 θ₁)) := fun y => by
    rw [klTerm_of_pos (radProb_pos π hθ₀ y)]; congr 1; unfold radProb
    rw [← Finset.prod_div_distrib, Real.log_prod]
    exact fun s _ => (div_pos (radStep_pos (hθ₀ _ (trajAct π y s).2) (y s)) (radStep_pos (hθ₁ _ (trajAct π y s).2) (y s))).ne'
  simp_rw [hlog_prod, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  let g : (Fin s.1 → Bool) → Bool → ℝ := fun u b => Real.log (radStep b (dot (π.act s u).1 θ₀) / radStep b (dot (π.act s u).1 θ₁))
  change ∑ y, radProb π θ₀ y * g (prefixBits y s.1 (le_of_lt s.2)) (y s) = _
  rw [sum_radProb_mul_step_fn π θ₀ s g]; unfold detExp
  exact Finset.sum_congr rfl fun y _ => by dsimp only; congr 1; rw [radKL_eq_sum_bool (hθ₀ _ (trajAct π y s).2)]; rfl

lemma klDiv_radProb_le {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T)
    {θ₀ θ₁ : Vec d} (hθ₀ : ∀ x ∈ X.arms, |dot x θ₀| ≤ 1 / 2) (hθ₁ : ∀ x ∈ X.arms, |dot x θ₁| ≤ 1 / 2) :
    klDiv (radProb π θ₀) (radProb π θ₁) ≤ (4 / 3 : ℝ) * ∑ s : Fin T, detExp π θ₀ (fun y => (dot (trajAct π y s).1 (θ₀ - θ₁)) ^ 2) := by
  rw [klDiv_radProb_eq π hθ₀ hθ₁, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  unfold detExp; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hrad := lemma4_radKL_le_four_thirds_sq (hθ₀ _ (trajAct π y s).2) (hθ₁ _ (trajAct π y s).2)
  rw [← dot_sub_right] at hrad; nlinarith [(radProb_pos π hθ₀ y).le]

def cumW {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (w : X.Arm → ℝ) (y : Fin T → Bool) (t : ℕ) : ℝ :=
  ∑ s : Fin T, if s.1 < t then w (trajAct π y s) else 0

lemma cumW_zero {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (w : X.Arm → ℝ) (y : Fin T → Bool) :
    cumW π w y 0 = 0 := by simp [cumW]

lemma cumW_mono {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) {w : X.Arm → ℝ}
    (hw : ∀ x, 0 ≤ w x) (y : Fin T → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : cumW π w y t₁ ≤ cumW π w y t₂ :=
  Finset.sum_le_sum fun s _ => by split_ifs <;> first | exact le_rfl | exact hw _ | omega

lemma cumW_eq_of_prefix_eq {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) (w : X.Arm → ℝ)
    {y z : Fin T → Bool} {k : ℕ} (hk : k ≤ T) (hpre : prefixBits z k hk = prefixBits y k hk) {t : ℕ} (ht : t ≤ k + 1) :
    cumW π w z t = cumW π w y t :=
  Finset.sum_congr rfl fun s _ => by
    split_ifs with hs
    · congr 1; unfold trajAct; congr 1; funext i; simpa [prefixBits] using congrFun hpre ⟨i.1, by omega⟩
    · rfl

def stopIdx {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K} (π : DetPolicy X T) (w : X.Arm → ℝ) (B : ℝ) (y : Fin T → Bool) : Fin T :=
  let S := Finset.univ.filter (fun k : Fin T => B ≤ cumW π w y (k.1 + 1))
  if h : S.Nonempty then S.min' h else ⟨T - 1, by omega⟩

lemma stopIdx_le_of_ge {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K} (π : DetPolicy X T)
    (w : X.Arm → ℝ) (B : ℝ) (y : Fin T → Bool) {k : Fin T} (hk : B ≤ cumW π w y (k.1 + 1)) : stopIdx hT π w B y ≤ k := by
  unfold stopIdx; dsimp only
  have hmem : k ∈ Finset.univ.filter (fun k : Fin T => B ≤ cumW π w y (k.1 + 1)) := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  rw [dif_pos ⟨k, hmem⟩]; exact Finset.min'_le _ k hmem

lemma cumW_lt_of_lt_stopIdx {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K} (π : DetPolicy X T)
    (w : X.Arm → ℝ) (B : ℝ) (y : Fin T → Bool) {k : Fin T} (hk : k.1 < (stopIdx hT π w B y).1) : cumW π w y (k.1 + 1) < B :=
  lt_of_not_ge fun hge => absurd (lt_of_lt_of_le hk (stopIdx_le_of_ge hT π w B y hge)) (lt_irrefl _)

lemma cumW_stopIdx_ge_of_lt_last {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K} (π : DetPolicy X T)
    (w : X.Arm → ℝ) (B : ℝ) (y : Fin T → Bool) (hlt : (stopIdx hT π w B y).1 + 1 < T) :
    B ≤ cumW π w y ((stopIdx hT π w B y).1 + 1) := by
  unfold stopIdx at hlt ⊢; dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exfalso; simp only at hlt; omega

lemma cumW_T_ge_iff_stopIdx {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K} (π : DetPolicy X T)
    {w : X.Arm → ℝ} (hw : ∀ x, 0 ≤ w x) (B : ℝ) (y : Fin T → Bool) :
    B ≤ cumW π w y T ↔ B ≤ cumW π w y ((stopIdx hT π w B y).1 + 1) :=
  ⟨fun hge => if hlt : (stopIdx hT π w B y).1 + 1 < T then cumW_stopIdx_ge_of_lt_last hT π w B y hlt
      else by rwa [show (stopIdx hT π w B y).1 + 1 = T by have := (stopIdx hT π w B y).2; omega],
   fun hge => hge.trans (cumW_mono π hw y (stopIdx hT π w B y).2)⟩

lemma cumW_stopIdx_lt {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K} (π : DetPolicy X T)
    (w : X.Arm → ℝ) {B : ℝ} (hB : 0 < B) (y : Fin T → Bool) : cumW π w y (stopIdx hT π w B y).1 < B := by
  by_cases h0 : (stopIdx hT π w B y).1 = 0
  · rw [h0, cumW_zero]; exact hB
  · have h := cumW_lt_of_lt_stopIdx hT π w B y (k := ⟨(stopIdx hT π w B y).1 - 1, by omega⟩) (by dsimp only; omega)
    rwa [show (stopIdx hT π w B y).1 - 1 + 1 = (stopIdx hT π w B y).1 by omega] at h

lemma lt_stopIdx_iff {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K} (π : DetPolicy X T)
    {w : X.Arm → ℝ} (hw : ∀ x, 0 ≤ w x) (B : ℝ) (y : Fin T → Bool) {s : Fin T} (hs : s.1 + 1 < T) :
    s.1 < (stopIdx hT π w B y).1 ↔ cumW π w y (s.1 + 1) < B :=
  ⟨cumW_lt_of_lt_stopIdx hT π w B y, fun hlt => by
    by_contra hnot
    have hle : (stopIdx hT π w B y).1 ≤ s.1 := Nat.le_of_not_lt hnot
    linarith [cumW_stopIdx_ge_of_lt_last hT π w B y (by omega), cumW_mono π hw y (Nat.succ_le_succ hle)]⟩

abbrev PrefixCode (T : ℕ) : Type := Σ k : Fin T, (Fin k.1 → Bool)

def stopPrefix {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K} (π : DetPolicy X T)
    (w : X.Arm → ℝ) (B : ℝ) (y : Fin T → Bool) : PrefixCode T :=
  ⟨stopIdx hT π w B y, prefixBits y (stopIdx hT π w B y).1 (le_of_lt (stopIdx hT π w B y).2)⟩

theorem lemma6_stopped_prefix_kl {d K T : ℕ} (hT : 1 ≤ T) {X : ActionSet d K}
    (π : DetPolicy X T) {θ₀ θ₁ : Vec d}
    (hθ₀ : ∀ x ∈ X.arms, |dot x θ₀| ≤ 1 / 2)
    (hθ₁ : ∀ x ∈ X.arms, |dot x θ₁| ≤ 1 / 2)
    {Δ : ℝ} (hΔ : 0 < Δ) (w : X.Arm → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hdiff : ∀ x : X.Arm, (dot x.1 (θ₁ - θ₀)) ^ 2 ≤ Δ ^ 2 * w x)
    {B : ℝ} (hB : 0 < B) :
    let A : Finset (Fin T → Bool) := Finset.univ.filter (fun y => B ≤ cumW π w y T)
    binKL (∑ y ∈ A, radProb π θ₁ y) (∑ y ∈ A, radProb π θ₀ y) ≤ (4 / 3 : ℝ) * Δ ^ 2 * B := by
  dsimp only
  have _ := hΔ
  set Φ : (Fin T → Bool) → PrefixCode T := stopPrefix hT π w B
  set U : Finset (PrefixCode T) := Finset.univ.image Φ
  set A : Finset (Fin T → Bool) := Finset.univ.filter (fun y => B ≤ cumW π w y T)
  -- Property 1: Cylinder characterization for every u ∈ U
  have hcyl : ∀ (u : PrefixCode T), u ∈ U → ∀ z : Fin T → Bool,
      Φ z = u ↔ prefixBits z u.1.1 (le_of_lt u.1.2) = u.2 := by
    intro u hu z
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
    constructor
    · intro h
      have h1 : stopIdx hT π w B z = stopIdx hT π w B y := congrArg Sigma.fst h
      have h2 : HEq (prefixBits z (stopIdx hT π w B z).1 (le_of_lt (stopIdx hT π w B z).2))
                    (prefixBits y (stopIdx hT π w B y).1 (le_of_lt (stopIdx hT π w B y).2)) :=
        (Sigma.ext_iff.mp h).2
      generalize hk : stopIdx hT π w B z = kz at h1 h2
      subst h1
      exact eq_of_heq h2
    · intro hpre
      set k := stopIdx hT π w B y
      have hcum : ∀ t : ℕ, t ≤ k.1 + 1 → cumW π w z t = cumW π w y t :=
        fun t ht => cumW_eq_of_prefix_eq π w (le_of_lt k.2) hpre ht
      have hstop : stopIdx hT π w B z = k := by
        apply Fin.ext
        apply le_antisymm
        · by_cases hlt : k.1 + 1 < T
          · have hge := cumW_stopIdx_ge_of_lt_last hT π w B y hlt
            rw [← hcum (k.1 + 1) le_rfl] at hge
            exact stopIdx_le_of_ge hT π w B z hge
          · have hkT : k.1 = T - 1 := by have := k.2; omega
            have hzT := (stopIdx hT π w B z).2
            omega
        · by_contra hlt
          push_neg at hlt
          have h1 : (stopIdx hT π w B z).1 + 1 < T := by
            have := k.2; omega
          have hge := cumW_stopIdx_ge_of_lt_last hT π w B z h1
          rw [hcum _ (by omega)] at hge
          have hltB := cumW_lt_of_lt_stopIdx hT π w B y hlt
          linarith
      dsimp only [Φ, stopPrefix]
      refine Sigma.ext hstop ?_
      have hcast : ∀ (k₁ k₂ : Fin T) (hk : k₁ = k₂)
          (hEq : prefixBits z k₂.1 (le_of_lt k₂.2) = prefixBits y k₂.1 (le_of_lt k₂.2)),
          HEq (prefixBits z k₁.1 (le_of_lt k₁.2)) (prefixBits y k₂.1 (le_of_lt k₂.2)) := by
        rintro k₁ k₂ rfl hEq
        exact heq_of_eq hEq
      exact hcast (stopIdx hT π w B z) k hstop hpre
  -- Pushforward PMFs on subtype {u // u ∈ U}
  let push : Vec d → { u : PrefixCode T // u ∈ U } → ℝ :=
    fun θ u => ∑ z : Fin T → Bool, if Φ z = u.1 then radProb π θ z else 0
  let P₁ := push θ₁
  let P₀ := push θ₀
  have hsum_u0 : ∀ (z : Fin T → Bool) (c : ℝ),
      (∑ u : { u : PrefixCode T // u ∈ U }, if Φ z = u.1 then c else 0) = c := by
    intro z c
    let u0 : { u : PrefixCode T // u ∈ U } := ⟨Φ z, Finset.mem_image_of_mem Φ (Finset.mem_univ z)⟩
    have ht : ∀ u : { u : PrefixCode T // u ∈ U },
        (if Φ z = u.1 then c else 0) = if u = u0 then c else 0 := fun u => by
      by_cases h : u = u0
      · subst h; simp [u0]
      · rw [if_neg (fun heq => h (Subtype.ext heq.symm)), if_neg h]
    simp_rw [ht]
    rw [Finset.sum_ite_eq' Finset.univ u0, if_pos (Finset.mem_univ u0)]
  -- Property 2: Exact pushforward formula
  have hP_eq : ∀ (θ : Vec d) (u : { u : PrefixCode T // u ∈ U }),
      push θ u = radProbPrefix π θ u.1.1.1 (le_of_lt u.1.1.2) u.1.2 := by
    intro θ u
    dsimp only [push]
    have hcongr : ∀ z : Fin T → Bool,
        (if Φ z = u.1 then radProb π θ z else 0) =
        (if prefixBits z u.1.1.1 (le_of_lt u.1.1.2) = u.1.2 then radProb π θ z else 0) := fun z => by
      by_cases hz : Φ z = u.1
      · rw [if_pos hz, if_pos ((hcyl u.1 u.2 z).mp hz)]
      · rw [if_neg hz, if_neg (fun h => hz ((hcyl u.1 u.2 z).mpr h))]
    simp_rw [hcongr]
    exact sum_radProb_cylinder π θ (T - u.1.1.1) u.1.1.1 (by omega) u.1.2
  have hP₁_pos : ∀ u, 0 < P₁ u := fun u => by dsimp only [P₁]; rw [hP_eq θ₁ u]; exact radProbPrefix_pos π hθ₁ _ _ _
  have hP₀_pos : ∀ u, 0 < P₀ u := fun u => by dsimp only [P₀]; rw [hP_eq θ₀ u]; exact radProbPrefix_pos π hθ₀ _ _ _
  have hP_sum : ∀ θ : Vec d, ∑ u : { u : PrefixCode T // u ∈ U }, push θ u = 1 := fun θ => by
    dsimp only [push]
    rw [Finset.sum_comm]
    simp_rw [hsum_u0]
    exact sum_radProb_eq_one π θ
  -- Property 3: A is measurable with respect to Φ
  have hA_meas : ∀ y z : Fin T → Bool, Φ z = Φ y → (z ∈ A ↔ y ∈ A) := by
    intro y z hΦ
    have hpre := (hcyl (Φ y) (Finset.mem_image_of_mem Φ (Finset.mem_univ y)) z).mp hΦ
    have hstop : stopIdx hT π w B z = stopIdx hT π w B y := congrArg Sigma.fst hΦ
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cumW_T_ge_iff_stopIdx hT π hw B z, cumW_T_ge_iff_stopIdx hT π hw B y, hstop,
        cumW_eq_of_prefix_eq π w (le_of_lt (stopIdx hT π w B y).2) hpre le_rfl]
  let Atilde : Finset { u : PrefixCode T // u ∈ U } :=
    Finset.univ.filter (fun u => ∃ y ∈ A, Φ y = u.1)
  have hAtilde_iff : ∀ z : Fin T → Bool,
      z ∈ A ↔ (⟨Φ z, Finset.mem_image_of_mem Φ (Finset.mem_univ z)⟩ :
        { u : PrefixCode T // u ∈ U }) ∈ Atilde := fun z => by
    simp only [Atilde, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨y, hy, hΦ⟩ => (hA_meas y z hΦ.symm).mpr hy⟩
  have hPushA : ∀ θ : Vec d, ∑ y ∈ A, radProb π θ y = ∑ u ∈ Atilde, push θ u := by
    intro θ
    dsimp only [push]
    rw [Finset.sum_comm]
    have hinner : ∀ z : Fin T → Bool,
        (∑ u ∈ Atilde, if Φ z = u.1 then radProb π θ z else 0) =
          if z ∈ A then radProb π θ z else 0 := by
      intro z
      let u0 : { u : PrefixCode T // u ∈ U } := ⟨Φ z, Finset.mem_image_of_mem Φ (Finset.mem_univ z)⟩
      have ht : ∀ u ∈ Atilde,
          (if Φ z = u.1 then radProb π θ z else 0) = if u = u0 then radProb π θ z else 0 := fun u _ => by
        by_cases h : u = u0
        · subst h; simp [u0]
        · rw [if_neg (fun heq => h (Subtype.ext heq.symm)), if_neg h]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' Atilde u0]
      by_cases hz : z ∈ A
      · rw [if_pos ((hAtilde_iff z).mp hz), if_pos hz]
      · rw [if_neg (fun hu => hz ((hAtilde_iff z).mpr hu)), if_neg hz]
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hdp : binKL (∑ y ∈ A, radProb π θ₁ y) (∑ y ∈ A, radProb π θ₀ y) ≤ klDiv P₁ P₀ := by
    rw [hPushA θ₁, hPushA θ₀]
    exact lemma2b_data_processing hP₁_pos hP₀_pos (hP_sum θ₁) (hP_sum θ₀) Atilde
  -- Property 4: Chain-rule bound on klDiv P₁ P₀
  let logR : (Fin T → Bool) → Fin T → ℝ := fun y s =>
    Real.log (radStep (y s) (dot (trajAct π y s).1 θ₁) / radStep (y s) (dot (trajAct π y s).1 θ₀))
  have hKL_bound : klDiv P₁ P₀ ≤ (4 / 3 : ℝ) * Δ ^ 2 * B := by
    unfold klDiv
    have hlog_u : ∀ u : { u : PrefixCode T // u ∈ U },
        klTerm (P₁ u) (P₀ u) =
          ∑ y : Fin T → Bool,
            if Φ y = u.1 then
              radProb π θ₁ y * ∑ s : Fin T, if s.1 < (stopIdx hT π w B y).1 then logR y s else 0
            else 0 := by
      intro u
      rw [klTerm_of_pos (hP₁_pos u)]
      have hlog_ratio : Real.log (P₁ u / P₀ u) =
          ∑ t : Fin u.1.1.1,
            Real.log (radStep (u.1.2 t)
              (dot (π.act ⟨t.1, lt_trans t.2 u.1.1.2⟩ (fun s : Fin t.1 => u.1.2 ⟨s.1, lt_trans s.2 t.2⟩)).1 θ₁) /
              radStep (u.1.2 t)
              (dot (π.act ⟨t.1, lt_trans t.2 u.1.1.2⟩ (fun s : Fin t.1 => u.1.2 ⟨s.1, lt_trans s.2 t.2⟩)).1 θ₀)) := by
        dsimp only [P₁, P₀]
        rw [hP_eq θ₁ u, hP_eq θ₀ u]
        unfold radProbPrefix
        rw [← Finset.prod_div_distrib, Real.log_prod]
        intro t _
        exact (div_pos (radStep_pos (hθ₁ _ (π.act _ _).2) (u.1.2 t))
                       (radStep_pos (hθ₀ _ (π.act _ _).2) (u.1.2 t))).ne'
      rw [hlog_ratio]
      dsimp only [P₁, push]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : Φ y = u.1
      · rw [if_pos hy, if_pos hy]
        congr 1
        let k := stopIdx hT π w B y
        have hsum_eq : (∑ s : Fin T, if s.1 < k.1 then logR y s else 0) =
            ∑ t : Fin k.1, logR y ⟨t.1, lt_trans t.2 k.2⟩ := by
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_nbij (fun t : Fin k.1 => (⟨t.1, lt_trans t.2 k.2⟩ : Fin T))
            (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun s hs => ⟨⟨s.1, (Finset.mem_filter.mp hs).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hsum_eq]
        generalize hu1 : u.1 = v at hy ⊢
        subst hy
        rfl
      · simp [hy]
    simp_rw [hlog_u]
    rw [Finset.sum_comm]
    simp_rw [hsum_u0, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hround : ∀ s : Fin T,
        (∑ y : Fin T → Bool, radProb π θ₁ y * if s.1 < (stopIdx hT π w B y).1 then logR y s else 0) =
        ∑ y : Fin T → Bool, radProb π θ₁ y *
          if s.1 < (stopIdx hT π w B y).1 then
            radKL (dot (trajAct π y s).1 θ₁) (dot (trajAct π y s).1 θ₀)
          else 0 := by
      intro s
      by_cases hs : s.1 + 1 < T
      · let cumPrefix : (Fin s.1 → Bool) → ℝ := fun u =>
          ∑ j : Fin (s.1 + 1), w (π.act ⟨j.1, by omega⟩ (fun i : Fin j.1 => u ⟨i.1, by omega⟩))
        have hcumEq : ∀ y : Fin T → Bool,
            cumW π w y (s.1 + 1) = cumPrefix (prefixBits y s.1 (le_of_lt s.2)) := fun y => by
          unfold cumW
          rw [← Finset.sum_filter]
          dsimp only [cumPrefix]
          symm
          refine Finset.sum_nbij (fun j : Fin (s.1 + 1) => (⟨j.1, by omega⟩ : Fin T))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        let g : (Fin s.1 → Bool) → Bool → ℝ := fun u b =>
          if cumPrefix u < B then
            Real.log (radStep b (dot (π.act s u).1 θ₁) / radStep b (dot (π.act s u).1 θ₀))
          else 0
        have hL : ∀ y : Fin T → Bool,
            (if s.1 < (stopIdx hT π w B y).1 then logR y s else 0) =
              g (prefixBits y s.1 (le_of_lt s.2)) (y s) := fun y => by
          simp only [lt_stopIdx_iff hT π hw B y hs, hcumEq y, g, logR, trajAct]
        simp_rw [hL]
        rw [sum_radProb_mul_step_fn π θ₁ s g]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        simp only [lt_stopIdx_iff hT π hw B y hs, hcumEq y, g, trajAct]
        by_cases hc : cumPrefix (prefixBits y s.1 (le_of_lt s.2)) < B
        · simp only [hc, ↓reduceIte]
          exact (radKL_eq_sum_bool (hθ₁ _ (π.act s _).2)).symm
        · simp [hc]
      · have hfalse : ∀ y : Fin T → Bool, ¬ (s.1 < (stopIdx hT π w B y).1) := fun y => by
          have := (stopIdx hT π w B y).2; omega
        simp [hfalse]
    simp_rw [hround]
    have hstep_le : ∑ s : Fin T, ∑ y : Fin T → Bool,
        radProb π θ₁ y *
          (if s.1 < (stopIdx hT π w B y).1 then
            radKL (dot (trajAct π y s).1 θ₁) (dot (trajAct π y s).1 θ₀) else 0) ≤
        ∑ s : Fin T, ∑ y : Fin T → Bool,
          radProb π θ₁ y *
            (if s.1 < (stopIdx hT π w B y).1 then (4 / 3 : ℝ) * Δ ^ 2 * w (trajAct π y s) else 0) := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (radProb_pos π hθ₁ y).le
      split_ifs
      · have hrad := lemma4_radKL_le_four_thirds_sq (hθ₁ _ (trajAct π y s).2) (hθ₀ _ (trajAct π y s).2)
        rw [← dot_sub_right] at hrad
        linarith [hdiff (trajAct π y s)]
      · exact le_rfl
    refine le_trans hstep_le ?_
    rw [Finset.sum_comm]
    have hre : ∀ y : Fin T → Bool,
        (∑ s : Fin T, radProb π θ₁ y *
          (if s.1 < (stopIdx hT π w B y).1 then (4 / 3 : ℝ) * Δ ^ 2 * w (trajAct π y s) else 0)) =
        (4 / 3 : ℝ) * Δ ^ 2 * (radProb π θ₁ y * cumW π w y (stopIdx hT π w B y).1) := fun y => by
      unfold cumW
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    simp_rw [hre]
    rw [← Finset.mul_sum]
    have hE_le : ∑ y : Fin T → Bool, radProb π θ₁ y * cumW π w y (stopIdx hT π w B y).1 ≤ B := by
      calc ∑ y : Fin T → Bool, radProb π θ₁ y * cumW π w y (stopIdx hT π w B y).1
          ≤ ∑ y : Fin T → Bool, radProb π θ₁ y * B :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (cumW_stopIdx_lt hT π w hB y).le (radProb_pos π hθ₁ y).le
        _ = (∑ y : Fin T → Bool, radProb π θ₁ y) * B := (Finset.sum_mul _ _ _).symm
        _ = B := by rw [sum_radProb_eq_one, one_mul]
    nlinarith [show (0 : ℝ) ≤ (4 / 3 : ℝ) * Δ ^ 2 by positivity]
  exact le_trans hdp hKL_bound

end

end FrontierRL.StructuredArms330

-- Stage3_SimplexAndCode
namespace FrontierRL.StructuredArms330

open Finset
open scoped BigOperators

noncomputable section

-- Section 1: Simplex Action Set X_simp(d, K) and Theorem A

def basisVec (d : ℕ) (i : Fin d) : Vec d :=
  Pi.single i (1 : ℝ)

def simplexPadVec (d K : ℕ) (hd : 2 ≤ d) (j : Fin (K - d)) : Vec d :=
  let α : ℝ := ((j.1 + 1 : ℕ) : ℝ) / ((K - d + 1 : ℕ) : ℝ)
  (1 - α) • basisVec d ⟨0, by omega⟩ + α • basisVec d ⟨1, by omega⟩

lemma simplexPadVec_apply_one (d K : ℕ) (hd : 2 ≤ d) (j : Fin (K - d)) :
    simplexPadVec d K hd j ⟨1, by omega⟩ =
      ((j.1 + 1 : ℕ) : ℝ) / ((K - d + 1 : ℕ) : ℝ) := by
  unfold simplexPadVec basisVec
  simp

lemma simplexPadVec_apply_zero (d K : ℕ) (hd : 2 ≤ d) (j : Fin (K - d)) :
    simplexPadVec d K hd j ⟨0, by omega⟩ =
      1 - ((j.1 + 1 : ℕ) : ℝ) / ((K - d + 1 : ℕ) : ℝ) := by
  unfold simplexPadVec basisVec
  simp

lemma simplexPadVec_apply_other (d K : ℕ) (hd : 2 ≤ d) (j : Fin (K - d))
    (i : Fin d) (hi0 : i.1 ≠ 0) (hi1 : i.1 ≠ 1) :
    simplexPadVec d K hd j i = 0 := by
  unfold simplexPadVec basisVec
  have h0 : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
  have h1 : i ≠ ⟨1, by omega⟩ := fun h => hi1 (congrArg Fin.val h)
  simp [Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]

def simplexActionSet (d K : ℕ) (hd : 2 ≤ d) (hK : d ≤ K) : ActionSet d K where
  arms := Finset.univ.image (basisVec d) ∪ Finset.univ.image (simplexPadVec d K hd)
  card_eq := by
    have hdisj : Disjoint (Finset.univ.image (basisVec d)) (Finset.univ.image (simplexPadVec d K hd)) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv2
        have hcoord := congrFun hj ⟨1, by omega⟩; rw [simplexPadVec_apply_one] at hcoord
        have hlt1 : ((j.1 + 1 : ℕ) : ℝ) / ((K - d + 1 : ℕ) : ℝ) < 1 :=
          (div_lt_one (by positivity : (0 : ℝ) < ((K - d + 1 : ℕ) : ℝ))).mpr (by exact_mod_cast (show j.1 + 1 < K - d + 1 by omega))
        have hgt0 : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) / ((K - d + 1 : ℕ) : ℝ) := by positivity
        unfold basisVec at hcoord
        by_cases hi : (⟨1, by omega⟩ : Fin d) = i
        · rw [hi, Pi.single_eq_same] at hcoord; linarith
        · rw [Pi.single_eq_of_ne hi] at hcoord; linarith
    have hinj1 : Function.Injective (basisVec d) := fun i₁ i₂ h => by
      by_contra hne; have := congrFun h i₁; unfold basisVec at this
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this; norm_num at this
    have hinj2 : Function.Injective (simplexPadVec d K hd) := fun j₁ j₂ h => by
      have hc := congrFun h ⟨1, by omega⟩; rw [simplexPadVec_apply_one, simplexPadVec_apply_one] at hc
      have hnum : ((j₁.1 + 1 : ℕ) : ℝ) = ((j₂.1 + 1 : ℕ) : ℝ) := (div_left_inj' (by positivity : ((K - d + 1 : ℕ) : ℝ) ≠ 0)).mp hc
      have : j₁.1 + 1 = j₂.1 + 1 := by exact_mod_cast hnum
      exact Fin.ext (by omega)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
  span_eq_top := span_eq_top_of_scaled_basis (c := (1 : ℝ)) one_ne_zero fun i => by
    rw [one_smul]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

lemma simplexActionSet_basis_mem (d K : ℕ) (hd : 2 ≤ d) (hK : d ≤ K) (i : Fin d) :
    basisVec d i ∈ (simplexActionSet d K hd hK).arms :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma simplexActionSet_coords {d K : ℕ} (hd : 2 ≤ d) (hK : d ≤ K) {x : Vec d} (hx : x ∈ (simplexActionSet d K hd hK).arms) :
    (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin d, x i = 1 := by
  rcases Finset.mem_union.mp hx with h1 | h2
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
    refine ⟨fun i => by unfold basisVec; by_cases hik : i = k <;> simp [hik, Pi.single_apply], ?_⟩
    unfold basisVec; rw [Finset.sum_eq_single k (fun i _ hik => by simp [Pi.single_eq_of_ne hik]) (fun hk => False.elim (hk (Finset.mem_univ k)))]; simp
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
    set α : ℝ := ((j.1 + 1 : ℕ) : ℝ) / ((K - d + 1 : ℕ) : ℝ)
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < ((K - d + 1 : ℕ) : ℝ))).mpr (by exact_mod_cast (show j.1 + 1 ≤ K - d + 1 by omega))
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; rw [simplexPadVec_apply_zero]; exact ⟨by linarith, by linarith⟩
      · by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1; rw [simplexPadVec_apply_one]; exact ⟨hα0, hα1⟩
        · rw [simplexPadVec_apply_other d K hd j i (fun h => hi0 (Fin.ext h)) (fun h => hi1 (Fin.ext h))]; exact ⟨le_rfl, by norm_num⟩
    · have hsplit : ∀ i : Fin d, simplexPadVec d K hd j i = (if i = ⟨0, by omega⟩ then 1 - α else 0) + (if i = ⟨1, by omega⟩ then α else 0) := fun i => by
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0; simp [show (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ by intro h; simp at h, simplexPadVec_apply_zero, α]
        · by_cases hi1 : i = ⟨1, by omega⟩
          · subst hi1; simp [hi0, simplexPadVec_apply_one, α]
          · simp [hi0, hi1, simplexPadVec_apply_other d K hd j i (fun h => hi0 (Fin.ext h)) (fun h => hi1 (Fin.ext h))]
      simp_rw [hsplit]; rw [Finset.sum_add_distrib]; simp

private lemma simplex_det_bayes_lower_bound {d K T : ℕ} (hd : 2 ≤ d)
    (hT : d ^ 2 ≤ T) {X : ActionSet d K}
    (hbasis : ∀ i : Fin d, basisVec d i ∈ X.arms)
    (hcoords : ∀ x ∈ X.arms, (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin d, x i = 1)
    (π : DetPolicy X T) :
    let Δ : ℝ := (1 / 4 : ℝ) * Real.sqrt (3 * (d : ℝ) / (2 * (T : ℝ)))
    (Real.sqrt 6 / 32 : ℝ) * Real.sqrt ((d : ℝ) * (T : ℝ)) ≤
      ∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) *
        detLossDiff π (-(Δ • basisVec d i)) ⟨basisVec d i, hbasis i⟩ := by
  dsimp only
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (show 1 ≤ T by nlinarith)
  have hTd : 2 * (d : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 * d ≤ T by nlinarith)
  let Δ : ℝ := (1 / 4 : ℝ) * Real.sqrt (3 * (d : ℝ) / (2 * (T : ℝ)))
  have hΔ_sq : Δ ^ 2 = 3 * (d : ℝ) / (32 * (T : ℝ)) := by dsimp only [Δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔ_le_half : Δ ≤ 1 / 2 := by
    have hsq : Δ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [hΔ_sq, div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (T : ℝ))]; nlinarith
    nlinarith [sq_nonneg (Δ - 1 / 2)]
  let θ : Fin d → Vec d := fun i => -(Δ • basisVec d i)
  let xStar : Fin d → X.Arm := fun i => ⟨basisVec d i, hbasis i⟩
  have hθ0 : ∀ x ∈ X.arms, |dot x (0 : Vec d)| ≤ 1 / 2 := fun _ _ => by simp [dot_zero_right]
  have hθ_bd : ∀ i : Fin d, ∀ x ∈ X.arms, |dot x (θ i)| ≤ 1 / 2 := fun i x hx => by
    have hc := (hcoords x hx).1 i
    have hd' : dot x (θ i) = -Δ * x i := by dsimp only [θ, basisVec]; rw [dot_neg_right, dot_smul_right, dot_single_right]; ring
    rw [hd', abs_mul, abs_neg, abs_of_nonneg hΔ_pos.le, abs_of_nonneg hc.1]; nlinarith [hc.2, hΔ_le_half]
  let W : Fin d → (Fin T → Bool) → ℝ := fun i y => ∑ t : Fin T, (trajAct π y t).1 i
  have hW_mem : ∀ i y, 0 ≤ W i y ∧ W i y ≤ (T : ℝ) := fun i y =>
    ⟨Finset.sum_nonneg fun t _ => ((hcoords _ (trajAct π y t).2).1 i).1,
     (Finset.sum_le_sum fun t _ => ((hcoords _ (trajAct π y t).2).1 i).2).trans (by simp)⟩
  have hW_sum : ∀ y, ∑ i : Fin d, W i y = (T : ℝ) := fun y => by
    dsimp only [W]; rw [Finset.sum_comm]; simp [fun t => (hcoords _ (trajAct π y t).2).2]
  have hE0_sum : ∑ i : Fin d, detExp π 0 (W i) = (T : ℝ) := by
    unfold detExp; rw [← Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hW_sum]; rw [← Finset.sum_mul, sum_radProb_eq_one, one_mul]
  have hE0_nonneg : ∀ i, 0 ≤ detExp π 0 (W i) := fun i =>
    Finset.sum_nonneg fun y _ => mul_nonneg (radProb_pos π hθ0 y).le (hW_mem i y).1
  have hKL_i : ∀ i : Fin d, klDiv (radProb π 0) (radProb π (θ i)) ≤ (4 / 3 : ℝ) * Δ ^ 2 * detExp π 0 (W i) := fun i => by
    refine (klDiv_radProb_le π hθ0 (hθ_bd i)).trans ?_
    have hsum : ∑ s : Fin T, detExp π 0 (fun y => (dot (trajAct π y s).1 (0 - θ i)) ^ 2) ≤ Δ ^ 2 * detExp π 0 (W i) := by
      unfold detExp; rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      dsimp only [W]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hd' : dot (trajAct π y s).1 (0 - θ i) = Δ * (trajAct π y s).1 i := by
        dsimp only [θ, basisVec]; rw [zero_sub, neg_neg, dot_smul_right, dot_single_right]; ring
      rw [hd', mul_pow]
      have hc := (hcoords _ (trajAct π y s).2).1 i
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith : ((trajAct π y s).1 i) ^ 2 ≤ (trajAct π y s).1 i) (sq_nonneg Δ)) (radProb_pos π hθ0 y).le
      linarith
    linarith
  have hPin_i : ∀ i : Fin d, detExp π (θ i) (W i) - detExp π 0 (W i) ≤
      (T : ℝ) * Real.sqrt ((2 / 3 : ℝ) * Δ ^ 2 * detExp π 0 (W i)) := fun i => by
    have hpin := lemma3c_pinsker_bound (fun y => radProb_pos π hθ0 y) (fun y => radProb_pos π (hθ_bd i) y)
      (sum_radProb_eq_one π 0) (sum_radProb_eq_one π (θ i)) (fun y => W i y / (T : ℝ))
      (fun y => ⟨div_nonneg (hW_mem i y).1 hT_pos.le, (div_le_one hT_pos).mpr (hW_mem i y).2⟩)
    rw [show ∑ y, radProb π 0 y * (W i y / (T : ℝ)) - ∑ y, radProb π (θ i) y * (W i y / (T : ℝ)) =
        (detExp π 0 (W i) - detExp π (θ i) (W i)) / (T : ℝ) by
      unfold detExp; simp_rw [mul_div_assoc', ← Finset.sum_div, sub_div]] at hpin
    have habs : (detExp π (θ i) (W i) - detExp π 0 (W i)) / (T : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) * klDiv (radProb π 0) (radProb π (θ i))) := by
      linarith [(abs_le.mp hpin).1, show (detExp π (θ i) (W i) - detExp π 0 (W i)) / (T : ℝ) = -((detExp π 0 (W i) - detExp π (θ i) (W i)) / (T : ℝ)) by ring]
    rw [div_le_iff₀ hT_pos, mul_comm] at habs
    exact habs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hKL_i i])) hT_pos.le)
  have hAvgW : (∑ i : Fin d, detExp π (θ i) (W i)) / (d : ℝ) ≤ (3 / 4 : ℝ) * (T : ℝ) := by
    have hsum_le : ∑ i : Fin d, detExp π (θ i) (W i) ≤
        (T : ℝ) + (T : ℝ) * Real.sqrt ((2 / 3 : ℝ) * Δ ^ 2) * ∑ i : Fin d, Real.sqrt (detExp π 0 (W i)) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hPin_i i
      rw [Finset.sum_sub_distrib, hE0_sum] at h1
      have h2 : ∑ i : Fin d, (T : ℝ) * Real.sqrt ((2 / 3 : ℝ) * Δ ^ 2 * detExp π 0 (W i)) =
          (T : ℝ) * Real.sqrt ((2 / 3 : ℝ) * Δ ^ 2) * ∑ i : Fin d, Real.sqrt (detExp π 0 (W i)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_mul (by positivity), mul_assoc]
      linarith
    have hCS : ∑ i : Fin d, Real.sqrt (detExp π 0 (W i)) ≤ Real.sqrt ((d : ℝ) * (T : ℝ)) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ)) (fun i => Real.sqrt (detExp π 0 (W i)))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsq
      rw [show ∑ i : Fin d, (Real.sqrt (detExp π 0 (W i))) ^ 2 = (T : ℝ) by
        simp_rw [fun i => Real.sq_sqrt (hE0_nonneg i)]; exact hE0_sum] at hsq
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hprod : Real.sqrt ((2 / 3 : ℝ) * Δ ^ 2) * Real.sqrt ((d : ℝ) * (T : ℝ)) = (d : ℝ) / 4 := by
      rw [← Real.sqrt_mul (by positivity), hΔ_sq,
          show (2 / 3 : ℝ) * (3 * (d : ℝ) / (32 * (T : ℝ))) * ((d : ℝ) * (T : ℝ)) = ((d : ℝ) / 4) ^ 2 by field_simp [hT_pos.ne']; ring,
          Real.sqrt_sq (by positivity)]
    have hstep1 : ∑ i : Fin d, detExp π (θ i) (W i) ≤ (T : ℝ) + (T : ℝ) * ((d : ℝ) / 4) := by
      have hmul := mul_le_mul_of_nonneg_left hCS (by positivity : 0 ≤ (T : ℝ) * Real.sqrt ((2 / 3 : ℝ) * Δ ^ 2))
      rw [mul_assoc (T : ℝ) _ (Real.sqrt ((d : ℝ) * (T : ℝ))), hprod] at hmul; linarith
    rw [div_le_iff₀ hd_pos]; nlinarith [show (2 : ℝ) ≤ d by exact_mod_cast hd, hT_pos]
  have hloss : ∀ i : Fin d, detLossDiff π (θ i) (xStar i) = Δ * ((T : ℝ) - detExp π (θ i) (W i)) := fun i => by
    unfold detLossDiff detExp
    have hterm : ∀ y, ∑ t : Fin T, dot ((trajAct π y t).1 - (xStar i).1) (θ i) = Δ * ((T : ℝ) - W i y) := fun y => by
      have ht : ∀ t : Fin T, dot ((trajAct π y t).1 - (xStar i).1) (θ i) = Δ * (1 - (trajAct π y t).1 i) := fun t => by
        dsimp only [θ, xStar, basisVec]
        rw [dot_sub_left, dot_neg_right, dot_neg_right, dot_smul_right, dot_smul_right, dot_single_right, dot_single_right, Pi.single_eq_same]; ring
      simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp_rw [hterm]
    rw [show ∑ y, radProb π (θ i) y * (Δ * ((T : ℝ) - W i y)) =
        Δ * ((∑ y, radProb π (θ i) y) * (T : ℝ) - ∑ y, radProb π (θ i) y * W i y) by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      sum_radProb_eq_one, one_mul]
  change (Real.sqrt 6 / 32 : ℝ) * Real.sqrt ((d : ℝ) * (T : ℝ)) ≤ ∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) * detLossDiff π (θ i) (xStar i)
  simp_rw [hloss]
  rw [show ∑ i : Fin d, (1 : ℝ) / (d : ℝ) * (Δ * ((T : ℝ) - detExp π (θ i) (W i))) =
      Δ * ((T : ℝ) - (∑ i : Fin d, detExp π (θ i) (W i)) / (d : ℝ)) by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd_pos.ne']]
  have hfinal : (Real.sqrt 6 / 32 : ℝ) * Real.sqrt ((d : ℝ) * (T : ℝ)) = (1 / 4 : ℝ) * Δ * (T : ℝ) := by
    have hsq : ((Real.sqrt 6 / 32 : ℝ) * Real.sqrt ((d : ℝ) * (T : ℝ))) ^ 2 = ((1 / 4 : ℝ) * Δ * (T : ℝ)) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) * (T : ℝ)), hΔ_sq]; field_simp [hT_pos.ne']; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt 6 / 32 : ℝ) * Real.sqrt ((d : ℝ) * (T : ℝ))),
        ← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * Δ * (T : ℝ)), hsq]
  rw [hfinal]
  linarith [mul_le_mul_of_nonneg_left (by linarith [hAvgW] : (1 / 4 : ℝ) * (T : ℝ) ≤ (T : ℝ) - (∑ i : Fin d, detExp π (θ i) (W i)) / (d : ℝ)) hΔ_pos.le]

theorem theoremA_simplex_lower_bound.{u} {d K T : ℕ} (hd : 2 ≤ d) (hK : d ≤ K) (hT : d ^ 2 ≤ T) :
    (Real.sqrt 6 / 32 : ℝ) * Real.sqrt ((d : ℝ) * (T : ℝ)) ≤
      minimaxRegret.{u} (by omega : 1 ≤ K) (simplexActionSet d K hd hK) T := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (show 1 ≤ T by nlinarith)
  have hTd : 2 * (d : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 * d ≤ T by nlinarith)
  let Δ : ℝ := (1 / 4 : ℝ) * Real.sqrt (3 * (d : ℝ) / (2 * (T : ℝ)))
  have hΔ_sq : Δ ^ 2 = 3 * (d : ℝ) / (32 * (T : ℝ)) := by dsimp only [Δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔ_le_half : Δ ≤ 1 / 2 := by
    have hsq : Δ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [hΔ_sq, div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (T : ℝ))]; nlinarith
    nlinarith [sq_nonneg (Δ - 1 / 2)]
  refine lemma1_minimax_reduction.{u} (by omega : 1 ≤ K) (fun _ : Fin d => (1 : ℝ) / (d : ℝ)) (fun _ => by positivity)
    (by simp [mul_inv_cancel₀ hd_pos.ne']) (fun i => -(Δ • basisVec d i))
    (fun i x hx => by
      have hc := (simplexActionSet_coords hd hK hx).1 i
      have hd' : dot x (-(Δ • basisVec d i)) = -Δ * x i := by unfold basisVec; rw [dot_neg_right, dot_smul_right, dot_single_right]; ring
      rw [hd', abs_mul, abs_neg, abs_of_nonneg hΔ_pos.le, abs_of_nonneg hc.1]; nlinarith [hc.2, hΔ_le_half])
    (fun i => ⟨basisVec d i, simplexActionSet_basis_mem d K hd hK i⟩)
    ((Real.sqrt 6 / 32 : ℝ) * Real.sqrt ((d : ℝ) * (T : ℝ)))
    (fun π => simplex_det_bayes_lower_bound hd hT (simplexActionSet_basis_mem d K hd hK) (fun _ hx => simplexActionSet_coords hd hK hx) π)

lemma card_quad_roots_le_two {F : Type*} [CommRing F] [NoZeroDivisors F] [Fintype F] [DecidableEq F]
    {c₀ c₁ c₂ : F} (hne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) :
    (Finset.univ.filter (fun a : F => c₀ + c₁ * a + c₂ * a ^ 2 = 0)).card ≤ 2 := by
  by_contra hgt; push_neg at hgt
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  have hr₁ := (Finset.mem_filter.mp ha₁).2; have hr₂ := (Finset.mem_filter.mp ha₂).2; have hr₃ := (Finset.mem_filter.mp ha₃).2
  have heq12 : c₁ + c₂ * (a₂ + a₁) = 0 := (mul_eq_zero.mp (by linear_combination hr₂ - hr₁ : (a₂ - a₁) * _ = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm h12))
  have heq13 : c₁ + c₂ * (a₃ + a₁) = 0 := (mul_eq_zero.mp (by linear_combination hr₃ - hr₁ : (a₃ - a₁) * _ = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm h13))
  have hc2 : c₂ = 0 := (mul_eq_zero.mp (by linear_combination heq13 - heq12 : c₂ * (a₃ - a₂) = 0)).resolve_right (sub_ne_zero.mpr (Ne.symm h23))
  have hc1 : c₁ = 0 := by linear_combination heq12 - (a₂ + a₁) * hc2
  have hc0 : c₀ = 0 := by linear_combination hr₁ - a₁ * hc1 - a₁ ^ 2 * hc2
  rcases hne with h | h | h <;> exact h (by assumption)

def finZModEquiv (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun a := (a.1 : ZMod p)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv a := Fin.ext (ZMod.val_natCast_of_lt a.2)
  right_inv z := ZMod.natCast_zmod_val z

def quadCodeVec (p : ℕ) (c : ZMod p × ZMod p × ZMod p) : Vec (p * p) := fun idx =>
  let ab := finProdFinEquiv.symm idx
  if (ab.2.1 : ZMod p) = c.1 + c.2.1 * (ab.1.1 : ZMod p) + c.2.2 * (ab.1.1 : ZMod p) ^ 2 then 1 / Real.sqrt (p : ℝ) else 0

lemma quadCodeVec_dot_eq (p : ℕ) [NeZero p] (c c' : ZMod p × ZMod p × ZMod p) :
    dot (quadCodeVec p c) (quadCodeVec p c') =
      ((Finset.univ.filter (fun a : ZMod p => c.1 + c.2.1 * a + c.2.2 * a ^ 2 = c'.1 + c'.2.1 * a + c'.2.2 * a ^ 2)).card : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let e : Fin p ≃ ZMod p := finZModEquiv p
  unfold dot quadCodeVec; rw [← Equiv.sum_comp finProdFinEquiv]; simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin p,
      ∑ b : Fin p, (if e b = c.1 + c.2.1 * e a + c.2.2 * (e a) ^ 2 then 1 / Real.sqrt (p : ℝ) else 0) *
        (if e b = c'.1 + c'.2.1 * e a + c'.2.2 * (e a) ^ 2 then 1 / Real.sqrt (p : ℝ) else 0) =
      if c.1 + c.2.1 * e a + c.2.2 * (e a) ^ 2 = c'.1 + c'.2.1 * e a + c'.2.2 * (e a) ^ 2 then 1 / (p : ℝ) else 0 := fun a => by
    let fa : ZMod p := c.1 + c.2.1 * e a + c.2.2 * (e a) ^ 2
    let ga : ZMod p := c'.1 + c'.2.1 * e a + c'.2.2 * (e a) ^ 2
    change ∑ b : Fin p, (if e b = fa then 1 / Real.sqrt (p : ℝ) else 0) * (if e b = ga then 1 / Real.sqrt (p : ℝ) else 0) = if fa = ga then 1 / (p : ℝ) else 0
    have hrew : ∀ b : Fin p, (if e b = fa then 1 / Real.sqrt (p : ℝ) else 0) * (if e b = ga then 1 / Real.sqrt (p : ℝ) else 0) =
        if e b = fa then (if fa = ga then 1 / (p : ℝ) else 0) else 0 := fun b => by
      by_cases h1 : e b = fa
      · rw [if_pos h1, if_pos h1]
        by_cases h2 : fa = ga
        · rw [if_pos (h1.trans h2), if_pos h2, div_mul_div_comm, one_mul, Real.mul_self_sqrt hp_pos.le]
        · rw [if_neg (fun h => h2 (h1.symm.trans h)), if_neg h2, mul_zero]
      · simp [h1]
    simp_rw [hrew]; rw [Equiv.sum_comp e (fun z : ZMod p => if z = fa then (if fa = ga then 1 / (p : ℝ) else 0) else 0), Finset.sum_ite_eq' Finset.univ fa, if_pos (Finset.mem_univ fa)]
  change ∑ a : Fin p, ∑ b : Fin p, (if e b = c.1 + c.2.1 * e a + c.2.2 * (e a) ^ 2 then 1 / Real.sqrt (p : ℝ) else 0) *
      (if e b = c'.1 + c'.2.1 * e a + c'.2.2 * (e a) ^ 2 then 1 / Real.sqrt (p : ℝ) else 0) = _
  simp_rw [hinner]
  rw [Equiv.sum_comp e (fun z : ZMod p => if c.1 + c.2.1 * z + c.2.2 * z ^ 2 = c'.1 + c'.2.1 * z + c'.2.2 * z ^ 2 then 1 / (p : ℝ) else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]

lemma quadCodeVec_dot_self {p : ℕ} (hp : 0 < p) (c : ZMod p × ZMod p × ZMod p) : dot (quadCodeVec p c) (quadCodeVec p c) = 1 := by
  haveI : NeZero p := ⟨hp.ne'⟩; rw [quadCodeVec_dot_eq p c c]; simp only [Finset.filter_true, Finset.card_univ, ZMod.card]
  exact div_self (by exact_mod_cast hp.ne')

lemma quadCodeVec_dot_nonneg {p : ℕ} (hp : 0 < p) (c c' : ZMod p × ZMod p × ZMod p) : 0 ≤ dot (quadCodeVec p c) (quadCodeVec p c') := by
  haveI : NeZero p := ⟨hp.ne'⟩; rw [quadCodeVec_dot_eq]; positivity

lemma zmod_noZeroDivisors {p : ℕ} (hp : Nat.Prime p) : NoZeroDivisors (ZMod p) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨fun {a b} hab => ?_⟩
  have hdvd : p ∣ a.val * b.val := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; simpa [ZMod.natCast_zmod_val] using hab)
  rcases hp.dvd_mul.mp hdvd with ha | hb
  · left; rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff _ _).mpr ha]
  · right; rw [← ZMod.natCast_zmod_val b, (ZMod.natCast_eq_zero_iff _ _).mpr hb]

lemma quadCodeVec_dot_le {p : ℕ} (hp : Nat.Prime p) {c c' : ZMod p × ZMod p × ZMod p} (hne : c ≠ c') :
    dot (quadCodeVec p c) (quadCodeVec p c') ≤ 2 / (p : ℝ) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩; haveI : NoZeroDivisors (ZMod p) := zmod_noZeroDivisors hp
  rw [quadCodeVec_dot_eq p c c']; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
  have hdiff : c.1 - c'.1 ≠ 0 ∨ c.2.1 - c'.2.1 ≠ 0 ∨ c.2.2 - c'.2.2 ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hne (Prod.ext (sub_eq_zero.mp hall.1) (Prod.ext (sub_eq_zero.mp hall.2.1) (sub_eq_zero.mp hall.2.2)))
  have hfilt : Finset.univ.filter (fun a : ZMod p => c.1 + c.2.1 * a + c.2.2 * a ^ 2 = c'.1 + c'.2.1 * a + c'.2.2 * a ^ 2) =
      Finset.univ.filter (fun a : ZMod p => (c.1 - c'.1) + (c.2.1 - c'.2.1) * a + (c.2.2 - c'.2.2) * a ^ 2 = 0) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (c.1 - c'.1) + (c.2.1 - c'.2.1) * a + (c.2.2 - c'.2.2) * a ^ 2 =
      (c.1 + c.2.1 * a + c.2.2 * a ^ 2) - (c'.1 + c'.2.1 * a + c'.2.2 * a ^ 2) by simp only [sub_mul]; abel, sub_eq_zero]
  rw [hfilt]; exact_mod_cast card_quad_roots_le_two hdiff

lemma quadCodeVec_injective {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) : Function.Injective (quadCodeVec p) := fun c c' h => by
  by_contra hne
  have h2 := quadCodeVec_dot_le hp hne; rw [h, quadCodeVec_dot_self hp.pos, le_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)] at h2
  linarith [show (5 : ℝ) ≤ p by exact_mod_cast hp5]

def quadCodeSet (p : ℕ) [NeZero p] : Finset (Vec (p * p)) :=
  Finset.univ.image (quadCodeVec p)

theorem lemma5_quadratic_code {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    (quadCodeSet p).card = p ^ 3 ∧
    (∀ v ∈ quadCodeSet p, dot v v = 1) ∧
    (∀ v ∈ quadCodeSet p, ∀ w ∈ quadCodeSet p, v ≠ w →
      0 ≤ dot v w ∧ dot v w ≤ 2 / (p : ℝ)) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold quadCodeSet
    rw [Finset.card_image_of_injective _ (quadCodeVec_injective hp hp5),
        Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  · intro v hv
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    exact quadCodeVec_dot_self hp.pos c
  · intro v hv w hw hne
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hw
    have hc : c ≠ c' := fun h => hne (congrArg (quadCodeVec p) h)
    exact ⟨quadCodeVec_dot_nonneg hp.pos c c', quadCodeVec_dot_le hp hc⟩

end

end FrontierRL.StructuredArms330

-- Stage4_ProductCodes
namespace FrontierRL.StructuredArms330

open Finset
open scoped BigOperators

noncomputable section

-- Section 1: Explicit Base-p Indexing of K₀ ≤ p^3 Code Vectors and Block Embedding

def codeIdx (p K₀ : ℕ) (i : Fin K₀) : ZMod p × ZMod p × ZMod p :=
  (((i.1 % p : ℕ) : ZMod p),
   (((i.1 / p) % p : ℕ) : ZMod p),
   ((i.1 / (p * p) : ℕ) : ZMod p))

lemma codeIdx_injective {p K₀ : ℕ} (hp : 0 < p) (hK₀ : K₀ ≤ p ^ 3) :
    Function.Injective (codeIdx p K₀) := by
  haveI : NeZero p := ⟨hp.ne'⟩
  intro i j h
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  have hval : ∀ {a b : ℕ}, a < p → b < p → ((a : ZMod p) = (b : ZMod p)) → a = b := fun ha hb heq => by
    have := congrArg ZMod.val heq; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  have hr1 : i.1 % p = j.1 % p := hval (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (congrArg Prod.fst h)
  have hr2 : (i.1 / p) % p = (j.1 / p) % p := hval (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (congrArg (fun x => x.2.1) h)
  have hlt : ∀ a : Fin K₀, a.1 / (p * p) < p := fun a =>
    (Nat.div_lt_iff_lt_mul hp2).mpr (by
      have : p ^ 3 = p * p * p := by ring
      have := a.2; nlinarith)
  have hr3 : i.1 / (p * p) = j.1 / (p * p) := hval (hlt i) (hlt j) (congrArg (fun x => x.2.2) h)
  have hrecon : ∀ n : ℕ, n = n % p + p * ((n / p) % p) + p * p * (n / (p * p)) := fun n => by
    have hA := Nat.mod_add_div n p
    have hB := Nat.mod_add_div (n / p) p
    rw [Nat.div_div_eq_div_mul n p p] at hB; nlinarith
  exact Fin.ext (by rw [hrecon i.1, hrecon j.1, hr1, hr2, hr3])

def codeVec (p K₀ : ℕ) (i : Fin K₀) : Vec (p * p) := quadCodeVec p (codeIdx p K₀ i)
lemma codeVec_dot_self {p K₀ : ℕ} (hp : 0 < p) (i : Fin K₀) : dot (codeVec p K₀ i) (codeVec p K₀ i) = 1 :=
  quadCodeVec_dot_self hp (codeIdx p K₀ i)
lemma codeVec_dot_nonneg {p K₀ : ℕ} (hp : 0 < p) (i j : Fin K₀) : 0 ≤ dot (codeVec p K₀ i) (codeVec p K₀ j) :=
  quadCodeVec_dot_nonneg hp (codeIdx p K₀ i) (codeIdx p K₀ j)
lemma codeVec_dot_le_of_ne {p K₀ : ℕ} (hp : Nat.Prime p) (hK₀ : K₀ ≤ p ^ 3) {i j : Fin K₀} (hne : i ≠ j) :
    dot (codeVec p K₀ i) (codeVec p K₀ j) ≤ 2 / (p : ℝ) :=
  quadCodeVec_dot_le hp (fun heq => hne (codeIdx_injective hp.pos hK₀ heq))
lemma codeVec_injective {p K₀ : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hK₀ : K₀ ≤ p ^ 3) :
    Function.Injective (codeVec p K₀) :=
  (quadCodeVec_injective hp hp5).comp (codeIdx_injective hp.pos hK₀)

private lemma blockIdx_lt {m p : ℕ} (r : Fin m) (j : Fin (p * p)) : r.1 * (p * p) + j.1 < m * (p * p) := by
  have h1 : (r.1 + 1) * (p * p) ≤ m * (p * p) := Nat.mul_le_mul_right (p * p) (Nat.succ_le_of_lt r.2)
  have h2 : (r.1 + 1) * (p * p) = r.1 * (p * p) + p * p := by ring
  omega

def blockProj (m p d : ℕ) (hmp : m * (p * p) ≤ d) (r : Fin m) (x : Vec d) : Vec (p * p) :=
  fun j => x ⟨r.1 * (p * p) + j.1, lt_of_lt_of_le (blockIdx_lt r j) hmp⟩

def embedBlocks (m p d : ℕ) (hp : 0 < p) (u : Fin m → Vec (p * p)) : Vec d :=
  fun idx =>
    if h : idx.1 < m * (p * p) then
      have hp2 : 0 < p * p := Nat.mul_pos hp hp
      u ⟨idx.1 / (p * p), (Nat.div_lt_iff_lt_mul hp2).mpr h⟩ ⟨idx.1 % (p * p), Nat.mod_lt _ hp2⟩
    else 0

lemma blockProj_embedBlocks (m p d : ℕ) (hp : 0 < p) (hmp : m * (p * p) ≤ d)
    (u : Fin m → Vec (p * p)) (r : Fin m) : blockProj m p d hmp r (embedBlocks m p d hp u) = u r := by
  funext j
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  dsimp only [blockProj, embedBlocks]; rw [dif_pos (blockIdx_lt r j)]
  have hr : (⟨(r.1 * (p * p) + j.1) / (p * p), (Nat.div_lt_iff_lt_mul hp2).mpr (blockIdx_lt r j)⟩ : Fin m) = r :=
    Fin.ext (by dsimp only; rw [mul_comm r.1 (p * p), Nat.mul_add_div hp2, Nat.div_eq_of_lt j.2, add_zero])
  have hj : (⟨(r.1 * (p * p) + j.1) % (p * p), Nat.mod_lt _ hp2⟩ : Fin (p * p)) = j :=
    Fin.ext (by dsimp only; rw [mul_comm r.1 (p * p), Nat.mul_add_mod, Nat.mod_eq_of_lt j.2])
  rw [hr, hj]

lemma dot_embedBlocks_right (m p d : ℕ) (hp : 0 < p) (hmp : m * (p * p) ≤ d)
    (x : Vec d) (u : Fin m → Vec (p * p)) :
    dot x (embedBlocks m p d hp u) = ∑ r : Fin m, dot (blockProj m p d hmp r x) (u r) := by
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  unfold dot
  have hfilt : ∑ i : Fin d, x i * embedBlocks m p d hp u i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < m * (p * p)), x i * embedBlocks m p d hp u i := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by unfold embedBlocks; split_ifs <;> ring
  rw [hfilt, ← Fintype.sum_prod_type']; symm
  refine Finset.sum_nbij (fun rj : Fin m × Fin (p * p) =>
      (⟨rj.1.1 * (p * p) + rj.2.1, lt_of_lt_of_le (blockIdx_lt rj.1 rj.2) hmp⟩ : Fin d))
    (fun rj _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockIdx_lt rj.1 rj.2⟩)
    (fun a _ b _ heq => by
      have hv : a.1.1 * (p * p) + a.2.1 = b.1.1 * (p * p) + b.2.1 := by simpa using congrArg Fin.val heq
      have h1 : a.1.1 = b.1.1 := by
        have ha : (a.1.1 * (p * p) + a.2.1) / (p * p) = a.1.1 := by rw [mul_comm a.1.1 (p * p), Nat.mul_add_div hp2, Nat.div_eq_of_lt a.2.2, add_zero]
        have hb : (b.1.1 * (p * p) + b.2.1) / (p * p) = b.1.1 := by rw [mul_comm b.1.1 (p * p), Nat.mul_add_div hp2, Nat.div_eq_of_lt b.2.2, add_zero]
        rw [← ha, hv, hb]
      exact Prod.ext (Fin.ext h1) (Fin.ext (by nlinarith)))
    (fun i hi => by
      have hilt := (Finset.mem_filter.mp hi).2
      refine ⟨(⟨i.1 / (p * p), (Nat.div_lt_iff_lt_mul hp2).mpr hilt⟩, ⟨i.1 % (p * p), Nat.mod_lt _ hp2⟩), Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only; linarith [Nat.div_add_mod i.1 (p * p), mul_comm (p * p) (i.1 / (p * p))])
    (fun rj _ => by
      dsimp only [blockProj, embedBlocks]; rw [dif_pos (blockIdx_lt rj.1 rj.2)]
      have hr : (⟨(rj.1.1 * (p * p) + rj.2.1) / (p * p), (Nat.div_lt_iff_lt_mul hp2).mpr (blockIdx_lt rj.1 rj.2)⟩ : Fin m) = rj.1 :=
        Fin.ext (by dsimp only; rw [mul_comm rj.1.1 (p * p), Nat.mul_add_div hp2, Nat.div_eq_of_lt rj.2.2, add_zero])
      have hj : (⟨(rj.1.1 * (p * p) + rj.2.1) % (p * p), Nat.mod_lt _ hp2⟩ : Fin (p * p)) = rj.2 :=
        Fin.ext (by dsimp only; rw [mul_comm rj.1.1 (p * p), Nat.mul_add_mod, Nat.mod_eq_of_lt rj.2.2])
      rw [hr, hj])

lemma dot_embedBlocks_self (m p d : ℕ) (hp : 0 < p) (hmp : m * (p * p) ≤ d) (u : Fin m → Vec (p * p)) :
    dot (embedBlocks m p d hp u) (embedBlocks m p d hp u) = ∑ r : Fin m, dot (u r) (u r) := by
  rw [dot_embedBlocks_right m p d hp hmp]; exact Finset.sum_congr rfl fun r _ => by rw [blockProj_embedBlocks]

lemma blockProj_dot_self_le (m p d : ℕ) (hmp : m * (p * p) ≤ d) (r : Fin m) (x : Vec d) :
    dot (blockProj m p d hmp r x) (blockProj m p d hmp r x) ≤ dot x x := by
  rw [dot_self_eq_sum_sq, dot_self_eq_sum_sq]
  let emb : Fin (p * p) → Fin d := fun j => ⟨r.1 * (p * p) + j.1, lt_of_lt_of_le (blockIdx_lt r j) hmp⟩
  have hinj : Function.Injective emb := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only [emb] at this; omega)
  rw [show ∑ j : Fin (p * p), (blockProj m p d hmp r x j) ^ 2 = ∑ i ∈ Finset.univ.image emb, (x i) ^ 2 by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]; rfl]
  exact Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (x i)

def codeArm (m p d K₀ : ℕ) (hp : 0 < p) (idx : Fin m → Fin K₀) : Vec d := embedBlocks m p d hp (fun r => codeVec p K₀ (idx r))
def spanArm (p d : ℕ) (k : Fin d) : Vec d := (1 / (2 * (p : ℝ))) • basisVec d k
def padArm (m p d K K₀ : ℕ) (hd : 2 ≤ d) (j : Fin (K - K₀ ^ m - d)) : Vec d :=
  ((1 / (2 * (p : ℝ))) * (((j.1 + 1 : ℕ) : ℝ) / ((K - K₀ ^ m - d + 1 : ℕ) : ℝ))) • basisVec d ⟨0, by omega⟩

lemma dot_self_codeArm {m p d K₀ : ℕ} (hp : 0 < p) (hmp : m * (p * p) ≤ d) (idx : Fin m → Fin K₀) :
    dot (codeArm m p d K₀ hp idx) (codeArm m p d K₀ hp idx) = (m : ℝ) := by
  unfold codeArm; rw [dot_embedBlocks_self m p d hp hmp]; simp [codeVec_dot_self hp]

lemma dot_self_spanArm {p d : ℕ} (k : Fin d) : dot (spanArm p d k) (spanArm p d k) = 1 / (4 * (p : ℝ) ^ 2) := by
  unfold spanArm basisVec; rw [dot_smul_left, dot_smul_right, dot_single_left, Pi.single_eq_same]; ring

lemma dot_self_padArm_lt {m p d K K₀ : ℕ} (hd : 2 ≤ d) (hp : 0 < p) (j : Fin (K - K₀ ^ m - d)) :
    dot (padArm m p d K K₀ hd j) (padArm m p d K K₀ hd j) < 1 / (4 * (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  set α : ℝ := ((j.1 + 1 : ℕ) : ℝ) / ((K - K₀ ^ m - d + 1 : ℕ) : ℝ)
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := (div_lt_one (by positivity : (0 : ℝ) < ((K - K₀ ^ m - d + 1 : ℕ) : ℝ))).mpr (by exact_mod_cast (show j.1 + 1 < K - K₀ ^ m - d + 1 by omega))
  have hdot : dot (padArm m p d K K₀ hd j) (padArm m p d K K₀ hd j) = (1 / (4 * (p : ℝ) ^ 2)) * α ^ 2 := by
    unfold padArm basisVec; rw [dot_smul_left, dot_smul_right, dot_single_left, Pi.single_eq_same]; dsimp only [α]; ring
  rw [hdot]; nlinarith [show α ^ 2 < 1 by nlinarith, show (0 : ℝ) < 1 / (4 * (p : ℝ) ^ 2) by positivity]

def productCodeActionSet (d K m p K₀ : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hmp : m * (p * p) ≤ d)
    (hK₀_le : K₀ ≤ p ^ 3) (hK_ge : K₀ ^ m + d ≤ K) : ActionSet d K where
  arms :=
    Finset.univ.image (codeArm m p d K₀ hp.pos) ∪
    Finset.univ.image (spanArm p d) ∪
    Finset.univ.image (padArm m p d K K₀ hd)
  card_eq := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hfrac_lt : (1 : ℝ) / (4 * (p : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    have hdisj12 : Disjoint (Finset.univ.image (codeArm m p d K₀ hp.pos)) (Finset.univ.image (spanArm p d)) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 => by
        obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv2
        have hsq := congrArg (fun x => dot x x) hk
        dsimp only at hsq; rw [dot_self_codeArm hp.pos hmp, dot_self_spanArm] at hsq; linarith
    have hdisj12_3 : Disjoint (Finset.univ.image (codeArm m p d K₀ hp.pos) ∪ Finset.univ.image (spanArm p d))
        (Finset.univ.image (padArm m p d K K₀ hd)) :=
      Finset.disjoint_left.mpr fun v hv12 hv3 => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv3
        have hlt := dot_self_padArm_lt hd hp.pos j; rw [hj] at hlt
        rcases Finset.mem_union.mp hv12 with hv1 | hv2
        · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hv1; rw [dot_self_codeArm hp.pos hmp] at hlt; linarith
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv2; rw [dot_self_spanArm] at hlt; linarith
    have hinj1 : Function.Injective (codeArm m p d K₀ hp.pos) := fun idx₁ idx₂ h => funext fun r => by
      have hr := congrArg (blockProj m p d hmp r) h; unfold codeArm at hr
      rw [blockProj_embedBlocks, blockProj_embedBlocks] at hr
      exact codeVec_injective hp hp5 hK₀_le hr
    have hinj2 : Function.Injective (spanArm p d) := fun k₁ k₂ h => by
      by_contra hne
      have hc := congrFun h k₁; unfold spanArm basisVec at hc
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hc; exact absurd hc (by positivity)
    have hinj3 : Function.Injective (padArm m p d K K₀ hd) := fun j₁ j₂ h => by
      have hc := congrFun h ⟨0, by omega⟩; unfold padArm basisVec at hc
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hc
      have hnum : ((j₁.1 + 1 : ℕ) : ℝ) = ((j₂.1 + 1 : ℕ) : ℝ) :=
        (div_left_inj' (by positivity : ((K - K₀ ^ m - d + 1 : ℕ) : ℝ) ≠ 0)).mp
          (mul_left_cancel₀ (by positivity : (1 / (2 * (p : ℝ))) ≠ 0) hc)
      have : j₁.1 + 1 = j₂.1 + 1 := by exact_mod_cast hnum
      exact Fin.ext (by omega)
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
        Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
        Finset.card_image_of_injective _ hinj3, Finset.card_univ, Finset.card_univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  span_eq_top := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact span_eq_top_of_scaled_basis (c := 1 / (2 * (p : ℝ))) (by positivity) fun i =>
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (spanArm p d) (Finset.mem_univ i))))

lemma productCodeActionSet_code_mem {d K m p K₀ : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hmp : m * (p * p) ≤ d)
    (hK₀_le : K₀ ≤ p ^ 3) (hK_ge : K₀ ^ m + d ≤ K) (idx : Fin m → Fin K₀) :
    codeArm m p d K₀ hp.pos idx ∈ (productCodeActionSet d K m p K₀ hd hm hp hp5 hmp hK₀_le hK_ge).arms :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ idx)))

lemma productCodeActionSet_coherence {d K m p K₀ : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hmp : m * (p * p) ≤ d)
    (hK₀_le : K₀ ≤ p ^ 3) (hK_ge : K₀ ^ m + d ≤ K)
    {x : Vec d} (hx : x ∈ (productCodeActionSet d K m p K₀ hd hm hp hp5 hmp hK₀_le hK_ge).arms)
    (r : Fin m) (i : Fin K₀) :
    |dot (blockProj m p d hmp r x) (codeVec p K₀ i)| ≤ 1 ∧
    (blockProj m p d hmp r x ≠ codeVec p K₀ i → |dot (blockProj m p d hmp r x) (codeVec p K₀ i)| ≤ 2 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hsmall : ∀ z : Vec d, dot z z ≤ 1 / (4 * (p : ℝ) ^ 2) →
      |dot (blockProj m p d hmp r z) (codeVec p K₀ i)| ≤ 1 / (2 * (p : ℝ)) := fun z hz => by
    have hcs := abs_dot_le_sqrt_mul (blockProj m p d hmp r z) (codeVec p K₀ i)
    rw [codeVec_dot_self hp.pos, Real.sqrt_one, mul_one] at hcs
    have hle1 : dot (blockProj m p d hmp r z) (blockProj m p d hmp r z) ≤ (1 / (2 * (p : ℝ))) ^ 2 := by
      linarith [blockProj_dot_self_le m p d hmp r z, show (1 / (2 * (p : ℝ))) ^ 2 = 1 / (4 * (p : ℝ) ^ 2) by ring]
    have hsq := Real.sqrt_le_sqrt hle1
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * (p : ℝ)))] at hsq
    exact hcs.trans hsq
  have h12_le_2p : 1 / (2 * (p : ℝ)) ≤ 2 / (p : ℝ) := (div_le_div_iff₀ (by positivity) hp_pos).mpr (by linarith)
  have h12_le_1 : 1 / (2 * (p : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rcases Finset.mem_union.mp hx with hx12 | hx3
  · rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx1
      unfold codeArm; rw [blockProj_embedBlocks]
      by_cases hi : idx r = i
      · subst hi; rw [codeVec_dot_self hp.pos]; exact ⟨by norm_num, fun h => False.elim (h rfl)⟩
      · have hle := codeVec_dot_le_of_ne hp hK₀_le hi
        rw [abs_of_nonneg (codeVec_dot_nonneg hp.pos (idx r) i)]
        exact ⟨hle.trans ((div_le_one hp_pos).mpr (by linarith)), fun _ => hle⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx2
      have hle := hsmall (spanArm p d k) (by rw [dot_self_spanArm])
      exact ⟨hle.trans h12_le_1, fun _ => hle.trans h12_le_2p⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx3
    have hle := hsmall (padArm m p d K K₀ hd j) (dot_self_padArm_lt hd hp.pos j).le
    exact ⟨hle.trans h12_le_1, fun _ => hle.trans h12_le_2p⟩

private lemma single_block_pbar_lt_half {K₀ p : ℕ} (hp : 0 < p) (hK₀_gt : p * p < K₀)
    (pv qv : Fin K₀ → ℝ)
    (hp_mem : ∀ i : Fin K₀, 0 ≤ pv i ∧ pv i ≤ 1)
    (hq_mem : ∀ i : Fin K₀, 0 ≤ qv i ∧ qv i ≤ 1)
    (hq0_imp : ∀ i : Fin K₀, qv i = 0 → pv i = 0)
    (hq1_imp : ∀ i : Fin K₀, qv i = 1 → pv i = 1)
    (hqbar_le : (∑ i : Fin K₀, qv i) / (K₀ : ℝ) ≤ (p : ℝ) ^ 2 / (4 * (K₀ : ℝ)))
    (hkl_i : ∀ i : Fin K₀, binKL (pv i) (qv i) ≤ (1 / 4 : ℝ) * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2)) :
    (∑ i : Fin K₀, pv i) / (K₀ : ℝ) < 1 / 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hK₀_pos : (0 : ℝ) < K₀ := by exact_mod_cast (show 0 < K₀ by nlinarith)
  have hK₀_gt' : (p : ℝ) ^ 2 < (K₀ : ℝ) := by simpa [sq] using (show ((p * p : ℕ) : ℝ) < K₀ by exact_mod_cast hK₀_gt)
  have hlog_pos : 0 < Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) := Real.log_pos ((one_lt_div (by positivity)).mpr hK₀_gt')
  set pbar : ℝ := (∑ i : Fin K₀, pv i) / (K₀ : ℝ)
  set qbar : ℝ := (∑ i : Fin K₀, qv i) / (K₀ : ℝ)
  have hqbar_nonneg : 0 ≤ qbar := div_nonneg (Finset.sum_nonneg fun i _ => (hq_mem i).1) hK₀_pos.le
  by_cases hq0 : qbar = 0
  · have hsum0 : ∑ i : Fin K₀, qv i = 0 := (div_eq_zero_iff.mp hq0).resolve_right hK₀_pos.ne'
    have hp0 : ∀ i : Fin K₀, pv i = 0 := fun i => hq0_imp i
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => (hq_mem j).1).mp hsum0 i (Finset.mem_univ i))
    have : pbar = 0 := by simp [pbar, hp0]
    linarith
  · have hqbar_pos : 0 < qbar := lt_of_le_of_ne hqbar_nonneg (Ne.symm hq0)
    have hqbar_lt1 : qbar < 1 := by
      have h4 : (p : ℝ) ^ 2 / (4 * (K₀ : ℝ)) < 1 / 4 := (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      linarith [hqbar_le]
    have hpbar0 : 0 ≤ pbar := div_nonneg (Finset.sum_nonneg fun i _ => (hp_mem i).1) hK₀_pos.le
    have hpbar1 : pbar ≤ 1 := (div_le_one hK₀_pos).mpr <| (Finset.sum_le_sum fun i _ => (hp_mem i).2).trans (by simp)
    have hconv := lemma2c_binKL_convex (show 1 ≤ K₀ by nlinarith) pv qv hp_mem hq_mem hq0_imp hq1_imp
    have havg_kl : (∑ i : Fin K₀, binKL (pv i) (qv i)) / (K₀ : ℝ) ≤ (1 / 4 : ℝ) * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) :=
      (div_le_iff₀ hK₀_pos).mpr <| (Finset.sum_le_sum fun i _ => hkl_i i).trans (by simp [mul_comm])
    have hlow := lemma3a_binKL_ge_mul_log_inv_sub_log_two hpbar0 hpbar1 hqbar_pos hqbar_lt1
    have hinv : 4 * (K₀ : ℝ) / (p : ℝ) ^ 2 ≤ 1 / qbar := (le_div_iff₀ hqbar_pos).mpr <| by
      linarith [mul_le_mul_of_nonneg_left hqbar_le (by positivity : (0 : ℝ) ≤ 4 * (K₀ : ℝ) / (p : ℝ) ^ 2),
                show 4 * (K₀ : ℝ) / (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 / (4 * (K₀ : ℝ))) = 1 by field_simp [hp_pos.ne', hK₀_pos.ne']]
    have hlog_mono := Real.log_le_log (by positivity) hinv
    have hlog4 : Real.log (4 * (K₀ : ℝ) / (p : ℝ) ^ 2) = 2 * Real.log 2 + Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) := by
      rw [show 4 * (K₀ : ℝ) / (p : ℝ) ^ 2 = (2 : ℝ) ^ 2 * ((K₀ : ℝ) / (p : ℝ) ^ 2) by ring,
          Real.log_mul (by norm_num : ((2 : ℝ) ^ 2) ≠ 0) (div_pos hK₀_pos (pow_pos hp_pos 2)).ne', Real.log_pow]; norm_num
    by_contra hge; push_neg at hge
    have hlog_4_pos : 0 < Real.log (4 * (K₀ : ℝ) / (p : ℝ) ^ 2) := by rw [hlog4]; linarith only [Real.log_pos (by norm_num : (1 : ℝ) < 2), hlog_pos]
    have h1 : pbar * Real.log (4 * (K₀ : ℝ) / (p : ℝ) ^ 2) - Real.log 2 ≤ (1 / 4 : ℝ) * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_left hlog_mono hpbar0, hlow, hconv, havg_kl]
    have h2 : (1 / 2 : ℝ) * Real.log (4 * (K₀ : ℝ) / (p : ℝ) ^ 2) - Real.log 2 ≤ pbar * Real.log (4 * (K₀ : ℝ) / (p : ℝ) ^ 2) - Real.log 2 := by
      linarith only [mul_le_mul_of_nonneg_right hge hlog_4_pos.le]
    rw [hlog4] at h1 h2; linarith only [h1, h2, hlog_pos]

private lemma single_block_regret_on_Ac {d K m p K₀ T : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hmp : m * (p * p) ≤ d)
    {X : ActionSet d K}
    (hcoh : ∀ x ∈ X.arms, ∀ r : Fin m, ∀ i : Fin K₀,
      |dot (blockProj m p d hmp r x) (codeVec p K₀ i)| ≤ 1 ∧
      (blockProj m p d hmp r x ≠ codeVec p K₀ i → |dot (blockProj m p d hmp r x) (codeVec p K₀ i)| ≤ 2 / (p : ℝ)))
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (π : DetPolicy X T) (r : Fin m) (i : Fin K₀) (y : Fin T → Bool)
    (hS_lt : cumW π (fun x => (dot (blockProj m p d hmp r x.1) (codeVec p K₀ i)) ^ 2) y T < 8 * (T : ℝ) / (p : ℝ) ^ 2) :
    (51 / 125 : ℝ) * Δ * (T : ℝ) ≤ ∑ t : Fin T, Δ * (1 - dot (blockProj m p d hmp r (trajAct π y t).1) (codeVec p K₀ i)) := by
  have hp5' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  let bp := blockProj m p d hmp r
  let cv := codeVec p K₀ i
  let N : ℝ := ∑ t : Fin T, if bp (trajAct π y t).1 = cv then 1 else 0
  let B : ℝ := 8 * (T : ℝ) / (p : ℝ) ^ 2
  have hN_lt_B : N < B := lt_of_le_of_lt (by
    unfold cumW; simp only [Fin.is_lt, ↓reduceIte]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases heq : bp (trajAct π y t).1 = cv
    · dsimp only [bp, cv] at heq; rw [if_pos heq, heq, codeVec_dot_self hp.pos]; norm_num
    · rw [if_neg heq]; exact sq_nonneg _) hS_lt
  have hterm : ∀ t : Fin T, Δ * (1 - 2 / (p : ℝ)) * (if bp (trajAct π y t).1 = cv then 0 else 1) ≤
      Δ * (1 - dot (bp (trajAct π y t).1) cv) := fun t => by
    by_cases heq : bp (trajAct π y t).1 = cv
    · rw [if_pos heq, heq, codeVec_dot_self hp.pos]; ring_nf; exact le_rfl
    · rw [if_neg heq, mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp ((hcoh _ (trajAct π y t).2 r i).2 heq)).2]) hΔ_pos.le
  have hsum_ind : ∑ t : Fin T, (if bp (trajAct π y t).1 = cv then (0 : ℝ) else 1) = (T : ℝ) - N := by
    simp_rw [show ∀ t : Fin T, (if bp (trajAct π y t).1 = cv then (0 : ℝ) else (1 : ℝ)) =
      1 - (if bp (trajAct π y t).1 = cv then 1 else 0) from fun t => by split_ifs <;> norm_num]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcoef1 : (3 / 5 : ℝ) ≤ 1 - 2 / (p : ℝ) := by linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 5) hp5']
  have hcoef2 : (17 / 25 : ℝ) ≤ 1 - 8 / (p : ℝ) ^ 2 := by
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) < 25) (by nlinarith only [hp5'] : (25 : ℝ) ≤ (p : ℝ) ^ 2)]
  have hge1 : Δ * (1 - 2 / (p : ℝ)) * ((T : ℝ) - B) ≤ ∑ t : Fin T, Δ * (1 - dot (bp (trajAct π y t).1) cv) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hN_lt_B] : (T : ℝ) - B ≤ (T : ℝ) - N)
      (mul_nonneg hΔ_pos.le (by linarith only [hcoef1]))).trans <| by
      rw [← hsum_ind, Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => hterm t
  have hprod : (51 / 125 : ℝ) ≤ (1 - 2 / (p : ℝ)) * (1 - 8 / (p : ℝ) ^ 2) := by
    linarith only [mul_le_mul hcoef1 hcoef2 (by norm_num) (by linarith only [hcoef1])]
  have hge2 : (51 / 125 : ℝ) * Δ * (T : ℝ) ≤ Δ * (1 - 2 / (p : ℝ)) * ((T : ℝ) - B) := by
    rw [show (T : ℝ) - B = (1 - 8 / (p : ℝ) ^ 2) * (T : ℝ) by dsimp only [B]; ring]
    linarith only [mul_le_mul_of_nonneg_left hprod (mul_nonneg hΔ_pos.le (Nat.cast_nonneg T))]
  exact hge2.trans hge1

private lemma single_block_stopped_kl_bound {d K m p K₀ T : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hmp : m * (p * p) ≤ d)
    (hK₀_gt : p * p < K₀) (hK₀_le : K₀ ≤ p ^ 3) (hT : 1 ≤ T)
    {X : ActionSet d K}
    (hcoh : ∀ x ∈ X.arms, ∀ r : Fin m, ∀ i : Fin K₀,
      |dot (blockProj m p d hmp r x) (codeVec p K₀ i)| ≤ 1 ∧
      (blockProj m p d hmp r x ≠ codeVec p K₀ i →
        |dot (blockProj m p d hmp r x) (codeVec p K₀ i)| ≤ 2 / (p : ℝ)))
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hmΔ : (m : ℝ) * Δ ≤ 1 / 2)
    (hΔ_sq : Δ ^ 2 = (3 / 128 : ℝ) * ((p : ℝ) ^ 2 * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) / (T : ℝ)))
    (π : DetPolicy X T) (r : Fin m) (idx : Fin m → Fin K₀) :
    (51 / 250 : ℝ) * Δ * (T : ℝ) <
      ((1 : ℝ) / (K₀ : ℝ)) * ∑ i : Fin K₀,
        detExp π (-(Δ • codeArm m p d K₀ hp.pos (Function.update idx r i)))
          (fun y => ∑ t : Fin T, Δ * (1 - dot (blockProj m p d hmp r (trajAct π y t).1) (codeVec p K₀ i))) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hK₀_pos : (0 : ℝ) < K₀ := by exact_mod_cast (show 0 < K₀ by nlinarith [hp.pos])
  let bp := blockProj m p d hmp r
  let cv := codeVec p K₀
  let θ₀ : Vec d := -(Δ • embedBlocks m p d hp.pos (fun s => if s = r then 0 else cv (idx s)))
  let θ : Fin K₀ → Vec d := fun i => -(Δ • codeArm m p d K₀ hp.pos (Function.update idx r i))
  have hbd_embed : ∀ u : Fin m → Vec (p * p),
      (∀ x ∈ X.arms, ∀ s, |dot (blockProj m p d hmp s x) (u s)| ≤ 1) →
      ∀ x ∈ X.arms, |dot x (-(Δ • embedBlocks m p d hp.pos u))| ≤ 1 / 2 := by
    intro u hu x hx
    rw [dot_neg_right, dot_smul_right, dot_embedBlocks_right m p d hp.pos hmp,
        abs_neg, abs_mul, abs_of_nonneg hΔ_pos.le]
    have hs : |∑ s : Fin m, dot (blockProj m p d hmp s x) (u s)| ≤ (m : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun s _ => hu x hx s).trans (by simp)
    nlinarith
  have hθ₀_bd : ∀ x ∈ X.arms, |dot x θ₀| ≤ 1 / 2 :=
    hbd_embed _ fun x hx s => by
      split_ifs
      · simp [dot_zero_right]
      · exact (hcoh x hx s (idx s)).1
  have hθ_bd : ∀ i : Fin K₀, ∀ x ∈ X.arms, |dot x (θ i)| ≤ 1 / 2 := fun i =>
    hbd_embed _ fun x hx s => (hcoh x hx s _).1
  let N : Fin K₀ → (Fin T → Bool) → ℝ :=
    fun i y => ∑ t : Fin T, if bp (trajAct π y t).1 = cv i then 1 else 0
  let w : Fin K₀ → X.Arm → ℝ := fun i x => (dot (bp x.1) (cv i)) ^ 2
  let B : ℝ := 8 * (T : ℝ) / (p : ℝ) ^ 2
  have hB_pos : 0 < B := by positivity
  let A : Fin K₀ → Finset (Fin T → Bool) := fun i => Finset.univ.filter (fun y => B ≤ cumW π (w i) y T)
  let pv : Fin K₀ → ℝ := fun i => ∑ y ∈ A i, radProb π (θ i) y
  let qv : Fin K₀ → ℝ := fun i => ∑ y ∈ A i, radProb π θ₀ y
  have hw_le : ∀ i (x : X.Arm), w i x ≤ (if bp x.1 = cv i then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2 := by
    intro i x
    dsimp only [w]
    by_cases heq : bp x.1 = cv i
    · rw [heq, codeVec_dot_self hp.pos, if_pos rfl]
      linarith [show (0 : ℝ) ≤ 4 / (p : ℝ) ^ 2 by positivity]
    · rw [if_neg heq, zero_add]
      have hsq : (dot (bp x.1) (cv i)) ^ 2 ≤ (2 / (p : ℝ)) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (dot (bp x.1) (cv i)), show (0 : ℝ) ≤ 2 / (p : ℝ) by positivity])
          ((hcoh x.1 x.2 r i).2 heq)
      linarith [show (2 / (p : ℝ)) ^ 2 = 4 / (p : ℝ) ^ 2 by ring]
  have hS_le : ∀ i y, cumW π (w i) y T ≤ N i y + 4 * (T : ℝ) / (p : ℝ) ^ 2 := fun i y => by
    unfold cumW
    simp only [Fin.is_lt, ↓reduceIte]
    calc ∑ t : Fin T, w i (trajAct π y t)
        ≤ ∑ t : Fin T, ((if bp (trajAct π y t).1 = cv i then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum fun t _ => hw_le i _
      _ = N i y + 4 * (T : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [N]; ring
  have hN_sum : ∀ y : Fin T → Bool, ∑ i : Fin K₀, N i y ≤ (T : ℝ) := fun y => by
    dsimp only [N]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun t _ => ?_).trans (by simp : (∑ _t : Fin T, (1 : ℝ)) ≤ T)
    by_cases hex : ∃ i₀ : Fin K₀, bp (trajAct π y t).1 = cv i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      have ht : ∀ i : Fin K₀, (if bp (trajAct π y t).1 = cv i then (1 : ℝ) else 0) = if i = i₀ then 1 else 0 := fun i => by
        by_cases hi : i = i₀
        · subst hi; simp [hi₀]
        · rw [if_neg (fun h => hi (codeVec_injective hp hp5 hK₀_le (hi₀.symm.trans h)).symm), if_neg hi]
      simp_rw [ht]; simp
    · push_neg at hex
      have h0 : ∀ i : Fin K₀, (if bp (trajAct π y t).1 = cv i then (1 : ℝ) else 0) = 0 := fun i => if_neg (hex i)
      simp [h0]
  have hqbar_le : (∑ i : Fin K₀, qv i) / (K₀ : ℝ) ≤ (p : ℝ) ^ 2 / (4 * (K₀ : ℝ)) := by
    have hcount : ∀ y, ∑ i : Fin K₀, (if y ∈ A i then (1 : ℝ) else 0) ≤ (p : ℝ) ^ 2 / 4 := fun y => by
      have ht : ∀ i, (if y ∈ A i then (1 : ℝ) else 0) ≤ ((p : ℝ) ^ 2 / (4 * (T : ℝ))) * N i y := fun i => by
        by_cases hy : y ∈ A i
        · rw [if_pos hy]
          have hB_le : B ≤ cumW π (w i) y T := (Finset.mem_filter.mp hy).2
          have hN_ge : 4 * (T : ℝ) / (p : ℝ) ^ 2 ≤ N i y := by
            have := hS_le i y; dsimp only [B] at hB_le
            linarith [show 8 * (T : ℝ) / (p : ℝ) ^ 2 - 4 * (T : ℝ) / (p : ℝ) ^ 2 = 4 * (T : ℝ) / (p : ℝ) ^ 2 by ring]
          have hmul := mul_le_mul_of_nonneg_left hN_ge (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 2 / (4 * (T : ℝ)))
          have h1 : (p : ℝ) ^ 2 / (4 * (T : ℝ)) * (4 * (T : ℝ) / (p : ℝ) ^ 2) = 1 := by
            field_simp [hp_pos.ne', hT_pos.ne']
          linarith
        · rw [if_neg hy]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num)
      calc ∑ i : Fin K₀, (if y ∈ A i then (1 : ℝ) else 0)
          ≤ ∑ i : Fin K₀, ((p : ℝ) ^ 2 / (4 * (T : ℝ))) * N i y := Finset.sum_le_sum fun i _ => ht i
        _ = ((p : ℝ) ^ 2 / (4 * (T : ℝ))) * ∑ i : Fin K₀, N i y := (Finset.mul_sum _ _ _).symm
        _ ≤ ((p : ℝ) ^ 2 / (4 * (T : ℝ))) * (T : ℝ) := mul_le_mul_of_nonneg_left (hN_sum y) (by positivity)
        _ = (p : ℝ) ^ 2 / 4 := by field_simp [hT_pos.ne']
    have hsum_q : ∑ i : Fin K₀, qv i ≤ (p : ℝ) ^ 2 / 4 := by
      have hrew : ∑ i : Fin K₀, qv i =
          ∑ y : Fin T → Bool, radProb π θ₀ y * ∑ i : Fin K₀, (if y ∈ A i then (1 : ℝ) else 0) := by
        dsimp only [qv]
        have h1 : ∀ i, ∑ y ∈ A i, radProb π θ₀ y = ∑ y, radProb π θ₀ y * (if y ∈ A i then (1 : ℝ) else 0) := fun i => by
          simp [mul_ite, Finset.sum_ite_mem]
        simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      rw [hrew]
      calc ∑ y, radProb π θ₀ y * ∑ i, (if y ∈ A i then (1 : ℝ) else 0)
          ≤ ∑ y, radProb π θ₀ y * ((p : ℝ) ^ 2 / 4) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcount y) (radProb_pos π hθ₀_bd y).le
        _ = (p : ℝ) ^ 2 / 4 := by rw [← Finset.sum_mul, sum_radProb_eq_one, one_mul]
    rw [div_le_div_iff₀ hK₀_pos (by positivity)]; nlinarith
  have hkl_i : ∀ i : Fin K₀, binKL (pv i) (qv i) ≤ (1 / 4 : ℝ) * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) := fun i => by
    have hdiff_i : ∀ x : X.Arm, (dot x.1 (θ i - θ₀)) ^ 2 ≤ Δ ^ 2 * w i x := fun x => by
      have hdot : dot x.1 (θ i - θ₀) = -Δ * dot (bp x.1) (cv i) := by
        dsimp only [θ, θ₀, codeArm, bp, cv]
        rw [dot_sub_right, dot_neg_right, dot_neg_right, dot_smul_right, dot_smul_right,
            dot_embedBlocks_right m p d hp.pos hmp, dot_embedBlocks_right m p d hp.pos hmp]
        have hsub : ∑ s : Fin m, dot (blockProj m p d hmp s x.1) (codeVec p K₀ (Function.update idx r i s)) -
            ∑ s : Fin m, dot (blockProj m p d hmp s x.1) (if s = r then 0 else codeVec p K₀ (idx s)) =
            dot (blockProj m p d hmp r x.1) (codeVec p K₀ i) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
          · simp [dot_zero_right]
          · intro s _ hs; simp [hs]
          · intro hr; exact False.elim (hr (Finset.mem_univ r))
        linear_combination -Δ * hsub
      rw [hdot, mul_pow]; dsimp only [w]; nlinarith
    have hlem6 := lemma6_stopped_prefix_kl hT π hθ₀_bd (hθ_bd i) hΔ_pos (w i) (fun _ => sq_nonneg _) hdiff_i hB_pos
    have hRHS : (4 / 3 : ℝ) * Δ ^ 2 * B = (1 / 4 : ℝ) * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) := by
      rw [hΔ_sq]; dsimp only [B]; field_simp [hp_pos.ne', hT_pos.ne']; ring
    rwa [hRHS] at hlem6
  set pbar : ℝ := (∑ i : Fin K₀, pv i) / (K₀ : ℝ)
  have hmem : ∀ (θ' : Vec d) (hθ' : ∀ x ∈ X.arms, |dot x θ'| ≤ 1 / 2) (S : Finset (Fin T → Bool)),
      0 ≤ ∑ y ∈ S, radProb π θ' y ∧ ∑ y ∈ S, radProb π θ' y ≤ 1 := fun θ' hθ' S =>
    ⟨Finset.sum_nonneg fun y _ => (radProb_pos π hθ' y).le,
      (Finset.sum_le_univ_sum_of_nonneg fun y => (radProb_pos π hθ' y).le).trans_eq (sum_radProb_eq_one π θ')⟩
  have hq0_imp : ∀ i, qv i = 0 → pv i = 0 := fun i hq0 => by
    have hAe : A i = ∅ := by
      by_contra hne
      linarith [Finset.sum_pos (fun y _ => radProb_pos π hθ₀_bd y) (Finset.nonempty_iff_ne_empty.mpr hne)]
    simp [pv, hAe]
  have hq1_imp : ∀ i, qv i = 1 → pv i = 1 := fun i hq1 => by
    have hAu : A i = Finset.univ := by
      by_contra hne
      have hc_ne : (A i)ᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hc => hne <| by
        ext y; simp only [Finset.mem_univ, iff_true]; by_contra hy
        have : y ∈ (A i)ᶜ := Finset.mem_compl.mpr hy; rw [hc] at this; exact Finset.notMem_empty y this
      have hc_pos := Finset.sum_pos (fun y _ => radProb_pos π hθ₀_bd y) hc_ne
      have htot := Finset.sum_add_sum_compl (A i) (radProb π θ₀)
      rw [sum_radProb_eq_one] at htot; dsimp only [qv] at hq1; linarith
    dsimp only [pv]; rw [hAu, sum_radProb_eq_one]
  have hpbar_lt : pbar < 1 / 2 := single_block_pbar_lt_half hp.pos hK₀_gt pv qv
    (fun i => hmem (θ i) (hθ_bd i) (A i)) (fun i => hmem θ₀ hθ₀_bd (A i)) hq0_imp hq1_imp hqbar_le hkl_i
  have hblock_i : ∀ i : Fin K₀,
      (51 / 125 : ℝ) * Δ * (T : ℝ) * (1 - pv i) ≤
        detExp π (θ i) (fun y => ∑ t : Fin T, Δ * (1 - dot (bp (trajAct π y t).1) (cv i))) := fun i => by
    have hnonneg : ∀ y, 0 ≤ ∑ t : Fin T, Δ * (1 - dot (bp (trajAct π y t).1) (cv i)) := fun y =>
      Finset.sum_nonneg fun t _ => mul_nonneg hΔ_pos.le (by linarith [(abs_le.mp (hcoh _ (trajAct π y t).2 r i).1).2])
    have hon_Ac : ∀ y ∈ (A i)ᶜ, (51 / 125 : ℝ) * Δ * (T : ℝ) ≤
        ∑ t : Fin T, Δ * (1 - dot (bp (trajAct π y t).1) (cv i)) := fun y hy => by
      have hS_lt : cumW π (w i) y T < B := lt_of_not_ge fun hge =>
        Finset.mem_compl.mp hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
      exact single_block_regret_on_Ac hp hp5 hmp hcoh hΔ_pos π r i y hS_lt
    have hAc_sum : ∑ y ∈ (A i)ᶜ, radProb π (θ i) y = 1 - pv i := by
      have := Finset.sum_add_sum_compl (A i) (radProb π (θ i))
      rw [sum_radProb_eq_one] at this; dsimp only [pv]; linarith
    unfold detExp
    calc (51 / 125 : ℝ) * Δ * (T : ℝ) * (1 - pv i)
        = ∑ y ∈ (A i)ᶜ, radProb π (θ i) y * ((51 / 125 : ℝ) * Δ * (T : ℝ)) := by
          rw [← Finset.sum_mul, hAc_sum, mul_comm]
      _ ≤ ∑ y ∈ (A i)ᶜ, radProb π (θ i) y * (∑ t : Fin T, Δ * (1 - dot (bp (trajAct π y t).1) (cv i))) :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hon_Ac y hy) (radProb_pos π (hθ_bd i) y).le
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (radProb_pos π (hθ_bd i) y).le (hnonneg y)
  have hsum_block := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hblock_i i
  have hLHS_eq : ∑ i : Fin K₀, (51 / 125 : ℝ) * Δ * (T : ℝ) * (1 - pv i) =
      (51 / 125 : ℝ) * Δ * (T : ℝ) * ((K₀ : ℝ) * (1 - pbar)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp only [pbar]; field_simp [hK₀_pos.ne']
  rw [hLHS_eq] at hsum_block
  have hdiv := mul_le_mul_of_nonneg_left hsum_block (show (0 : ℝ) ≤ 1 / (K₀ : ℝ) by positivity)
  rw [show (1 / (K₀ : ℝ)) * ((51 / 125 : ℝ) * Δ * (T : ℝ) * ((K₀ : ℝ) * (1 - pbar))) =
      (51 / 125 : ℝ) * Δ * (T : ℝ) * (1 - pbar) by field_simp [hK₀_pos.ne']] at hdiv
  have hstrict : (51 / 250 : ℝ) * Δ * (T : ℝ) < (51 / 125 : ℝ) * Δ * (T : ℝ) * (1 - pbar) := by
    have h1 : (1 / 2 : ℝ) < 1 - pbar := by linarith only [hpbar_lt]
    have hmul := mul_lt_mul_of_pos_left h1 (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 51 / 125) hΔ_pos) hT_pos)
    linarith only [hmul, show (51 / 125 : ℝ) * Δ * (T : ℝ) * (1 / 2 : ℝ) = (51 / 250 : ℝ) * Δ * (T : ℝ) by ring]
  exact lt_of_lt_of_le hstrict hdiv

lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr two_lt_exp_one

private lemma productCode_det_bayes_lower_bound {d K m p K₀ T : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hmp : m * (p * p) ≤ d)
    (hK₀_gt : p * p < K₀) (hK₀_le : K₀ ≤ p ^ 3) (hT : 1 ≤ T)
    {X : ActionSet d K}
    (hcode_mem : ∀ idx : Fin m → Fin K₀, codeArm m p d K₀ hp.pos idx ∈ X.arms)
    (hcoh : ∀ x ∈ X.arms, ∀ r : Fin m, ∀ i : Fin K₀,
      |dot (blockProj m p d hmp r x) (codeVec p K₀ i)| ≤ 1 ∧
      (blockProj m p d hmp r x ≠ codeVec p K₀ i →
        |dot (blockProj m p d hmp r x) (codeVec p K₀ i)| ≤ 2 / (p : ℝ)))
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hmΔ_le : (m : ℝ) * Δ ≤ 1 / 2)
    (hΔ_sq : Δ ^ 2 = (3 / 128 : ℝ) * ((p : ℝ) ^ 2 * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) / (T : ℝ)))
    (π : DetPolicy X T) :
    (51 / 250 : ℝ) * (m : ℝ) * Δ * (T : ℝ) ≤
      ∑ idx : Fin m → Fin K₀, (1 / (K₀ : ℝ) ^ m) *
        detLossDiff π (-(Δ • codeArm m p d K₀ hp.pos idx))
          ⟨codeArm m p d K₀ hp.pos idx, hcode_mem idx⟩ := by
  have hK₀_pos : (0 : ℝ) < K₀ := by exact_mod_cast (show 0 < K₀ by nlinarith [hp.pos])
  have hKm_pos : (0 : ℝ) < (K₀ : ℝ) ^ m := by positivity
  let arm := codeArm m p d K₀ hp.pos
  change _ ≤ ∑ idx : Fin m → Fin K₀, (1 / (K₀ : ℝ) ^ m) * detLossDiff π (-(Δ • arm idx)) ⟨arm idx, hcode_mem idx⟩
  have hdecomp : ∀ idx : Fin m → Fin K₀,
      detLossDiff π (-(Δ • arm idx)) ⟨arm idx, hcode_mem idx⟩ =
      ∑ r : Fin m, detExp π (-(Δ • arm idx))
        (fun y => ∑ t : Fin T, Δ * (1 - dot (blockProj m p d hmp r (trajAct π y t).1) (codeVec p K₀ (idx r)))) := fun idx => by
    unfold detLossDiff detExp
    have hinner : ∀ y : Fin T → Bool,
        ∑ t : Fin T, dot ((trajAct π y t).1 - arm idx) (-(Δ • arm idx)) =
        ∑ r : Fin m, ∑ t : Fin T, Δ * (1 - dot (blockProj m p d hmp r (trajAct π y t).1) (codeVec p K₀ (idx r))) := fun y => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [dot_sub_left, dot_neg_right, dot_neg_right, dot_smul_right, dot_smul_right]
      dsimp only [arm]; unfold codeArm
      rw [dot_embedBlocks_right m p d hp.pos hmp, dot_embedBlocks_self m p d hp.pos hmp]
      have h1 : ∀ r : Fin m, dot (codeVec p K₀ (idx r)) (codeVec p K₀ (idx r)) = 1 := fun r => codeVec_dot_self hp.pos (idx r)
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [hdecomp, Finset.mul_sum]; rw [Finset.sum_comm]
  have hblock_avg : ∀ r : Fin m,
      (51 / 250 : ℝ) * Δ * (T : ℝ) ≤
        ∑ idx : Fin m → Fin K₀, (1 / (K₀ : ℝ) ^ m) * detExp π (-(Δ • arm idx))
          (fun y => ∑ t : Fin T, Δ * (1 - dot (blockProj m p d hmp r (trajAct π y t).1) (codeVec p K₀ (idx r)))) := fun r => by
    let F : (Fin m → Fin K₀) → ℝ := fun idx => detExp π (-(Δ • arm idx))
      (fun y => ∑ t : Fin T, Δ * (1 - dot (blockProj m p d hmp r (trajAct π y t).1) (codeVec p K₀ (idx r))))
    have hinv : ∑ idx : Fin m → Fin K₀, ∑ i : Fin K₀, F (Function.update idx r i) =
        (K₀ : ℝ) * ∑ idx : Fin m → Fin K₀, F idx := by
      have hupd : ∀ (idx : Fin m → Fin K₀) (i : Fin K₀),
          (Function.update (Function.update idx r i) r (idx r), Function.update idx r i r) = (idx, i) := fun idx i =>
        Prod.ext (funext fun s => by by_cases hs : s = r <;> simp [hs]) (by simp)
      let swap : (Fin m → Fin K₀) × Fin K₀ ≃ (Fin m → Fin K₀) × Fin K₀ :=
        { toFun := fun p => (Function.update p.1 r p.2, p.1 r)
          invFun := fun p => (Function.update p.1 r p.2, p.1 r)
          left_inv := fun ⟨idx, i⟩ => hupd idx i
          right_inv := fun ⟨idx, i⟩ => hupd idx i }
      have heq := Equiv.sum_comp swap (fun p : (Fin m → Fin K₀) × Fin K₀ => F p.1)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at heq
      change ∑ idx, ∑ i, F (Function.update idx r i) = ∑ idx, ∑ _i : Fin K₀, F idx at heq
      rw [heq]; simp [Finset.sum_const, ← Finset.mul_sum]
    have hper_idx : ∀ idx, (51 / 250 : ℝ) * Δ * (T : ℝ) ≤ ((1 : ℝ) / (K₀ : ℝ)) * ∑ i : Fin K₀, F (Function.update idx r i) := fun idx => by
      have h := single_block_stopped_kl_bound hp hp5 hmp hK₀_gt hK₀_le hT hcoh hΔ_pos hmΔ_le hΔ_sq π r idx
      simp_rw [show ∀ i, F (Function.update idx r i) = detExp π (-(Δ • arm (Function.update idx r i)))
          (fun y => ∑ t : Fin T, Δ * (1 - dot (blockProj m p d hmp r (trajAct π y t).1) (codeVec p K₀ i))) from
        fun i => by dsimp only [F]; simp]
      exact h.le
    have hsum_all := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hper_idx idx
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, hinv,
        show (1 / (K₀ : ℝ)) * ((K₀ : ℝ) * ∑ idx, F idx) = ∑ idx, F idx by field_simp [hK₀_pos.ne']] at hsum_all
    rw [← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hsum_all (show (0 : ℝ) ≤ 1 / (K₀ : ℝ) ^ m by positivity)
    linarith [show 1 / (K₀ : ℝ) ^ m * ((K₀ : ℝ) ^ m * ((51 / 250 : ℝ) * Δ * (T : ℝ))) =
        (51 / 250 : ℝ) * Δ * (T : ℝ) by field_simp [hKm_pos.ne']]
  calc (51 / 250 : ℝ) * (m : ℝ) * Δ * (T : ℝ)
      = ∑ _r : Fin m, (51 / 250 : ℝ) * Δ * (T : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun r _ => hblock_avg r

theorem theoremB_product_code_lower_bound.{u} {d K m p K₀ T : ℕ}
    (hd : 2 ≤ d) (hK_le : K ≤ 2 ^ d) (hm : 1 ≤ m)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hmp : m * (p * p) ≤ d)
    (hK₀_gt : p * p < K₀) (hK₀_le : K₀ ≤ p ^ 3) (hK_ge : K₀ ^ m + d ≤ K)
    (hT : d ^ 2 ≤ T) :
    (3 / 100 : ℝ) * (m : ℝ) * (p : ℝ) * Real.sqrt ((T : ℝ) * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2)) <
      minimaxRegret.{u} (by omega : 1 ≤ K)
        (productCodeActionSet d K m p K₀ hd hm hp hp5 hmp hK₀_le hK_ge) T := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hT_ge1 : 1 ≤ T := by nlinarith
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT_ge1
  have hK₀_pos : (0 : ℝ) < K₀ := by exact_mod_cast (show 0 < K₀ by nlinarith [hp.pos])
  have hK₀_gt' : (p : ℝ) ^ 2 < (K₀ : ℝ) := by simpa [sq] using (show ((p * p : ℕ) : ℝ) < K₀ by exact_mod_cast hK₀_gt)
  let lg : ℝ := Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2)
  have hlog_pos : 0 < lg := Real.log_pos ((one_lt_div (by positivity)).mpr hK₀_gt')
  let Δ : ℝ := Real.sqrt ((3 / 128 : ℝ) * ((p : ℝ) ^ 2 * lg / (T : ℝ)))
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : Δ ^ 2 = (3 / 128 : ℝ) * ((p : ℝ) ^ 2 * lg / (T : ℝ)) := Real.sq_sqrt (by positivity)
  have hmΔ_le : (m : ℝ) * Δ ≤ 1 / 2 := by
    have hmlog : (m : ℝ) * lg < (d : ℝ) := by
      have hp2_gt1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith [show (5 : ℝ) ≤ p by exact_mod_cast hp5]
      have hlt1 : lg < Real.log (K₀ : ℝ) := Real.log_lt_log (by positivity) (div_lt_self hK₀_pos hp2_gt1)
      have hle2 : (m : ℝ) * Real.log (K₀ : ℝ) ≤ (d : ℝ) * Real.log 2 := by
        rw [← Real.log_pow, ← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast (show K₀ ^ m ≤ 2 ^ d by omega))
      nlinarith [log_two_lt_one, hd_pos, mul_lt_mul_of_pos_left hlt1 hm_pos]
    have hmp2 : (m : ℝ) * (p : ℝ) ^ 2 ≤ (d : ℝ) := by
      simpa [sq, mul_assoc] using (show ((m * (p * p) : ℕ) : ℝ) ≤ d by exact_mod_cast hmp)
    have hd2T : (d : ℝ) ^ 2 ≤ (T : ℝ) := by exact_mod_cast hT
    have hsq : ((m : ℝ) * Δ) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, hΔ_sq,
          show (m : ℝ) ^ 2 * ((3 / 128 : ℝ) * ((p : ℝ) ^ 2 * lg / (T : ℝ))) =
            (3 / 128 : ℝ) * (((m : ℝ) * (p : ℝ) ^ 2) * ((m : ℝ) * lg) / (T : ℝ)) by ring]
      have hnum : ((m : ℝ) * (p : ℝ) ^ 2) * ((m : ℝ) * lg) < (d : ℝ) ^ 2 := by
        nlinarith [show (0 : ℝ) < (m : ℝ) * (p : ℝ) ^ 2 by positivity, show (0 : ℝ) < (m : ℝ) * lg by positivity]
      have hdiv : ((m : ℝ) * (p : ℝ) ^ 2) * ((m : ℝ) * lg) / (T : ℝ) < 1 := (div_lt_one hT_pos).mpr (by linarith)
      linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ) * Δ), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt hsq.le
  let L : ℝ := (51 / 250 : ℝ) * (m : ℝ) * Δ * (T : ℝ)
  have hL_gt : (3 / 100 : ℝ) * (m : ℝ) * (p : ℝ) * Real.sqrt ((T : ℝ) * lg) < L := by
    have hΔT : Δ * (T : ℝ) = Real.sqrt (3 / 128 : ℝ) * (p : ℝ) * Real.sqrt ((T : ℝ) * lg) := by
      have hsq : (Δ * (T : ℝ)) ^ 2 = (Real.sqrt (3 / 128 : ℝ) * (p : ℝ) * Real.sqrt ((T : ℝ) * lg)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hΔ_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hT_pos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Δ * (T : ℝ)),
          ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (3 / 128 : ℝ) * (p : ℝ) * Real.sqrt ((T : ℝ) * lg)), hsq]
    have hconst : (3 / 100 : ℝ) < (51 / 250 : ℝ) * Real.sqrt (3 / 128 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 100),
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (51 / 250 : ℝ) * Real.sqrt (3 / 128 : ℝ))]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hmul := mul_lt_mul_of_pos_right hconst (by positivity : 0 < (m : ℝ) * (p : ℝ) * Real.sqrt ((T : ℝ) * lg))
    have hL_eq : L = ((51 / 250 : ℝ) * Real.sqrt (3 / 128 : ℝ)) * ((m : ℝ) * (p : ℝ) * Real.sqrt ((T : ℝ) * lg)) := by
      dsimp only [L]; linear_combination (51 / 250 : ℝ) * (m : ℝ) * hΔT
    linarith
  refine lt_of_lt_of_le hL_gt ?_
  have hKm_pos : (0 : ℝ) < (K₀ : ℝ) ^ m := by positivity
  refine lemma1_minimax_reduction.{u} (by omega : 1 ≤ K)
    (fun _ : Fin m → Fin K₀ => 1 / (K₀ : ℝ) ^ m) (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, mul_one_div, div_self hKm_pos.ne'])
    (fun idx => -(Δ • codeArm m p d K₀ hp.pos idx))
    (fun idx x hx => by
      unfold codeArm
      rw [dot_neg_right, dot_smul_right, dot_embedBlocks_right m p d hp.pos hmp,
          abs_neg, abs_mul, abs_of_nonneg hΔ_pos.le]
      have hsum : |∑ s : Fin m, dot (blockProj m p d hmp s x) (codeVec p K₀ (idx s))| ≤ (m : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun s _ => (productCodeActionSet_coherence hd hm hp hp5 hmp hK₀_le hK_ge hx s (idx s)).1).trans (by simp)
      linarith only [mul_le_mul_of_nonneg_left hsum hΔ_pos.le, hmΔ_le])
    (fun idx => ⟨codeArm m p d K₀ hp.pos idx, productCodeActionSet_code_mem hd hm hp hp5 hmp hK₀_le hK_ge idx⟩)
    L
    (fun π => productCode_det_bayes_lower_bound hp hp5 hmp hK₀_gt hK₀_le hT_ge1
      (productCodeActionSet_code_mem hd hm hp hp5 hmp hK₀_le hK_ge)
      (fun _ hx => productCodeActionSet_coherence hd hm hp hp5 hmp hK₀_le hK_ge hx)
      hΔ_pos hmΔ_le hΔ_sq π)

end

end FrontierRL.StructuredArms330

-- Stage5_BertrandAndMain
namespace FrontierRL.StructuredArms330

open Finset Filter
open scoped BigOperators

noncomputable section

-- Section 1: Self-Contained Erdős Proof of Bertrand's Postulate

private lemma legendre_factorial {p : ℕ} (hp : Nat.Prime p) :
    ∀ n : ℕ, (Nat.factorial n).factorization p = ∑ k ∈ Finset.Ico 1 (n + 1), n / p ^ k
  | 0 => by simp
  | n + 1 => by
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
        Finsupp.add_apply, legendre_factorial hp n]
    conv_rhs => rw [Finset.sum_Ico_succ_top (by omega)]
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le (n + 1))), add_zero]
    rw [Finset.sum_congr rfl (fun k _ => Nat.succ_div), Finset.sum_add_distrib]
    have hval_le : (n + 1).factorization p ≤ n := by
      have h2 : 2 ^ ((n + 1).factorization p) < 2 ^ (n + 1) :=
        lt_of_le_of_lt ((Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd (Nat.succ_pos n) (Nat.ordProj_dvd (n + 1) p)))
          Nat.lt_two_pow_self
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2; omega
    have hcount : ∑ k ∈ Finset.Ico 1 (n + 1), (if p ^ k ∣ n + 1 then 1 else 0) = (n + 1).factorization p := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (Finset.Ico 1 (n + 1)).filter (fun k => p ^ k ∣ n + 1) = Finset.Ico 1 ((n + 1).factorization p + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]
        rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n), Nat.succ_eq_add_one]; omega
      rw [hfilt, Nat.card_Ico]; omega
    rw [hcount, add_comm]

private lemma factorization_central_binom {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ((2 * n).choose n).factorization p = ∑ k ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ k - 2 * (n / p ^ k)) := by
  have hrel : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at h
  have hne1 : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hne2 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hfac : ((2 * n).choose n * n.factorial * n.factorial).factorization p =
      ((2 * n).factorial).factorization p := congrArg (fun m => m.factorization p) hrel
  rw [Nat.factorization_mul (Nat.mul_ne_zero hne1 hne2) hne2, Nat.factorization_mul hne1 hne2,
      Finsupp.add_apply, Finsupp.add_apply, legendre_factorial hp (2 * n), legendre_factorial hp n] at hfac
  have hext : ∑ k ∈ Finset.Ico 1 (n + 1), n / p ^ k = ∑ k ∈ Finset.Ico 1 (2 * n + 1), n / p ^ k := by
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun k hk hnot => ?_
    simp only [Finset.mem_Ico] at hk hnot
    exact Nat.div_eq_of_lt (lt_of_lt_of_le (lt_of_lt_of_le (by omega) Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le k))
  rw [hext] at hfac
  have hle : ∀ k ∈ Finset.Ico 1 (2 * n + 1), 2 * (n / p ^ k) ≤ (2 * n) / p ^ k := fun k _ =>
    (Nat.le_div_iff_mul_le (pow_pos hp.pos k)).mpr (by linarith [Nat.mul_div_le n (p ^ k)])
  have hsum_add : ∑ k ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ k - 2 * (n / p ^ k)) +
      2 * ∑ k ∈ Finset.Ico 1 (2 * n + 1), n / p ^ k = ∑ k ∈ Finset.Ico 1 (2 * n + 1), (2 * n) / p ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => Nat.sub_add_cancel (hle k hk)
  omega

private lemma div_double_sub_le_one (n m : ℕ) : (2 * n) / m - 2 * (n / m) ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hlt : 2 * n < (2 * (n / m) + 2) * m := by
      have h1 : n < (n / m + 1) * m := by
        have := Nat.div_add_mod n m
        have := Nat.mod_lt n hm_pos
        nlinarith
      linarith
    have hdiv_lt : (2 * n) / m < 2 * (n / m) + 2 :=
      (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt
    omega

private lemma pow_factorization_choose_le {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    p ^ (((2 * n).choose n).factorization p) ≤ 2 * n := by
  let S := (Finset.Ico 1 (2 * n + 1)).filter (fun k => p ^ k ≤ 2 * n)
  have hv_le : ((2 * n).choose n).factorization p ≤ S.card := by
    rw [factorization_central_binom hp n]
    have hsub : ∑ k ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ k - 2 * (n / p ^ k)) =
        ∑ k ∈ S, ((2 * n) / p ^ k - 2 * (n / p ^ k)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hnot
      have hgt : 2 * n < p ^ k := by
        by_contra hle
        push_neg at hle
        exact hnot (Finset.mem_filter.mpr ⟨hk, hle⟩)
      rw [Nat.div_eq_of_lt hgt]
      simp
    rw [hsub]
    calc ∑ k ∈ S, ((2 * n) / p ^ k - 2 * (n / p ^ k))
        ≤ ∑ _k ∈ S, 1 := Finset.sum_le_sum fun k _ => div_double_sub_le_one n (p ^ k)
      _ = S.card := by simp
  by_cases hS0 : S.card = 0
  · have hv0 : ((2 * n).choose n).factorization p = 0 := by omega
    rw [hv0, pow_zero]
    omega
  · have hSne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
    let r := S.max' hSne
    have hr_mem : r ∈ S := Finset.max'_mem S hSne
    have hr_le : p ^ r ≤ 2 * n := (Finset.mem_filter.mp hr_mem).2
    have hS_sub : S ⊆ Finset.Ico 1 (r + 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
      have hkr : k ≤ r := Finset.le_max' S k hk
      exact Finset.mem_Ico.mpr ⟨hk1, by omega⟩
    have hcard_le : S.card ≤ r := by
      have := Finset.card_le_card hS_sub
      rw [Nat.card_Ico] at this
      omega
    calc p ^ (((2 * n).choose n).factorization p)
        ≤ p ^ r := Nat.pow_le_pow_right hp.pos (le_trans hv_le hcard_le)
      _ ≤ 2 * n := hr_le

private lemma factorization_choose_le_one_of_sq_gt {p n : ℕ} (hp : Nat.Prime p) (hsq : 2 * n < p * p) :
    ((2 * n).choose n).factorization p ≤ 1 := by
  rw [factorization_central_binom hp n]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [Finset.sum_eq_single 1]
    · exact div_double_sub_le_one n (p ^ 1)
    · intro k hk hk1
      have hk2 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hsq ((by ring : p * p = p ^ 2) ▸ Nat.pow_le_pow_right hp.pos hk2))]; simp
    · intro h; exact False.elim (h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))

private lemma factorization_choose_eq_zero_of_two_thirds {p n : ℕ} (hp : Nat.Prime p)
    (hn5 : 5 ≤ n) (hlow : 2 * n < 3 * p) (hhi : p ≤ n) : ((2 * n).choose n).factorization p = 0 := by
  have hsq : 2 * n < p * p := by nlinarith
  rw [factorization_central_binom hp n]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk1 := (Finset.mem_Ico.mp hk).1
  by_cases hkeq : k = 1
  · subst hkeq; rw [pow_one]
    have h1 : n / p = 1 := le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))) ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
    have h2 : (2 * n) / p = 2 := le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))) ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
    rw [h1, h2]; rfl
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hsq ((by ring : p * p = p ^ 2) ▸ Nat.pow_le_pow_right hp.pos (by omega)))]; simp

private def primorial (m : ℕ) : ℕ := ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p

private lemma prime_dvd_factorial_iff {p : ℕ} (hp : Nat.Prime p) : ∀ n : ℕ, p ∣ n.factorial ↔ p ≤ n
  | 0 => by simp only [Nat.factorial_zero, Nat.dvd_one, Nat.le_zero]; have := hp.two_le; omega
  | n + 1 => by
    rw [Nat.factorial_succ, hp.dvd_mul, prime_dvd_factorial_iff hp n]
    exact ⟨fun h => h.elim (Nat.le_of_dvd (Nat.succ_pos n)) (by omega),
      fun hle => if heq : p = n + 1 then Or.inl (heq ▸ dvd_rfl) else Or.inr (by omega)⟩

private lemma prime_of_trial_div {p k : ℕ} (hp : 2 ≤ p) (hk : p < k * k) (hdiv : ∀ d ∈ Finset.Ico 2 k, ¬ d ∣ p) :
    Nat.Prime p := Nat.prime_def_lt'.mpr ⟨hp, fun m hm2 hmlt ⟨q, hq⟩ =>
  if hmk : m < k then hdiv m (Finset.mem_Ico.mpr ⟨hm2, hmk⟩) ⟨q, hq⟩
  else hdiv q (Finset.mem_Ico.mpr ⟨by by_contra h; rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> omega, by nlinarith⟩) ⟨m, by linarith⟩⟩

private lemma prod_primes_dvd_of_dvd {S : Finset ℕ} {N : ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : Nat.Prime a := hprime a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpp : Nat.Prime p := hprime p (Finset.mem_insert_of_mem hp)
      exact (Nat.coprime_primes hpa hpp).mpr (fun heq => ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma primorial_le_four_pow : ∀ m : ℕ, primorial m ≤ 4 ^ m := fun m => by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm2 : m ≤ 2
    · interval_cases m <;> decide
    · rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hnotp : ¬ Nat.Prime m := fun hp => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ⟨k, by omega⟩; omega
        have hEq : primorial m = primorial (m - 1) := by
          unfold primorial
          rw [show m + 1 = (m - 1 + 1) + 1 by omega, Finset.range_add_one, Finset.filter_insert, show m - 1 + 1 = m by omega, if_neg hnotp]
        rw [hEq]; exact (ih (m - 1) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsplit : (Finset.range (m + 1)).filter Nat.Prime =
            (Finset.range (k + 2)).filter Nat.Prime ∪ (Finset.Ico (k + 2) (2 * k + 2)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          exact ⟨fun ⟨hlt, hp⟩ => by by_cases hpk : p < k + 2; exact Or.inl ⟨hpk, hp⟩; exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩,
                 fun h => h.elim (fun ⟨hlt, hp⟩ => ⟨by omega, hp⟩) (fun ⟨⟨_, hlt⟩, hp⟩ => ⟨by omega, hp⟩)⟩
        have hdisj : Disjoint ((Finset.range (k + 2)).filter Nat.Prime) ((Finset.Ico (k + 2) (2 * k + 2)).filter Nat.Prime) :=
          Finset.disjoint_left.mpr fun p h1 h2 => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
        have hdvd_choose : (∏ p ∈ (Finset.Ico (k + 2) (2 * k + 2)).filter Nat.Prime, p) ∣ (2 * k + 1).choose k := by
          refine prod_primes_dvd_of_dvd (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
          have hpp := (Finset.mem_filter.mp hp).2
          have hb := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
          have hrel : (2 * k + 1).choose k * k.factorial * (k + 1).factorial = (2 * k + 1).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
            rwa [show 2 * k + 1 - k = k + 1 by omega] at this
          have hp_fac : p ∣ (2 * k + 1).factorial := (prime_dvd_factorial_iff hpp _).mpr (by omega)
          rw [← hrel] at hp_fac
          rcases hpp.dvd_mul.mp hp_fac with hleft | hr
          · rcases hpp.dvd_mul.mp hleft with hc | hkf
            · exact hc
            · exfalso; have := (prime_dvd_factorial_iff hpp _).mp hkf; omega
          · exfalso; have := (prime_dvd_factorial_iff hpp _).mp hr; omega
        have hchoose_le : (2 * k + 1).choose k ≤ 4 ^ k := by
          have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
            have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega); rwa [show 2 * k + 1 - k = k + 1 by omega] at this
          have hsum := Nat.sum_range_choose (2 * k + 1)
          have hpair : (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) ≤ ∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i := by
            have hle := Finset.sum_le_sum_of_subset (f := fun i => (2 * k + 1).choose i)
              (show ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) from fun i hi => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rw [Finset.mem_range]; omega)
            rwa [Finset.sum_pair (by omega)] at hle
          have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
          rw [show 2 * k + 2 = 2 * k + 1 + 1 from rfl, hsum, hpow] at hpair; omega
        have hprod2_le := (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd_choose).trans hchoose_le
        unfold primorial at *
        rw [hsplit, Finset.prod_union hdisj, hk]
        exact (Nat.mul_le_mul (ih (k + 1) (by omega)) hprod2_le).trans_eq (by rw [← pow_add]; congr 1; omega)

private lemma four_pow_le_two_mul_choose {n : ℕ} (hn : 1 ≤ n) : 4 ^ n ≤ 2 * n * (2 * n).choose n := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 4 ^ n := by rw [Nat.sum_range_choose, pow_mul]; norm_num
  have hsplit : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k =
      (2 * n).choose 0 + (2 * n).choose (2 * n) + ∑ k ∈ Finset.Ico 1 (2 * n), (2 * n).choose k := by
    have hset : Finset.range (2 * n + 1) = insert 0 (insert (2 * n) (Finset.Ico 1 (2 * n))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]; ring
  have hmid : ∀ k, (2 * n).choose k ≤ (2 * n).choose n := fun k => by
    simpa [Nat.mul_div_right _ (by norm_num : 0 < 2)] using Nat.choose_le_middle k (2 * n)
  have hinner : ∑ k ∈ Finset.Ico 1 (2 * n), (2 * n).choose k ≤ (2 * n - 1) * (2 * n).choose n :=
    (Finset.sum_le_sum fun k _ => hmid k).trans (by simp)
  have hge2 : 2 ≤ (2 * n).choose n := by have := hmid 1; rw [Nat.choose_one_right] at this; omega
  rw [← hsum, hsplit, Nat.choose_zero_right, Nat.choose_self]
  have hmul : (2 * n - 1) * (2 * n).choose n + (2 * n).choose n = 2 * n * (2 * n).choose n := by
    calc _ = (2 * n - 1 + 1) * (2 * n).choose n := by ring
      _ = _ := by rw [show 2 * n - 1 + 1 = 2 * n by omega]
  omega

private lemma add_one_pow_seven_lt_two_pow : ∀ s : ℕ, 40 ≤ s → (s + 1) ^ 7 < 2 ^ s := fun s hs => by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 7 ≤ 2 * (k + 1) ^ 7 := by
      have h1 : 41 ≤ k + 1 := by omega
      rw [show (k + 2) ^ 7 = (k + 1) ^ 7 + 7 * (k + 1) ^ 6 + 21 * (k + 1) ^ 5 + 35 * (k + 1) ^ 4 +
          35 * (k + 1) ^ 3 + 21 * (k + 1) ^ 2 + 7 * (k + 1) + 1 by ring]
      have p2 : 7 * (k + 1) + 1 ≤ (k + 1) ^ 2 := by nlinarith
      have p3 : 22 * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by nlinarith
      have p4 : 36 * (k + 1) ^ 3 ≤ (k + 1) ^ 4 := by nlinarith
      have p5 : 36 * (k + 1) ^ 4 ≤ (k + 1) ^ 5 := by nlinarith
      have p6 : 22 * (k + 1) ^ 5 ≤ (k + 1) ^ 6 := by nlinarith
      have p7 : 8 * (k + 1) ^ 6 ≤ (k + 1) ^ 7 := by nlinarith
      omega
    calc (k + 1 + 1) ^ 7 = (k + 2) ^ 7 := by ring
      _ ≤ 2 * (k + 1) ^ 7 := hstep
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

theorem bertrand_postulate {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n := by
  by_cases hsmall : n < 800
  · by_cases h1 : n < 2; · exact ⟨2, by decide, by omega, by omega⟩
    by_cases h2 : n < 3; · exact ⟨3, by decide, by omega, by omega⟩
    by_cases h3 : n < 5; · exact ⟨5, by decide, by omega, by omega⟩
    by_cases h4 : n < 7; · exact ⟨7, by decide, by omega, by omega⟩
    by_cases h5 : n < 13; · exact ⟨13, by decide, by omega, by omega⟩
    by_cases h6 : n < 23; · exact ⟨23, by decide, by omega, by omega⟩
    by_cases h7 : n < 43; · exact ⟨43, by decide, by omega, by omega⟩
    by_cases h8 : n < 83; · exact ⟨83, by decide, by omega, by omega⟩
    by_cases h9 : n < 163; · exact ⟨163, prime_of_trial_div (k := 13) (by omega) (by omega) (by decide), by omega, by omega⟩
    by_cases h10 : n < 317; · exact ⟨317, prime_of_trial_div (k := 18) (by omega) (by omega) (by decide), by omega, by omega⟩
    by_cases h11 : n < 631; · exact ⟨631, prime_of_trial_div (k := 26) (by omega) (by omega) (by decide), by omega, by omega⟩
    exact ⟨1259, prime_of_trial_div (k := 36) (by omega) (by omega) (by decide), by omega, by omega⟩
  · have hn800 : 800 ≤ n := by omega
    by_contra hnone; push_neg at hnone
    let C := (2 * n).choose n
    have hC_ne : C ≠ 0 := (Nat.choose_pos (by omega)).ne'
    let s := Nat.sqrt (2 * n)
    have hs40 : 40 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs_sq_le : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
    have h2n_lt_s1 : 2 * n < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (2 * n)
    have hsupp_bound : ∀ p ∈ C.factorization.support, Nat.Prime p ∧ p ≤ 2 * n / 3 := by
      intro p hp_mem
      have hpp := Nat.prime_of_mem_primeFactors hp_mem
      have hdvdC := Nat.dvd_of_mem_primeFactors hp_mem
      have hple2n : p ≤ 2 * n := (prime_dvd_factorial_iff hpp _).mp <| by
        have hrel : C * n.factorial * n.factorial = (2 * n).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
          rwa [show 2 * n - n = n by omega] at this
        rw [← hrel]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvdC _) _
      have hplen : p ≤ n := le_of_not_gt fun hgt => absurd (hnone p hpp hgt) (not_lt.mpr hple2n)
      have h3p : 3 * p ≤ 2 * n := le_of_not_gt fun hgt =>
        (Finsupp.mem_support_iff.mp hp_mem) (factorization_choose_eq_zero_of_two_thirds hpp (by omega) hgt hplen)
      exact ⟨hpp, (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr (by linarith)⟩
    let A := C.factorization.support.filter (fun p => p ≤ s)
    let B := C.factorization.support.filter (fun p => s < p)
    have hC_prod : C = (∏ p ∈ A, p ^ C.factorization p) * (∏ p ∈ B, p ^ C.factorization p) := by
      have h1 := Nat.factorization_prod_pow_eq_self hC_ne; rw [Finsupp.prod] at h1
      conv_lhs => rw [← h1]
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hA hB => by
        have := (Finset.mem_filter.mp hA).2; have := (Finset.mem_filter.mp hB).2; omega
      have hunion : A ∪ B = C.factorization.support := by
        ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hle : p ≤ s <;> [left; right] <;> exact ⟨h, by omega⟩⟩
      rw [← Finset.prod_union hdisj, hunion]
    have hA_le : ∏ p ∈ A, p ^ C.factorization p ≤ (2 * n) ^ s := by
      have hcardA : A.card ≤ s := by
        have hsub : A ⊆ Finset.Ico 1 (s + 1) := fun p hp =>
          Finset.mem_Ico.mpr ⟨(hsupp_bound p (Finset.mem_filter.mp hp).1).1.pos, by have := (Finset.mem_filter.mp hp).2; omega⟩
        have := Finset.card_le_card hsub; rw [Nat.card_Ico] at this; omega
      exact (Finset.prod_le_prod' fun p hp => pow_factorization_choose_le (hsupp_bound p (Finset.mem_filter.mp hp).1).1 (by omega)).trans
        (by simpa using Nat.pow_le_pow_right (by omega) hcardA)
    have hB_le : ∏ p ∈ B, p ^ C.factorization p ≤ 4 ^ (2 * n / 3) := by
      have hterm : ∀ p ∈ B, p ^ C.factorization p ≤ p := fun p hp => by
        have hpp := (hsupp_bound p (Finset.mem_filter.mp hp).1).1
        have hgt := (Finset.mem_filter.mp hp).2
        have hv1 := factorization_choose_le_one_of_sq_gt hpp (by nlinarith : 2 * n < p * p)
        simpa using Nat.pow_le_pow_right hpp.pos hv1
      have hsubB : B ⊆ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hsupp_bound p (Finset.mem_filter.mp hp).1).2; omega),
          (hsupp_bound p (Finset.mem_filter.mp hp).1).1⟩
      exact (Finset.prod_le_prod' hterm).trans <|
        (Finset.prod_le_prod_of_subset_of_one_le' hsubB fun p hp _ => (Finset.mem_filter.mp hp).2.pos).trans
          (primorial_le_four_pow (2 * n / 3))
    have hmain_le : 4 ^ n ≤ (2 * n) ^ (1 + s) * 4 ^ (2 * n / 3) := by
      calc 4 ^ n ≤ 2 * n * C := four_pow_le_two_mul_choose (by omega)
        _ = 2 * n * ((∏ p ∈ A, p ^ C.factorization p) * (∏ p ∈ B, p ^ C.factorization p)) := by conv_lhs => rw [hC_prod]
        _ ≤ 2 * n * ((2 * n) ^ s * 4 ^ (2 * n / 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hA_le hB_le)
        _ = (2 * n) ^ (1 + s) * 4 ^ (2 * n / 3) := by rw [pow_add, pow_one]; ring
    have hcube : 4 ^ (3 * n) ≤ (2 * n) ^ (3 * (1 + s)) * 4 ^ (2 * n) := by
      have h3 := Nat.pow_le_pow_left hmain_le 3
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h3
      calc 4 ^ (3 * n) = 4 ^ (n * 3) := by rw [mul_comm]
        _ ≤ (2 * n) ^ ((1 + s) * 3) * 4 ^ (2 * n / 3 * 3) := h3
        _ ≤ (2 * n) ^ (3 * (1 + s)) * 4 ^ (2 * n) := by
            rw [mul_comm (1 + s) 3]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ 3))
    have hstrict : (2 * n) ^ (3 * (1 + s)) < 4 ^ n := by
      calc (2 * n) ^ (3 * (1 + s))
          ≤ ((s + 1) ^ 2) ^ (3 * (1 + s)) := Nat.pow_le_pow_left h2n_lt_s1.le _
        _ = (s + 1) ^ (6 * (1 + s)) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (s + 1) ^ (7 * s) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = ((s + 1) ^ 7) ^ s := by rw [pow_mul]
        _ < (2 ^ s) ^ s := Nat.pow_lt_pow_left (add_one_pow_seven_lt_two_pow s hs40) (by omega)
        _ = 2 ^ (s * s) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) hs_sq_le
        _ = 4 ^ n := by rw [pow_mul]; norm_num
    have hcontra : 4 ^ (3 * n) < 4 ^ (3 * n) :=
      lt_of_le_of_lt hcube <| (Nat.mul_lt_mul_of_pos_right hstrict (by positivity)).trans_eq (by rw [← pow_add]; congr 1; ring)
    exact lt_irrefl _ hcontra

-- Section 2: Lemma 7 (Bertrand Prime Bracket) and Elementary Exp/Log Bounds

theorem lemma7_bertrand_bracket {q : ℕ} (hq : 6 ≤ q) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ ((q : ℝ) + 1) / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ) := by
  have hn : 1 ≤ q / 2 := by omega
  obtain ⟨p, hp, hgt, hle⟩ := bertrand_postulate hn
  have hp5 : 5 ≤ p := by
    have hgt3 : 3 < p := by omega
    by_contra hlt5
    have hp4 : p = 4 := by omega
    subst hp4
    exact absurd hp (by decide)
  have hle_q : p ≤ q := by omega
  have hlow : q + 1 ≤ 2 * p := by omega
  refine ⟨p, hp, hp5, ?_, ?_⟩
  · have hlow' : (q : ℝ) + 1 ≤ 2 * (p : ℝ) := by exact_mod_cast hlow
    linarith
  · exact_mod_cast hle_q

theorem lemma7_block_prime {d m : ℕ} (hd : 36 ≤ d) (hm1 : 1 ≤ m) (hmM : m ≤ d / 36) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧
      (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.sqrt ((d : ℝ) / (m : ℝ)) ∧
      (d : ℝ) / 4 < (m : ℝ) * (p : ℝ) ^ 2 ∧
      m * (p * p) ≤ d := by
  have hdm36 : 36 ≤ d / m := by
    have hm36 : 36 * m ≤ d := by
      have := Nat.div_mul_le_self d 36
      nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  let q := Nat.sqrt (d / m)
  have hq6 : 6 ≤ q := by
    rw [Nat.le_sqrt]
    omega
  obtain ⟨p, hp, hp5, hlow, hhi⟩ := lemma7_bertrand_bracket hq6
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq_sq_le : q * q ≤ d / m := Nat.sqrt_le (d / m)
  have hdm_lt : d / m < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (d / m)
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt ((d : ℝ) / (m : ℝ)) := by
    have hq2 : (q : ℝ) ^ 2 ≤ (d : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hnat : q * q * m ≤ d := le_trans (Nat.mul_le_mul_right m hq_sq_le) (Nat.div_mul_le_self d m)
      have hcast : ((q * q * m : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    rw [← Real.sqrt_sq (Nat.cast_nonneg q)]
    exact Real.sqrt_le_sqrt hq2
  have hsqrt_lt_q1 : Real.sqrt ((d : ℝ) / (m : ℝ)) < (q : ℝ) + 1 := by
    have hlt2 : (d : ℝ) / (m : ℝ) < ((q : ℝ) + 1) ^ 2 := by
      rw [div_lt_iff₀ hm_pos]
      have hnat : d < (q + 1) * (q + 1) * m := by
        have hdiv := Nat.div_add_mod d m
        have hmod := Nat.mod_lt d (show 0 < m by omega)
        have hq1 : d / m + 1 ≤ (q + 1) * (q + 1) := hdm_lt
        nlinarith
      have hcast : (d : ℝ) < (((q + 1) * (q + 1) * m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt2
  have hp_gt : (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ)) < (p : ℝ) := by linarith
  have hp_le : (p : ℝ) ≤ Real.sqrt ((d : ℝ) / (m : ℝ)) := le_trans hhi hq_le_sqrt
  have hmp2_gt : (d : ℝ) / 4 < (m : ℝ) * (p : ℝ) ^ 2 := by
    have hsq : ((1 / 2 : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ))) ^ 2 < (p : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg ((d : ℝ) / (m : ℝ))]) hp_gt
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_lt_mul_of_pos_left hsq hm_pos
    have hsimp : (m : ℝ) * ((1 / 2 : ℝ) ^ 2 * ((d : ℝ) / (m : ℝ))) = (d : ℝ) / 4 := by
      field_simp [hm_pos.ne']
      ring
    linarith
  have hmp2_le : m * (p * p) ≤ d := by
    have hp_le_q : p ≤ q := by exact_mod_cast hhi
    have hpp : p * p ≤ q * q := Nat.mul_le_mul hp_le_q hp_le_q
    calc m * (p * p) ≤ m * (q * q) := Nat.mul_le_mul_left m hpp
      _ ≤ m * (d / m) := Nat.mul_le_mul_left m hq_sq_le
      _ ≤ d := Nat.mul_div_le d m
  exact ⟨p, hp, hp5, hp_gt, hp_le, hmp2_gt, hmp2_le⟩

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ) = 8 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  norm_num [Nat.factorial] at hb
  linarith [(abs_le.mp hb).2]

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact exp_one_lt_three

lemma log_three_lt_two : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h2 := two_lt_exp_one
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith

-- Section 3: Main Theorem (Theorem 1 — Finite-T and Asymptotic liminf Bounds)

private lemma theorem1_case4_params {d K : ℕ} (hd : 36 ≤ d) (hK3d : 3 * d ≤ K) (hK_hi : K ≤ 2 ^ d)
    (pFun : ℕ → ℕ)
    (hpFun_spec : ∀ m, 1 ≤ m → m ≤ d / 36 →
      Nat.Prime (pFun m) ∧ 5 ≤ pFun m ∧ (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ)) < (pFun m : ℝ) ∧
      (pFun m : ℝ) ≤ Real.sqrt ((d : ℝ) / (m : ℝ)) ∧ (d : ℝ) / 4 < (m : ℝ) * (pFun m : ℝ) ^ 2 ∧
      m * (pFun m * pFun m) ≤ d)
    (hcase4 : (pFun 1) ^ 3 ≤ K - d) :
    ∃ (m p : ℕ), 1 ≤ m ∧ Nat.Prime p ∧ 5 ≤ p ∧ m * (p * p) ≤ d ∧ p * p < p ^ 3 ∧ (p ^ 3) ^ m + d ≤ K ∧
      (1 / 144 : ℝ) * (d : ℝ) * Real.log ((K : ℝ) / (d : ℝ)) ≤
        (m : ℝ) ^ 2 * (p : ℝ) ^ 2 * Real.log (((p ^ 3 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hK_lo : d ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKd_ge3 : (3 : ℝ) ≤ (K : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by exact_mod_cast hK3d)
  have hlog_gt1 : 1 < Real.log ((K : ℝ) / (d : ℝ)) := by linarith [Real.log_le_log (by norm_num) hKd_ge3, one_lt_log_three]
  let M : ℕ := d / 36
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  let S : Finset ℕ := (Finset.Icc 1 M).filter (fun m => (pFun m) ^ (3 * m) ≤ K - d)
  have h1mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩, by simpa using hcase4⟩
  obtain ⟨mStar, hmStar_eq_max⟩ : ∃ m, m = S.max' ⟨1, h1mem⟩ := ⟨_, rfl⟩
  have hmStar_mem : mStar ∈ S := hmStar_eq_max ▸ Finset.max'_mem S ⟨1, h1mem⟩
  have hmStar_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmStar_mem).1
  have hmStar_le_Kd : (pFun mStar) ^ (3 * mStar) ≤ K - d := (Finset.mem_filter.mp hmStar_mem).2
  have hpStar := hpFun_spec mStar hmStar_Icc.1 hmStar_Icc.2
  obtain ⟨pStar, hpStar_eq⟩ : ∃ p, p = pFun mStar := ⟨_, rfl⟩
  rw [← hpStar_eq] at hmStar_le_Kd hpStar
  have hpStar_pos : (0 : ℝ) < pStar := by exact_mod_cast hpStar.1.pos
  have hK₀_gt : pStar * pStar < pStar ^ 3 := by nlinarith only [hpStar.2.1, show pStar ^ 3 = pStar * pStar * pStar by ring]
  have hK_ge : (pStar ^ 3) ^ mStar + d ≤ K := by rw [← pow_mul]; omega
  refine ⟨mStar, pStar, hmStar_Icc.1, hpStar.1, hpStar.2.1, hpStar.2.2.2.2.2, hK₀_gt, hK_ge, ?_⟩
  rw [show Real.log (((pStar ^ 3 : ℕ) : ℝ) / (pStar : ℝ) ^ 2) = Real.log (pStar : ℝ) by
    push_cast; rw [show (pStar : ℝ) ^ 3 / (pStar : ℝ) ^ 2 = (pStar : ℝ) by field_simp [hpStar_pos.ne']]]
  by_cases hm_lt : mStar < M
  · have hm1_leM : mStar + 1 ≤ M := hm_lt
    have hm1_ge1 : 1 ≤ mStar + 1 := by omega
    have hKd_lt : K - d < (pFun (mStar + 1)) ^ (3 * (mStar + 1)) := lt_of_not_ge fun hle => by
      have := Finset.le_max' S (mStar + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1_ge1, hm1_leM⟩, hle⟩); omega
    have hpNext := hpFun_spec (mStar + 1) hm1_ge1 hm1_leM
    obtain ⟨pNext, hpNext_eq⟩ : ∃ p, p = pFun (mStar + 1) := ⟨_, rfl⟩
    rw [← hpNext_eq] at hKd_lt hpNext
    have hpNext_pos : (0 : ℝ) < pNext := by exact_mod_cast hpNext.1.pos
    have hmStar_pos : (0 : ℝ) < mStar := by exact_mod_cast hmStar_Icc.1
    have hd_4m_gt9 : (9 : ℝ) < (d : ℝ) / (4 * (mStar : ℝ)) := (lt_div_iff₀ (by positivity)).mpr <| by
      have hnat : 36 * mStar < d := by have := Nat.div_mul_le_self d 36; dsimp only [M] at hm1_leM; omega
      have hcast : ((36 * mStar : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith only [hcast]
    have hlog_pStar_gt : (1 / 2 : ℝ) * Real.log ((d : ℝ) / (4 * (mStar : ℝ))) < Real.log (pStar : ℝ) := by
      have h1 : Real.log ((d : ℝ) / (4 * (mStar : ℝ))) < Real.log ((pStar : ℝ) ^ 2) :=
        Real.log_lt_log (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by linarith only [hpStar.2.2.2.2.1]))
      rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1]
    have hlog_pStar_gt9 : (1 / 2 : ℝ) * Real.log 9 < Real.log (pStar : ℝ) := by
      linarith only [Real.log_lt_log (by norm_num) hd_4m_gt9, hlog_pStar_gt]
    have hlog_pNext_lt : Real.log (pNext : ℝ) < 2 * Real.log (pStar : ℝ) := by
      have h1 : (pNext : ℝ) ^ 2 ≤ (d : ℝ) / ((mStar + 1 : ℕ) : ℝ) := by
        have hsq := sq_le_sq' (by linarith only [hpNext_pos, Real.sqrt_nonneg ((d : ℝ) / ((mStar + 1 : ℕ) : ℝ))]) hpNext.2.2.2.1
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have h2 : (d : ℝ) / ((mStar + 1 : ℕ) : ℝ) < (d : ℝ) / (mStar : ℝ) :=
        div_lt_div_of_pos_left hd_pos hmStar_pos (by push_cast; linarith only [])
      have h3 : (pNext : ℝ) ^ 2 < 4 * ((d : ℝ) / (4 * (mStar : ℝ))) := by
        linarith only [h1, h2, show 4 * ((d : ℝ) / (4 * (mStar : ℝ))) = (d : ℝ) / (mStar : ℝ) by field_simp [hmStar_pos.ne']]
      have hlog1 := Real.log_lt_log (by positivity) h3
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog1; push_cast at hlog1
      linarith only [hlog1, Real.log_lt_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 9), hlog_pStar_gt, hlog_pStar_gt9]
    have hlog_Kd_lt : Real.log ((K - d : ℕ) : ℝ) < 12 * (mStar : ℝ) * Real.log (pStar : ℝ) := by
      have h1 : Real.log ((K - d : ℕ) : ℝ) < Real.log ((pNext : ℝ) ^ (3 * (mStar + 1))) :=
        Real.log_lt_log (by exact_mod_cast (show 0 < K - d by omega)) (by exact_mod_cast hKd_lt)
      rw [Real.log_pow] at h1
      have h3m : ((3 * (mStar + 1) : ℕ) : ℝ) ≤ 6 * (mStar : ℝ) := by
        simpa using (show ((3 * (mStar + 1) : ℕ) : ℝ) ≤ ((6 * mStar : ℕ) : ℝ) by exact_mod_cast (show 3 * (mStar + 1) ≤ 6 * mStar by omega))
      have h2 := mul_le_mul_of_nonneg_right h3m (Real.log_nonneg (show (1 : ℝ) ≤ (pNext : ℝ) by exact_mod_cast (show 1 ≤ pNext by omega)))
      have h3 := mul_lt_mul_of_pos_left hlog_pNext_lt (by positivity : 0 < 6 * (mStar : ℝ))
      linarith only [h1, h2, h3]
    have hKd_gt_div : (K : ℝ) / (d : ℝ) < ((K - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub hK_lo, div_lt_iff₀ hd_pos]
      nlinarith only [show 3 * (d : ℝ) ≤ K by exact_mod_cast hK3d, show (2 : ℝ) ≤ d by exact_mod_cast (show 2 ≤ d by omega)]
    have hmlog_gt : (1 / 12 : ℝ) * Real.log ((K : ℝ) / (d : ℝ)) < (mStar : ℝ) * Real.log (pStar : ℝ) := by
      linarith only [lt_trans (Real.log_lt_log (by positivity) hKd_gt_div) hlog_Kd_lt]
    have hprod := mul_le_mul hpStar.2.2.2.2.1.le hmlog_gt.le (by linarith only [hlog_gt1]) (by positivity)
    rw [show ((mStar : ℝ) * (pStar : ℝ) ^ 2) * ((mStar : ℝ) * Real.log (pStar : ℝ)) = (mStar : ℝ) ^ 2 * (pStar : ℝ) ^ 2 * Real.log (pStar : ℝ) by ring,
        show ((d : ℝ) / 4) * ((1 / 12 : ℝ) * Real.log ((K : ℝ) / (d : ℝ))) = (1 / 48 : ℝ) * (d : ℝ) * Real.log ((K : ℝ) / (d : ℝ)) by ring] at hprod
    linarith only [hprod, mul_nonneg hd_pos.le (by linarith only [hlog_gt1] : 0 ≤ Real.log ((K : ℝ) / (d : ℝ)))]
  · have hmStar_eq : mStar = M := le_antisymm hmStar_Icc.2 (Nat.le_of_not_lt hm_lt)
    have hM_gt : (d : ℝ) / 72 < (mStar : ℝ) := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 72)).mpr <| by
      rw [hmStar_eq]
      have hnat : d < 72 * M := by have := Nat.div_add_mod d 36; have := Nat.mod_lt d (by norm_num : 0 < 36); dsimp only [M] at *; omega
      have hcast : (d : ℝ) < ((72 * M : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linarith only [hcast]
    have hlog_pStar_gt : 2 * Real.log 2 < Real.log (pStar : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ 2) < Real.log (pStar : ℝ) :=
        Real.log_lt_log (by norm_num) (by linarith only [show (4 : ℝ) < pStar by exact_mod_cast (show 4 < pStar by omega)])
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlogKd_lt : Real.log ((K : ℝ) / (d : ℝ)) < (d : ℝ) * Real.log 2 := by
      have h1 := Real.log_lt_log (div_pos hK_pos hd_pos)
        (lt_of_lt_of_le (div_lt_self hK_pos (by exact_mod_cast (show 1 < d by omega))) (by exact_mod_cast hK_hi : (K : ℝ) ≤ (2 : ℝ) ^ d))
      rwa [Real.log_pow] at h1
    have hstep1 := mul_lt_mul'' hM_gt hpStar.2.2.2.2.1 (by positivity) (by positivity)
    have hstep2 := mul_lt_mul'' hstep1 hlog_pStar_gt (by positivity) (by linarith only [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
    rw [show (d : ℝ) / 72 * ((d : ℝ) / 4) * (2 * Real.log 2) = (1 / 144 : ℝ) * (d : ℝ) * ((d : ℝ) * Real.log 2) by ring,
        show (mStar : ℝ) * ((mStar : ℝ) * (pStar : ℝ) ^ 2) * Real.log (pStar : ℝ) = (mStar : ℝ) ^ 2 * (pStar : ℝ) ^ 2 * Real.log (pStar : ℝ) by ring] at hstep2
    linarith only [hstep2, mul_lt_mul_of_pos_left hlogKd_lt (by positivity : (0 : ℝ) < (1 / 144) * (d : ℝ))]

theorem theorem1_finite_T.{u} {d K : ℕ} (hd : 2 ≤ d) (hK_lo : d ≤ K) (hK_hi : K ≤ 2 ^ d) :
    ∃ X : ActionSet d K, ∀ T : ℕ, d ^ 2 ≤ T →
      (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) *
        Real.sqrt (T : ℝ) ≤
        minimaxRegret.{u} (by omega : 1 ≤ K) X T := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  -- Helper for Cases 1 and 2 via Theorem A whenever max 1 (log (K/d)) ≤ 36
  have hfromA : max 1 (Real.log ((K : ℝ) / (d : ℝ))) ≤ 36 →
      ∃ X : ActionSet d K, ∀ T : ℕ, d ^ 2 ≤ T →
        (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) * Real.sqrt (T : ℝ) ≤
          minimaxRegret.{u} (by omega : 1 ≤ K) X T := fun hmax_le => by
    refine ⟨simplexActionSet d K hd hK_lo, fun T hT => (le_trans ?_ (theoremA_simplex_lower_bound.{u} hd hK_lo hT))⟩
    have hsqrt_le : Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) ≤ 6 * Real.sqrt (d : ℝ) := by
      calc Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ))))
          ≤ Real.sqrt (36 * (d : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt 36 * Real.sqrt (d : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 6 * Real.sqrt (d : ℝ) := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hconst : (1 / 400 : ℝ) * 6 ≤ Real.sqrt 6 / 32 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 400) * 6),
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 6 / 32)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    conv_rhs => rw [Real.sqrt_mul hd_pos.le]
    have h1 : (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) ≤ (Real.sqrt 6 / 32 : ℝ) * Real.sqrt (d : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 1 / 400),
                mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg (d : ℝ))]
    linarith [mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (T : ℝ))]
  -- Case 1: 2 ≤ d < 36
  by_cases hd36 : d < 36
  · refine hfromA (max_le (by norm_num) ?_)
    have hKd : (K : ℝ) / (d : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      rw [div_le_iff₀ hd_pos]
      have h2d : 2 ^ d = 2 ^ (d - 1) * 2 := by conv_lhs => rw [show d = d - 1 + 1 by omega]; rw [pow_succ]
      exact_mod_cast (hK_hi.trans (h2d ▸ Nat.mul_le_mul_left _ hd))
    have h1 := Real.log_le_log (by positivity) hKd
    rw [Real.log_pow] at h1
    nlinarith [show ((d - 1 : ℕ) : ℝ) ≤ 34 by exact_mod_cast (show d - 1 ≤ 34 by omega),
               (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le, log_two_lt_one]
  have hd36' : 36 ≤ d := by omega
  -- Case 2: 36 ≤ d and K < 3 * d
  by_cases hK3d : K < 3 * d
  · refine hfromA (max_le (by norm_num) ?_)
    have hKd : (K : ℝ) / (d : ℝ) < 3 := (div_lt_iff₀ hd_pos).mpr (by exact_mod_cast hK3d)
    linarith [Real.log_lt_log (by positivity) hKd, log_three_lt_two]
  -- Remaining cases: 36 ≤ d and 3 * d ≤ K ≤ 2 ^ d
  have hK3d' : 3 * d ≤ K := by omega
  have hKd_ge3 : (3 : ℝ) ≤ (K : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by exact_mod_cast hK3d')
  have hlog_gt1 : 1 < Real.log ((K : ℝ) / (d : ℝ)) := by
    linarith [Real.log_le_log (by norm_num) hKd_ge3, one_lt_log_three]
  have hmax_eq : max 1 (Real.log ((K : ℝ) / (d : ℝ))) = Real.log ((K : ℝ) / (d : ℝ)) := max_eq_right hlog_gt1.le
  let M : ℕ := d / 36
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  let pFun : ℕ → ℕ := fun m => if h : 1 ≤ m ∧ m ≤ M then Classical.choose (lemma7_block_prime hd36' h.1 h.2) else 5
  have hpFun_spec : ∀ m, 1 ≤ m → m ≤ d / 36 →
      Nat.Prime (pFun m) ∧ 5 ≤ pFun m ∧
      (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ)) < (pFun m : ℝ) ∧
      (pFun m : ℝ) ≤ Real.sqrt ((d : ℝ) / (m : ℝ)) ∧
      (d : ℝ) / 4 < (m : ℝ) * (pFun m : ℝ) ^ 2 ∧
      m * (pFun m * pFun m) ≤ d := fun m hm1 hmM => by
    dsimp only [pFun]; rw [dif_pos ⟨hm1, hmM⟩]; exact Classical.choose_spec (lemma7_block_prime hd36' hm1 hmM)
  have hfromB : ∀ (m p K₀ : ℕ) (hm : 1 ≤ m) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
      (hmp : m * (p * p) ≤ d) (hK₀_gt : p * p < K₀) (hK₀_le : K₀ ≤ p ^ 3) (hK_ge : K₀ ^ m + d ≤ K),
      (1 / 144 : ℝ) * (d : ℝ) * Real.log ((K : ℝ) / (d : ℝ)) ≤
        (m : ℝ) ^ 2 * (p : ℝ) ^ 2 * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) →
      ∃ X : ActionSet d K, ∀ T : ℕ, d ^ 2 ≤ T →
        (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) * Real.sqrt (T : ℝ) ≤
          minimaxRegret.{u} (by omega : 1 ≤ K) X T := by
    intro m p K₀ hm hp hp5 hmp hK₀_gt hK₀_le hK_ge hkey
    refine ⟨productCodeActionSet d K m p K₀ hd hm hp hp5 hmp hK₀_le hK_ge, fun T hT => ?_⟩
    have hB := theoremB_product_code_lower_bound.{u} hd hK_hi hm hp hp5 hmp hK₀_gt hK₀_le hK_ge hT
    rw [hmax_eq]
    have hK₀_gt' : (p : ℝ) ^ 2 < (K₀ : ℝ) := by simpa [sq] using (show ((p * p : ℕ) : ℝ) < K₀ by exact_mod_cast hK₀_gt)
    have hlogK₀ : 0 ≤ Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2) := (Real.log_pos ((one_lt_div (by positivity)).mpr hK₀_gt')).le
    have hsqrt_step : (1 / 12 : ℝ) * Real.sqrt ((d : ℝ) * Real.log ((K : ℝ) / (d : ℝ))) ≤
        (m : ℝ) * (p : ℝ) * Real.sqrt (Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 12) * Real.sqrt ((d : ℝ) * Real.log ((K : ℝ) / (d : ℝ)))),
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (m : ℝ) * (p : ℝ) * Real.sqrt (Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2)))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hd_pos.le (by linarith)), Real.sq_sqrt hlogK₀]
      linarith
    have hmul : (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * Real.log ((K : ℝ) / (d : ℝ))) * Real.sqrt (T : ℝ) ≤
        (3 / 100 : ℝ) * (m : ℝ) * (p : ℝ) * Real.sqrt ((T : ℝ) * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg T)]
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_step (by norm_num : (0 : ℝ) ≤ 3 / 100))
                  (Real.sqrt_nonneg (T : ℝ))]
    exact le_trans hmul hB.le
  let p₁ := pFun 1
  have hp₁ := hpFun_spec 1 le_rfl hM1
  -- Case 3: 3 * d ≤ K < d + p₁ ^ 3
  by_cases hcase3 : K < d + p₁ ^ 3
  · refine hfromB 1 p₁ (K - d) le_rfl hp₁.1 hp₁.2.1 hp₁.2.2.2.2.2 ?_ (by omega) (by rw [pow_one]; omega) ?_
    · have : p₁ * p₁ ≤ d := by simpa using hp₁.2.2.2.2.2
      omega
    have hp1_pos : (0 : ℝ) < p₁ := by exact_mod_cast hp₁.1.pos
    have hp1sq_le : (p₁ : ℝ) ^ 2 ≤ (d : ℝ) := by
      simpa [sq] using (show ((p₁ * p₁ : ℕ) : ℝ) ≤ d by exact_mod_cast (show p₁ * p₁ ≤ d by simpa using hp₁.2.2.2.2.2))
    have hratio : Real.sqrt ((K : ℝ) / (d : ℝ)) ≤ ((K - d : ℕ) : ℝ) / (p₁ : ℝ) ^ 2 := by
      rw [Nat.cast_sub hK_lo]
      have hstep1 : (K : ℝ) / (d : ℝ) - 1 ≤ ((K : ℝ) - (d : ℝ)) / (p₁ : ℝ) ^ 2 := by
        rw [show (K : ℝ) / (d : ℝ) - 1 = ((K : ℝ) - (d : ℝ)) / (d : ℝ) by field_simp [hd_pos.ne']]
        exact div_le_div_of_nonneg_left (by linarith [show (d : ℝ) ≤ K by exact_mod_cast hK_lo]) (by positivity) hp1sq_le
      have hstep2 : Real.sqrt ((K : ℝ) / (d : ℝ)) ≤ (K : ℝ) / (d : ℝ) - 1 := by
        rw [← Real.sqrt_sq (by linarith [hKd_ge3] : (0 : ℝ) ≤ (K : ℝ) / (d : ℝ) - 1)]
        exact Real.sqrt_le_sqrt (by nlinarith [hKd_ge3])
      linarith
    have hlog_ge : (1 / 2 : ℝ) * Real.log ((K : ℝ) / (d : ℝ)) ≤ Real.log (((K - d : ℕ) : ℝ) / (p₁ : ℝ) ^ 2) := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hratio
      rw [Real.log_sqrt (by positivity)] at h1; linarith
    have hp1_gt : (d : ℝ) / 4 < (p₁ : ℝ) ^ 2 := by simpa using hp₁.2.2.2.2.1
    have hprod := mul_le_mul hp1_gt.le hlog_ge (by positivity) (by positivity)
    simp only [Nat.cast_one, one_pow, one_mul]
    linarith [mul_nonneg hd_pos.le (by linarith [hlog_gt1] : (0 : ℝ) ≤ Real.log ((K : ℝ) / (d : ℝ)))]
  -- Case 4: max(3 * d, d + p₁^3) ≤ K ≤ 2^d
  obtain ⟨mStar, pStar, hmStar1, hpStarP, hpStar5, hmpStar, hK₀_gt, hK_ge, hkey⟩ :=
    theorem1_case4_params hd36' hK3d' hK_hi pFun hpFun_spec (by dsimp only [p₁] at hcase3; omega)
  exact hfromB mStar pStar (pStar ^ 3) hmStar1 hpStarP hpStar5 hmpStar hK₀_gt le_rfl hK_ge hkey

theorem theorem1_minimaxSup.{u} {d K : ℕ} (hd : 2 ≤ d) (hK_lo : d ≤ K) (hK_hi : K ≤ 2 ^ d)
    {T : ℕ} (hT : d ^ 2 ≤ T) :
    (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) ≤
      minimaxSup.{u} d K (by omega : 1 ≤ K) T / Real.sqrt (T : ℝ) := by
  obtain ⟨X, hX⟩ := theorem1_finite_T.{u} hd hK_lo hK_hi
  have hT_pos : (0 : ℝ) < T := by
    have : 1 ≤ T := by nlinarith
    exact_mod_cast this
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  rw [le_div_iff₀ hsqrt_pos]
  exact le_trans (hX T hT) (minimaxRegret_le_minimaxSup.{u} (by omega : 1 ≤ K) X T)

theorem theorem1_liminf_real.{u} {d K : ℕ} (hd : 2 ≤ d) (hK_lo : d ≤ K) (hK_hi : K ≤ 2 ^ d) :
    (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) ≤
      Filter.liminf (fun T : ℕ => minimaxSup.{u} d K (by omega : 1 ≤ K) T / Real.sqrt (T : ℝ))
        Filter.atTop := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun T : ℕ => minimaxSup.{u} d K (by omega : 1 ≤ K) T / Real.sqrt (T : ℝ)) := by
    refine Filter.isCoboundedUnder_ge_of_le Filter.atTop
      (x := 2 * Real.sqrt (2 * (K : ℝ) * max 1 (Real.log (K : ℝ)))) ?_
    intro T
    by_cases hT : 1 ≤ T
    · exact minimaxSup_div_sqrt_le.{u} (by omega : 1 ≤ K) ⟨simplexActionSet d K hd hK_lo⟩ hT
    · have hT0 : T = 0 := by omega
      subst hT0
      simp only [Nat.cast_zero, Real.sqrt_zero, div_zero]
      positivity
  refine Filter.le_liminf_of_le hcob ?_
  filter_upwards [Filter.eventually_ge_atTop (d ^ 2)] with T hT
  exact theorem1_minimaxSup.{u} hd hK_lo hK_hi hT

theorem theorem1_liminf_ereal.{u} {d K : ℕ} (hd : 2 ≤ d) (hK_lo : d ≤ K) (hK_hi : K ≤ 2 ^ d) :
    (((1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) : ℝ) : EReal) ≤
      Filter.liminf
        (fun T : ℕ => ((minimaxSup.{u} d K (by omega : 1 ≤ K) T / Real.sqrt (T : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop (d ^ 2)] with T hT
  exact_mod_cast theorem1_minimaxSup.{u} hd hK_lo hK_hi hT

end

end FrontierRL.StructuredArms330

-- Stage6_Certificate
namespace FrontierRL.StructuredArms330

namespace Certificate

noncomputable section

-- Target 1: Bandit model, exact-loss & Rademacher environments, Lemma 1 (Yao reduction), and Exp3 upper bound
def modelAndYaoReduction.{u, v} : Prop :=
  (∀ {d K T : ℕ} (X : ActionSet d K) (θ : Fin T → Vec d),
      (∀ t, ∀ x ∈ X.arms, |dot x (θ t)| ≤ 1) →
      ∃ env : ValidEnv X T, ∀ t H,
        env.lossKernel t H = MeasureTheory.Measure.dirac (θ t) ∧
        ∀ x : X.Arm, env.fbKernel t (H, θ t, x) = MeasureTheory.Measure.dirac (dot x.1 (θ t))) ∧
  (∀ {d K T : ℕ} {X : ActionSet d K} (π : DetPolicy X T) {θ : Vec d},
      (∀ x ∈ X.arms, |dot x θ| ≤ 1 / 2) →
      (∀ y : Fin T → Bool, (1 / 4 : ℝ) ^ T ≤ radProb π θ y) ∧
      (∑ y : Fin T → Bool, radProb π θ y = 1)) ∧
  (∀ {d K T : ℕ} {X : ActionSet d K} {J : Type v} [Fintype J]
      (μ : J → ℝ) (θ : J → Vec d)
      (hθ : ∀ j, ∀ x ∈ X.arms, |dot x (θ j)| ≤ 1 / 2)
      (xStar : J → X.Arm) (L : ℝ),
      (∀ π : DetPolicy X T, L ≤ ∑ j : J, μ j * detLossDiff π (θ j) (xStar j)) →
      ∀ π : BehavioralPolicy X T,
        L ≤ ∑ j : J, μ j *
          valBack π (rademacherEnv X T (θ j) (fun x hx => le_trans (hθ j x hx) (by norm_num)))
            (xStar j) T 0 (Nat.zero_add T) Fin.elim0) ∧
  (∀ {d K T : ℕ} (hK : 1 ≤ K) {X : ActionSet d K} {J : Type v} [Fintype J]
      (μ : J → ℝ), (∀ j, 0 ≤ μ j) → (∑ j : J, μ j = 1) →
      ∀ (θ : J → Vec d), (∀ j, ∀ x ∈ X.arms, |dot x (θ j)| ≤ 1 / 2) →
      ∀ (xStar : J → X.Arm) (L : ℝ),
        (∀ π : DetPolicy X T, L ≤ ∑ j : J, μ j * detLossDiff π (θ j) (xStar j)) →
        (∀ π : Policy.{u} X T, L ≤ worstCaseRegret hK π) ∧
        L ≤ minimaxRegret.{u} hK X T) ∧
  (∀ {d K : ℕ} (hK : 1 ≤ K) (X : ActionSet d K) {T : ℕ}, 1 ≤ T →
      minimaxRegret.{u} hK X T ≤
        2 * Real.sqrt (2 * (K : ℝ) * max 1 (Real.log (K : ℝ))) * Real.sqrt (T : ℝ)) ∧
  (∀ {d K : ℕ} (hK : 1 ≤ K), Nonempty (ActionSet d K) → ∀ {T : ℕ}, 1 ≤ T →
      minimaxSup.{u} d K hK T / Real.sqrt (T : ℝ) ≤
        2 * Real.sqrt (2 * (K : ℝ) * max 1 (Real.log (K : ℝ))))

theorem checkedModelAndYaoReduction.{u, v} : modelAndYaoReduction.{u, v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d K T X θ hθ
    refine ⟨exactLossEnv X T θ hθ, fun t H => ⟨rfl, fun x => ?_⟩⟩
    simp only [exactLossEnv, ProbabilityTheory.Kernel.deterministic_apply]
    rw [clampUnit_eq_self (hθ t x.1 x.2)]
  · intro d K T X π θ hθ
    exact ⟨fun y => radProb_ge_quarter_pow π hθ y, sum_radProb_eq_one π θ⟩
  · intro d K T X J _ μ θ hθ xStar L hdet π
    exact lemma1_behavioral_reduction μ θ hθ xStar L hdet π
  · intro d K T hK X J _ μ hμ_nonneg hμ_sum θ hθ xStar L hdet
    exact ⟨fun π => lemma1_yao_reduction.{u} hK μ hμ_nonneg hμ_sum θ hθ xStar L hdet π,
      lemma1_minimax_reduction.{u} hK μ hμ_nonneg hμ_sum θ hθ xStar L hdet⟩
  · intro d K hK X T hT
    exact exp3_minimax_upper_bound.{u} hK X hT
  · intro d K hK hne T hT
    exact minimaxSup_div_sqrt_le.{u} hK hne hT

-- Target 2: Information-theoretic lemmas (Lemmas 2(a)-(c), 3(a)-(c), and 4)
def infoTheoryLemmas.{v} : Prop :=
  (∀ {ι : Type v} (s : Finset ι) (a b : ι → ℝ),
      (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, 0 ≤ b i) → (∀ i ∈ s, b i = 0 → a i = 0) →
      klTerm (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, klTerm (a i) (b i)) ∧
  (∀ {ι : Type v} [Fintype ι] [DecidableEq ι] {P Q : ι → ℝ},
      (∀ i, 0 < P i) → (∀ i, 0 < Q i) →
      (∑ i : ι, P i = 1) → (∑ i : ι, Q i = 1) →
      ∀ E : Finset ι, binKL (∑ i ∈ E, P i) (∑ i ∈ E, Q i) ≤ klDiv P Q) ∧
  (∀ {n : ℕ}, 1 ≤ n → ∀ (p q : Fin n → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
      (∀ i, q i = 0 → p i = 0) → (∀ i, q i = 1 → p i = 1) →
      binKL ((∑ i : Fin n, p i) / (n : ℝ)) ((∑ i : Fin n, q i) / (n : ℝ)) ≤
        (∑ i : Fin n, binKL (p i) (q i)) / (n : ℝ)) ∧
  (∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 → 0 < q → q < 1 →
      p * Real.log (1 / q) - Real.log 2 ≤ binKL p q ∧
      2 * (p - q) ^ 2 ≤ binKL p q) ∧
  (∀ {Ω : Type v} [Fintype Ω] [DecidableEq Ω] {P Q : Ω → ℝ},
      (∀ ω, 0 < P ω) → (∀ ω, 0 < Q ω) →
      (∑ ω : Ω, P ω = 1) → (∑ ω : Ω, Q ω = 1) →
      ∀ (Z : Ω → ℝ), (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) →
        |∑ ω : Ω, P ω * Z ω - ∑ ω : Ω, Q ω * Z ω| ≤ Real.sqrt ((1 / 2 : ℝ) * klDiv P Q)) ∧
  (∀ {a b : ℝ}, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → radKL a b ≤ (4 / 3 : ℝ) * (a - b) ^ 2)

theorem checkedInfoTheoryLemmas.{v} : infoTheoryLemmas.{v} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι s a b ha hb hab
    exact lemma2a_log_sum_ineq s a b ha hb hab
  · intro ι _ _ P Q hP hQ hPs hQs E
    exact lemma2b_data_processing hP hQ hPs hQs E
  · intro n hn p q hp hq h0 h1
    exact lemma2c_binKL_convex hn p q hp hq h0 h1
  · intro p q hp0 hp1 hq0 hq1
    exact ⟨lemma3a_binKL_ge_mul_log_inv_sub_log_two hp0 hp1 hq0 hq1,
      lemma3b_binKL_ge_two_mul_sq hp0 hp1 hq0 hq1⟩
  · intro Ω _ _ P Q hP hQ hPs hQs Z hZ
    exact lemma3c_pinsker_bound hP hQ hPs hQs Z hZ
  · intro a b ha hb
    exact lemma4_radKL_le_four_thirds_sq ha hb

-- Target 3: Theorem A (Base Simplex Lower Bound)
def simplexBaseBound.{u} : Prop :=
  ∀ {d K T : ℕ} (hd : 2 ≤ d) (hK : d ≤ K), d ^ 2 ≤ T →
    (Real.sqrt 6 / 32 : ℝ) * Real.sqrt ((d : ℝ) * (T : ℝ)) ≤
      minimaxRegret.{u} (by omega : 1 ≤ K) (simplexActionSet d K hd hK) T

theorem checkedSimplexBaseBound.{u} : simplexBaseBound.{u} := by
  intro d K T hd hK hT
  exact theoremA_simplex_lower_bound.{u} hd hK hT

-- Target 4: Lemma 5 (Deterministic Quadratic Polynomial Code over F_p)
def quadraticPolynomialCode : Prop :=
  ∀ {p : ℕ} (hp : Nat.Prime p), 5 ≤ p →
    letI : NeZero p := ⟨hp.ne_zero⟩
    (quadCodeSet p).card = p ^ 3 ∧
    (∀ v ∈ quadCodeSet p, dot v v = 1) ∧
    (∀ v ∈ quadCodeSet p, ∀ w ∈ quadCodeSet p, v ≠ w →
      0 ≤ dot v w ∧ dot v w ≤ 2 / (p : ℝ))

theorem checkedQuadraticPolynomialCode : quadraticPolynomialCode := by
  intro p hp hp5
  exact lemma5_quadratic_code hp hp5

-- Target 5: Lemma 6 (Stopped-Prefix Reverse-KL Inequality)
def stoppedPrefixKL : Prop :=
  ∀ {d K T : ℕ}, 1 ≤ T → ∀ {X : ActionSet d K}
    (π : DetPolicy X T) {θ₀ θ₁ : Vec d},
    (∀ x ∈ X.arms, |dot x θ₀| ≤ 1 / 2) →
    (∀ x ∈ X.arms, |dot x θ₁| ≤ 1 / 2) →
    ∀ {Δ : ℝ}, 0 < Δ →
    ∀ (w : X.Arm → ℝ), (∀ x, 0 ≤ w x) →
    (∀ x : X.Arm, (dot x.1 (θ₁ - θ₀)) ^ 2 ≤ Δ ^ 2 * w x) →
    ∀ {B : ℝ}, 0 < B →
      let A : Finset (Fin T → Bool) := Finset.univ.filter (fun y => B ≤ cumW π w y T)
      binKL (∑ y ∈ A, radProb π θ₁ y) (∑ y ∈ A, radProb π θ₀ y) ≤ (4 / 3 : ℝ) * Δ ^ 2 * B

theorem checkedStoppedPrefixKL : stoppedPrefixKL := by
  intro d K T hT X π θ₀ θ₁ hθ₀ hθ₁ Δ hΔ w hw hdiff B hB
  exact lemma6_stopped_prefix_kl hT π hθ₀ hθ₁ hΔ w hw hdiff hB

-- Target 6: Theorem B (Multi-Block Product-of-Codes Lower Bound)
def productCodeLowerBound.{u} : Prop :=
  ∀ {d K m p K₀ T : ℕ} (hd : 2 ≤ d), K ≤ 2 ^ d → ∀ (hm : 1 ≤ m)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hmp : m * (p * p) ≤ d),
    p * p < K₀ → ∀ (hK₀_le : K₀ ≤ p ^ 3) (hK_ge : K₀ ^ m + d ≤ K),
    d ^ 2 ≤ T →
      (3 / 100 : ℝ) * (m : ℝ) * (p : ℝ) *
          Real.sqrt ((T : ℝ) * Real.log ((K₀ : ℝ) / (p : ℝ) ^ 2)) <
        minimaxRegret.{u} (by omega : 1 ≤ K)
          (productCodeActionSet d K m p K₀ hd hm hp hp5 hmp hK₀_le hK_ge) T

theorem checkedProductCodeLowerBound.{u} : productCodeLowerBound.{u} := by
  intro d K m p K₀ T hd hK_le hm hp hp5 hmp hK₀_gt hK₀_le hK_ge hT
  exact theoremB_product_code_lower_bound.{u} hd hK_le hm hp hp5 hmp hK₀_gt hK₀_le hK_ge hT

-- Target 7: Bertrand's Postulate, Lemma 7, and Theorem 1 (Finite-T and Asymptotic liminf Bounds)
def mainTheorem.{u} : Prop :=
  (∀ {n : ℕ}, 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ 2 * n) ∧
  (∀ {q : ℕ}, 6 ≤ q →
      ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ ((q : ℝ) + 1) / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ (q : ℝ)) ∧
  (∀ {d m : ℕ}, 36 ≤ d → 1 ≤ m → m ≤ d / 36 →
      ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧
        (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) / (m : ℝ)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.sqrt ((d : ℝ) / (m : ℝ)) ∧
        (d : ℝ) / 4 < (m : ℝ) * (p : ℝ) ^ 2 ∧
        m * (p * p) ≤ d) ∧
  (∀ {d K : ℕ} (hd : 2 ≤ d) (hK_lo : d ≤ K), K ≤ 2 ^ d →
      ∃ X : ActionSet d K, ∀ T : ℕ, d ^ 2 ≤ T →
        (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) *
          Real.sqrt (T : ℝ) ≤
          minimaxRegret.{u} (by omega : 1 ≤ K) X T) ∧
  (∀ {d K : ℕ} (hd : 2 ≤ d) (hK_lo : d ≤ K), K ≤ 2 ^ d → ∀ {T : ℕ}, d ^ 2 ≤ T →
      (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) ≤
        minimaxSup.{u} d K (by omega : 1 ≤ K) T / Real.sqrt (T : ℝ)) ∧
  (∀ {d K : ℕ} (hd : 2 ≤ d) (hK_lo : d ≤ K), K ≤ 2 ^ d →
      (1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) ≤
        Filter.liminf
          (fun T : ℕ => minimaxSup.{u} d K (by omega : 1 ≤ K) T / Real.sqrt (T : ℝ))
          Filter.atTop) ∧
  (∀ {d K : ℕ} (hd : 2 ≤ d) (hK_lo : d ≤ K), K ≤ 2 ^ d →
      (((1 / 400 : ℝ) * Real.sqrt ((d : ℝ) * max 1 (Real.log ((K : ℝ) / (d : ℝ)))) : ℝ) : EReal) ≤
        Filter.liminf
          (fun T : ℕ => ((minimaxSup.{u} d K (by omega : 1 ≤ K) T / Real.sqrt (T : ℝ) : ℝ) : EReal))
          Filter.atTop)

theorem checkedMainTheorem.{u} : mainTheorem.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact bertrand_postulate hn
  · intro q hq
    exact lemma7_bertrand_bracket hq
  · intro d m hd hm1 hmM
    exact lemma7_block_prime hd hm1 hmM
  · intro d K hd hK_lo hK_hi
    exact theorem1_finite_T.{u} hd hK_lo hK_hi
  · intro d K hd hK_lo hK_hi T hT
    exact theorem1_minimaxSup.{u} hd hK_lo hK_hi hT
  · intro d K hd hK_lo hK_hi
    exact theorem1_liminf_real.{u} hd hK_lo hK_hi
  · intro d K hd hK_lo hK_hi
    exact theorem1_liminf_ereal.{u} hd hK_lo hK_hi

end

end Certificate

end FrontierRL.StructuredArms330

-- Public target comparisons and axiom reports.
example : FrontierRL.StructuredArms330.Certificate.modelAndYaoReduction := FrontierRL.StructuredArms330.Certificate.checkedModelAndYaoReduction
#print axioms FrontierRL.StructuredArms330.Certificate.checkedModelAndYaoReduction
example : FrontierRL.StructuredArms330.Certificate.infoTheoryLemmas := FrontierRL.StructuredArms330.Certificate.checkedInfoTheoryLemmas
#print axioms FrontierRL.StructuredArms330.Certificate.checkedInfoTheoryLemmas
example : FrontierRL.StructuredArms330.Certificate.simplexBaseBound := FrontierRL.StructuredArms330.Certificate.checkedSimplexBaseBound
#print axioms FrontierRL.StructuredArms330.Certificate.checkedSimplexBaseBound
example : FrontierRL.StructuredArms330.Certificate.quadraticPolynomialCode := FrontierRL.StructuredArms330.Certificate.checkedQuadraticPolynomialCode
#print axioms FrontierRL.StructuredArms330.Certificate.checkedQuadraticPolynomialCode
example : FrontierRL.StructuredArms330.Certificate.stoppedPrefixKL := FrontierRL.StructuredArms330.Certificate.checkedStoppedPrefixKL
#print axioms FrontierRL.StructuredArms330.Certificate.checkedStoppedPrefixKL
example : FrontierRL.StructuredArms330.Certificate.productCodeLowerBound := FrontierRL.StructuredArms330.Certificate.checkedProductCodeLowerBound
#print axioms FrontierRL.StructuredArms330.Certificate.checkedProductCodeLowerBound
example : FrontierRL.StructuredArms330.Certificate.mainTheorem := FrontierRL.StructuredArms330.Certificate.checkedMainTheorem
#print axioms FrontierRL.StructuredArms330.Certificate.checkedMainTheorem

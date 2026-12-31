import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-
FRL-148, revision 1. Written by an AI model. Definitions only.

A finite discounted CMDP with states `S`, actions `A` and cost index `K`.
Occupancies are defined from the state process of a stationary policy by the
discounted series, and not by the Bellman flow equations.
-/

open scoped BigOperators Topology
open Filter

noncomputable section

namespace FRL148

/-- Real state-action tables (rewards and occupancies). -/
abbrev Table (S A : Type) := S → A → ℝ

/-- Real transition tables. The number `P s a s'` is the chance of `s'` after `(s, a)`. -/
abbrev Kernel (S A : Type) := S → A → S → ℝ

/-- A probability vector on a finite type. -/
def IsDist {X : Type} [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

section Definitions

variable {S A K : Type} [Fintype S] [Fintype A]

def IsKernel (P : Kernel S A) : Prop := ∀ s a, IsDist (P s a)

/-- A stationary randomized (Markov) policy. -/
def IsPolicy (π : Table S A) : Prop := ∀ s, IsDist (π s)

/-- The law of the state at time `t`, from start law `ν`, kernel `P` and policy `π`. -/
def stateLaw (ν : S → ℝ) (P : Kernel S A) (π : Table S A) : ℕ → S → ℝ
  | 0 => ν
  | t + 1 => fun s' => ∑ s, ∑ a, stateLaw ν P π t s * π s a * P s a s'

/-- The `(1-γ)`-normalized discounted occupancy of a policy:
`(1-γ) ∑ₜ γᵗ Pr(sₜ = s, aₜ = a)`. -/
def occupancy (ν : S → ℝ) (P : Kernel S A) (γ : ℝ) (π : Table S A) : Table S A :=
  fun s a => (1 - γ) * ∑' t : ℕ, γ ^ t * (stateLaw ν P π t s * π s a)

/-- The unconstrained occupancy polytope under kernel `P`. -/
def occupancies (ν : S → ℝ) (P : Kernel S A) (γ : ℝ) : Set (Table S A) :=
  {μ | ∃ π, IsPolicy π ∧ occupancy ν P γ π = μ}

/-- The expected cost with index `k`, that is the entry `k` of `Ψᵀ μ`. -/
def cost (Ψ : S → A → K → ℝ) (μ : Table S A) (k : K) : ℝ := ∑ s, ∑ a, Ψ s a k * μ s a

/-- `F(P, b)`: occupancies under `P` that satisfy `Ψᵀ μ ≤ b`. -/
def feasible (ν : S → ℝ) (γ : ℝ) (Ψ : S → A → K → ℝ) (P : Kernel S A) (b : K → ℝ) :
    Set (Table S A) :=
  {μ | μ ∈ occupancies ν P γ ∧ ∀ k, cost Ψ μ k ≤ b k}

/-- `rᵀ μ - f μ`. -/
def objective (f : Table S A → ℝ) (r μ : Table S A) : ℝ := (∑ s, ∑ a, r s a * μ s a) - f μ

/-- The set of maximizers of `rᵀ μ - f μ` over a set `F`. -/
def optimal (f : Table S A → ℝ) (F : Set (Table S A)) (r : Table S A) : Set (Table S A) :=
  {μ | μ ∈ F ∧ ∀ μ' ∈ F, objective f r μ' ≤ objective f r μ}

/-- The state-action probability simplex. -/
def simplex (S A : Type) [Fintype S] [Fintype A] : Set (Table S A) :=
  {μ | (∀ s a, 0 ≤ μ s a) ∧ ∑ s, ∑ a, μ s a = 1}

end Definitions

/-- One source instance: all data and all assumptions in the setup of FRL-148. -/
structure Source (S A K : Type) [Fintype S] [Fintype A] where
  /-- start law -/
  ν : S → ℝ
  ν_dist : IsDist ν
  /-- discount -/
  γ : ℝ
  γ_pos : 0 < γ
  γ_lt_one : γ < 1
  /-- cost matrix, the same at the source and at the target -/
  Ψ : S → A → K → ℝ
  /-- source kernel and thresholds -/
  P₀ : Kernel S A
  P₀_kernel : IsKernel P₀
  b₀ : K → ℝ
  /-- some source occupancy is positive and satisfies all costs strictly -/
  slater : ∃ μ ∈ feasible ν γ Ψ P₀ b₀, (∀ s a, 0 < μ s a) ∧ ∀ k, cost Ψ μ k < b₀ k
  /-- domain of the regularizer -/
  X : Set (Table S A)
  X_closed : IsClosed X
  X_convex : Convex ℝ X
  simplex_subset : simplex S A ⊆ X
  /-- regularizer -/
  f : Table S A → ℝ
  f_continuous : ContinuousOn f X
  f_strictConvex : StrictConvexOn ℝ X f
  f_differentiable : ∀ μ ∈ interior X, DifferentiableAt ℝ f μ
  /-- the gradient norm diverges on approach from the interior of the domain to the
  relative boundary of the source unconstrained occupancy polytope -/
  f_steep : ∀ μ ∈ intrinsicFrontier ℝ (occupancies ν P₀ γ),
    Tendsto (fun x => ‖fderiv ℝ f x‖) (𝓝[interior X] μ) atTop
  /-- the exact expert occupancy -/
  μE : Table S A
  /-- the set `C` is nonempty -/
  explained : ∃ r, optimal f (feasible ν γ Ψ P₀ b₀) r = {μE}

namespace Source

variable {S A K : Type} [Fintype S] [Fintype A]

/-- `F(P, b)` for the fixed start law, discount and costs of the instance. -/
def F (I : Source S A K) (P : Kernel S A) (b : K → ℝ) : Set (Table S A) :=
  feasible I.ν I.γ I.Ψ P b

/-- `O(P, b; r)`, as the set of maximizers. -/
def O (I : Source S A K) (P : Kernel S A) (b : K → ℝ) (r : Table S A) : Set (Table S A) :=
  optimal I.f (I.F P b) r

/-- `C`: the rewards for which the expert is the optimal source occupancy. -/
def C (I : Source S A K) : Set (Table S A) := {r | I.O I.P₀ I.b₀ r = {I.μE}}

end Source

/-! ### Occupancies and Bellman flow -/

section Flow

variable {S A K : Type} [Fintype S] [Fintype A]

lemma stateLaw_dist {ν : S → ℝ} {P : Kernel S A} {π : Table S A} (hν : IsDist ν)
    (hP : IsKernel P) (hπ : IsPolicy π) (t : ℕ) : IsDist (stateLaw ν P π t) := by
  induction t with
  | zero => exact hν
  | succ t ih =>
    refine ⟨fun s' => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (ih.1 s) ((hπ s).1 a)) ((hP s a).1 s'), ?_⟩
    change ∑ s', ∑ s, ∑ a, stateLaw ν P π t s * π s a * P s a s' = 1
    rw [Finset.sum_comm]
    calc ∑ s, ∑ s', ∑ a, stateLaw ν P π t s * π s a * P s a s'
        = ∑ s, stateLaw ν P π t s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (hP s _).2, mul_one]
          rw [← Finset.mul_sum, (hπ s).2, mul_one]
      _ = 1 := ih.2

lemma dist_le_one {X : Type} [Fintype X] {p : X → ℝ} (h : IsDist p) (x : X) : p x ≤ 1 := by
  rw [← h.2]; exact Finset.single_le_sum (fun y _ => h.1 y) (Finset.mem_univ x)

lemma summable_law {ν : S → ℝ} {P : Kernel S A} {π : Table S A} (hν : IsDist ν)
    (hP : IsKernel P) (hπ : IsPolicy π) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : S) :
    Summable fun t : ℕ => γ ^ t * stateLaw ν P π t s := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg h0 t)
    ((stateLaw_dist hν hP hπ t).1 s)) (fun t => ?_) (summable_geometric_of_lt_one h0 h1)
  exact mul_le_of_le_one_right (pow_nonneg h0 t) (dist_le_one (stateLaw_dist hν hP hπ t) s)

/-- The discounted state series. -/
def disc (ν : S → ℝ) (P : Kernel S A) (γ : ℝ) (π : Table S A) (s : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * stateLaw ν P π t s

lemma occupancy_eq (ν : S → ℝ) (P : Kernel S A) (γ : ℝ) (π : Table S A) (s : S) (a : A) :
    occupancy ν P γ π s a = (1 - γ) * disc ν P γ π s * π s a := by
  unfold occupancy disc
  rw [mul_assoc, ← tsum_mul_right]
  simp only [mul_assoc]

lemma disc_nonneg {ν : S → ℝ} {P : Kernel S A} {π : Table S A} (hν : IsDist ν)
    (hP : IsKernel P) (hπ : IsPolicy π) {γ : ℝ} (h0 : 0 ≤ γ) (s : S) : 0 ≤ disc ν P γ π s :=
  tsum_nonneg fun t => mul_nonneg (pow_nonneg h0 t) ((stateLaw_dist hν hP hπ t).1 s)

lemma disc_flow {ν : S → ℝ} {P : Kernel S A} {π : Table S A} (hν : IsDist ν)
    (hP : IsKernel P) (hπ : IsPolicy π) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (s : S) :
    disc ν P γ π s = ν s + γ * ∑ s', ∑ a, disc ν P γ π s' * π s' a * P s' a s := by
  have key : HasSum (fun t : ℕ => γ ^ (t + 1) * stateLaw ν P π (t + 1) s)
      (γ * ∑ s', ∑ a, disc ν P γ π s' * π s' a * P s' a s) := by
    have h : HasSum (fun t : ℕ => γ * ∑ s', ∑ a, γ ^ t * stateLaw ν P π t s' * π s' a * P s' a s)
        (γ * ∑ s', ∑ a, disc ν P γ π s' * π s' a * P s' a s) := by
      refine HasSum.mul_left γ (hasSum_sum fun s' _ => hasSum_sum fun a _ => ?_)
      exact ((summable_law hν hP hπ h0 h1 s').hasSum.mul_right _).mul_right _
    refine h.congr_fun ?_ |> fun h => h
    intro t
    change γ ^ (t + 1) * ∑ s', ∑ a, stateLaw ν P π t s' * π s' a * P s' a s = _
    rw [pow_succ, mul_comm (γ ^ t) γ, mul_assoc]
    congr 1
    simp_rw [Finset.mul_sum, mul_assoc]
  have h := (summable_law hν hP hπ h0 h1 s).tsum_eq_zero_add
  rw [key.tsum_eq] at h
  simpa [disc, stateLaw] using h

/-- Column form of a discounted stochastic system has only the zero solution. -/
lemma contraction_zero {Q : S → S → ℝ} (hQ : ∀ s, IsDist (Q s)) {γ : ℝ} (h0 : 0 ≤ γ)
    (h1 : γ < 1) {z : S → ℝ} (hz : ∀ s, z s = γ * ∑ s', Q s' s * z s') : z = 0 := by
  have h : ∑ s, |z s| ≤ γ * ∑ s, |z s| := by
    calc ∑ s, |z s| ≤ ∑ s, γ * ∑ s', Q s' s * |z s'| := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [hz s, abs_mul, abs_of_nonneg h0]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) h0
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [abs_mul, abs_of_nonneg ((hQ s').1 s)]
      _ = γ * ∑ s, |z s| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [← Finset.sum_mul, (hQ _).2, one_mul]
  have hn : 0 ≤ ∑ s, |z s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  have h2 : ∑ s, |z s| = 0 := by nlinarith
  funext s
  have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => abs_nonneg (z s)).1 h2 s (Finset.mem_univ s)
  simpa using this

/-- The discounted system has a solution for every right-hand side. -/
lemma contraction_solve {Q : S → S → ℝ} (hQ : ∀ s, IsDist (Q s)) {γ : ℝ} (h0 : 0 ≤ γ)
    (h1 : γ < 1) (g : S → ℝ) : ∃ x : S → ℝ, ∀ s, x s - γ * ∑ s', Q s' s * x s' = g s := by
  let T : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x s => x s - γ * ∑ s', Q s' s * x s'
      map_add' := by
        intro x y; funext s
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c x; funext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have : ∑ s', Q s' s * (c * x s') = c * ∑ s', Q s' s * x s' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring }
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    refine contraction_zero hQ h0 h1 fun s => ?_
    have : z s - γ * ∑ s', Q s' s * z s' = 0 := congrFun hz s
    linarith
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 inj) g
  exact ⟨x, fun s => congrFun hx s⟩

/-- The left side of the Bellman flow equation, `(E - γP)ᵀ μ`. -/
def flow (γ : ℝ) (P : Kernel S A) (μ : Table S A) (s : S) : ℝ :=
  ∑ a, μ s a - γ * ∑ s', ∑ a, P s' a s * μ s' a

/-- The occupancies of policies are the solutions of the Bellman flow equations. -/
theorem mem_occupancies_iff {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    {ν : S → ℝ} {P : Kernel S A} {γ : ℝ} (hν : IsDist ν) (hP : IsKernel P)
    (h0 : 0 ≤ γ) (h1 : γ < 1) (μ : Table S A) :
    μ ∈ occupancies ν P γ ↔ (∀ s a, 0 ≤ μ s a) ∧
      ∀ s, ∑ a, μ s a - γ * ∑ s', ∑ a, P s' a s * μ s' a = (1 - γ) * ν s := by
  classical
  have h1' : 0 < 1 - γ := by linarith
  constructor
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨fun s a => ?_, fun s => ?_⟩
    · rw [occupancy_eq]
      exact mul_nonneg (mul_nonneg h1'.le (disc_nonneg hν hP hπ h0 s)) ((hπ s).1 a)
    · simp_rw [occupancy_eq]
      rw [← Finset.mul_sum, (hπ s).2, mul_one]
      have e : ∑ s', ∑ a, P s' a s * ((1 - γ) * disc ν P γ π s' * π s' a)
          = (1 - γ) * ∑ s', ∑ a, disc ν P γ π s' * π s' a * P s' a s := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      have := disc_flow hν hP hπ h0 h1 s
      linear_combination (1 - γ) * this
  · rintro ⟨hμ, hf⟩
    let m : S → ℝ := fun s => ∑ a, μ s a
    have hm : ∀ s, 0 ≤ m s := fun s => Finset.sum_nonneg fun a _ => hμ s a
    let π : Table S A := fun s a => if m s = 0 then (Fintype.card A : ℝ)⁻¹ else μ s a / m s
    have card : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hπ : IsPolicy π := by
      intro s
      by_cases h : m s = 0
      · refine ⟨fun a => by simp only [π, h, ↓reduceIte]; positivity, ?_⟩
        simp [π, h, card]
      · refine ⟨fun a => by simp only [π, h, ↓reduceIte]; exact div_nonneg (hμ s a) (hm s), ?_⟩
        simp only [π, h, ↓reduceIte]
        rw [← Finset.sum_div]; exact div_self h
    have hμπ : ∀ s a, μ s a = m s * π s a := by
      intro s a
      by_cases h : m s = 0
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hμ s a).1 h a (Finset.mem_univ a)
        rw [h, this, zero_mul]
      · simp only [π, h, ↓reduceIte]; field_simp
    have hQ : ∀ s, IsDist (fun s' => ∑ a, π s a * P s a s') := by
      intro s
      refine ⟨fun s' => Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s'), ?_⟩
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (hP s _).2, mul_one]
      exact (hπ s).2
    have hz : (fun s => m s - (1 - γ) * disc ν P γ π s) = 0 := by
      refine contraction_zero hQ h0 h1 fun s => ?_
      have e1 := hf s
      have e2 := disc_flow hν hP hπ h0 h1 s
      have e3 : ∑ s', ∑ a, P s' a s * μ s' a = ∑ s', (∑ a, π s' a * P s' a s) * m s' := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [hμπ s' a]; ring
      have e4 : ∑ s', ∑ a, disc ν P γ π s' * π s' a * P s' a s
          = ∑ s', (∑ a, π s' a * P s' a s) * disc ν P γ π s' := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      have e5 : ∑ s', (∑ a, π s' a * P s' a s) * (m s' - (1 - γ) * disc ν P γ π s')
          = ∑ s', (∑ a, π s' a * P s' a s) * m s'
            - (1 - γ) * ∑ s', (∑ a, π s' a * P s' a s) * disc ν P γ π s' := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e5]
      rw [e3] at e1
      rw [e4] at e2
      change m s - _ = _ at e1
      linear_combination e1 - (1 - γ) * e2
    refine ⟨π, hπ, ?_⟩
    funext s a
    rw [occupancy_eq, hμπ s a]
    have := congrFun hz s
    simp only [Pi.zero_apply] at this
    rw [← sub_eq_zero.1 this]

lemma occ_iff [Nonempty A] {ν : S → ℝ} {P : Kernel S A} {γ : ℝ} (hν : IsDist ν)
    (hP : IsKernel P) (h0 : 0 ≤ γ) (h1 : γ < 1) (μ : Table S A) :
    μ ∈ occupancies ν P γ ↔ (∀ s a, 0 ≤ μ s a) ∧ ∀ s, flow γ P μ s = (1 - γ) * ν s :=
  mem_occupancies_iff hν hP h0 h1 μ

lemma occ_subset_simplex [Nonempty A] {ν : S → ℝ} {P : Kernel S A} {γ : ℝ} (hν : IsDist ν)
    (hP : IsKernel P) (h0 : 0 ≤ γ) (h1 : γ < 1) : occupancies ν P γ ⊆ simplex S A := by
  intro μ hμ
  obtain ⟨hn, hf⟩ := (occ_iff hν hP h0 h1 μ).1 hμ
  refine ⟨hn, ?_⟩
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset S) = Finset.univ) fun s _ => hf s
  unfold flow at h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hν.2] at h
  have e : ∑ s, ∑ s', ∑ a, P s' a s * μ s' a = ∑ s', ∑ a, μ s' a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, (hP s' _).2, one_mul]
  rw [e] at h
  have h3 : (1 - γ) * (∑ s, ∑ a, μ s a - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h <;> linarith

lemma flow_add (γ : ℝ) (P : Kernel S A) (μ μ' : Table S A) (s : S) :
    flow γ P (μ + μ') s = flow γ P μ s + flow γ P μ' s := by
  simp only [flow, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

lemma flow_smul (γ : ℝ) (P : Kernel S A) (c : ℝ) (μ : Table S A) (s : S) :
    flow γ P (c • μ) s = c * flow γ P μ s := by
  simp only [flow, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]; ring

lemma continuous_flow (γ : ℝ) (P : Kernel S A) (s : S) :
    Continuous fun μ : Table S A => flow γ P μ s := by
  unfold flow; fun_prop

lemma continuous_cost (Ψ : S → A → K → ℝ) (k : K) :
    Continuous fun μ : Table S A => cost Ψ μ k := by
  unfold cost; fun_prop

lemma cost_add (Ψ : S → A → K → ℝ) (μ μ' : Table S A) (k : K) :
    cost Ψ (μ + μ') k = cost Ψ μ k + cost Ψ μ' k := by
  simp only [cost, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma cost_smul (Ψ : S → A → K → ℝ) (c : ℝ) (μ : Table S A) (k : K) :
    cost Ψ (c • μ) k = c * cost Ψ μ k := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]

lemma isCompact_simplex : IsCompact (simplex S A) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {μ : Table S A | ∀ s a, 0 ≤ μ s a} := by
      have e : {μ : Table S A | ∀ s a, 0 ≤ μ s a} = ⋂ s, ⋂ a, {μ | 0 ≤ μ s a} := by
        ext μ; simp
      rw [e]
      exact isClosed_iInter fun s => isClosed_iInter fun a =>
        isClosed_le continuous_const (by fun_prop)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Table S A)) (r := 1)).subset ?_
    intro μ hμ
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (hμ.1 s a), ← hμ.2]
    exact (Finset.single_le_sum (fun a _ => hμ.1 s a) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun s => ∑ a, μ s a)
        (fun s _ => Finset.sum_nonneg fun a _ => hμ.1 s a) (Finset.mem_univ s))

end Flow

/-! ### Optimal occupancies: existence and uniqueness -/

section Optimal

variable {S A K : Type} [Fintype S] [Fintype A]

lemma objective_continuousOn {f : Table S A → ℝ} {X : Set (Table S A)} (hf : ContinuousOn f X)
    (r : Table S A) : ContinuousOn (objective f r) X := by
  unfold objective
  have h : Continuous fun μ : Table S A => ∑ s, ∑ a, r s a * μ s a := by fun_prop
  exact h.continuousOn.sub hf

/-- A strictly convex continuous regularizer has one maximizer on a nonempty, compact and
convex set. -/
lemma optimal_eq_singleton {f : Table S A → ℝ} {X F : Set (Table S A)}
    (hf : ContinuousOn f X) (hs : StrictConvexOn ℝ X f) (hFX : F ⊆ X) (hc : IsCompact F)
    (hcv : Convex ℝ F) (hne : F.Nonempty) (r : Table S A) : ∃ μ, optimal f F r = {μ} := by
  obtain ⟨μ, hμ, hmax⟩ := hc.exists_isMaxOn hne ((objective_continuousOn hf r).mono hFX)
  refine ⟨μ, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hμ, fun μ' h => hmax h⟩, ?_⟩⟩
  rintro μ' ⟨hμ', hmax'⟩
  by_contra hne'
  have hmid := hcv hμ hμ' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hsc := hs.2 (hFX hμ) (hFX hμ') (Ne.symm hne') (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h1 := hmax' _ hmid
  have h2 := hmax' _ hμ
  have h3 : objective f r μ' ≤ objective f r μ := hmax hμ'
  have lin : ∑ s, ∑ a, r s a * ((1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • μ') s a
      = 1 / 2 * ∑ s, ∑ a, r s a * μ s a + 1 / 2 * ∑ s, ∑ a, r s a * μ' s a := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm]
  unfold objective at h1 h2 h3
  rw [lin] at h1
  simp only [smul_eq_mul] at hsc
  linarith

lemma feasible_compact_convex [Nonempty A] {ν : S → ℝ} {P : Kernel S A} {γ : ℝ}
    (hν : IsDist ν) (hP : IsKernel P) (h0 : 0 ≤ γ) (h1 : γ < 1) (Ψ : S → A → K → ℝ)
    (b : K → ℝ) : IsCompact (feasible ν γ Ψ P b) ∧ Convex ℝ (feasible ν γ Ψ P b) := by
  have e : feasible ν γ Ψ P b = simplex S A ∩
      ((⋂ s, {μ | flow γ P μ s = (1 - γ) * ν s}) ∩ ⋂ k, {μ | cost Ψ μ k ≤ b k}) := by
    ext μ
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨occ_subset_simplex hν hP h0 h1 h,
        Set.mem_iInter.2 ((occ_iff hν hP h0 h1 μ).1 h).2, Set.mem_iInter.2 hc⟩
    · rintro ⟨h, hf, hc⟩
      exact ⟨(occ_iff hν hP h0 h1 μ).2 ⟨h.1, Set.mem_iInter.1 hf⟩, Set.mem_iInter.1 hc⟩
  constructor
  · rw [e]
    refine isCompact_simplex.inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun s => isClosed_eq (continuous_flow γ P s) continuous_const
    · exact isClosed_iInter fun k => isClosed_le (continuous_cost Ψ k) continuous_const
  · rintro μ ⟨hμ, hc⟩ μ' ⟨hμ', hc'⟩ u v hu hv huv
    obtain ⟨hn, hf⟩ := (occ_iff hν hP h0 h1 μ).1 hμ
    obtain ⟨hn', hf'⟩ := (occ_iff hν hP h0 h1 μ').1 hμ'
    refine ⟨(occ_iff hν hP h0 h1 _).2 ⟨fun s a => ?_, fun s => ?_⟩, fun k => ?_⟩
    · exact add_nonneg (mul_nonneg hu (hn s a)) (mul_nonneg hv (hn' s a))
    · rw [flow_add, flow_smul, flow_smul, hf, hf', ← add_mul, huv, one_mul]
    · rw [cost_add, cost_smul, cost_smul]
      calc u * cost Ψ μ k + v * cost Ψ μ' k ≤ u * b k + v * b k :=
            add_le_add (mul_le_mul_of_nonneg_left (hc k) hu) (mul_le_mul_of_nonneg_left (hc' k) hv)
        _ = b k := by rw [← add_mul, huv, one_mul]

lemma objective_add_smul (f : Table S A → ℝ) (r w μ : Table S A) (T : ℝ) :
    objective f (r + T • w) μ = objective f r μ + T * ∑ s, ∑ a, w s a * μ s a := by
  simp only [objective, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Adding a reward that is constant on `F` does not change the maximizers. -/
lemma optimal_shift {f : Table S A → ℝ} {F : Set (Table S A)} {w : Table S A} {c : ℝ}
    (hw : ∀ μ ∈ F, ∑ s, ∑ a, w s a * μ s a = c) (r : Table S A) (T : ℝ) :
    optimal f F (r + T • w) = optimal f F r := by
  ext μ
  change (μ ∈ F ∧ ∀ μ' ∈ F, objective f (r + T • w) μ' ≤ objective f (r + T • w) μ) ↔
    (μ ∈ F ∧ ∀ μ' ∈ F, objective f r μ' ≤ objective f r μ)
  simp only [objective_add_smul]
  refine and_congr_right fun hμ => forall₂_congr fun μ' hμ' => ?_
  rw [hw μ hμ, hw μ' hμ', add_le_add_iff_right]

end Optimal

/-! ### The construction -/

section Construction

variable {S A : Type} [Fintype S] [Fintype A]

open Classical in
/-- Potential shaping by the indicator of the state `s₁`, for the kernel `P`. -/
def shaping (γ : ℝ) (P : Kernel S A) (s₁ : S) : Table S A :=
  fun s a => (if s = s₁ then 1 else 0) - γ * P s a s₁

lemma shaping_pair (γ : ℝ) (P : Kernel S A) (s₁ : S) (μ : Table S A) :
    ∑ s, ∑ a, shaping γ P s₁ s a * μ s a = flow γ P μ s₁ := by
  classical
  have e : ∀ s, ∑ a, shaping γ P s₁ s a * μ s a
      = (if s = s₁ then ∑ a, μ s a else 0) - γ * ∑ a, P s a s₁ * μ s a := by
    intro s
    simp only [shaping, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    split_ifs <;> simp
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [flow]

/-- The direction of the kernel change: only the row `(s₀, a₀)` moves, toward `s₁`. -/
def rowDir (P : Kernel S A) (s₀ : S) (a₀ : A) (s₁ : S) : S → ℝ := by
  classical exact fun s' => (if s' = s₁ then 1 else 0) - P s₀ a₀ s'

open Classical in
def kernelDir (P : Kernel S A) (s₀ : S) (a₀ : A) (s₁ : S) : Kernel S A :=
  fun s a s' => if s = s₀ ∧ a = a₀ then rowDir P s₀ a₀ s₁ s' else 0

omit [Fintype A] in
lemma moved_isKernel {P : Kernel S A} (hP : IsKernel P) (s₀ : S) (a₀ : A) (s₁ : S) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1) : IsKernel (P + η • kernelDir P s₀ a₀ s₁) := by
  classical
  intro s a
  by_cases h : s = s₀ ∧ a = a₀
  · obtain ⟨rfl, rfl⟩ := h
    have e : ∀ s', (P + η • kernelDir P s a s₁) s a s'
        = (1 - η) * P s a s' + η * (if s' = s₁ then 1 else 0) := by
      intro s'
      simp only [kernelDir, rowDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, and_self, ↓reduceIte]
      ring
    refine ⟨fun s' => ?_, ?_⟩
    · rw [e]
      have := (hP s a).1 s'
      have : 0 ≤ 1 - η := by linarith
      positivity
    · simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, (hP s a).2]
      simp
  · have e : (P + η • kernelDir P s₀ a₀ s₁) s a = P s a := by
      funext s'; simp [kernelDir, h]
    rw [e]; exact hP s a

/-- Flow under the moved kernel. -/
lemma flow_moved (γ : ℝ) (P : Kernel S A) (s₀ : S) (a₀ : A) (s₁ : S) (η : ℝ) (μ : Table S A)
    (s : S) : flow γ (P + η • kernelDir P s₀ a₀ s₁) μ s
      = flow γ P μ s - γ * η * μ s₀ a₀ * rowDir P s₀ a₀ s₁ s := by
  classical
  have e : ∑ s', ∑ a, (P + η • kernelDir P s₀ a₀ s₁) s' a s * μ s' a
      = ∑ s', ∑ a, P s' a s * μ s' a + η * rowDir P s₀ a₀ s₁ s * μ s₀ a₀ := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single s₀, Finset.sum_eq_single a₀]
    · simp [kernelDir]
    · intro a _ ha; simp [kernelDir, ha]
    · simp
    · intro s' _ hs; simp [kernelDir, hs]
    · simp
  unfold flow
  rw [e]; ring

open Classical in
/-- Put the state weights `x` on the actions chosen by `σ`. -/
def lift (σ : S → A) (x : S → ℝ) : Table S A := fun s a => if a = σ s then x s else 0

lemma flow_lift (γ : ℝ) (P : Kernel S A) (σ : S → A) (x : S → ℝ) (s : S) :
    flow γ P (lift σ x) s = x s - γ * ∑ s', P s' (σ s') s * x s' := by
  classical
  simp [flow, lift]

lemma lift_solve {P : Kernel S A} (hP : IsKernel P) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (σ : S → A) (g : S → ℝ) : ∃ x, ∀ s, flow γ P (lift σ x) s = g s := by
  obtain ⟨x, hx⟩ := contraction_solve (Q := fun s => P s (σ s)) (fun s => hP s (σ s)) h0 h1 g
  exact ⟨x, fun s => by rw [flow_lift]; exact hx s⟩

end Construction

/-! ### Main theorem -/

section Main

/-- A positive point with strict costs stays so after a small move. -/
lemma small_move {S A K : Type} [Fintype S] [Fintype A] [Fintype K] {Ψ : S → A → K → ℝ}
    {b : K → ℝ} {μ : Table S A} (hpos : ∀ s a, 0 < μ s a) (hslack : ∀ k, cost Ψ μ k < b k)
    (z : Table S A) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ s a, 0 < (μ + t • z) s a) ∧ ∀ k, cost Ψ (μ + t • z) k < b k := by
  refine Filter.Eventually.and ?_ ?_
  · refine Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun a => ?_
    have hc : Continuous fun t : ℝ => (μ + t • z) s a := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hpos s a))
  · refine Filter.eventually_all.2 fun k => ?_
    have hc : Continuous fun t : ℝ => cost Ψ (μ + t • z) k := by
      simp only [cost_add, cost_smul]; fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hslack k))

/-- Stronger form. One kernel and one pair of rewards work for all thresholds near `b₀`. -/
theorem frl148_uniform {S A K : Type} [Fintype S] [Fintype A] [Fintype K]
    [Nontrivial S] [Nontrivial A]
    (I : Source S A K) (Np : Seminorm ℝ (Kernel S A)) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Kernel S A, IsKernel P ∧ Np (P - I.P₀) < ε ∧ ∃ r ∈ I.C, ∃ r' ∈ I.C,
      ∀ᶠ b in 𝓝 I.b₀, (I.F P b).Nonempty ∧
        ∃ μ μ', I.O P b r = {μ} ∧ I.O P b r' = {μ'} ∧ μ ≠ μ' := by
  classical
  have g0 := I.γ_pos
  have g1 := I.γ_lt_one
  have hP0 := I.P₀_kernel
  obtain ⟨μ₀, ⟨hocc, -⟩, hpos, hslack⟩ := I.slater
  have hflow₀ := ((occ_iff I.ν_dist hP0 g0.le g1 μ₀).1 hocc).2
  -- the state-action pair whose row moves, and a policy `σ` that never uses it
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne A
  let σ : S → A := fun _ => a₁
  have hlift : ∀ x, lift σ x s₀ a₀ = 0 := fun x => by simp [lift, σ, ha]
  -- a next state that the row does not reach with certainty
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, I.P₀ s₀ a₀ s₁ < 1 := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne S
    by_contra hcon
    have hcon' : ∀ s, 1 ≤ I.P₀ s₀ a₀ s := fun s => not_lt.1 fun h => hcon ⟨s, h⟩
    have h2 : I.P₀ s₀ a₀ u + I.P₀ s₀ a₀ v ≤ 1 := by
      rw [← (hP0 s₀ a₀).2, ← Finset.sum_pair huv]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun x _ _ => (hP0 s₀ a₀).1 x
    linarith [hcon' u, hcon' v]
  have hg : 0 < rowDir I.P₀ s₀ a₀ s₁ s₁ := by simp only [rowDir, ↓reduceIte]; linarith
  -- choose the size `η` of the kernel change
  obtain ⟨x, hx⟩ := lift_solve hP0 g0.le g1 σ (rowDir I.P₀ s₀ a₀ s₁)
  have hN : ∀ᶠ η : ℝ in 𝓝 0, η * Np (kernelDir I.P₀ s₀ a₀ s₁) < ε := by
    have hc : Continuous fun η : ℝ => η * Np (kernelDir I.P₀ s₀ a₀ s₁) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨η, ⟨⟨⟨hposa, hslacka⟩, hηN⟩, hη1⟩, hη0⟩ :=
    ((((small_move hpos hslack ((I.γ * μ₀ s₀ a₀) • lift σ x)).and hN).and
      (gt_mem_nhds (zero_lt_one' ℝ))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  replace hη0 : 0 < η := hη0
  set μa : Table S A := μ₀ + η • ((I.γ * μ₀ s₀ a₀) • lift σ x) with hμa
  let P : Kernel S A := I.P₀ + η • kernelDir I.P₀ s₀ a₀ s₁
  have hP : IsKernel P := moved_isKernel hP0 s₀ a₀ s₁ hη0.le hη1.le
  have hflowP : ∀ μ s, flow I.γ P μ s
      = flow I.γ I.P₀ μ s - I.γ * η * μ s₀ a₀ * rowDir I.P₀ s₀ a₀ s₁ s :=
    fun μ s => flow_moved I.γ I.P₀ s₀ a₀ s₁ η μ s
  have ha0 : μa s₀ a₀ = μ₀ s₀ a₀ := by simp [hμa, hlift]
  have hflowa : ∀ s, flow I.γ P μa s = (1 - I.γ) * I.ν s := by
    intro s
    rw [hflowP, ha0, hμa, flow_add, flow_smul, flow_smul, hx, hflow₀]; ring
  -- a direction along which the mass of `(s₀, a₀)` changes
  let e : Table S A := fun s a => if s = s₀ ∧ a = a₀ then 1 else 0
  obtain ⟨y, hy⟩ := lift_solve hP0 g0.le g1 σ (flow I.γ P e)
  let h : Table S A := e + (-1 : ℝ) • lift σ y
  have hh : h s₀ a₀ = 1 := by simp [h, hlift, e]
  have hflowh : ∀ s, flow I.γ P h s = 0 := by
    intro s
    have : flow I.γ P (lift σ y) s = flow I.γ I.P₀ (lift σ y) s := by
      rw [hflowP, hlift]; ring
    rw [flow_add, flow_smul, this, hy]; ring
  obtain ⟨τ, ⟨hposb, hslackb⟩, hτ⟩ :=
    ((small_move hposa hslacka h).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  replace hτ : 0 < τ := hτ
  set μb : Table S A := μa + τ • h with hμb
  have hb0 : μb s₀ a₀ = μ₀ s₀ a₀ + τ := by simp [hμb, ha0, hh]
  have hflowb : ∀ s, flow I.γ P μb s = (1 - I.γ) * I.ν s := by
    intro s
    rw [hμb, flow_add, flow_smul, hflowa, hflowh]; ring
  have hocca : μa ∈ occupancies I.ν P I.γ :=
    (occ_iff I.ν_dist hP g0.le g1 _).2 ⟨fun s a => (hposa s a).le, hflowa⟩
  have hoccb : μb ∈ occupancies I.ν P I.γ :=
    (occ_iff I.ν_dist hP g0.le g1 _).2 ⟨fun s a => (hposb s a).le, hflowb⟩
  -- the two rewards
  obtain ⟨r₀, hr₀⟩ := I.explained
  obtain ⟨B, hB⟩ := (isCompact_simplex (S := S) (A := A)).exists_bound_of_continuousOn
    ((objective_continuousOn I.f_continuous r₀).mono I.simplex_subset)
  let w : Table S A := shaping I.γ I.P₀ s₁
  let c : ℝ := I.γ * η * rowDir I.P₀ s₀ a₀ s₁ s₁
  have hc : 0 < c := mul_pos (mul_pos g0 hη0) hg
  let T : ℝ := (4 * B + 1) / (c * τ)
  have hT : T * (c * τ) = 4 * B + 1 := div_mul_cancel₀ _ (mul_pos hc hτ).ne'
  have hC : ∀ T : ℝ, r₀ + T • w ∈ I.C := by
    intro T
    have hw : ∀ μ ∈ feasible I.ν I.γ I.Ψ I.P₀ I.b₀,
        ∑ s, ∑ a, w s a * μ s a = (1 - I.γ) * I.ν s₁ := by
      intro μ hμ
      rw [shaping_pair]
      exact ((occ_iff I.ν_dist hP0 g0.le g1 μ).1 hμ.1).2 s₁
    exact (optimal_shift hw r₀ T).trans hr₀
  refine ⟨P, hP, ?_, r₀ + T • w, hC T, r₀ + (-T) • w, hC (-T), ?_⟩
  · have : P - I.P₀ = η • kernelDir I.P₀ s₀ a₀ s₁ := add_sub_cancel_left _ _
    rw [this, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hη0]
    exact hηN
  have hnear : ∀ μ : Table S A, (∀ k, cost I.Ψ μ k < I.b₀ k) →
      ∀ᶠ b in 𝓝 I.b₀, ∀ k, cost I.Ψ μ k ≤ b k := by
    intro μ hμ
    refine Filter.eventually_all.2 fun k => ?_
    have hc : Continuous fun b : K → ℝ => b k := continuous_apply k
    exact (hc.continuousAt.eventually (lt_mem_nhds (hμ k))).mono fun b h => le_of_lt h
  filter_upwards [hnear μa hslacka, hnear μb hslackb] with b hba hbb
  have hFa : μa ∈ I.F P b := ⟨hocca, hba⟩
  have hFb : μb ∈ I.F P b := ⟨hoccb, hbb⟩
  have hsub : I.F P b ⊆ simplex S A := fun μ hμ =>
    occ_subset_simplex I.ν_dist hP g0.le g1 hμ.1
  obtain ⟨hcomp, hconv⟩ := feasible_compact_convex I.ν_dist hP g0.le g1 I.Ψ b
  have hex := optimal_eq_singleton I.f_continuous I.f_strictConvex
    (hsub.trans I.simplex_subset) hcomp hconv ⟨μa, hFa⟩
  obtain ⟨μ, hμ⟩ := hex (r₀ + T • w)
  obtain ⟨μ', hμ'⟩ := hex (r₀ + (-T) • w)
  refine ⟨⟨μa, hFa⟩, μ, μ', hμ, hμ', ?_⟩
  rintro rfl
  have m1 : μ ∈ optimal I.f (I.F P b) (r₀ + T • w) := by
    rw [hμ]; rfl
  have m2 : μ ∈ optimal I.f (I.F P b) (r₀ + (-T) • w) := by
    rw [hμ']; rfl
  -- on the target set the shaping reward is a constant plus `c` times the mass of `(s₀, a₀)`
  have hw : ∀ μ ∈ I.F P b, ∑ s, ∑ a, w s a * μ s a = (1 - I.γ) * I.ν s₁ + c * μ s₀ a₀ := by
    intro μ hμ
    have h1 := ((occ_iff I.ν_dist hP g0.le g1 μ).1 hμ.1).2 s₁
    rw [hflowP] at h1
    rw [shaping_pair]
    simp only [c]; linear_combination h1
  have i1 := m1.2 μb hFb
  have i2 := m2.2 μa hFa
  rw [objective_add_smul, objective_add_smul, hw _ hFb, hw _ m1.1, hb0] at i1
  rw [objective_add_smul, objective_add_smul, hw _ hFa, hw _ m1.1, ha0] at i2
  have ba := hB μa (hsub hFa)
  have bb := hB μb (hsub hFb)
  have bm := hB μ (hsub m1.1)
  rw [Real.norm_eq_abs, abs_le] at ba bb bm
  have hsum : objective I.f r₀ μb + objective I.f r₀ μa + T * (c * τ)
      ≤ 2 * objective I.f r₀ μ := by linear_combination i1 + i2
  rw [hT] at hsum
  linarith [ba.1, bb.1, bm.2]

/-- FRL-148. For every source instance, every norm on kernels (`Np`), every norm on
thresholds (`Nb`) and every `ε > 0` there are two rewards in `C` and a feasible target
`(P, b)` within `ε` at which the two optimal occupancies, each unique, are different.
The norms are only required to be seminorms, which covers every norm. -/
theorem frl148 {S A K : Type} [Fintype S] [Fintype A] [Fintype K] [Nontrivial S] [Nontrivial A]
    (I : Source S A K) (Np : Seminorm ℝ (Kernel S A)) (Nb : Seminorm ℝ (K → ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r ∈ I.C, ∃ r' ∈ I.C, ∃ (P : Kernel S A) (b : K → ℝ),
      IsKernel P ∧ max (Np (P - I.P₀)) (Nb (b - I.b₀)) < ε ∧ (I.F P b).Nonempty ∧
      ∃ μ μ', I.O P b r = {μ} ∧ I.O P b r' = {μ'} ∧ μ ≠ μ' := by
  obtain ⟨P, hP, hN, r, hr, r', hr', h⟩ := frl148_uniform I Np ε hε
  refine ⟨r, hr, r', hr', P, I.b₀, hP, ?_, h.self_of_nhds⟩
  exact max_lt hN (by simpa using hε)

end Main

/-! ### One fixed pair of rewards for every size of the change -/

section FixedPair

variable {S A K : Type} [Fintype S] [Fintype A]

open Classical in
/-- The table that represents a linear functional. -/
def gradTable (L : Table S A →L[ℝ] ℝ) : Table S A :=
  fun s a => L fun s' a' => if s' = s ∧ a' = a then 1 else 0

lemma gradTable_pair (L : Table S A →L[ℝ] ℝ) (μ : Table S A) :
    ∑ s, ∑ a, gradTable L s a * μ s a = L μ := by
  classical
  have e : μ = ∑ s, ∑ a, μ s a • (fun s' a' => if s' = s ∧ a' = a then (1 : ℝ) else 0) := by
    funext s' a'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single s', Finset.sum_eq_single a']
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
  conv_rhs => rw [e]
  simp only [map_sum, map_smul, smul_eq_mul, gradTable, mul_comm]

/-- The derivative of a function along a line. -/
lemma hasDerivAt_line {f : Table S A → ℝ} {μ : Table S A} (hf : DifferentiableAt ℝ f μ)
    (h : Table S A) : HasDerivAt (fun t : ℝ => f (μ + t • h)) (fderiv ℝ f μ h) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => μ + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add μ
  have h2 : HasFDerivAt f (fderiv ℝ f μ) (μ + (0 : ℝ) • h) := by
    simpa using hf.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- The gradient inequality of a convex function. -/
lemma gradient_le {f : Table S A → ℝ} {X : Set (Table S A)} (hc : ConvexOn ℝ X f)
    {μ μ' : Table S A} (hμ : μ ∈ X) (hμ' : μ' ∈ X) (hf : DifferentiableAt ℝ f μ) :
    fderiv ℝ f μ (μ' - μ) ≤ f μ' - f μ := by
  have h := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_line hf (μ' - μ))).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht))
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with t ht ht1
  replace ht : 0 < t := ht
  have h2 := hc.2 hμ hμ' (by linarith : (0 : ℝ) ≤ 1 - t) ht.le (by ring)
  have e : (1 - t) • μ + t • μ' = μ + t • (μ' - μ) := by module
  rw [e] at h2
  simp only [smul_eq_mul] at h2
  rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ ht]
  linarith

/-- With the gradient at `μ` as reward, `μ` is the only maximizer on the whole domain. -/
lemma gradient_reward {f : Table S A → ℝ} {X : Set (Table S A)} (hs : StrictConvexOn ℝ X f)
    {μ μ' : Table S A} (hμ : μ ∈ X) (hμ' : μ' ∈ X) (hne : μ' ≠ μ)
    (hf : DifferentiableAt ℝ f μ) :
    objective f (gradTable (fderiv ℝ f μ)) μ' < objective f (gradTable (fderiv ℝ f μ)) μ := by
  have h1 := hs.2 hμ hμ' (Ne.symm hne) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm := hs.1 hμ hμ' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h2 := gradient_le hs.convexOn hμ hm hf
  have e : (1 / 2 : ℝ) • μ + (1 / 2 : ℝ) • μ' - μ = (1 / 2 : ℝ) • (μ' - μ) := by module
  rw [e, map_smul, map_sub] at h2
  simp only [smul_eq_mul] at h1 h2
  unfold objective
  rw [gradTable_pair, gradTable_pair]
  linarith

/-- First-order condition along a direction in which the feasible set is open. -/
lemma first_order {f : Table S A → ℝ} {F : Set (Table S A)} {r μ h : Table S A}
    (hμ : μ ∈ optimal f F r) (hf : DifferentiableAt ℝ f μ)
    (hF : ∀ᶠ t : ℝ in 𝓝 0, μ + t • h ∈ F) :
    ∑ s, ∑ a, r s a * h s a = fderiv ℝ f μ h := by
  have lin : ∀ t : ℝ, ∑ s, ∑ a, r s a * (μ + t • h) s a
      = ∑ s, ∑ a, r s a * μ s a + t * ∑ s, ∑ a, r s a * h s a := by
    intro t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm]
  have hd : HasDerivAt (fun t : ℝ => objective f r (μ + t • h))
      (∑ s, ∑ a, r s a * h s a - fderiv ℝ f μ h) 0 := by
    simp only [objective, lin]
    have h1 : HasDerivAt (fun t : ℝ => ∑ s, ∑ a, r s a * μ s a
        + t * ∑ s, ∑ a, r s a * h s a) (∑ s, ∑ a, r s a * h s a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (∑ s, ∑ a, r s a * h s a)).const_add (∑ s, ∑ a, r s a * μ s a)
    exact h1.sub (hasDerivAt_line hf h)
  have hmax : IsLocalMax (fun t : ℝ => objective f r (μ + t • h)) 0 := by
    filter_upwards [hF] with t ht
    simpa using hμ.2 _ ht
  exact sub_eq_zero.1 (hmax.hasDerivAt_eq_zero hd)

/-- Away from a unique maximizer the objective stays below the maximum by a margin. -/
lemma margin {f : Table S A → ℝ} {X : Set (Table S A)} (hf : ContinuousOn f X)
    (hX : simplex S A ⊆ X) {r μ : Table S A}
    (hmax : ∀ μ' ∈ X, μ' ≠ μ → objective f r μ' < objective f r μ)
    {U : Set (Table S A)} (hU : U ∈ 𝓝 μ) :
    ∃ κ > 0, ∀ μ' ∈ simplex S A, μ' ∉ U → objective f r μ' ≤ objective f r μ - κ := by
  obtain ⟨V, hVU, hV, hμV⟩ := mem_nhds_iff.1 hU
  have hc : IsCompact (simplex S A \ V) := isCompact_simplex.diff hV
  rcases (simplex S A \ V).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun μ' h1 h2 => ?_⟩
    have : μ' ∈ simplex S A \ V := ⟨h1, fun h => h2 (hVU h)⟩
    rw [he] at this; exact this.elim
  · obtain ⟨m, hm, hmm⟩ := hc.exists_isMaxOn hne
      ((objective_continuousOn hf r).mono fun _ h => hX h.1)
    have hlt := hmax m (hX hm.1) (fun h => hm.2 (h ▸ hμV))
    refine ⟨objective f r μ - objective f r m, sub_pos.2 hlt, fun μ' h1 h2 => ?_⟩
    have : objective f r μ' ≤ objective f r m := hmm ⟨h1, fun h => h2 (hVU h)⟩
    linarith

/-- The assumption of a diverging gradient makes an expert inside the domain positive. -/
lemma expert_pos [Nonempty A] (I : Source S A K) (hint : I.μE ∈ interior I.X) :
    ∀ s a, 0 < I.μE s a := by
  obtain ⟨μ₀, ⟨hocc₀, -⟩, hpos, -⟩ := I.slater
  have hE : I.μE ∈ occupancies I.ν I.P₀ I.γ := by
    obtain ⟨r, hr⟩ := I.explained
    have h : I.μE ∈ optimal I.f (feasible I.ν I.γ I.Ψ I.P₀ I.b₀) r := by rw [hr]; rfl
    exact h.1.1
  have hiff := occ_iff I.ν_dist I.P₀_kernel I.γ_pos.le I.γ_lt_one
  intro s a
  refine (((hiff _).1 hE).1 s a).lt_of_ne' fun h0 => ?_
  -- a zero entry puts the expert on the relative boundary
  have hfr : I.μE ∈ intrinsicFrontier ℝ (occupancies I.ν I.P₀ I.γ) := by
    refine mem_intrinsicFrontier.2 ⟨⟨I.μE, subset_affineSpan ℝ _ hE⟩, ⟨subset_closure hE, ?_⟩, rfl⟩
    intro hin
    let line : ℝ → affineSpan ℝ (occupancies I.ν I.P₀ I.γ) := fun t =>
      ⟨AffineMap.lineMap I.μE μ₀ t, AffineMap.lineMap_mem t (subset_affineSpan ℝ _ hE)
        (subset_affineSpan ℝ _ hocc₀)⟩
    have hline : Continuous line :=
      Continuous.subtype_mk (AffineMap.lineMap_continuous (R := ℝ)) _
    have h0' : line 0 = ⟨I.μE, subset_affineSpan ℝ _ hE⟩ :=
      Subtype.ext (AffineMap.lineMap_apply_zero _ _)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (line t : Table S A) ∈ occupancies I.ν I.P₀ I.γ := by
      have h1 : ∀ᶠ y : affineSpan ℝ (occupancies I.ν I.P₀ I.γ) in 𝓝 (line 0),
          (y : Table S A) ∈ occupancies I.ν I.P₀ I.γ := by
        rw [h0']; exact mem_interior_iff_mem_nhds.1 hin
      exact hline.continuousAt.eventually h1
    obtain ⟨t, ht, hneg⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))).exists
    replace hneg : t < 0 := hneg
    have h1 : 0 ≤ (line t : Table S A) s a := ((hiff _).1 ht).1 s a
    have h2 : (line t : Table S A) s a = t * μ₀ s a := by
      simp [line, AffineMap.lineMap_apply, h0]
    rw [h2] at h1
    nlinarith [hpos s a]
  -- but the gradient at the expert is one finite number
  have h1 := (I.f_steep _ hfr).eventually (eventually_gt_atTop ‖fderiv ℝ I.f I.μE‖)
  exact lt_irrefl _ (h1.self_of_nhdsWithin hint)

/-- One fixed pair of rewards for every `ε`. If the expert lies in the interior of the domain
of the regularizer, then `C` holds one reward `r` and, as close to `r` as we like, another
reward `r'`, so that this one pair is separated within every distance `ε` of the source. -/
theorem frl148_fixed_pair {S A K : Type} [Fintype S] [Fintype A] [Fintype K]
    [Nontrivial S] [Nontrivial A] (I : Source S A K) (hE : I.μE ∈ interior I.X) :
    ∃ r ∈ I.C, ∀ (Nr : Seminorm ℝ (Table S A)) (ρ : ℝ), 0 < ρ →
      ∃ r' ∈ I.C, Nr (r' - r) < ρ ∧
        ∀ (Np : Seminorm ℝ (Kernel S A)) (Nb : Seminorm ℝ (K → ℝ)) (ε : ℝ), 0 < ε →
          ∃ (P : Kernel S A) (b : K → ℝ),
            IsKernel P ∧ max (Np (P - I.P₀)) (Nb (b - I.b₀)) < ε ∧ (I.F P b).Nonempty ∧
            ∃ μ μ', I.O P b r = {μ} ∧ I.O P b r' = {μ'} ∧ μ ≠ μ' := by
  classical
  have g0 := I.γ_pos
  have g1 := I.γ_lt_one
  have hP0 := I.P₀_kernel
  have hEpos := expert_pos I hE
  have hEX := interior_subset hE
  have hdiff := I.f_differentiable _ hE
  have hEF : I.μE ∈ feasible I.ν I.γ I.Ψ I.P₀ I.b₀ := by
    obtain ⟨r, hr⟩ := I.explained
    have h : I.μE ∈ optimal I.f (feasible I.ν I.γ I.Ψ I.P₀ I.b₀) r := by rw [hr]; rfl
    exact h.1
  have hflowE := ((occ_iff I.ν_dist hP0 g0.le g1 _).1 hEF.1).2
  have hsubE : feasible I.ν I.γ I.Ψ I.P₀ I.b₀ ⊆ simplex S A := fun μ hμ =>
    occ_subset_simplex I.ν_dist hP0 g0.le g1 hμ.1
  -- the gradient reward, and shaping added to it
  set r₀ := gradTable (fderiv ℝ I.f I.μE) with hr₀
  have hbest : ∀ μ' ∈ I.X, μ' ≠ I.μE → objective I.f r₀ μ' < objective I.f r₀ I.μE :=
    fun μ' h hne => gradient_reward I.f_strictConvex hEX h hne hdiff
  have hr₀C : optimal I.f (feasible I.ν I.γ I.Ψ I.P₀ I.b₀) r₀ = {I.μE} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hEF, fun μ' h => ?_⟩, fun μ' h => ?_⟩
    · by_cases he : μ' = I.μE
      · rw [he]
      · exact (hbest μ' (I.simplex_subset (hsubE h)) he).le
    · by_contra he
      exact absurd (h.2 _ hEF) (not_le.2 (hbest μ' (I.simplex_subset (hsubE h.1)) he))
  -- the row that moves
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_ne A
  let σ : S → A := fun _ => a₁
  have hlift : ∀ x, lift σ x s₀ a₀ = 0 := fun x => by simp [lift, σ, ha]
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, I.P₀ s₀ a₀ s₁ < 1 := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne S
    by_contra hcon
    have hcon' : ∀ s, 1 ≤ I.P₀ s₀ a₀ s := fun s => not_lt.1 fun h => hcon ⟨s, h⟩
    have h2 : I.P₀ s₀ a₀ u + I.P₀ s₀ a₀ v ≤ 1 := by
      rw [← (hP0 s₀ a₀).2, ← Finset.sum_pair huv]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun x _ _ => (hP0 s₀ a₀).1 x
    linarith [hcon' u, hcon' v]
  have hg : 0 < rowDir I.P₀ s₀ a₀ s₁ s₁ := by simp only [rowDir, ↓reduceIte]; linarith
  set d := rowDir I.P₀ s₀ a₀ s₁ s₁ with hd
  let w : Table S A := shaping I.γ I.P₀ s₁
  have hC : ∀ T : ℝ, r₀ + T • w ∈ I.C := by
    intro T
    have hw : ∀ μ ∈ feasible I.ν I.γ I.Ψ I.P₀ I.b₀,
        ∑ s, ∑ a, w s a * μ s a = (1 - I.γ) * I.ν s₁ := by
      intro μ hμ
      rw [shaping_pair]
      exact ((occ_iff I.ν_dist hP0 g0.le g1 μ).1 hμ.1).2 s₁
    exact (optimal_shift hw r₀ T).trans hr₀C
  refine ⟨r₀, hr₀C, fun Nr ρ hρ => ?_⟩
  -- choose the second reward
  obtain ⟨T, hTρ, hT0⟩ : ∃ T : ℝ, T * Nr w < ρ ∧ 0 < T := by
    have hc : Continuous fun T : ℝ => T * Nr w := by fun_prop
    exact (((hc.continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds (by simpa using hρ))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  refine ⟨r₀ + T • w, hC T, ?_, fun Np Nb ε hε => ?_⟩
  · rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hT0]
    exact hTρ
  -- relax every threshold by `δ`
  obtain ⟨δ, hδε, hδ⟩ : ∃ δ : ℝ, δ * Nb (fun _ => 1) < ε ∧ 0 < δ := by
    have hc : Continuous fun δ : ℝ => δ * Nb (fun _ => 1) := by fun_prop
    exact (((hc.continuousAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds (by simpa using hε))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  let b : K → ℝ := I.b₀ + δ • (fun _ => 1 : K → ℝ)
  have hb : ∀ k, b k = I.b₀ k + δ := fun k => by simp [b]
  have hslackE : ∀ k, cost I.Ψ I.μE k < b k := fun k => by rw [hb]; linarith [hEF.2 k]
  -- a neighborhood of the expert in which no constraint binds
  let U : Set (Table S A) := {μ | μ ∈ interior I.X ∧ (∀ s a, 0 < μ s a) ∧ ∀ k, cost I.Ψ μ k < b k}
  have hU : U ∈ 𝓝 I.μE := by
    refine Filter.Eventually.and (isOpen_interior.mem_nhds hE) (Filter.Eventually.and ?_ ?_)
    · refine Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun a => ?_
      have hc : Continuous fun μ : Table S A => μ s a := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (hEpos s a))
    · exact Filter.eventually_all.2 fun k =>
        (continuous_cost I.Ψ k).continuousAt.eventually (gt_mem_nhds (hslackE k))
  obtain ⟨κ, hκ, hmargin⟩ := margin I.f_continuous I.simplex_subset hbest hU
  -- choose the size `η` of the kernel change
  obtain ⟨x, hx⟩ := lift_solve hP0 g0.le g1 σ (rowDir I.P₀ s₀ a₀ s₁)
  let z : Table S A := (I.γ * I.μE s₀ a₀) • lift σ x
  have hN : ∀ᶠ η : ℝ in 𝓝 0, η * Np (kernelDir I.P₀ s₀ a₀ s₁) < ε := by
    have hc : Continuous fun η : ℝ => η * Np (kernelDir I.P₀ s₀ a₀ s₁) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have hTc : ∀ᶠ η : ℝ in 𝓝 0, T * (I.γ * η * d) < κ / 2 := by
    have hc : Continuous fun η : ℝ => T * (I.γ * η * d) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hκ))
  have hJ : ∀ᶠ η : ℝ in 𝓝 0,
      objective I.f r₀ I.μE - κ / 2 < objective I.f r₀ (I.μE + η • z) := by
    have h1 : ContinuousAt (objective I.f r₀) I.μE :=
      (objective_continuousOn I.f_continuous r₀).continuousAt (mem_interior_iff_mem_nhds.1 hE)
    have h2 : Continuous fun η : ℝ => I.μE + η • z := by fun_prop
    have h3 : Tendsto (fun η : ℝ => I.μE + η • z) (𝓝 0) (𝓝 I.μE) := by
      simpa using h2.tendsto 0
    exact (h1.tendsto.comp h3).eventually (lt_mem_nhds (by linarith))
  obtain ⟨η, ⟨⟨⟨⟨⟨hposa, hslacka⟩, hηN⟩, hη1⟩, hηT⟩, hηJ⟩, hη0⟩ :=
    ((((((small_move hEpos hslackE z).and hN).and (gt_mem_nhds (zero_lt_one' ℝ))).and
      hTc).and hJ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  replace hη0 : 0 < η := hη0
  set μa : Table S A := I.μE + η • z with hμa
  let P : Kernel S A := I.P₀ + η • kernelDir I.P₀ s₀ a₀ s₁
  have hP : IsKernel P := moved_isKernel hP0 s₀ a₀ s₁ hη0.le hη1.le
  have hflowP : ∀ μ s, flow I.γ P μ s
      = flow I.γ I.P₀ μ s - I.γ * η * μ s₀ a₀ * rowDir I.P₀ s₀ a₀ s₁ s :=
    fun μ s => flow_moved I.γ I.P₀ s₀ a₀ s₁ η μ s
  have ha0 : μa s₀ a₀ = I.μE s₀ a₀ := by simp [hμa, z, hlift]
  have hflowa : ∀ s, flow I.γ P μa s = (1 - I.γ) * I.ν s := by
    intro s
    rw [hflowP, ha0, hμa, flow_add, flow_smul, flow_smul, hx, hflowE]; ring
  have hFa : μa ∈ I.F P b :=
    ⟨(occ_iff I.ν_dist hP g0.le g1 _).2 ⟨fun s a => (hposa s a).le, hflowa⟩,
      fun k => (hslacka k).le⟩
  -- the free direction
  let e : Table S A := fun s a => if s = s₀ ∧ a = a₀ then 1 else 0
  obtain ⟨y, hy⟩ := lift_solve hP0 g0.le g1 σ (flow I.γ P e)
  let h : Table S A := e + (-1 : ℝ) • lift σ y
  have hh : h s₀ a₀ = 1 := by simp [h, hlift, e]
  have hflowh : ∀ s, flow I.γ P h s = 0 := by
    intro s
    have : flow I.γ P (lift σ y) s = flow I.γ I.P₀ (lift σ y) s := by
      rw [hflowP, hlift]; ring
    rw [flow_add, flow_smul, this, hy]; ring
  have hsub : I.F P b ⊆ simplex S A := fun μ hμ =>
    occ_subset_simplex I.ν_dist hP g0.le g1 hμ.1
  -- both optima lie in the neighborhood of the expert
  have hc0 : 0 < I.γ * η * d := mul_pos (mul_pos g0 hη0) hg
  have hw : ∀ μ ∈ I.F P b, ∑ s, ∑ a, w s a * μ s a
      = (1 - I.γ) * I.ν s₁ + I.γ * η * d * μ s₀ a₀ := by
    intro μ hμ
    have h1 := ((occ_iff I.ν_dist hP g0.le g1 μ).1 hμ.1).2 s₁
    rw [hflowP] at h1
    rw [shaping_pair]
    linear_combination h1
  have hmass : ∀ μ ∈ I.F P b, 0 ≤ μ s₀ a₀ ∧ μ s₀ a₀ ≤ 1 := by
    intro μ hμ
    obtain ⟨hn, h1⟩ := hsub hμ
    refine ⟨hn s₀ a₀, ?_⟩
    rw [← h1]
    exact (Finset.single_le_sum (fun a _ => hn s₀ a) (Finset.mem_univ a₀)).trans
      (Finset.single_le_sum (f := fun s => ∑ a, μ s a)
        (fun s _ => Finset.sum_nonneg fun a _ => hn s a) (Finset.mem_univ s₀))
  have hnear : ∀ T' : ℝ, 0 ≤ T' → T' ≤ T → ∀ μ ∈ optimal I.f (I.F P b) (r₀ + T' • w), μ ∈ U := by
    intro T' h0 h1 μ hμ
    by_contra hnot
    have i1 := hmargin μ (hsub hμ.1) hnot
    have i2 := hμ.2 μa hFa
    rw [objective_add_smul, objective_add_smul, hw _ hFa, hw _ hμ.1] at i2
    have i3 : T' * (I.γ * η * d) * (μ s₀ a₀ - μa s₀ a₀) ≤ T * (I.γ * η * d) := by
      have j1 : T' * (I.γ * η * d) ≤ T * (I.γ * η * d) := mul_le_mul_of_nonneg_right h1 hc0.le
      have j2 : μ s₀ a₀ - μa s₀ a₀ ≤ 1 := by linarith [(hmass μ hμ.1).2, (hmass μa hFa).1]
      exact (mul_le_of_le_one_right (mul_nonneg h0 hc0.le) j2).trans j1
    linarith
  obtain ⟨hcomp, hconv⟩ := feasible_compact_convex I.ν_dist hP g0.le g1 I.Ψ b
  have hex := optimal_eq_singleton I.f_continuous I.f_strictConvex
    (hsub.trans I.simplex_subset) hcomp hconv ⟨μa, hFa⟩
  obtain ⟨μ, hμ⟩ := hex r₀
  obtain ⟨μ', hμ'⟩ := hex (r₀ + T • w)
  refine ⟨P, b, hP, max_lt ?_ ?_, ⟨μa, hFa⟩, μ, μ', hμ, hμ', ?_⟩
  · have : P - I.P₀ = η • kernelDir I.P₀ s₀ a₀ s₁ := add_sub_cancel_left _ _
    rw [this, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hη0]
    exact hηN
  · have : b - I.b₀ = δ • (fun _ => 1 : K → ℝ) := add_sub_cancel_left _ _
    rw [this, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hδ]
    exact hδε
  rintro rfl
  have m1 : μ ∈ optimal I.f (I.F P b) r₀ := by rw [hμ]; rfl
  have m2 : μ ∈ optimal I.f (I.F P b) (r₀ + T • w) := by rw [hμ']; rfl
  obtain ⟨hUX, hUpos, hUcost⟩ := hnear T hT0.le le_rfl μ m2
  have hopen : ∀ᶠ t : ℝ in 𝓝 0, μ + t • h ∈ I.F P b := by
    filter_upwards [small_move hUpos hUcost h] with t ht
    refine ⟨(occ_iff I.ν_dist hP g0.le g1 _).2 ⟨fun s a => (ht.1 s a).le, fun s => ?_⟩,
      fun k => (ht.2 k).le⟩
    rw [flow_add, flow_smul, hflowh, ((occ_iff I.ν_dist hP g0.le g1 μ).1 m1.1.1).2]; ring
  have f1 := first_order m1 (I.f_differentiable _ hUX) hopen
  have f2 := first_order m2 (I.f_differentiable _ hUX) hopen
  have hwh : ∑ s, ∑ a, w s a * h s a = I.γ * η * d := by
    have h1 := hflowh s₁
    rw [hflowP, hh] at h1
    rw [shaping_pair]
    linear_combination h1
  have hsum : ∑ s, ∑ a, (r₀ + T • w) s a * h s a
      = ∑ s, ∑ a, r₀ s a * h s a + T * ∑ s, ∑ a, w s a * h s a := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hsum, hwh, f1] at f2
  have := mul_pos hT0 hc0
  linarith

end FixedPair

/-! ### The assumptions are satisfiable -/

section Example

/-- Negative entropy of an occupancy table. -/
def negEnt (μ : Table Bool Bool) : ℝ := ∑ s, ∑ a, μ s a * Real.log (μ s a)

/-- The nonnegative orthant. -/
def orthant : Set (Table Bool Bool) := {μ | ∀ s a, 0 ≤ μ s a}

lemma interior_orthant_pos {μ : Table Bool Bool} (h : μ ∈ interior orthant) (s a : Bool) :
    0 < μ s a := by
  have ho : IsOpenMap fun μ : Table Bool Bool => μ s a :=
    (isOpenMap_eval a : IsOpenMap fun g : Bool → ℝ => g a).comp
      (isOpenMap_eval s : IsOpenMap fun g : Bool → Bool → ℝ => g s)
  have h1 : (fun μ : Table Bool Bool => μ s a) '' interior orthant ⊆ interior (Set.Ici 0) := by
    refine (ho.image_interior_subset _).trans (interior_mono ?_)
    rintro _ ⟨ν, hν, rfl⟩
    exact hν s a
  rw [interior_Ici] at h1
  exact h1 ⟨μ, h, rfl⟩

lemma negEnt_strict : StrictConvexOn ℝ orthant negEnt := by
  have hcv : Convex ℝ orthant := by
    intro x hx y hy u v hu hv _ s a
    exact add_nonneg (mul_nonneg hu (hx s a)) (mul_nonneg hv (hy s a))
  refine ⟨hcv, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hle : ∀ s a, (u • x + v • y) s a * Real.log ((u • x + v • y) s a)
      ≤ u * (x s a * Real.log (x s a)) + v * (y s a * Real.log (y s a)) := fun s a =>
    Real.convexOn_mul_log.2 (hx s a) (hy s a) hu.le hv.le huv
  obtain ⟨s, a, hsa⟩ : ∃ s a, x s a ≠ y s a := by
    by_contra hcon
    refine hxy (funext fun s => funext fun a => ?_)
    by_contra h; exact hcon ⟨s, a, h⟩
  have hlt : (u • x + v • y) s a * Real.log ((u • x + v • y) s a)
      < u * (x s a * Real.log (x s a)) + v * (y s a * Real.log (y s a)) :=
    Real.strictConvexOn_mul_log.2 (hx s a) (hy s a) hsa hu hv huv
  have hsum : negEnt (u • x + v • y)
      < ∑ s, ∑ a, (u * (x s a * Real.log (x s a)) + v * (y s a * Real.log (y s a))) := by
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun a _ => hle s a)
      ⟨s, Finset.mem_univ s, Finset.sum_lt_sum (fun a _ => hle s a) ⟨a, Finset.mem_univ a, hlt⟩⟩
  refine hsum.trans_eq ?_
  simp only [negEnt, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]

/-- Evaluation at `(s, a)` as a continuous linear map. -/
def coord (s a : Bool) : Table Bool Bool →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => Bool → ℝ) s)

lemma negEnt_hasFDerivAt {x : Table Bool Bool} (hx : ∀ s a, 0 < x s a) :
    HasFDerivAt negEnt (∑ s, ∑ a, (Real.log (x s a) + 1) • coord s a) x := by
  unfold negEnt
  refine HasFDerivAt.fun_sum fun s _ => HasFDerivAt.fun_sum fun a _ => ?_
  exact (Real.hasDerivAt_mul_log (hx s a).ne').comp_hasFDerivAt x (coord s a).hasFDerivAt

lemma negEnt_grad_norm {x : Table Bool Bool} (hx : ∀ s a, 0 < x s a) (s a : Bool) :
    -(Real.log (x s a)) - 1 ≤ ‖fderiv ℝ negEnt x‖ := by
  rw [(negEnt_hasFDerivAt hx).fderiv]
  set L := ∑ s, ∑ a, (Real.log (x s a) + 1) • coord s a with hL
  let e : Table Bool Bool := fun s' a' => if s' = s ∧ a' = a then 1 else 0
  have he : ‖e‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro s'
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro a'
    simp only [e]; split_ifs <;> simp
  have hLe : L e = Real.log (x s a) + 1 := by
    have hc : ∀ s' a', coord s' a' e = if s' = s ∧ a' = a then 1 else 0 := fun _ _ => rfl
    cases s <;> cases a <;> simp [hL, hc]
  calc -(Real.log (x s a)) - 1 = -(L e) := by rw [hLe]; ring
    _ ≤ ‖L e‖ := neg_le_abs _
    _ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
    _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg _) he

lemma frontier_zero {ν : Bool → ℝ} {P : Kernel Bool Bool} {γ : ℝ} (hν : IsDist ν)
    (hP : IsKernel P) (h0 : 0 ≤ γ) (h1 : γ < 1) {μ : Table Bool Bool}
    (h : μ ∈ intrinsicFrontier ℝ (occupancies ν P γ)) : ∃ s a, μ s a ≤ 0 := by
  by_contra hcon
  have hpos : ∀ s a, 0 < μ s a := fun s a => not_le.1 fun h => hcon ⟨s, a, h⟩
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicFrontier.1 h
  refine hy.2 (mem_interior.2 ⟨{z | ∀ s a, 0 < (z : Table Bool Bool) s a}, ?_, ?_, hpos⟩)
  · intro z hz
    refine (occ_iff hν hP h0 h1 _).2 ⟨fun s a => (hz s a).le, ?_⟩
    refine affineSpan_induction (p := fun μ => ∀ s, flow γ P μ s = (1 - γ) * ν s) z.2
      (fun μ hμ => ((occ_iff hν hP h0 h1 μ).1 hμ).2) ?_
    intro c u v w hu hv hw s
    have e : c • (u -ᵥ v) +ᵥ w = c • u + ((-c) • v + w) := by
      simp only [vsub_eq_sub, vadd_eq_add]; module
    rw [e, flow_add, flow_add, flow_smul, flow_smul, hu, hv, hw]; ring
  · have e : {z : affineSpan ℝ (occupancies ν P γ) | ∀ s a, 0 < (z : Table Bool Bool) s a}
        = ⋂ s, ⋂ a, {z : affineSpan ℝ (occupancies ν P γ) |
          0 < (z : Table Bool Bool) s a} := by
      ext z; simp
    rw [e]
    refine isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun a => ?_
    refine isOpen_lt continuous_const ?_
    exact (continuous_apply a).comp ((continuous_apply s).comp continuous_subtype_val)

/-- The assumptions are satisfiable, also those of `frl148_fixed_pair`, and also with an expert
on an active cost constraint: there is a source instance with two states, two actions and one
cost that binds at the expert, and the expert lies in the interior of the domain. -/
theorem source_example : ∃ I : Source Bool Bool Unit,
    cost I.Ψ I.μE () = I.b₀ () ∧ I.μE ∈ interior I.X := by
  let ν : Bool → ℝ := fun _ => 1 / 2
  let P : Kernel Bool Bool := fun _ _ _ => 1 / 2
  let Ψ : Bool → Bool → Unit → ℝ := fun _ a _ => if a then 1 else 0
  have hν : IsDist ν := ⟨fun _ => by simp only [ν]; norm_num, by simp [ν]⟩
  have hP : IsKernel P := fun _ _ => ⟨fun _ => by simp only [P]; norm_num, by simp [P]⟩
  have g0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have g1 : (1 / 2 : ℝ) < 1 := by norm_num
  let u : Table Bool Bool := fun _ a => if a then 1 / 16 else 7 / 16
  have hu : u ∈ feasible ν (1 / 2) Ψ P (fun _ => 1 / 4) ∧ (∀ s a, 0 < u s a) ∧
      ∀ k, cost Ψ u k < 1 / 4 := by
    have hc : ∀ k, cost Ψ u k < 1 / 4 := by
      intro k; simp only [cost, Fintype.sum_bool, Ψ, u]; norm_num
    have hp : ∀ s a, 0 < u s a := fun s a => by cases a <;> (simp only [u]; norm_num)
    refine ⟨⟨(occ_iff hν hP g0 g1 u).2 ⟨fun s a => (hp s a).le, fun s => ?_⟩,
      fun k => (hc k).le⟩, hp, hc⟩
    simp only [flow, Fintype.sum_bool, u, P, ν]; norm_num
  have hsub : simplex Bool Bool ⊆ orthant := fun μ h => h.1
  have hcont : ContinuousOn negEnt orthant := by
    have h : ∀ s a, Continuous fun μ : Table Bool Bool => μ s a * Real.log (μ s a) :=
      fun s a => Real.continuous_mul_log.comp ((continuous_apply a).comp (continuous_apply s))
    have : Continuous negEnt := by
      unfold negEnt
      simp only [Fintype.sum_bool]
      exact ((h _ _).add (h _ _)).add ((h _ _).add (h _ _))
    exact this.continuousOn
  -- the expert, with the gradient at the expert as reward
  let m : Table Bool Bool := fun _ a => if a then 1 / 8 else 3 / 8
  have hmpos : ∀ s a, 0 < m s a := fun s a => by cases a <;> (simp only [m]; norm_num)
  have hbind : cost Ψ m () = 1 / 4 := by
    simp only [cost, Fintype.sum_bool, Ψ, m]; norm_num
  have hmF : m ∈ feasible ν (1 / 2) Ψ P (fun _ => 1 / 4) := by
    refine ⟨(occ_iff hν hP g0 g1 m).2 ⟨fun s a => (hmpos s a).le, fun s => ?_⟩,
      fun _ => hbind.le⟩
    simp only [flow, Fintype.sum_bool, m, P, ν]; norm_num
  have hmint : m ∈ interior orthant := by
    refine mem_interior_iff_mem_nhds.2 (Filter.eventually_all.2 fun s =>
      Filter.eventually_all.2 fun a => ?_)
    have hc : Continuous fun μ : Table Bool Bool => μ s a := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (hmpos s a))).mono fun μ h => le_of_lt h
  have hE : optimal negEnt (feasible ν (1 / 2) Ψ P fun _ => 1 / 4)
      (gradTable (fderiv ℝ negEnt m)) = {m} := by
    have hbest : ∀ μ' ∈ feasible ν (1 / 2) Ψ P (fun _ => 1 / 4), μ' ≠ m →
        objective negEnt (gradTable (fderiv ℝ negEnt m)) μ'
          < objective negEnt (gradTable (fderiv ℝ negEnt m)) m := fun μ' h hne =>
      gradient_reward negEnt_strict (interior_subset hmint)
        (hsub (occ_subset_simplex hν hP g0 g1 h.1)) hne
        (negEnt_hasFDerivAt hmpos).differentiableAt
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hmF, fun μ' h => ?_⟩, fun μ' h => ?_⟩
    · by_cases he : μ' = m
      · rw [he]
      · exact (hbest μ' h he).le
    · by_contra he
      exact absurd (h.2 _ hmF) (not_le.2 (hbest μ' h.1 he))
  refine ⟨{ ν := ν, ν_dist := hν, γ := 1 / 2, γ_pos := by norm_num, γ_lt_one := g1, Ψ := Ψ
            P₀ := P, P₀_kernel := hP, b₀ := fun _ => 1 / 4, slater := ⟨u, hu⟩, X := orthant
            X_closed := ?_, X_convex := negEnt_strict.1, simplex_subset := hsub, f := negEnt
            f_continuous := hcont, f_strictConvex := negEnt_strict
            f_differentiable := fun μ hμ =>
              (negEnt_hasFDerivAt (interior_orthant_pos hμ)).differentiableAt
            f_steep := ?_, μE := m, explained := ⟨_, hE⟩ }, hbind, hmint⟩
  · have e : orthant = ⋂ s, ⋂ a, {μ | 0 ≤ μ s a} := by ext μ; simp [orthant]
    rw [e]
    exact isClosed_iInter fun s => isClosed_iInter fun a =>
      isClosed_le continuous_const ((continuous_apply a).comp (continuous_apply s))
  · intro μ hμ
    obtain ⟨s, a, h⟩ := frontier_zero hν hP g0 g1 hμ
    have hcl : ∀ᶠ x in 𝓝[interior orthant] μ, x ∈ interior orthant := self_mem_nhdsWithin
    have hc : Tendsto (fun x : Table Bool Bool => x s a) (𝓝[interior orthant] μ)
        (𝓝[>] (0 : ℝ)) := by
      have hc1 : Tendsto (fun x : Table Bool Bool => x s a) (𝓝[interior orthant] μ)
          (𝓝 (μ s a)) :=
        (((continuous_apply a).comp (continuous_apply s)).tendsto μ).mono_left
          nhdsWithin_le_nhds
      by_cases hz : μ s a = 0
      · rw [hz] at hc1
        exact tendsto_nhdsWithin_iff.2
          ⟨hc1, hcl.mono fun x hx => interior_orthant_pos hx s a⟩
      · have hneg : ∀ᶠ x in 𝓝[interior orthant] μ, x s a < 0 :=
          hc1.eventually (gt_mem_nhds (lt_of_le_of_ne h hz))
        have hbot : 𝓝[interior orthant] μ = ⊥ := by
          rw [← Filter.eventually_false_iff_eq_bot]
          filter_upwards [hneg, hcl] with x h1 h2
          exact absurd (interior_orthant_pos h2 s a) (not_lt.2 h1.le)
        rw [hbot]; exact tendsto_bot
    have hlog : Tendsto (fun x : Table Bool Bool => -(Real.log (x s a)) - 1)
        (𝓝[interior orthant] μ) atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hc))
    exact tendsto_atTop_mono' _
      (hcl.mono fun x hx => negEnt_grad_norm (interior_orthant_pos hx) s a) hlog

end Example

end FRL148

open FRL148

example : ∀ {S A K : Type} [Fintype S] [Fintype A] [Fintype K] [Nontrivial S] [Nontrivial A] (I : Source S A K) (Np : Seminorm ℝ (Kernel S A)) (Nb : Seminorm ℝ (K → ℝ)) (ε : ℝ) (_hε : 0 < ε), ∃ r ∈ I.C, ∃ r' ∈ I.C, ∃ (P : Kernel S A) (b : K → ℝ), IsKernel P ∧ max (Np (P - I.P₀)) (Nb (b - I.b₀)) < ε ∧ (I.F P b).Nonempty ∧ ∃ μ μ', I.O P b r = {μ} ∧ I.O P b r' = {μ'} ∧ μ ≠ μ' := FRL148.frl148
#print axioms FRL148.frl148

example : ∀ {S A K : Type} [Fintype S] [Fintype A] [Fintype K] [Nontrivial S] [Nontrivial A] (I : Source S A K) (Np : Seminorm ℝ (Kernel S A)) (ε : ℝ) (_hε : 0 < ε), ∃ P : Kernel S A, IsKernel P ∧ Np (P - I.P₀) < ε ∧ ∃ r ∈ I.C, ∃ r' ∈ I.C, ∀ᶠ b in 𝓝 I.b₀, (I.F P b).Nonempty ∧ ∃ μ μ', I.O P b r = {μ} ∧ I.O P b r' = {μ'} ∧ μ ≠ μ' := FRL148.frl148_uniform
#print axioms FRL148.frl148_uniform

example : ∀ {S A K : Type} [Fintype S] [Fintype A] [Fintype K] [Nontrivial S] [Nontrivial A] (I : Source S A K) (_hE : I.μE ∈ interior I.X), ∃ r ∈ I.C, ∀ (Nr : Seminorm ℝ (Table S A)) (ρ : ℝ), 0 < ρ → ∃ r' ∈ I.C, Nr (r' - r) < ρ ∧ ∀ (Np : Seminorm ℝ (Kernel S A)) (Nb : Seminorm ℝ (K → ℝ)) (ε : ℝ), 0 < ε → ∃ (P : Kernel S A) (b : K → ℝ), IsKernel P ∧ max (Np (P - I.P₀)) (Nb (b - I.b₀)) < ε ∧ (I.F P b).Nonempty ∧ ∃ μ μ', I.O P b r = {μ} ∧ I.O P b r' = {μ'} ∧ μ ≠ μ' := FRL148.frl148_fixed_pair
#print axioms FRL148.frl148_fixed_pair

example : ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] {ν : S → ℝ} {P : Kernel S A} {γ : ℝ} (_hν : IsDist ν) (_hP : IsKernel P) (_h0 : 0 ≤ γ) (_h1 : γ < 1) (μ : Table S A), μ ∈ occupancies ν P γ ↔ (∀ s a, 0 ≤ μ s a) ∧ ∀ s, ∑ a, μ s a - γ * ∑ s', ∑ a, P s' a s * μ s' a = (1 - γ) * ν s := FRL148.mem_occupancies_iff
#print axioms FRL148.mem_occupancies_iff

example : ∃ I : Source Bool Bool Unit, cost I.Ψ I.μE () = I.b₀ () ∧ I.μE ∈ interior I.X := FRL148.source_example
#print axioms FRL148.source_example

-- FrontierRL FRL-575: Sharp Minimax Regret Characterization for Learning Proper Scoring Rules.
-- Reference: Chen, Wu, Wu, Yang (ICML 2023), "How much profit is lost while learning to pay for accurate information?"
-- Formalizes Theorem 1 (uniform O_tilde(sqrt T) upper bound via DOUBLING-GAUGE-UCB),
-- Theorem 2 (matching Omega(sqrt T) lower bound >= (1/60) sqrt T for all adaptive policies),
-- and the sharp minimax resolution establishing Theta_tilde(sqrt T) and refuting T^(2/3) tightness.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

namespace FrontierRL.ScoringRegret575

section Stage1_Model
open scoped BigOperators
open MeasureTheory

-- Fixed model parameters independent of the horizon T.
structure Params where
  K : ℕ
  C_O : ℕ
  N_Ω : ℕ
  N_A : ℕ
  B_S : ℝ
  B_u : ℝ
  γ : ℝ
  hK : 0 < K
  hO : 0 < C_O
  hΩ : 0 < N_Ω
  hA : 0 < N_A
  hBS : 0 < B_S
  hBu : 0 ≤ B_u
  hγ : 0 < γ

def Params.Dmax (P : Params) : ℕ := 1 + P.C_O * P.N_Ω

lemma Params.Dmax_pos (P : Params) : 0 < P.Dmax := by
  unfold Params.Dmax
  omega

-- Probability simplex Delta(Omega) over Fin n.
@[ext]
structure Simplex (n : ℕ) where
  val : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ val i
  sum_eq_one : ∑ i, val i = 1

def dot {n : ℕ} (v : Fin n → ℝ) (σ : Simplex n) : ℝ :=
  ∑ ω, v ω * σ.val ω

lemma dot_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ ω, 0 ≤ v ω) (σ : Simplex n) :
    0 ≤ dot v σ := by
  unfold dot
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hv ω) (σ.nonneg ω))

lemma dot_le_bound {n : ℕ} {v : Fin n → ℝ} {B : ℝ} (hv : ∀ ω, v ω ≤ B) (σ : Simplex n) :
    dot v σ ≤ B := by
  unfold dot
  calc ∑ ω, v ω * σ.val ω
      ≤ ∑ ω, B * σ.val ω :=
        Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_right (hv ω) (σ.nonneg ω))
    _ = B * ∑ ω, σ.val ω := by rw [← Finset.mul_sum]
    _ = B := by rw [σ.sum_eq_one, mul_one]

lemma bound_le_dot {n : ℕ} {v : Fin n → ℝ} {B : ℝ} (hv : ∀ ω, B ≤ v ω) (σ : Simplex n) :
    B ≤ dot v σ := by
  unfold dot
  calc B = B * ∑ ω, σ.val ω := by rw [σ.sum_eq_one, mul_one]
    _ = ∑ ω, B * σ.val ω := by rw [Finset.mul_sum]
    _ ≤ ∑ ω, v ω * σ.val ω :=
        Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_right (hv ω) (σ.nonneg ω))

lemma abs_dot_le {n : ℕ} {v : Fin n → ℝ} {B : ℝ} (hv : ∀ ω, |v ω| ≤ B) (σ : Simplex n) :
    |dot v σ| ≤ B := by
  rw [abs_le]
  constructor
  · exact bound_le_dot (fun ω => (abs_le.mp (hv ω)).1) σ
  · exact dot_le_bound (fun ω => (abs_le.mp (hv ω)).2) σ

lemma dot_add {n : ℕ} (v w : Fin n → ℝ) (σ : Simplex n) :
    dot (fun ω => v ω + w ω) σ = dot v σ + dot w σ := by
  unfold dot
  simp [add_mul, Finset.sum_add_distrib]

lemma dot_sub {n : ℕ} (v w : Fin n → ℝ) (σ : Simplex n) :
    dot (fun ω => v ω - w ω) σ = dot v σ - dot w σ := by
  unfold dot
  simp [sub_mul, Finset.sum_sub_distrib]

lemma dot_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) (σ : Simplex n) :
    dot (fun ω => c * v ω) σ = c * dot v σ := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  ring

noncomputable def Simplex.pointMass {n : ℕ} (ω₀ : Fin n) : Simplex n where
  val := fun ω => if ω = ω₀ then 1 else 0
  nonneg := fun ω => by split_ifs <;> linarith
  sum_eq_one := by simp

lemma dot_pointMass {n : ℕ} (v : Fin n → ℝ) (ω₀ : Fin n) :
    dot v (Simplex.pointMass ω₀) = v ω₀ := by
  unfold dot Simplex.pointMass
  simp

-- Bounded nonnegative proper scoring rule S : Delta(Omega) x Omega -> [0, B_S].
@[ext]
structure ProperScore (N_Ω : ℕ) (B_S : ℝ) where
  score : Simplex N_Ω → Fin N_Ω → ℝ
  nonneg : ∀ σ ω, 0 ≤ score σ ω
  le_bound : ∀ σ ω, score σ ω ≤ B_S
  proper : ∀ σ τ, dot (score τ) σ ≤ dot (score σ) σ

def ProperScore.expected {N_Ω : ℕ} {B_S : ℝ} (S : ProperScore N_Ω B_S) (σ : Simplex N_Ω) : ℝ :=
  dot (S.score σ) σ

lemma ProperScore.expected_nonneg {N_Ω : ℕ} {B_S : ℝ} (S : ProperScore N_Ω B_S)
    (σ : Simplex N_Ω) : 0 ≤ S.expected σ :=
  dot_nonneg (S.nonneg σ) σ

lemma ProperScore.expected_le {N_Ω : ℕ} {B_S : ℝ} (S : ProperScore N_Ω B_S)
    (σ : Simplex N_Ω) : S.expected σ ≤ B_S :=
  dot_le_bound (S.le_bound σ) σ

def ProperScore.zero (N_Ω : ℕ) {B_S : ℝ} (hBS : 0 ≤ B_S) : ProperScore N_Ω B_S where
  score := fun _ _ => 0
  nonneg := fun _ _ => le_refl 0
  le_bound := fun _ _ => hBS
  proper := fun _ _ => le_refl _

lemma ProperScore.zero_expected (N_Ω : ℕ) {B_S : ℝ} (hBS : 0 ≤ B_S) (σ : Simplex N_Ω) :
    (ProperScore.zero N_Ω hBS).expected σ = 0 := by
  unfold ProperScore.expected ProperScore.zero dot
  simp

-- Joint distribution P_e in Delta(O x Omega).
@[ext]
structure JointDist (C_O N_Ω : ℕ) where
  prob : Fin C_O → Fin N_Ω → ℝ
  nonneg : ∀ o ω, 0 ≤ prob o ω
  sum_eq_one : ∑ o, ∑ ω, prob o ω = 1

def JointDist.margO {C_O N_Ω : ℕ} (D : JointDist C_O N_Ω) (o : Fin C_O) : ℝ :=
  ∑ ω, D.prob o ω

lemma JointDist.margO_nonneg {C_O N_Ω : ℕ} (D : JointDist C_O N_Ω) (o : Fin C_O) :
    0 ≤ D.margO o :=
  Finset.sum_nonneg (fun ω _ => D.nonneg o ω)

lemma JointDist.sum_margO {C_O N_Ω : ℕ} (D : JointDist C_O N_Ω) :
    ∑ o, D.margO o = 1 :=
  D.sum_eq_one

lemma JointDist.prob_eq_zero_of_margO_eq_zero {C_O N_Ω : ℕ} (D : JointDist C_O N_Ω)
    {o : Fin C_O} (h : D.margO o = 0) (ω : Fin N_Ω) : D.prob o ω = 0 := by
  have hsum : ∑ ω' ∈ (Finset.univ : Finset (Fin N_Ω)), D.prob o ω' = 0 := h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => D.nonneg o ω')).mp hsum
  exact h0 ω (Finset.mem_univ ω)

noncomputable def JointDist.postMap {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (o : Fin C_O) : Simplex N_Ω :=
  if h : 0 < D.margO o then
    { val := fun ω => D.prob o ω / D.margO o
      nonneg := fun ω => div_nonneg (D.nonneg o ω) (le_of_lt h)
      sum_eq_one := by
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt h) }
  else
    Simplex.pointMass ⟨0, hΩ⟩

lemma JointDist.margO_mul_postMap {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (o : Fin C_O) (ω : Fin N_Ω) :
    D.margO o * (D.postMap hΩ o).val ω = D.prob o ω := by
  unfold JointDist.postMap
  split_ifs with h
  · exact mul_div_cancel₀ (D.prob o ω) (ne_of_gt h)
  · have hm : D.margO o = 0 := le_antisymm (not_lt.mp h) (D.margO_nonneg o)
    rw [hm, zero_mul, D.prob_eq_zero_of_margO_eq_zero hm ω]

noncomputable def JointDist.suppQ {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) : Finset (Simplex N_Ω) :=
  by
    classical
    exact (Finset.univ.filter (fun o => 0 < D.margO o)).image (D.postMap hΩ)

noncomputable def JointDist.qMass {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (σ : Simplex N_Ω) : ℝ :=
  by
    classical
    exact ∑ o ∈ Finset.univ.filter (fun o => 0 < D.margO o ∧ D.postMap hΩ o = σ), D.margO o

noncomputable def JointDist.expQ {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (f : Simplex N_Ω → ℝ) : ℝ :=
  ∑ o, D.margO o * f (D.postMap hΩ o)

lemma JointDist.suppQ_nonempty {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) : (D.suppQ hΩ).Nonempty := by
  classical
  have hex : ∃ o : Fin C_O, 0 < D.margO o := by
    by_contra h
    push_neg at h
    have h0 : ∑ o : Fin C_O, D.margO o = 0 :=
      Finset.sum_eq_zero (fun o _ => le_antisymm (h o) (D.margO_nonneg o))
    linarith [D.sum_margO]
  rcases hex with ⟨o, ho⟩
  refine ⟨D.postMap hΩ o, ?_⟩
  unfold JointDist.suppQ
  exact Finset.mem_image.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho⟩, rfl⟩

lemma JointDist.suppQ_card_le {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) : (D.suppQ hΩ).card ≤ C_O := by
  classical
  unfold JointDist.suppQ
  calc ((Finset.univ.filter (fun o => 0 < D.margO o)).image (D.postMap hΩ)).card
      ≤ (Finset.univ.filter (fun o => 0 < D.margO o)).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin C_O)).card := Finset.card_filter_le _ _
    _ = C_O := Fintype.card_fin C_O

lemma JointDist.qMass_nonneg {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (σ : Simplex N_Ω) : 0 ≤ D.qMass hΩ σ := by
  classical
  unfold JointDist.qMass
  exact Finset.sum_nonneg (fun o _ => D.margO_nonneg o)

lemma JointDist.qMass_pos_iff {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (σ : Simplex N_Ω) :
    0 < D.qMass hΩ σ ↔ σ ∈ D.suppQ hΩ := by
  classical
  unfold JointDist.qMass JointDist.suppQ
  constructor
  · intro hpos
    have hne : (Finset.univ.filter (fun o => 0 < D.margO o ∧ D.postMap hΩ o = σ)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hpos
      linarith
    rcases hne with ⟨o, ho⟩
    rw [Finset.mem_filter] at ho
    exact Finset.mem_image.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho.2.1⟩, ho.2.2⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨o, ho, rfl⟩
    rw [Finset.mem_filter] at ho
    have hmem' : o ∈ Finset.univ.filter (fun o' => 0 < D.margO o' ∧ D.postMap hΩ o' = D.postMap hΩ o) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho.2, rfl⟩
    have hle : D.margO o ≤ ∑ o' ∈ Finset.univ.filter (fun o' => 0 < D.margO o' ∧ D.postMap hΩ o' = D.postMap hΩ o), D.margO o' :=
      Finset.single_le_sum (fun o' _ => D.margO_nonneg o') hmem'
    linarith [ho.2]

lemma JointDist.qMass_eq_zero_of_not_mem {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) {σ : Simplex N_Ω} (h : σ ∉ D.suppQ hΩ) :
    D.qMass hΩ σ = 0 := by
  have hnot : ¬ (0 < D.qMass hΩ σ) := mt (D.qMass_pos_iff hΩ σ).mp h
  exact le_antisymm (not_lt.mp hnot) (D.qMass_nonneg hΩ σ)

lemma JointDist.expQ_eq_sum_suppQ {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (f : Simplex N_Ω → ℝ) :
    D.expQ hΩ f = ∑ σ ∈ D.suppQ hΩ, D.qMass hΩ σ * f σ := by
  classical
  unfold JointDist.expQ JointDist.suppQ JointDist.qMass
  have hpos : ∑ o : Fin C_O, D.margO o * f (D.postMap hΩ o) =
      ∑ o ∈ Finset.univ.filter (fun o => 0 < D.margO o), D.margO o * f (D.postMap hΩ o) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun o _ hnot => ?_)
    rw [Finset.mem_filter] at hnot
    have hm : D.margO o = 0 := by
      have hle : D.margO o ≤ 0 := not_lt.mp (fun hlt => hnot ⟨Finset.mem_univ o, hlt⟩)
      exact le_antisymm hle (D.margO_nonneg o)
    rw [hm, zero_mul]
  rw [hpos]
  rw [← Finset.sum_fiberwise_of_maps_to (g := D.postMap hΩ) (t := (Finset.univ.filter (fun o => 0 < D.margO o)).image (D.postMap hΩ))
      (fun o ho => Finset.mem_image_of_mem _ ho)]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_mul]
  have hfilt : (Finset.univ.filter (fun o => 0 < D.margO o)).filter (fun o => D.postMap hΩ o = σ) =
      Finset.univ.filter (fun o => 0 < D.margO o ∧ D.postMap hΩ o = σ) := by
    ext o
    simp
  rw [hfilt]
  refine Finset.sum_congr rfl (fun o ho => ?_)
  rw [Finset.mem_filter] at ho
  rw [ho.2.2]

lemma JointDist.expQ_eq_sum_of_subset {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) {S : Finset (Simplex N_Ω)} (hsub : D.suppQ hΩ ⊆ S)
    (f : Simplex N_Ω → ℝ) :
    D.expQ hΩ f = ∑ σ ∈ S, D.qMass hΩ σ * f σ := by
  rw [D.expQ_eq_sum_suppQ hΩ f]
  refine Finset.sum_subset hsub (fun σ _ hnot => ?_)
  rw [D.qMass_eq_zero_of_not_mem hΩ hnot, zero_mul]

lemma JointDist.sum_qMass_eq_one {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) : ∑ σ ∈ D.suppQ hΩ, D.qMass hΩ σ = 1 := by
  have h := D.expQ_eq_sum_suppQ hΩ (fun _ => 1)
  unfold JointDist.expQ at h
  simp only [mul_one] at h
  rw [← h, D.sum_margO]

lemma JointDist.sum_prob_eq_expQ {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (g : Simplex N_Ω → Fin N_Ω → ℝ) :
    ∑ o, ∑ ω, D.prob o ω * g (D.postMap hΩ o) ω =
      D.expQ hΩ (fun σ => dot (g σ) σ) := by
  unfold JointDist.expQ dot
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  calc D.prob o ω * g (D.postMap hΩ o) ω
      = (D.margO o * (D.postMap hΩ o).val ω) * g (D.postMap hΩ o) ω := by
        rw [D.margO_mul_postMap hΩ o ω]
    _ = D.margO o * (g (D.postMap hΩ o) ω * (D.postMap hΩ o).val ω) := by ring

lemma JointDist.expQ_mono {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) {f g : Simplex N_Ω → ℝ} (hfg : ∀ σ, f σ ≤ g σ) :
    D.expQ hΩ f ≤ D.expQ hΩ g :=
  Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (hfg _) (D.margO_nonneg o))

lemma JointDist.expQ_const {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (c : ℝ) : D.expQ hΩ (fun _ => c) = c := by
  unfold JointDist.expQ
  rw [← Finset.sum_mul, D.sum_margO, one_mul]

lemma JointDist.expQ_add {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (f g : Simplex N_Ω → ℝ) :
    D.expQ hΩ (fun σ => f σ + g σ) = D.expQ hΩ f + D.expQ hΩ g := by
  unfold JointDist.expQ
  simp [mul_add, Finset.sum_add_distrib]

lemma JointDist.expQ_sub {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (f g : Simplex N_Ω → ℝ) :
    D.expQ hΩ (fun σ => f σ - g σ) = D.expQ hΩ f - D.expQ hΩ g := by
  unfold JointDist.expQ
  simp [mul_sub, Finset.sum_sub_distrib]

lemma JointDist.expQ_smul {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω)
    (D : JointDist C_O N_Ω) (c : ℝ) (f : Simplex N_Ω → ℝ) :
    D.expQ hΩ (fun σ => c * f σ) = c * D.expQ hΩ f := by
  unfold JointDist.expQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  ring

-- Public inputs (revealed to the principal before round 1) and admissible instances.
structure PublicInput (P : Params) where
  u : Fin P.N_A → Fin P.N_Ω → ℝ
  u_abs_le : ∀ a ω, |u a ω| ≤ P.B_u
  witness : Fin P.K → ProperScore P.N_Ω P.B_S

noncomputable def agentUtilOf {P : Params} (dist : Fin P.K → JointDist P.C_O P.N_Ω)
    (cost : Fin P.K → ℝ) (e : Fin P.K) (S : ProperScore P.N_Ω P.B_S) : ℝ :=
  (dist e).expQ P.hΩ S.expected - cost e

structure AdmissibleInstance (P : Params) where
  pub : PublicInput P
  cost : Fin P.K → ℝ
  dist : Fin P.K → JointDist P.C_O P.N_Ω
  margin : ∀ e e', e ≠ e' →
    agentUtilOf dist cost e (pub.witness e) - agentUtilOf dist cost e' (pub.witness e) > P.γ

-- Best decision a*(sigma), agent best response k_I*(S), and principal profit h_I(S).
def expUtil {N_A N_Ω : ℕ} (u : Fin N_A → Fin N_Ω → ℝ) (a : Fin N_A) (σ : Simplex N_Ω) : ℝ :=
  dot (u a) σ

noncomputable def optUtil {N_A N_Ω : ℕ} (hA : 0 < N_A)
    (u : Fin N_A → Fin N_Ω → ℝ) (σ : Simplex N_Ω) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hA⟩, Finset.mem_univ _⟩ (fun a => expUtil u a σ)

lemma expUtil_le_optUtil {N_A N_Ω : ℕ} (hA : 0 < N_A)
    (u : Fin N_A → Fin N_Ω → ℝ) (a : Fin N_A) (σ : Simplex N_Ω) :
    expUtil u a σ ≤ optUtil hA u σ :=
  Finset.le_sup' (fun a' => expUtil u a' σ) (Finset.mem_univ a)

lemma exists_bestAction {N_A N_Ω : ℕ} (hA : 0 < N_A)
    (u : Fin N_A → Fin N_Ω → ℝ) (σ : Simplex N_Ω) :
    ∃ a : Fin N_A, expUtil u a σ = optUtil hA u σ := by
  have hne : (Finset.univ : Finset (Fin N_A)).Nonempty := ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup' hne (fun a => expUtil u a σ) with ⟨a, _, ha⟩
  exact ⟨a, ha.symm⟩

noncomputable def bestAction {N_A N_Ω : ℕ} (hA : 0 < N_A)
    (u : Fin N_A → Fin N_Ω → ℝ) (σ : Simplex N_Ω) : Fin N_A := by
  classical
  have hne : (Finset.univ.filter (fun a => expUtil u a σ = optUtil hA u σ)).Nonempty := by
    rcases exists_bestAction hA u σ with ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  exact (Finset.univ.filter (fun a => expUtil u a σ = optUtil hA u σ)).min' hne

lemma expUtil_bestAction {N_A N_Ω : ℕ} (hA : 0 < N_A)
    (u : Fin N_A → Fin N_Ω → ℝ) (σ : Simplex N_Ω) :
    expUtil u (bestAction hA u σ) σ = optUtil hA u σ := by
  classical
  unfold bestAction
  set s := Finset.univ.filter (fun a => expUtil u a σ = optUtil hA u σ)
  have hne : s.Nonempty := by
    rcases exists_bestAction hA u σ with ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem s hne)).2

lemma abs_optUtil_le {P : Params} (pub : PublicInput P) (σ : Simplex P.N_Ω) :
    |optUtil P.hA pub.u σ| ≤ P.B_u := by
  rw [← expUtil_bestAction P.hA pub.u σ]
  exact abs_dot_le (pub.u_abs_le (bestAction P.hA pub.u σ)) σ

noncomputable def agentUtil {P : Params} (I : AdmissibleInstance P)
    (e : Fin P.K) (S : ProperScore P.N_Ω P.B_S) : ℝ :=
  agentUtilOf I.dist I.cost e S

noncomputable def maxAgentUtil {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hK⟩, Finset.mem_univ _⟩ (fun e => agentUtil I e S)

noncomputable def bestEffortSet {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) : Finset (Fin P.K) := by
  classical
  exact Finset.univ.filter (fun e => agentUtil I e S = maxAgentUtil I S)

lemma bestEffortSet_nonempty {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) : (bestEffortSet I S).Nonempty := by
  classical
  have hne : (Finset.univ : Finset (Fin P.K)).Nonempty := ⟨⟨0, P.hK⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup' hne (fun e => agentUtil I e S) with ⟨e, _, he⟩
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he.symm⟩⟩

lemma mem_bestEffortSet_iff {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) (e : Fin P.K) :
    e ∈ bestEffortSet I S ↔ ∀ e', agentUtil I e' S ≤ agentUtil I e S := by
  classical
  unfold bestEffortSet maxAgentUtil
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h e'
    rw [h]
    exact Finset.le_sup' (fun e'' => agentUtil I e'' S) (Finset.mem_univ e')
  · intro h
    apply le_antisymm
    · exact Finset.le_sup' (fun e'' => agentUtil I e'' S) (Finset.mem_univ e)
    · exact Finset.sup'_le _ _ (fun e' _ => h e')

noncomputable def effortProfit {P : Params} (I : AdmissibleInstance P)
    (e : Fin P.K) (S : ProperScore P.N_Ω P.B_S) : ℝ :=
  (I.dist e).expQ P.hΩ (fun σ => optUtil P.hA I.pub.u σ - S.expected σ)

noncomputable def hProfit {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) : ℝ :=
  (bestEffortSet I S).sup' (bestEffortSet_nonempty I S) (fun e => effortProfit I e S)

noncomputable def bestEffort {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) : Fin P.K := by
  classical
  have hne : ((bestEffortSet I S).filter (fun e => effortProfit I e S = hProfit I S)).Nonempty := by
    rcases Finset.exists_mem_eq_sup' (bestEffortSet_nonempty I S) (fun e => effortProfit I e S) with
      ⟨e, he, hval⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hval.symm⟩⟩
  exact ((bestEffortSet I S).filter (fun e => effortProfit I e S = hProfit I S)).min' hne

lemma bestEffort_mem_bestEffortSet {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) : bestEffort I S ∈ bestEffortSet I S := by
  classical
  unfold bestEffort
  set s := (bestEffortSet I S).filter (fun e => effortProfit I e S = hProfit I S)
  have hne : s.Nonempty := by
    rcases Finset.exists_mem_eq_sup' (bestEffortSet_nonempty I S) (fun e => effortProfit I e S) with
      ⟨e, he, hval⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hval.symm⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem s hne)).1

lemma effortProfit_bestEffort {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) :
    effortProfit I (bestEffort I S) S = hProfit I S := by
  classical
  unfold bestEffort
  set s := (bestEffortSet I S).filter (fun e => effortProfit I e S = hProfit I S)
  have hne : s.Nonempty := by
    rcases Finset.exists_mem_eq_sup' (bestEffortSet_nonempty I S) (fun e => effortProfit I e S) with
      ⟨e, he, hval⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hval.symm⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem s hne)).2

lemma bestEffort_eq_of_strict {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) (e : Fin P.K)
    (hstrict : ∀ e', e' ≠ e → agentUtil I e' S < agentUtil I e S) :
    bestEffort I S = e := by
  have hmem := bestEffort_mem_bestEffortSet I S
  rw [mem_bestEffortSet_iff] at hmem
  by_contra hne
  have h1 := hmem e
  have h2 := hstrict (bestEffort I S) hne
  linarith

lemma bestEffort_witness {P : Params} (I : AdmissibleInstance P) (e : Fin P.K) :
    bestEffort I (I.pub.witness e) = e := by
  refine bestEffort_eq_of_strict I (I.pub.witness e) e (fun e' hne => ?_)
  have hm := I.margin e e' hne.symm
  unfold agentUtil
  linarith [P.hγ]

lemma effortProfit_bounds {P : Params} (I : AdmissibleInstance P)
    (e : Fin P.K) (S : ProperScore P.N_Ω P.B_S) :
    -P.B_u - P.B_S ≤ effortProfit I e S ∧ effortProfit I e S ≤ P.B_u := by
  unfold effortProfit
  constructor
  · calc -P.B_u - P.B_S = (I.dist e).expQ P.hΩ (fun _ => -P.B_u - P.B_S) := by
          rw [JointDist.expQ_const]
      _ ≤ (I.dist e).expQ P.hΩ (fun σ => optUtil P.hA I.pub.u σ - S.expected σ) := by
          refine JointDist.expQ_mono P.hΩ (I.dist e) (fun σ => ?_)
          have hu := (abs_le.mp (abs_optUtil_le I.pub σ)).1
          have hs := S.expected_le σ
          linarith
  · calc (I.dist e).expQ P.hΩ (fun σ => optUtil P.hA I.pub.u σ - S.expected σ)
        ≤ (I.dist e).expQ P.hΩ (fun _ => P.B_u) := by
          refine JointDist.expQ_mono P.hΩ (I.dist e) (fun σ => ?_)
          have hu := (abs_le.mp (abs_optUtil_le I.pub σ)).2
          have hs := S.expected_nonneg σ
          linarith
      _ = P.B_u := JointDist.expQ_const P.hΩ (I.dist e) P.B_u

lemma hProfit_bounds {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) :
    -P.B_u - P.B_S ≤ hProfit I S ∧ hProfit I S ≤ P.B_u := by
  rw [← effortProfit_bestEffort I S]
  exact effortProfit_bounds I (bestEffort I S) S

-- Lemma 2.1: Attainment and effort decomposition of the benchmark.
def icRegion {P : Params} (I : AdmissibleInstance P) (e : Fin P.K) :
    Set (ProperScore P.N_Ω P.B_S) :=
  { S | ∀ e', agentUtil I e' S ≤ agentUtil I e S }

lemma witness_mem_icRegion {P : Params} (I : AdmissibleInstance P) (e : Fin P.K) :
    I.pub.witness e ∈ icRegion I e := by
  intro e'
  by_cases h : e' = e
  · subst h; exact le_refl _
  · have hm := I.margin e e' (Ne.symm h)
    unfold agentUtil
    linarith [P.hγ]

-- Extension of a proper finite-support score table to all of Delta(Omega).
noncomputable def extendScore {N_Ω M : ℕ} (hM : 0 < M) {B_S : ℝ}
    (v : Fin M → Fin N_Ω → ℝ)
    (hnonneg : ∀ i ω, 0 ≤ v i ω)
    (hbound : ∀ i ω, v i ω ≤ B_S) : ProperScore N_Ω B_S := by
  classical
  let maxVal : Simplex N_Ω → ℝ :=
    fun τ => Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j => dot (v j) τ)
  let jStar : Simplex N_Ω → Fin M := fun τ =>
    (Finset.univ.filter (fun j => dot (v j) τ = maxVal τ)).min' (by
      rcases Finset.exists_mem_eq_sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j => dot (v j) τ) with
        ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩)
  refine
    { score := fun τ ω => v (jStar τ) ω
      nonneg := fun τ ω => hnonneg (jStar τ) ω
      le_bound := fun τ ω => hbound (jStar τ) ω
      proper := fun σ τ => ?_ }
  have hmax : dot (v (jStar σ)) σ = maxVal σ := by
    have hne : (Finset.univ.filter (fun j => dot (v j) σ = maxVal σ)).Nonempty := by
      rcases Finset.exists_mem_eq_sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j => dot (v j) σ) with
        ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  rw [hmax]
  exact Finset.le_sup' (fun j => dot (v j) σ) (Finset.mem_univ (jStar τ))

lemma extendScore_expected {N_Ω M : ℕ} (hM : 0 < M) {B_S : ℝ}
    (v : Fin M → Fin N_Ω → ℝ)
    (hnonneg : ∀ i ω, 0 ≤ v i ω)
    (hbound : ∀ i ω, v i ω ≤ B_S)
    (τ : Simplex N_Ω) :
    (extendScore hM v hnonneg hbound).expected τ =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j => dot (v j) τ) := by
  classical
  unfold ProperScore.expected extendScore
  dsimp only
  set maxVal : Simplex N_Ω → ℝ :=
    fun τ' => Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j => dot (v j) τ')
  have hne : (Finset.univ.filter (fun j => dot (v j) τ = maxVal τ)).Nonempty := by
    rcases Finset.exists_mem_eq_sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j => dot (v j) τ) with
      ⟨j, _, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

lemma extendScore_expected_on_support {N_Ω M : ℕ} (hM : 0 < M) {B_S : ℝ}
    (τ : Fin M → Simplex N_Ω)
    (v : Fin M → Fin N_Ω → ℝ)
    (hnonneg : ∀ i ω, 0 ≤ v i ω)
    (hbound : ∀ i ω, v i ω ≤ B_S)
    (hprop : ∀ i j, dot (v j) (τ i) ≤ dot (v i) (τ i))
    (i : Fin M) :
    (extendScore hM v hnonneg hbound).expected (τ i) = dot (v i) (τ i) := by
  rw [extendScore_expected]
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j _ => hprop i j)
  · exact Finset.le_sup' (fun j => dot (v j) (τ i)) (Finset.mem_univ i)

lemma exists_max_on_icRegion {P : Params} (I : AdmissibleInstance P) (e : Fin P.K) :
    ∃ Sstar ∈ icRegion I e, ∀ S ∈ icRegion I e, effortProfit I e S ≤ effortProfit I e Sstar := by
  classical
  let allSupp : Finset (Simplex P.N_Ω) := Finset.univ.biUnion (fun e' => (I.dist e').suppQ P.hΩ)
  have hSuppNe : allSupp.Nonempty := by
    rcases (I.dist ⟨0, P.hK⟩).suppQ_nonempty P.hΩ with ⟨σ, hσ⟩
    exact ⟨σ, Finset.mem_biUnion.mpr ⟨⟨0, P.hK⟩, Finset.mem_univ _, hσ⟩⟩
  let M := allSupp.card
  have hM : 0 < M := Finset.card_pos.mpr hSuppNe
  let enum : Fin M ≃ { σ // σ ∈ allSupp } := (allSupp.equivFin).symm
  let τ : Fin M → Simplex P.N_Ω := fun i => (enum i).1
  have hsub : ∀ e', (I.dist e').suppQ P.hΩ ⊆ allSupp :=
    fun e' => Finset.subset_biUnion_of_mem (fun e'' => (I.dist e'').suppQ P.hΩ) (Finset.mem_univ e')
  have hexp_eq : ∀ (e' : Fin P.K) (f : Simplex P.N_Ω → ℝ),
      (I.dist e').expQ P.hΩ f = ∑ i : Fin M, (I.dist e').qMass P.hΩ (τ i) * f (τ i) := by
    intro e' f
    rw [(I.dist e').expQ_eq_sum_of_subset P.hΩ (hsub e') f]
    rw [← Finset.sum_attach allSupp (fun σ => (I.dist e').qMass P.hΩ σ * f σ)]
    exact (Fintype.sum_equiv enum _ _ (fun _ => rfl)).symm
  let box : Set (Fin M → Fin P.N_Ω → ℝ) :=
    Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc 0 P.B_S))
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  let propSet : Set (Fin M → Fin P.N_Ω → ℝ) :=
    ⋂ (i : Fin M), ⋂ (j : Fin M), { v | dot (v j) (τ i) ≤ dot (v i) (τ i) }
  let icSet : Set (Fin M → Fin P.N_Ω → ℝ) :=
    ⋂ (e' : Fin P.K), { v |
      I.cost e - I.cost e' ≤
        ∑ i : Fin M, ((I.dist e).qMass P.hΩ (τ i) - (I.dist e').qMass P.hΩ (τ i)) * dot (v i) (τ i) }
  let poly : Set (Fin M → Fin P.N_Ω → ℝ) := box ∩ propSet ∩ icSet
  have hcont_dot : ∀ (i j : Fin M), Continuous (fun v : Fin M → Fin P.N_Ω → ℝ => dot (v j) (τ i)) := by
    intro i j
    unfold dot
    exact continuous_finset_sum _ (fun ω _ =>
      ((continuous_apply ω).comp (continuous_apply j)).mul continuous_const)
  have hprop_closed : IsClosed propSet :=
    isClosed_iInter (fun i => isClosed_iInter (fun j =>
      isClosed_le (hcont_dot i j) (hcont_dot i i)))
  have hic_closed : IsClosed icSet :=
    isClosed_iInter (fun e' =>
      isClosed_le continuous_const
        (continuous_finset_sum _ (fun i _ => continuous_const.mul (hcont_dot i i))))
  have hpoly_compact : IsCompact poly :=
    (hbox_compact.inter_right hprop_closed).inter_right hic_closed
  have hV_mem : ∀ S ∈ icRegion I e, (fun i => S.score (τ i)) ∈ poly := by
    intro S hS
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i _ ω _
      exact ⟨S.nonneg (τ i) ω, S.le_bound (τ i) ω⟩
    · simp only [propSet, Set.mem_iInter, Set.mem_setOf_eq]
      intro i j
      exact S.proper (τ i) (τ j)
    · simp only [icSet, Set.mem_iInter, Set.mem_setOf_eq]
      intro e'
      have hge := hS e'
      unfold agentUtil agentUtilOf at hge
      rw [hexp_eq e, hexp_eq e'] at hge
      have hsub_sum :
          ∑ i : Fin M, ((I.dist e).qMass P.hΩ (τ i) - (I.dist e').qMass P.hΩ (τ i)) *
              dot (S.score (τ i)) (τ i) =
          (∑ i : Fin M, (I.dist e).qMass P.hΩ (τ i) * S.expected (τ i)) -
          (∑ i : Fin M, (I.dist e').qMass P.hΩ (τ i) * S.expected (τ i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold ProperScore.expected
        ring
      linarith
  have hpoly_ne : poly.Nonempty :=
    ⟨fun i => (I.pub.witness e).score (τ i), hV_mem _ (witness_mem_icRegion I e)⟩
  let obj : (Fin M → Fin P.N_Ω → ℝ) → ℝ := fun v =>
    ∑ i : Fin M, (I.dist e).qMass P.hΩ (τ i) * (optUtil P.hA I.pub.u (τ i) - dot (v i) (τ i))
  have hobj_cont : Continuous obj :=
    continuous_finset_sum _ (fun i _ =>
      continuous_const.mul (continuous_const.sub (hcont_dot i i)))
  rcases hpoly_compact.exists_isMaxOn hpoly_ne hobj_cont.continuousOn with ⟨vStar, hvStar, hmax⟩
  have hnonneg : ∀ i ω, 0 ≤ vStar i ω := fun i ω => (hvStar.1.1 i (Set.mem_univ _) ω (Set.mem_univ _)).1
  have hbound : ∀ i ω, vStar i ω ≤ P.B_S := fun i ω => (hvStar.1.1 i (Set.mem_univ _) ω (Set.mem_univ _)).2
  have hprop : ∀ i j, dot (vStar j) (τ i) ≤ dot (vStar i) (τ i) := by
    intro i j
    have h := hvStar.1.2
    simp only [propSet, Set.mem_iInter, Set.mem_setOf_eq] at h
    exact h i j
  let Sstar := extendScore hM vStar hnonneg hbound
  have hSstar_exp : ∀ i, Sstar.expected (τ i) = dot (vStar i) (τ i) :=
    extendScore_expected_on_support hM τ vStar hnonneg hbound hprop
  have hSstar_ic : Sstar ∈ icRegion I e := by
    intro e'
    have hic := hvStar.2
    simp only [icSet, Set.mem_iInter, Set.mem_setOf_eq] at hic
    have hge := hic e'
    unfold agentUtil agentUtilOf
    rw [hexp_eq e, hexp_eq e']
    have hsub_sum :
        ∑ i : Fin M, ((I.dist e).qMass P.hΩ (τ i) - (I.dist e').qMass P.hΩ (τ i)) *
            dot (vStar i) (τ i) =
        (∑ i : Fin M, (I.dist e).qMass P.hΩ (τ i) * Sstar.expected (τ i)) -
        (∑ i : Fin M, (I.dist e').qMass P.hΩ (τ i) * Sstar.expected (τ i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hSstar_exp i]
      ring
    linarith
  refine ⟨Sstar, hSstar_ic, fun S hS => ?_⟩
  have hle := hmax (hV_mem S hS)
  unfold effortProfit
  rw [hexp_eq e, hexp_eq e]
  have h1 : ∑ i : Fin M, (I.dist e).qMass P.hΩ (τ i) * (optUtil P.hA I.pub.u (τ i) - S.expected (τ i)) =
      obj (fun i => S.score (τ i)) := by
    rfl
  have h2 : ∑ i : Fin M, (I.dist e).qMass P.hΩ (τ i) * (optUtil P.hA I.pub.u (τ i) - Sstar.expected (τ i)) =
      obj vStar := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hSstar_exp i]
  rw [h1, h2]
  exact hle

noncomputable def optRuleForEffort {P : Params} (I : AdmissibleInstance P) (e : Fin P.K) :
    ProperScore P.N_Ω P.B_S :=
  Classical.choose (exists_max_on_icRegion I e)

lemma optRuleForEffort_mem_icRegion {P : Params} (I : AdmissibleInstance P) (e : Fin P.K) :
    optRuleForEffort I e ∈ icRegion I e :=
  (Classical.choose_spec (exists_max_on_icRegion I e)).1

noncomputable def hStarEffort {P : Params} (I : AdmissibleInstance P) (e : Fin P.K) : ℝ :=
  effortProfit I e (optRuleForEffort I e)

lemma effortProfit_le_hStarEffort {P : Params} (I : AdmissibleInstance P) (e : Fin P.K)
    {S : ProperScore P.N_Ω P.B_S} (hS : S ∈ icRegion I e) :
    effortProfit I e S ≤ hStarEffort I e :=
  (Classical.choose_spec (exists_max_on_icRegion I e)).2 S hS

noncomputable def hStar {P : Params} (I : AdmissibleInstance P) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hK⟩, Finset.mem_univ _⟩ (fun e => hStarEffort I e)

lemma hStarEffort_le_hStar {P : Params} (I : AdmissibleInstance P) (e : Fin P.K) :
    hStarEffort I e ≤ hStar I :=
  Finset.le_sup' (fun e' => hStarEffort I e') (Finset.mem_univ e)

lemma hProfit_le_hStar {P : Params} (I : AdmissibleInstance P) (S : ProperScore P.N_Ω P.B_S) :
    hProfit I S ≤ hStar I := by
  rw [← effortProfit_bestEffort I S]
  have hmem : S ∈ icRegion I (bestEffort I S) :=
    (mem_bestEffortSet_iff I S (bestEffort I S)).mp (bestEffort_mem_bestEffortSet I S)
  exact le_trans (effortProfit_le_hStarEffort I (bestEffort I S) hmem)
    (hStarEffort_le_hStar I (bestEffort I S))

lemma exists_global_optRule {P : Params} (I : AdmissibleInstance P) :
    ∃ Sstar : ProperScore P.N_Ω P.B_S,
      hProfit I Sstar = hStar I ∧ ∀ S : ProperScore P.N_Ω P.B_S, hProfit I S ≤ hStar I := by
  rcases Finset.exists_mem_eq_sup' ⟨⟨0, P.hK⟩, Finset.mem_univ _⟩ (fun e => hStarEffort I e) with
    ⟨eStar, _, heStar⟩
  refine ⟨optRuleForEffort I eStar, ?_, fun S => hProfit_le_hStar I S⟩
  apply le_antisymm
  · exact hProfit_le_hStar I (optRuleForEffort I eStar)
  · have hmem : eStar ∈ bestEffortSet I (optRuleForEffort I eStar) :=
      (mem_bestEffortSet_iff I _ eStar).mpr (optRuleForEffort_mem_icRegion I eStar)
    calc hStar I = hStarEffort I eStar := heStar
      _ = effortProfit I eStar (optRuleForEffort I eStar) := rfl
      _ ≤ hProfit I (optRuleForEffort I eStar) :=
        Finset.le_sup' (fun e => effortProfit I e (optRuleForEffort I eStar)) hmem

lemma hStar_bounds {P : Params} (I : AdmissibleInstance P) :
    -P.B_u - P.B_S ≤ hStar I ∧ hStar I ≤ P.B_u := by
  rcases exists_global_optRule I with ⟨Sstar, hEq, _⟩
  rw [← hEq]
  exact hProfit_bounds I Sstar

lemma hStar_sub_hProfit_le {P : Params} (I : AdmissibleInstance P)
    (S : ProperScore P.N_Ω P.B_S) :
    hStar I - hProfit I S ≤ 2 * P.B_u + P.B_S := by
  have h1 := (hStar_bounds I).2
  have h2 := (hProfit_bounds I S).1
  linarith

-- Lemma 2.2: Automatic cost-difference and margin bounds.
lemma cost_diff_lt_of_ne {P : Params} (I : AdmissibleInstance P)
    {e e' : Fin P.K} (hne : e ≠ e') :
    I.cost e - I.cost e' < P.B_S - P.γ := by
  have hm := I.margin e e' hne
  unfold agentUtilOf at hm
  have h1 : (I.dist e).expQ P.hΩ (I.pub.witness e).expected ≤ P.B_S := by
    calc (I.dist e).expQ P.hΩ (I.pub.witness e).expected
        ≤ (I.dist e).expQ P.hΩ (fun _ => P.B_S) :=
          JointDist.expQ_mono P.hΩ (I.dist e) (fun σ => (I.pub.witness e).expected_le σ)
      _ = P.B_S := JointDist.expQ_const P.hΩ (I.dist e) P.B_S
  have h2 : 0 ≤ (I.dist e').expQ P.hΩ (I.pub.witness e).expected := by
    calc (0 : ℝ) = (I.dist e').expQ P.hΩ (fun _ => 0) :=
          (JointDist.expQ_const P.hΩ (I.dist e') 0).symm
      _ ≤ (I.dist e').expQ P.hΩ (I.pub.witness e).expected :=
          JointDist.expQ_mono P.hΩ (I.dist e') (fun σ => (I.pub.witness e).expected_nonneg σ)
  linarith

lemma abs_cost_diff_lt {P : Params} (I : AdmissibleInstance P)
    {e e' : Fin P.K} (hne : e ≠ e') :
    |I.cost e - I.cost e'| < P.B_S - P.γ := by
  rw [abs_lt]
  have h1 := cost_diff_lt_of_ne I hne
  have h2 := cost_diff_lt_of_ne I hne.symm
  constructor <;> linarith

lemma gamma_lt_BS_of_two_le {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) :
    P.γ < P.B_S := by
  let e0 : Fin P.K := ⟨0, by omega⟩
  let e1 : Fin P.K := ⟨1, by omega⟩
  have hne : e0 ≠ e1 := by
    intro h
    have := congrArg Fin.val h
    simp [e0, e1] at this
  have h := abs_cost_diff_lt I hne
  have hnn : 0 ≤ |I.cost e0 - I.cost e1| := abs_nonneg _
  linarith

-- Online interaction protocol, deterministic and randomized policies, and cumulative regret.
structure RoundRecord (P : Params) where
  score : ProperScore P.N_Ω P.B_S
  effort : Fin P.K
  report : Simplex P.N_Ω
  outcome : Fin P.N_Ω

structure DetPolicy (P : Params) (T : ℕ) where
  choose : PublicInput P → (t : Fin T) → (Fin t.1 → RoundRecord P) → ProperScore P.N_Ω P.B_S

noncomputable def execHist {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq : Fin T → Fin P.C_O × Fin P.N_Ω) :
    (t : ℕ) → t ≤ T → (Fin t → RoundRecord P)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
      let prev := execHist I π seq t (Nat.le_of_succ_le ht)
      let S := π.choose I.pub ⟨t, ht⟩ prev
      let e := bestEffort I S
      let p := seq ⟨t, ht⟩
      let σ := (I.dist e).postMap P.hΩ p.1
      Fin.snoc prev ⟨S, e, σ, p.2⟩

lemma execHist_castSucc {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq : Fin T → Fin P.C_O × Fin P.N_Ω)
    (t : ℕ) (ht : t + 1 ≤ T) (i : Fin t) :
    execHist I π seq (t + 1) ht i.castSucc = execHist I π seq t (Nat.le_of_succ_le ht) i := by
  simp [execHist, Fin.snoc_castSucc]

lemma execHist_last {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq : Fin T → Fin P.C_O × Fin P.N_Ω)
    (t : ℕ) (ht : t + 1 ≤ T) :
    execHist I π seq (t + 1) ht (Fin.last t) =
      let prev := execHist I π seq t (Nat.le_of_succ_le ht)
      let S := π.choose I.pub ⟨t, ht⟩ prev
      let e := bestEffort I S
      let p := seq ⟨t, ht⟩
      ⟨S, e, (I.dist e).postMap P.hΩ p.1, p.2⟩ := by
  simp [execHist, Fin.snoc_last]

lemma execHist_castLE {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq : Fin T → Fin P.C_O × Fin P.N_Ω) :
    ∀ (t₁ t₂ : ℕ) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ T) (i : Fin t₁),
      execHist I π seq t₂ h₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 h₁₂⟩ =
        execHist I π seq t₁ (le_trans h₁₂ h₂) i := by
  intro t₁ t₂ h₁₂
  induction t₂ with
  | zero =>
      intro h₂ i
      have ht1 : t₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
      subst ht1
      exact Fin.elim0 i
  | succ m ih =>
      intro h₂ i
      by_cases heq : t₁ = m + 1
      · subst heq
        rfl
      · have hle : t₁ ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h₁₂ heq)
        have hlt : i.1 < m := Nat.lt_of_lt_of_le i.2 hle
        have h1 : (⟨i.1, Nat.lt_of_lt_of_le i.2 h₁₂⟩ : Fin (m + 1)) = (⟨i.1, hlt⟩ : Fin m).castSucc :=
          rfl
        rw [h1, execHist_castSucc]
        exact ih hle (Nat.le_of_succ_le h₂) i

lemma execHist_congr {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq₁ seq₂ : Fin T → Fin P.C_O × Fin P.N_Ω) :
    ∀ (t : ℕ) (ht : t ≤ T),
      (∀ i : Fin t, seq₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩ = seq₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩) →
      execHist I π seq₁ t ht = execHist I π seq₂ t ht := by
  intro t
  induction t with
  | zero =>
      intro _ _
      funext i
      exact Fin.elim0 i
  | succ m ih =>
      intro hm hseq
      have hprev : execHist I π seq₁ m (Nat.le_of_succ_le hm) =
          execHist I π seq₂ m (Nat.le_of_succ_le hm) :=
        ih (Nat.le_of_succ_le hm) (fun i => hseq i.castSucc)
      have hlast : seq₁ ⟨m, hm⟩ = seq₂ ⟨m, hm⟩ := hseq (Fin.last m)
      simp only [execHist, hprev, hlast]

noncomputable def execHistPrefix {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) : (t : ℕ) → (ht : t ≤ T) → (Fin t → Fin P.C_O × Fin P.N_Ω) →
      (Fin t → RoundRecord P)
  | 0, _, _ => Fin.elim0
  | t + 1, ht, seq =>
      let prev := execHistPrefix I π t (Nat.le_of_succ_le ht) (Fin.init seq)
      let S := π.choose I.pub ⟨t, ht⟩ prev
      let e := bestEffort I S
      let p := seq (Fin.last t)
      let σ := (I.dist e).postMap P.hΩ p.1
      Fin.snoc prev ⟨S, e, σ, p.2⟩

lemma execHistPrefix_eq_execHist {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq : Fin T → Fin P.C_O × Fin P.N_Ω) :
    ∀ (t : ℕ) (ht : t ≤ T),
      execHistPrefix I π t ht (fun i => seq ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩) =
        execHist I π seq t ht := by
  intro t
  induction t with
  | zero =>
      intro _
      funext i; exact Fin.elim0 i
  | succ m ih =>
      intro hm
      have hinit : Fin.init (fun i : Fin (m + 1) => seq ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) =
          fun i : Fin m => seq ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ := by
        funext i; rfl
      simp only [execHistPrefix, execHist, hinit, ih (Nat.le_of_succ_le hm)]
      rfl

noncomputable def trajProbPrefix {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (t : ℕ) (ht : t ≤ T) (seq : Fin t → Fin P.C_O × Fin P.N_Ω) : ℝ :=
  ∏ i : Fin t, (I.dist (execHistPrefix I π t ht seq i).effort).prob (seq i).1 (seq i).2

noncomputable def trajProb {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq : Fin T → Fin P.C_O × Fin P.N_Ω) : ℝ :=
  ∏ i : Fin T, (I.dist (execHist I π seq T le_rfl i).effort).prob (seq i).1 (seq i).2

lemma trajProbPrefix_T {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq : Fin T → Fin P.C_O × Fin P.N_Ω) :
    trajProbPrefix I π T le_rfl seq = trajProb I π seq := by
  unfold trajProbPrefix trajProb
  have h := execHistPrefix_eq_execHist I π seq T le_rfl
  have hseq : (fun i : Fin T => seq ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩) = seq := by
    funext i; rfl
  rw [hseq] at h
  rw [h]

lemma fin_init_snoc {α : Type*} {t : ℕ} (pref : Fin t → α) (x : α) :
    Fin.init (Fin.snoc pref x : Fin (t + 1) → α) = pref := by
  funext i
  simp [Fin.init, Fin.snoc_castSucc]

lemma trajProbPrefix_succ {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (t : ℕ) (ht : t + 1 ≤ T)
    (pref : Fin t → Fin P.C_O × Fin P.N_Ω) (x : Fin P.C_O × Fin P.N_Ω) :
    trajProbPrefix I π (t + 1) ht (Fin.snoc pref x) =
      trajProbPrefix I π t (Nat.le_of_succ_le ht) pref *
        (I.dist (bestEffort I (π.choose I.pub ⟨t, ht⟩
          (execHistPrefix I π t (Nat.le_of_succ_le ht) pref)))).prob x.1 x.2 := by
  unfold trajProbPrefix
  rw [Fin.prod_univ_castSucc]
  have hinit : Fin.init (Fin.snoc pref x : Fin (t + 1) → Fin P.C_O × Fin P.N_Ω) = pref :=
    fin_init_snoc pref x
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [execHistPrefix, hinit, Fin.snoc_castSucc]
  · simp [execHistPrefix, hinit, Fin.snoc_last]

lemma trajProbPrefix_nonneg {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (t : ℕ) (ht : t ≤ T) (seq : Fin t → Fin P.C_O × Fin P.N_Ω) :
    0 ≤ trajProbPrefix I π t ht seq :=
  Finset.prod_nonneg (fun _ _ => (I.dist _).nonneg _ _)

lemma trajProb_nonneg {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) (seq : Fin T → Fin P.C_O × Fin P.N_Ω) :
    0 ≤ trajProb I π seq := by
  rw [← trajProbPrefix_T]
  exact trajProbPrefix_nonneg I π T le_rfl seq

-- Equivalence splitting Fin (t + 1) -> alpha into (Fin t -> alpha) x alpha via Fin.snoc.
def finSnocEquiv {α : Type*} (t : ℕ) :
    ((Fin t → α) × α) ≃ (Fin (t + 1) → α) where
  toFun := fun p => Fin.snoc p.1 p.2
  invFun := fun f => (Fin.init f, f (Fin.last t))
  left_inv := fun ⟨pref, x⟩ => Prod.ext (by funext i; simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
  right_inv := fun f => Fin.snoc_init_self f

lemma sum_trajProbPrefix_eq_one {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) :
    ∀ (t : ℕ) (ht : t ≤ T),
      ∑ seq : Fin t → Fin P.C_O × Fin P.N_Ω, trajProbPrefix I π t ht seq = 1 := by
  intro t
  induction t with
  | zero =>
      intro _
      rw [Fintype.sum_unique]
      simp [trajProbPrefix]
  | succ m ih =>
      intro hm
      rw [← Fintype.sum_equiv (finSnocEquiv m) _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [finSnocEquiv, Equiv.coe_fn_mk, trajProbPrefix_succ]
      calc ∑ pref : Fin m → Fin P.C_O × Fin P.N_Ω,
            ∑ x : Fin P.C_O × Fin P.N_Ω,
              trajProbPrefix I π m (Nat.le_of_succ_le hm) pref *
                (I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
                  (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).prob x.1 x.2
          = ∑ pref : Fin m → Fin P.C_O × Fin P.N_Ω,
              trajProbPrefix I π m (Nat.le_of_succ_le hm) pref *
                ∑ x : Fin P.C_O × Fin P.N_Ω,
                  (I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
                    (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).prob x.1 x.2 := by
            refine Finset.sum_congr rfl (fun pref _ => ?_)
            rw [← Finset.mul_sum]
        _ = ∑ pref : Fin m → Fin P.C_O × Fin P.N_Ω,
              trajProbPrefix I π m (Nat.le_of_succ_le hm) pref * 1 := by
            refine Finset.sum_congr rfl (fun pref _ => ?_)
            congr 1
            rw [Fintype.sum_prod_type]
            exact (I.dist _).sum_eq_one
        _ = 1 := by
            simp only [mul_one]
            exact ih (Nat.le_of_succ_le hm)

lemma sum_trajProb_eq_one {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) :
    ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω, trajProb I π seq = 1 := by
  simp_rw [← trajProbPrefix_T]
  exact sum_trajProbPrefix_eq_one I π T le_rfl

noncomputable def roundRealizedProfit {P : Params} (I : AdmissibleInstance P)
    (rec : RoundRecord P) : ℝ :=
  I.pub.u (bestAction P.hA I.pub.u rec.report) rec.outcome -
    rec.score.score rec.report rec.outcome

noncomputable def detReward {P : Params} (I : AdmissibleInstance P) {T : ℕ}
    (π : DetPolicy P T) (T' : ℕ := T) : ℝ :=
  let _ := T'
  ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
    trajProb I π seq * ∑ t : Fin T, roundRealizedProfit I (execHist I π seq T le_rfl t)

noncomputable def detRegret {P : Params} (I : AdmissibleInstance P) {T : ℕ}
    (π : DetPolicy P T) : ℝ :=
  (T : ℝ) * hStar I - detReward I π

-- Tower property: expected realized profit equals expected sum of h_I(S_t).
lemma sum_trajProbPrefix_realized_eq_hProfit {P : Params} {T : ℕ}
    (I : AdmissibleInstance P) (π : DetPolicy P T) :
    ∀ (t : ℕ) (ht : t ≤ T),
      ∑ seq : Fin t → Fin P.C_O × Fin P.N_Ω,
        trajProbPrefix I π t ht seq *
          ∑ i : Fin t, roundRealizedProfit I (execHistPrefix I π t ht seq i) =
      ∑ seq : Fin t → Fin P.C_O × Fin P.N_Ω,
        trajProbPrefix I π t ht seq *
          ∑ i : Fin t, hProfit I (execHistPrefix I π t ht seq i).score := by
  intro t
  induction t with
  | zero =>
      intro _
      simp
  | succ m ih =>
      intro hm
      rw [← Fintype.sum_equiv (finSnocEquiv m) _ _ (fun _ => rfl)]
      rw [← Fintype.sum_equiv (finSnocEquiv m) _ _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [finSnocEquiv, Equiv.coe_fn_mk]
      have hsplit : ∀ (f : RoundRecord P → ℝ),
          ∑ pref : Fin m → Fin P.C_O × Fin P.N_Ω,
            ∑ x : Fin P.C_O × Fin P.N_Ω,
              trajProbPrefix I π (m + 1) hm (Fin.snoc pref x) *
                ∑ i : Fin (m + 1), f (execHistPrefix I π (m + 1) hm (Fin.snoc pref x) i) =
          (∑ pref : Fin m → Fin P.C_O × Fin P.N_Ω,
            trajProbPrefix I π m (Nat.le_of_succ_le hm) pref *
              ∑ i : Fin m, f (execHistPrefix I π m (Nat.le_of_succ_le hm) pref i)) +
          ∑ pref : Fin m → Fin P.C_O × Fin P.N_Ω,
            trajProbPrefix I π m (Nat.le_of_succ_le hm) pref *
              ∑ x : Fin P.C_O × Fin P.N_Ω,
                (I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
                  (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).prob x.1 x.2 *
                f ⟨π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref),
                   bestEffort I (π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)),
                   (I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
                     (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).postMap P.hΩ x.1,
                   x.2⟩ := by
        intro f
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun pref _ => ?_)
        have hinit : ∀ x, Fin.init (Fin.snoc pref x : Fin (m + 1) → Fin P.C_O × Fin P.N_Ω) = pref :=
          fun x => fin_init_snoc pref x
        have hstep : ∀ x,
            trajProbPrefix I π (m + 1) hm (Fin.snoc pref x) *
              ∑ i : Fin (m + 1), f (execHistPrefix I π (m + 1) hm (Fin.snoc pref x) i) =
            (trajProbPrefix I π m (Nat.le_of_succ_le hm) pref *
              ∑ i : Fin m, f (execHistPrefix I π m (Nat.le_of_succ_le hm) pref i)) *
              (I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
                (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).prob x.1 x.2 +
            trajProbPrefix I π m (Nat.le_of_succ_le hm) pref *
              ((I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
                (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).prob x.1 x.2 *
              f ⟨π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref),
                 bestEffort I (π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)),
                 (I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
                   (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).postMap P.hΩ x.1,
                 x.2⟩) := by
          intro x
          rw [trajProbPrefix_succ, Fin.sum_univ_castSucc]
          have hcast : ∀ i : Fin m,
              execHistPrefix I π (m + 1) hm (Fin.snoc pref x) i.castSucc =
                execHistPrefix I π m (Nat.le_of_succ_le hm) pref i := by
            intro i
            simp [execHistPrefix, hinit, Fin.snoc_castSucc]
          have hlast : execHistPrefix I π (m + 1) hm (Fin.snoc pref x) (Fin.last m) =
              ⟨π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref),
               bestEffort I (π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)),
               (I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
                 (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).postMap P.hΩ x.1,
               x.2⟩ := by
            simp [execHistPrefix, hinit, Fin.snoc_last]
          simp_rw [hcast, hlast]
          ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_prod_type, (I.dist _).sum_eq_one, mul_one]
      rw [hsplit (roundRealizedProfit I), hsplit (fun r => hProfit I r.score)]
      rw [ih (Nat.le_of_succ_le hm)]
      congr 1
      refine Finset.sum_congr rfl (fun pref _ => ?_)
      congr 1
      set S := π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)
      set e := bestEffort I S
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hLHS :
          ∑ o : Fin P.C_O, ∑ ω : Fin P.N_Ω,
            (I.dist e).prob o ω *
              roundRealizedProfit I ⟨S, e, (I.dist e).postMap P.hΩ o, ω⟩ =
          effortProfit I e S := by
        unfold roundRealizedProfit effortProfit
        rw [(I.dist e).sum_prob_eq_expQ P.hΩ (fun σ ω => I.pub.u (bestAction P.hA I.pub.u σ) ω - S.score σ ω)]
        refine Finset.sum_congr rfl (fun o _ => ?_)
        congr 1
        dsimp only
        rw [dot_sub]
        have hu : dot (I.pub.u (bestAction P.hA I.pub.u ((I.dist e).postMap P.hΩ o)))
            ((I.dist e).postMap P.hΩ o) = optUtil P.hA I.pub.u ((I.dist e).postMap P.hΩ o) :=
          expUtil_bestAction P.hA I.pub.u _
        rw [hu]
        rfl
      have hRHS :
          ∑ o : Fin P.C_O, ∑ ω : Fin P.N_Ω,
            (I.dist e).prob o ω * hProfit I S = hProfit I S := by
        calc ∑ o : Fin P.C_O, ∑ ω : Fin P.N_Ω, (I.dist e).prob o ω * hProfit I S
            = (∑ o : Fin P.C_O, ∑ ω : Fin P.N_Ω, (I.dist e).prob o ω) * hProfit I S := by
              simp only [← Finset.sum_mul]
          _ = hProfit I S := by rw [(I.dist e).sum_eq_one, one_mul]
      rw [hLHS, hRHS, effortProfit_bestEffort I S]

lemma detReward_eq_sum_hProfit {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) :
    detReward I π =
      ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
        trajProb I π seq * ∑ t : Fin T, hProfit I (execHist I π seq T le_rfl t).score := by
  unfold detReward
  have h := sum_trajProbPrefix_realized_eq_hProfit I π T le_rfl
  have hseq : ∀ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
      execHistPrefix I π T le_rfl seq = execHist I π seq T le_rfl := by
    intro seq
    have h0 := execHistPrefix_eq_execHist I π seq T le_rfl
    have heq : (fun i : Fin T => seq ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩) = seq := by
      funext i; rfl
    rw [heq] at h0
    exact h0
  simp_rw [trajProbPrefix_T, hseq] at h
  exact h

lemma detRegret_eq_sum_gap {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) :
    detRegret I π =
      ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
        trajProb I π seq *
          ∑ t : Fin T, (hStar I - hProfit I (execHist I π seq T le_rfl t).score) := by
  unfold detRegret
  rw [detReward_eq_sum_hProfit]
  have hconst : (T : ℝ) * hStar I =
      ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
        trajProb I π seq * ∑ _t : Fin T, hStar I := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul, sum_trajProb_eq_one, one_mul]
  rw [hconst, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun seq _ => ?_)
  rw [← mul_sub, Finset.sum_sub_distrib]

-- Randomized adaptive policy via independent internal randomness xi ~ law.
structure RandPolicy (P : Params) (T : ℕ) where
  Ξ : Type
  instMeas : MeasurableSpace Ξ
  law : Measure Ξ
  instProb : IsProbabilityMeasure law
  policy : Ξ → DetPolicy P T
  integrable_reward : ∀ I : AdmissibleInstance P,
    Integrable (fun ξ => detReward I (policy ξ)) law

attribute [instance] RandPolicy.instMeas RandPolicy.instProb

noncomputable def randRegret {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : RandPolicy P T) : ℝ :=
  (T : ℝ) * hStar I - ∫ ξ, detReward I (π.policy ξ) ∂π.law

lemma randRegret_eq_integral_detRegret {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : RandPolicy P T) :
    randRegret I π = ∫ ξ, detRegret I (π.policy ξ) ∂π.law := by
  unfold randRegret detRegret
  rw [integral_sub (integrable_const _) (π.integrable_reward I)]
  simp [integral_const, measureReal_univ_eq_one]

noncomputable def DetPolicy.toRand {P : Params} {T : ℕ} (π : DetPolicy P T) : RandPolicy P T where
  Ξ := Unit
  instMeas := inferInstance
  law := Measure.dirac ()
  instProb := inferInstance
  policy := fun _ => π
  integrable_reward := fun _ => integrable_const _

lemma randRegret_toRand {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) :
    randRegret I π.toRand = detRegret I π := by
  unfold randRegret DetPolicy.toRand detRegret
  simp

-- Trivial case K = 1: posting the identically zero rule achieves zero regret.
def constZeroPolicy (P : Params) (T : ℕ) : DetPolicy P T where
  choose := fun _ _ _ => ProperScore.zero P.N_Ω (le_of_lt P.hBS)

lemma detRegret_constZero_of_K_eq_one {P : Params} (hK1 : P.K = 1)
    (I : AdmissibleInstance P) (T : ℕ) :
    detRegret I (constZeroPolicy P T) = 0 := by
  rw [detRegret_eq_sum_gap]
  have hzero : hProfit I (ProperScore.zero P.N_Ω (le_of_lt P.hBS)) = hStar I := by
    apply le_antisymm
    · exact hProfit_le_hStar I _
    · rcases exists_global_optRule I with ⟨Sstar, hEq, _⟩
      rw [← hEq, ← effortProfit_bestEffort I Sstar, ← effortProfit_bestEffort I _]
      have he : bestEffort I Sstar = bestEffort I (ProperScore.zero P.N_Ω (le_of_lt P.hBS)) := by
        apply Fin.ext
        have h1 := (bestEffort I Sstar).2
        have h2 := (bestEffort I (ProperScore.zero P.N_Ω (le_of_lt P.hBS))).2
        omega
      rw [he]
      unfold effortProfit
      refine JointDist.expQ_mono P.hΩ _ (fun σ => ?_)
      rw [ProperScore.zero_expected]
      linarith [Sstar.expected_nonneg σ]
  refine Finset.sum_eq_zero (fun seq _ => ?_)
  have hscore : ∀ t : Fin T, (execHist I (constZeroPolicy P T) seq T le_rfl t).score =
      ProperScore.zero P.N_Ω (le_of_lt P.hBS) := by
    intro t
    have hlt : t.1 + 1 ≤ T := t.2
    have hcast := execHist_castLE I (constZeroPolicy P T) seq (t.1 + 1) T hlt le_rfl (Fin.last t.1)
    have heq : (⟨(Fin.last t.1).1, Nat.lt_of_lt_of_le (Fin.last t.1).2 hlt⟩ : Fin T) = t := by
      ext; rfl
    rw [heq] at hcast
    rw [hcast, execHist_last]
    rfl
  simp [hscore, hzero]

end Stage1_Model

section Stage2_Gauge
open scoped BigOperators

-- Finite query interaction tree for exact round-by-round oracle accounting.
inductive QueryProg (Score α : Type) where
  | pure (a : α) : QueryProg Score α
  | ask (s : Score) (cont : Bool → QueryProg Score α) : QueryProg Score α

def QueryProg.map {Score α β : Type} (f : α → β) : QueryProg Score α → QueryProg Score β
  | .pure a => .pure (f a)
  | .ask s cont => .ask s (fun b => (cont b).map f)

def QueryProg.bind {Score α β : Type} :
    QueryProg Score α → (α → QueryProg Score β) → QueryProg Score β
  | .pure a, f => f a
  | .ask s cont, f => .ask s (fun b => (cont b).bind f)

def QueryProg.depth {Score α : Type} : QueryProg Score α → ℕ
  | .pure _ => 0
  | .ask _ cont => 1 + max (cont false).depth (cont true).depth

def QueryProg.eval {Score α : Type} (O : Score → Bool) : QueryProg Score α → α
  | .pure a => a
  | .ask s cont => (cont (O s)).eval O

lemma QueryProg.eval_pure {Score α : Type} (O : Score → Bool) (a : α) :
    (QueryProg.pure (Score := Score) a).eval O = a := rfl

lemma QueryProg.eval_ask {Score α : Type} (O : Score → Bool) (s : Score)
    (cont : Bool → QueryProg Score α) :
    (QueryProg.ask s cont).eval O = (cont (O s)).eval O := rfl

lemma QueryProg.eval_map {Score α β : Type} (O : Score → Bool) (f : α → β)
    (p : QueryProg Score α) :
    (p.map f).eval O = f (p.eval O) := by
  induction p with
  | pure a => rfl
  | ask s cont ih => exact ih (O s)

lemma QueryProg.eval_bind {Score α β : Type} (O : Score → Bool)
    (p : QueryProg Score α) (f : α → QueryProg Score β) :
    (p.bind f).eval O = (f (p.eval O)).eval O := by
  induction p with
  | pure a => rfl
  | ask s cont ih => exact ih (O s)

lemma QueryProg.depth_map {Score α β : Type} (f : α → β) (p : QueryProg Score α) :
    (p.map f).depth = p.depth := by
  induction p with
  | pure _ => rfl
  | ask s cont ih => simp [QueryProg.map, QueryProg.depth, ih]

lemma QueryProg.depth_bind_le {Score α β : Type} (p : QueryProg Score α)
    (f : α → QueryProg Score β) (B : ℕ) (hB : ∀ a, (f a).depth ≤ B) :
    (p.bind f).depth ≤ p.depth + B := by
  induction p with
  | pure a =>
      simp only [QueryProg.bind, QueryProg.depth, zero_add]
      exact hB a
  | ask s cont ih =>
      simp only [QueryProg.bind, QueryProg.depth]
      have h0 := ih false
      have h1 := ih true
      omega

-- Coordinate flattening Unit + (Fin m x Fin N_Omega) <-> Fin (1 + m * N_Omega).
def idxEquiv {N_Ω : ℕ} (hΩ : 0 < N_Ω) (m : ℕ) :
    Unit ⊕ (Fin m × Fin N_Ω) ≃ Fin (1 + m * N_Ω) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (j, ω) =>
        ⟨1 + j.1 * N_Ω + ω.1, by
          have h1 : (j.1 + 1) * N_Ω ≤ m * N_Ω := Nat.mul_le_mul_right N_Ω j.2
          have h2 : j.1 * N_Ω + ω.1 < (j.1 + 1) * N_Ω := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_lt_add_left ω.2 _
          omega⟩
  invFun k :=
    if h0 : k.1 = 0 then Sum.inl ()
    else
      Sum.inr
        (⟨(k.1 - 1) / N_Ω, by
          have hlt : k.1 - 1 < m * N_Ω := by omega
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm m N_Ω))⟩,
         ⟨(k.1 - 1) % N_Ω, Nat.mod_lt _ hΩ⟩)
  left_inv
    | Sum.inl () => by simp
    | Sum.inr (j, ω) => by
        have hne : ¬ (1 + j.1 * N_Ω + ω.1 = 0) := by omega
        simp only [hne, dite_false]
        congr 1
        ext
        · dsimp only
          have hsub : 1 + j.1 * N_Ω + ω.1 - 1 = ω.1 + N_Ω * j.1 := by ring_nf; omega
          rw [hsub, Nat.add_mul_div_left _ _ hΩ, Nat.div_eq_of_lt ω.2, zero_add]
        · dsimp only
          have hsub : 1 + j.1 * N_Ω + ω.1 - 1 = ω.1 + N_Ω * j.1 := by ring_nf; omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ω.2]
  right_inv k := by
    by_cases h0 : k.1 = 0
    · simp only [h0, dite_true]
      exact Fin.ext h0.symm
    · simp only [h0, dite_false]
      apply Fin.ext
      dsimp only
      have hdm : N_Ω * ((k.1 - 1) / N_Ω) + (k.1 - 1) % N_Ω = k.1 - 1 :=
        Nat.div_add_mod (k.1 - 1) N_Ω
      have hdm' : (k.1 - 1) / N_Ω * N_Ω + (k.1 - 1) % N_Ω = k.1 - 1 := by
        rwa [Nat.mul_comm] at hdm
      omega

def coordAlpha {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (x : Fin (1 + m * N_Ω) → ℝ) : ℝ :=
  x (idxEquiv hΩ m (Sum.inl ()))

def coordW {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (x : Fin (1 + m * N_Ω) → ℝ)
    (j : Fin m) (ω : Fin N_Ω) : ℝ :=
  x (idxEquiv hΩ m (Sum.inr (j, ω)))

def packX {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (α : ℝ) (W : Fin m → Fin N_Ω → ℝ) :
    Fin (1 + m * N_Ω) → ℝ :=
  fun k =>
    match (idxEquiv hΩ m).symm k with
    | Sum.inl () => α
    | Sum.inr (j, ω) => W j ω

lemma coordAlpha_packX {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (α : ℝ) (W : Fin m → Fin N_Ω → ℝ) :
    coordAlpha hΩ (packX hΩ α W) = α := by
  simp [coordAlpha, packX]

lemma coordW_packX {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (α : ℝ) (W : Fin m → Fin N_Ω → ℝ)
    (j : Fin m) (ω : Fin N_Ω) :
    coordW hΩ (packX hΩ α W) j ω = W j ω := by
  simp [coordW, packX]

lemma coordAlpha_add {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (x y : Fin (1 + m * N_Ω) → ℝ) :
    coordAlpha hΩ (x + y) = coordAlpha hΩ x + coordAlpha hΩ y := rfl

lemma coordAlpha_smul {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (c : ℝ) (x : Fin (1 + m * N_Ω) → ℝ) :
    coordAlpha hΩ (c • x) = c * coordAlpha hΩ x := rfl

lemma coordW_add {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (x y : Fin (1 + m * N_Ω) → ℝ) (j : Fin m) :
    coordW hΩ (x + y) j = fun ω => coordW hΩ x j ω + coordW hΩ y j ω := rfl

lemma coordW_smul {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (c : ℝ) (x : Fin (1 + m * N_Ω) → ℝ) (j : Fin m) :
    coordW hΩ (c • x) j = fun ω => c * coordW hΩ x j ω := rfl

def basePoint {N_Ω m : ℕ} (hΩ : 0 < N_Ω) : Fin (1 + m * N_Ω) → ℝ :=
  packX hΩ 1 (fun _ _ => 0)

lemma coordAlpha_basePoint {N_Ω m : ℕ} (hΩ : 0 < N_Ω) :
    coordAlpha hΩ (basePoint (m := m) hΩ) = 1 :=
  coordAlpha_packX hΩ 1 _

lemma coordW_basePoint {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (j : Fin m) (ω : Fin N_Ω) :
    coordW hΩ (basePoint (m := m) hΩ) j ω = 0 :=
  coordW_packX hΩ 1 _ j ω

-- Known compact convex polytope P(Sigma_hat) in R^(1 + m * N_Omega).
def polyP {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (σ : Fin m → Simplex N_Ω) (B_S : ℝ) :
    Set (Fin (1 + m * N_Ω) → ℝ) :=
  { x |
    0 ≤ coordAlpha hΩ x ∧ coordAlpha hΩ x ≤ 1 ∧
    (∀ j ω, 0 ≤ coordW hΩ x j ω ∧ coordW hΩ x j ω ≤ (1 - coordAlpha hΩ x) * B_S) ∧
    (∀ i j, dot (coordW hΩ x j) (σ i) ≤ dot (coordW hΩ x i) (σ i)) }

lemma basePoint_mem_polyP {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (σ : Fin m → Simplex N_Ω) (B_S : ℝ) :
    basePoint (m := m) hΩ ∈ polyP hΩ σ B_S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coordAlpha_basePoint]; linarith
  · rw [coordAlpha_basePoint]
  · intro j ω
    rw [coordW_basePoint, coordAlpha_basePoint]
    constructor <;> linarith
  · intro i j
    have hz : ∀ k, coordW hΩ (basePoint (m := m) hΩ) k = fun _ => 0 := by
      intro k; funext ω; exact coordW_basePoint hΩ k ω
    rw [hz i, hz j]

lemma polyP_convex {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (σ : Fin m → Simplex N_Ω) (B_S : ℝ) :
    Convex ℝ (polyP hΩ σ B_S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coordAlpha_add, coordAlpha_smul, coordAlpha_smul]
    nlinarith [hx.1, hy.1]
  · rw [coordAlpha_add, coordAlpha_smul, coordAlpha_smul]
    nlinarith [hx.2.1, hy.2.1]
  · intro j ω
    have hxj := hx.2.2.1 j ω
    have hyj := hy.2.2.1 j ω
    change 0 ≤ a * coordW hΩ x j ω + b * coordW hΩ y j ω ∧
      a * coordW hΩ x j ω + b * coordW hΩ y j ω ≤
        (1 - (a * coordAlpha hΩ x + b * coordAlpha hΩ y)) * B_S
    constructor
    · nlinarith
    · have h1 : a * coordW hΩ x j ω ≤ a * ((1 - coordAlpha hΩ x) * B_S) :=
        mul_le_mul_of_nonneg_left hxj.2 ha
      have h2 : b * coordW hΩ y j ω ≤ b * ((1 - coordAlpha hΩ y) * B_S) :=
        mul_le_mul_of_nonneg_left hyj.2 hb
      have h3 : a * ((1 - coordAlpha hΩ x) * B_S) + b * ((1 - coordAlpha hΩ y) * B_S) =
          (1 - (a * coordAlpha hΩ x + b * coordAlpha hΩ y)) * B_S := by
        calc a * ((1 - coordAlpha hΩ x) * B_S) + b * ((1 - coordAlpha hΩ y) * B_S)
            = ((a + b) - (a * coordAlpha hΩ x + b * coordAlpha hΩ y)) * B_S := by ring
          _ = (1 - (a * coordAlpha hΩ x + b * coordAlpha hΩ y)) * B_S := by rw [hab]
      linarith
  · intro i j
    rw [coordW_add, coordW_smul, coordW_smul, coordW_add, coordW_smul, coordW_smul]
    rw [dot_add, dot_smul, dot_smul, dot_add, dot_smul, dot_smul]
    have hxi := hx.2.2.2 i j
    have hyi := hy.2.2.2 i j
    nlinarith

lemma polyP_compact {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (σ : Fin m → Simplex N_Ω) {B_S : ℝ}
    (hBS : 0 ≤ B_S) :
    IsCompact (polyP hΩ σ B_S) := by
  let M := max 1 B_S
  let box : Set (Fin (1 + m * N_Ω) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 M)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : polyP hΩ σ B_S ⊆ box := by
    intro x hx k _
    rcases hx with ⟨hα0, hα1, hW, _⟩
    cases hk : (idxEquiv hΩ m).symm k with
    | inl u =>
        cases u
        have hkeq : k = idxEquiv hΩ m (Sum.inl ()) := by
          rw [← hk, Equiv.apply_symm_apply]
        rw [hkeq]
        exact ⟨hα0, le_trans hα1 (le_max_left 1 B_S)⟩
    | inr p =>
        rcases p with ⟨j, ω⟩
        have hkeq : k = idxEquiv hΩ m (Sum.inr (j, ω)) := by
          rw [← hk, Equiv.apply_symm_apply]
        rw [hkeq]
        have hj := hW j ω
        refine ⟨hj.1, le_trans hj.2 (le_trans ?_ (le_max_right 1 B_S))⟩
        nlinarith
  have hclosed : IsClosed (polyP hΩ σ B_S) := by
    have hcontA : Continuous (fun x : Fin (1 + m * N_Ω) → ℝ => coordAlpha hΩ x) :=
      continuous_apply _
    have hcontW : ∀ j ω, Continuous (fun x : Fin (1 + m * N_Ω) → ℝ => coordW hΩ x j ω) :=
      fun j ω => continuous_apply _
    have hcontDot : ∀ i j, Continuous (fun x : Fin (1 + m * N_Ω) → ℝ => dot (coordW hΩ x j) (σ i)) :=
      fun i j => continuous_finset_sum _ (fun ω _ => (hcontW j ω).mul continuous_const)
    have h1 : IsClosed { x : Fin (1 + m * N_Ω) → ℝ | 0 ≤ coordAlpha hΩ x } :=
      isClosed_le continuous_const hcontA
    have h2 : IsClosed { x : Fin (1 + m * N_Ω) → ℝ | coordAlpha hΩ x ≤ 1 } :=
      isClosed_le hcontA continuous_const
    have h3 : IsClosed (⋂ j, ⋂ ω, { x : Fin (1 + m * N_Ω) → ℝ |
        0 ≤ coordW hΩ x j ω ∧ coordW hΩ x j ω ≤ (1 - coordAlpha hΩ x) * B_S }) :=
      isClosed_iInter (fun j => isClosed_iInter (fun ω =>
        (isClosed_le continuous_const (hcontW j ω)).inter
          (isClosed_le (hcontW j ω) ((continuous_const.sub hcontA).mul continuous_const))))
    have h4 : IsClosed (⋂ i, ⋂ j, { x : Fin (1 + m * N_Ω) → ℝ |
        dot (coordW hΩ x j) (σ i) ≤ dot (coordW hΩ x i) (σ i) }) :=
      isClosed_iInter (fun i => isClosed_iInter (fun j =>
        isClosed_le (hcontDot i j) (hcontDot i i)))
    have heq : polyP hΩ σ B_S =
        ({ x | 0 ≤ coordAlpha hΩ x } ∩ { x | coordAlpha hΩ x ≤ 1 }) ∩
        ((⋂ j, ⋂ ω, { x | 0 ≤ coordW hΩ x j ω ∧ coordW hΩ x j ω ≤ (1 - coordAlpha hΩ x) * B_S }) ∩
         (⋂ i, ⋂ j, { x | dot (coordW hΩ x j) (σ i) ≤ dot (coordW hΩ x i) (σ i) })) := by
      ext x
      simp [polyP, and_assoc]
    rw [heq]
    exact (h1.inter h2).inter (h3.inter h4)
  exact hbox.of_isClosed_subset hclosed hsub

-- Scoring rule T(x) = alpha * witness_e + S_W for x in polyP.
noncomputable def ruleT {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (x : Fin (1 + m * P.N_Ω) → ℝ) : ProperScore P.N_Ω P.B_S := by
  classical
  exact
    if hx : x ∈ polyP P.hΩ σ P.B_S then
      let α := coordAlpha P.hΩ x
      let W := coordW P.hΩ x
      let SW := extendScore hm W (fun j ω => (hx.2.2.1 j ω).1)
        (fun j ω => (hx.2.2.1 j ω).2)
      { score := fun τ ω => α * (pub.witness e).score τ ω + SW.score τ ω
        nonneg := fun τ ω => by
          have h1 : 0 ≤ α * (pub.witness e).score τ ω :=
            mul_nonneg hx.1 ((pub.witness e).nonneg τ ω)
          have h2 : 0 ≤ SW.score τ ω := SW.nonneg τ ω
          linarith
        le_bound := fun τ ω => by
          have h1 : α * (pub.witness e).score τ ω ≤ α * P.B_S :=
            mul_le_mul_of_nonneg_left ((pub.witness e).le_bound τ ω) hx.1
          have h2 : SW.score τ ω ≤ (1 - α) * P.B_S := SW.le_bound τ ω
          linarith
        proper := fun τ τ' => by
          rw [dot_add, dot_smul, dot_add, dot_smul]
          have h1 : α * dot ((pub.witness e).score τ') τ ≤ α * dot ((pub.witness e).score τ) τ :=
            mul_le_mul_of_nonneg_left ((pub.witness e).proper τ τ') hx.1
          have h2 : dot (SW.score τ') τ ≤ dot (SW.score τ) τ := SW.proper τ τ'
          linarith }
    else
      pub.witness e

-- Lemma 3.1(1): expected score formula for T(x).
lemma ruleT_expected {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) (τ : Simplex P.N_Ω) :
    (ruleT pub e hm σ x).expected τ =
      coordAlpha P.hΩ x * (pub.witness e).expected τ +
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ) := by
  classical
  unfold ProperScore.expected ruleT
  simp only [hx, dite_true]
  rw [dot_add, dot_smul]
  congr 1
  exact extendScore_expected hm (coordW P.hΩ x)
    (fun j ω => (hx.2.2.1 j ω).1) (fun j ω => (hx.2.2.1 j ω).2) τ

lemma ruleT_expected_on_support {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) (i : Fin m) :
    (ruleT pub e hm σ x).expected (σ i) =
      coordAlpha P.hΩ x * (pub.witness e).expected (σ i) + dot (coordW P.hΩ x i) (σ i) := by
  rw [ruleT_expected pub e hm σ hx (σ i)]
  congr 1
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j _ => hx.2.2.2 i j)
  · exact Finset.le_sup' (fun j => dot (coordW P.hΩ x j) (σ i)) (Finset.mem_univ i)

lemma ruleT_basePoint {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    ruleT pub e hm σ (basePoint (m := m) P.hΩ) = pub.witness e := by
  classical
  ext τ ω
  have hx : basePoint (m := m) P.hΩ ∈ polyP P.hΩ σ P.B_S := basePoint_mem_polyP P.hΩ σ P.B_S
  unfold ruleT
  simp only [hx, dite_true, coordAlpha_basePoint, one_mul]
  have hSW : (extendScore hm (coordW P.hΩ (basePoint (m := m) P.hΩ))
      (fun j ω => (hx.2.2.1 j ω).1) (fun j ω => (hx.2.2.1 j ω).2)).score τ ω = 0 := by
    unfold extendScore
    dsimp only
    exact coordW_basePoint P.hΩ _ ω
  rw [hSW, add_zero]

lemma erase_nonempty {K : ℕ} (hK2 : 2 ≤ K) (e : Fin K) :
    (Finset.univ.erase e).Nonempty := by
  have hcard : 1 < (Finset.univ : Finset (Fin K)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hpos : 0 < (Finset.univ.erase e).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e)]
    omega
  exact Finset.card_pos.mp hpos

-- Continuity of finite sup' and inf' on topological spaces.
lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
      have hfun : (fun x => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i => f i x)) =
          fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
        funext x
        exact Finset.sup'_cons ht (fun i => f i x)
      rw [hfun]
      exact (hf a (Finset.mem_cons_self a t)).max
        (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
      have hfun : (fun x => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
          fun x => min (f a x) (t.inf' ht (fun i => f i x)) := by
        funext x
        exact Finset.inf'_cons ht (fun i => f i x)
      rw [hfun]
      exact (hf a (Finset.mem_cons_self a t)).min
        (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))

-- Exact finite-dimensional concave lower bound F(x) and true margin G_true(x).
noncomputable def etaTrue {P : Params} (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (σ : Fin m → Simplex P.N_Ω) : ℝ := by
  classical
  exact P.B_S * ∑ τ ∈ (I.dist e).suppQ P.hΩ \ Finset.univ.image σ, (I.dist e).qMass P.hΩ τ

lemma etaTrue_nonneg {P : Params} (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (σ : Fin m → Simplex P.N_Ω) :
    0 ≤ etaTrue I e σ := by
  classical
  unfold etaTrue
  exact mul_nonneg (le_of_lt P.hBS) (Finset.sum_nonneg (fun τ _ => (I.dist e).qMass_nonneg P.hΩ τ))

noncomputable def fFun {P : Params} (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) (e' : Fin P.K)
    (x : Fin (1 + m * P.N_Ω) → ℝ) : ℝ :=
  coordAlpha P.hΩ x *
    ((I.dist e).expQ P.hΩ (I.pub.witness e).expected -
     (I.dist e').expQ P.hΩ (I.pub.witness e).expected) +
  (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) -
  (I.dist e').expQ P.hΩ
    (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ)) -
  (I.cost e - I.cost e')

noncomputable def FFun {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (x : Fin (1 + m * P.N_Ω) → ℝ) : ℝ :=
  (Finset.univ.erase e).inf' (erase_nonempty hK2 e) (fun e' => fFun I e hm σ e' x)

noncomputable def GTrue {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (x : Fin (1 + m * P.N_Ω) → ℝ) : ℝ :=
  (Finset.univ.erase e).inf' (erase_nonempty hK2 e)
    (fun e' => agentUtil I e (ruleT I.pub e hm σ x) - agentUtil I e' (ruleT I.pub e hm σ x))

-- Lemma 3.1(2): Exact concavity, Lipschitzness, and continuity of F.
lemma fFun_concaveOn {P : Params} (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) (e' : Fin P.K) :
    ConcaveOn ℝ (polyP P.hΩ σ P.B_S) (fFun I e hm σ e') := by
  refine ⟨polyP_convex P.hΩ σ P.B_S, ?_⟩
  intro x _ y _ a b ha hb hab
  unfold fFun
  have hsup : ∀ τ : Simplex P.N_Ω,
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ (a • x + b • y) j) τ) ≤
      a * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ) +
      b * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ y j) τ) := by
    intro τ
    refine Finset.sup'_le _ _ (fun j _ => ?_)
    rw [coordW_add, coordW_smul, coordW_smul, dot_add, dot_smul, dot_smul]
    have h1 : dot (coordW P.hΩ x j) τ ≤
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun k => dot (coordW P.hΩ x k) τ) :=
      Finset.le_sup' (fun k => dot (coordW P.hΩ x k) τ) (Finset.mem_univ j)
    have h2 : dot (coordW P.hΩ y j) τ ≤
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun k => dot (coordW P.hΩ y k) τ) :=
      Finset.le_sup' (fun k => dot (coordW P.hΩ y k) τ) (Finset.mem_univ j)
    nlinarith
  have hexp_le :
      (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j => dot (coordW P.hΩ (a • x + b • y) j) τ)) ≤
      a * (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j => dot (coordW P.hΩ x j) τ)) +
      b * (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j => dot (coordW P.hΩ y j) τ)) := by
    calc (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
            (fun j => dot (coordW P.hΩ (a • x + b • y) j) τ))
        ≤ (I.dist e').expQ P.hΩ (fun τ =>
            a * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ) +
            b * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ y j) τ)) :=
          JointDist.expQ_mono P.hΩ (I.dist e') hsup
      _ = _ := by rw [JointDist.expQ_add, JointDist.expQ_smul, JointDist.expQ_smul]
  have hsum :
      ∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ (a • x + b • y) i) (σ i) =
      a * (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) +
      b * (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ y i) (σ i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coordW_add, coordW_smul, coordW_smul, dot_add, dot_smul, dot_smul]
    ring
  rw [coordAlpha_add, coordAlpha_smul, coordAlpha_smul, hsum]
  simp only [smul_eq_mul]
  have hconst : (a + b) * (I.cost e - I.cost e') = I.cost e - I.cost e' := by rw [hab, one_mul]
  linarith

lemma FFun_concaveOn {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    ConcaveOn ℝ (polyP P.hΩ σ P.B_S) (FFun hK2 I e hm σ) := by
  refine ⟨polyP_convex P.hΩ σ P.B_S, ?_⟩
  intro x hx y hy a b ha hb hab
  unfold FFun
  refine Finset.le_inf' _ _ (fun e' he' => ?_)
  have hfc := (fFun_concaveOn I e hm σ e').2 hx hy ha hb hab
  simp only [smul_eq_mul] at hfc ⊢
  have hx' : (Finset.univ.erase e).inf' (erase_nonempty hK2 e) (fun e'' => fFun I e hm σ e'' x) ≤
      fFun I e hm σ e' x := Finset.inf'_le (fun e'' => fFun I e hm σ e'' x) he'
  have hy' : (Finset.univ.erase e).inf' (erase_nonempty hK2 e) (fun e'' => fFun I e hm σ e'' y) ≤
      fFun I e hm σ e' y := Finset.inf'_le (fun e'' => fFun I e hm σ e'' y) he'
  nlinarith

lemma abs_sup'_sub_sup'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f g : α → ℝ) {B : ℝ} (hB : ∀ a ∈ s, |f a - g a| ≤ B) :
    |s.sup' hs f - s.sup' hs g| ≤ B := by
  rw [abs_le]
  constructor
  · have h : s.sup' hs g ≤ s.sup' hs f + B := by
      refine Finset.sup'_le _ _ (fun a ha => ?_)
      have hab := (abs_le.mp (hB a ha)).1
      have hle := Finset.le_sup' f ha
      linarith
    linarith
  · have h : s.sup' hs f ≤ s.sup' hs g + B := by
      refine Finset.sup'_le _ _ (fun a ha => ?_)
      have hab := (abs_le.mp (hB a ha)).2
      have hle := Finset.le_sup' g ha
      linarith
    linarith

lemma abs_inf'_sub_inf'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f g : α → ℝ) {B : ℝ} (hB : ∀ a ∈ s, |f a - g a| ≤ B) :
    |s.inf' hs f - s.inf' hs g| ≤ B := by
  rw [abs_le]
  constructor
  · have h : s.inf' hs g - B ≤ s.inf' hs f := by
      refine Finset.le_inf' _ _ (fun a ha => ?_)
      have hab := (abs_le.mp (hB a ha)).1
      have hle := Finset.inf'_le g ha
      linarith
    linarith
  · have h : s.inf' hs f - B ≤ s.inf' hs g := by
      refine Finset.le_inf' _ _ (fun a ha => ?_)
      have hab := (abs_le.mp (hB a ha)).2
      have hle := Finset.inf'_le f ha
      linarith
    linarith

def supNorm {D : ℕ} (hD : 0 < D) (x : Fin D → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hD⟩, Finset.mem_univ _⟩ (fun k => |x k|)

lemma abs_apply_le_supNorm {D : ℕ} (hD : 0 < D) (x : Fin D → ℝ) (k : Fin D) :
    |x k| ≤ supNorm hD x :=
  Finset.le_sup' (fun k' => |x k'|) (Finset.mem_univ k)

lemma supNorm_nonneg {D : ℕ} (hD : 0 < D) (x : Fin D → ℝ) : 0 ≤ supNorm hD x :=
  le_trans (abs_nonneg _) (abs_apply_le_supNorm hD x ⟨0, hD⟩)

lemma FFun_lipschitz {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) (hinj : Function.Injective σ)
    (x y : Fin (1 + m * P.N_Ω) → ℝ) :
    |FFun hK2 I e hm σ x - FFun hK2 I e hm σ y| ≤
      (P.B_S + 2) * supNorm (by omega) (x - y) := by
  classical
  set d := supNorm (by omega : 0 < 1 + m * P.N_Ω) (x - y)
  have hd_nn : 0 ≤ d := supNorm_nonneg _ _
  have hα : |coordAlpha P.hΩ x - coordAlpha P.hΩ y| ≤ d :=
    abs_apply_le_supNorm _ (x - y) (idxEquiv P.hΩ m (Sum.inl ()))
  have hW : ∀ j ω, |coordW P.hΩ x j ω - coordW P.hΩ y j ω| ≤ d :=
    fun j ω => abs_apply_le_supNorm _ (x - y) (idxEquiv P.hΩ m (Sum.inr (j, ω)))
  have hdot : ∀ j τ, |dot (coordW P.hΩ x j) τ - dot (coordW P.hΩ y j) τ| ≤ d := by
    intro j τ
    rw [← dot_sub]
    exact abs_dot_le (fun ω => hW j ω) τ
  have hsum_q : ∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) ≤ 1 := by
    rw [← (I.dist e).sum_qMass_eq_one P.hΩ]
    have h1 : ∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) =
        ∑ τ ∈ Finset.univ.image σ, (I.dist e).qMass P.hΩ τ := by
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rw [h1]
    have h2 : ∑ τ ∈ Finset.univ.image σ, (I.dist e).qMass P.hΩ τ =
        ∑ τ ∈ (Finset.univ.image σ) ∩ (I.dist e).suppQ P.hΩ, (I.dist e).qMass P.hΩ τ := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun τ hτ hnot => ?_)
      have hns : τ ∉ (I.dist e).suppQ P.hΩ := fun hs => hnot (Finset.mem_inter.mpr ⟨hτ, hs⟩)
      exact (I.dist e).qMass_eq_zero_of_not_mem P.hΩ hns
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun τ _ _ => (I.dist e).qMass_nonneg P.hΩ τ)
  unfold FFun
  refine abs_inf'_sub_inf'_le _ _ _ (fun e' _ => ?_)
  unfold fFun
  set cW := (I.dist e).expQ P.hΩ (I.pub.witness e).expected -
      (I.dist e').expQ P.hΩ (I.pub.witness e).expected
  have hcW : |cW| ≤ P.B_S := by
    have h1 : 0 ≤ (I.dist e).expQ P.hΩ (I.pub.witness e).expected := by
      calc (0 : ℝ) = (I.dist e).expQ P.hΩ (fun _ => 0) := (JointDist.expQ_const _ _ _).symm
        _ ≤ _ := JointDist.expQ_mono _ _ (fun τ => (I.pub.witness e).expected_nonneg τ)
    have h2 : (I.dist e).expQ P.hΩ (I.pub.witness e).expected ≤ P.B_S := by
      calc _ ≤ (I.dist e).expQ P.hΩ (fun _ => P.B_S) :=
            JointDist.expQ_mono _ _ (fun τ => (I.pub.witness e).expected_le τ)
        _ = P.B_S := JointDist.expQ_const _ _ _
    have h3 : 0 ≤ (I.dist e').expQ P.hΩ (I.pub.witness e).expected := by
      calc (0 : ℝ) = (I.dist e').expQ P.hΩ (fun _ => 0) := (JointDist.expQ_const _ _ _).symm
        _ ≤ _ := JointDist.expQ_mono _ _ (fun τ => (I.pub.witness e).expected_nonneg τ)
    have h4 : (I.dist e').expQ P.hΩ (I.pub.witness e).expected ≤ P.B_S := by
      calc _ ≤ (I.dist e').expQ P.hΩ (fun _ => P.B_S) :=
            JointDist.expQ_mono _ _ (fun τ => (I.pub.witness e).expected_le τ)
        _ = P.B_S := JointDist.expQ_const _ _ _
    rw [abs_le]
    constructor <;> linarith
  have hT1 : |(coordAlpha P.hΩ x - coordAlpha P.hΩ y) * cW| ≤ P.B_S * d := by
    rw [abs_mul]
    calc |coordAlpha P.hΩ x - coordAlpha P.hΩ y| * |cW| ≤ d * P.B_S :=
          mul_le_mul hα hcW (abs_nonneg _) hd_nn
      _ = P.B_S * d := mul_comm _ _
  have hT2 : |(∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) -
      (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ y i) (σ i))| ≤ d := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin m, ((I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i) -
            (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ y i) (σ i))|
        ≤ ∑ i : Fin m, |(I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i) -
            (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ y i) (σ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) *
            |dot (coordW P.hΩ x i) (σ i) - dot (coordW P.hΩ y i) (σ i)| := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg ((I.dist e).qMass_nonneg P.hΩ (σ i))]
      _ ≤ ∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * d :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdot i (σ i))
            ((I.dist e).qMass_nonneg P.hΩ (σ i)))
      _ = (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i)) * d := by rw [← Finset.sum_mul]
      _ ≤ 1 * d := mul_le_mul_of_nonneg_right hsum_q hd_nn
      _ = d := one_mul d
  have hT3 : |(I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j => dot (coordW P.hΩ x j) τ)) -
      (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j => dot (coordW P.hΩ y j) τ))| ≤ d := by
    rw [← JointDist.expQ_sub]
    unfold JointDist.expQ
    calc |∑ o : Fin P.C_O, (I.dist e').margO o *
            (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) ((I.dist e').postMap P.hΩ o)) -
             Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ y j) ((I.dist e').postMap P.hΩ o)))|
        ≤ ∑ o : Fin P.C_O, |(I.dist e').margO o *
            (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) ((I.dist e').postMap P.hΩ o)) -
             Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ y j) ((I.dist e').postMap P.hΩ o)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ o : Fin P.C_O, (I.dist e').margO o * d := by
          refine Finset.sum_le_sum (fun o _ => ?_)
          rw [abs_mul, abs_of_nonneg ((I.dist e').margO_nonneg o)]
          refine mul_le_mul_of_nonneg_left ?_ ((I.dist e').margO_nonneg o)
          exact abs_sup'_sub_sup'_le _ _ _ (fun j _ => hdot j _)
      _ = (∑ o : Fin P.C_O, (I.dist e').margO o) * d := by rw [← Finset.sum_mul]
      _ = d := by rw [(I.dist e').sum_margO, one_mul]
  have hdiff :
      (coordAlpha P.hΩ x * cW + (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) -
        (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ)) -
        (I.cost e - I.cost e')) -
      (coordAlpha P.hΩ y * cW + (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ y i) (σ i)) -
        (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ y j) τ)) -
        (I.cost e - I.cost e')) =
      (coordAlpha P.hΩ x - coordAlpha P.hΩ y) * cW +
      ((∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) -
        (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ y i) (σ i))) -
      ((I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ)) -
        (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ y j) τ))) := by
    ring
  rw [hdiff]
  have htri1 := abs_sub
    ((coordAlpha P.hΩ x - coordAlpha P.hΩ y) * cW +
      ((∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) -
        (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ y i) (σ i))))
    ((I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ)) -
      (I.dist e').expQ P.hΩ (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ y j) τ)))
  have htri2 := abs_add_le ((coordAlpha P.hΩ x - coordAlpha P.hΩ y) * cW)
    ((∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) -
      (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ y i) (σ i)))
  linarith

lemma FFun_continuous {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    Continuous (FFun hK2 I e hm σ) := by
  have hcontA : Continuous (fun x : Fin (1 + m * P.N_Ω) → ℝ => coordAlpha P.hΩ x) :=
    continuous_apply _
  have hcontDot : ∀ j τ, Continuous (fun x : Fin (1 + m * P.N_Ω) → ℝ => dot (coordW P.hΩ x j) τ) :=
    fun j τ => continuous_finset_sum _ (fun ω _ => (continuous_apply _).mul continuous_const)
  have hcontSup : ∀ τ, Continuous (fun x : Fin (1 + m * P.N_Ω) → ℝ =>
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ)) :=
    fun τ => continuous_finset_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j x => dot (coordW P.hΩ x j) τ) (fun j _ => hcontDot j τ)
  unfold FFun
  refine continuous_finset_inf' (erase_nonempty hK2 e) (fun e' x => fFun I e hm σ e' x)
    (fun e' _ => ?_)
  unfold fFun JointDist.expQ
  exact (((hcontA.mul continuous_const).add
    (continuous_finset_sum _ (fun i _ => continuous_const.mul (hcontDot i (σ i))))).sub
    (continuous_finset_sum _ (fun o _ => continuous_const.mul (hcontSup _)))).sub
    continuous_const

-- Lemma 3.1(3): Exact sandwich F(x) <= G_true(x) <= F(x) + eta_true.
lemma FFun_sandwich {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    FFun hK2 I e hm σ x ≤ GTrue hK2 I e hm σ x ∧
      GTrue hK2 I e hm σ x ≤ FFun hK2 I e hm σ x + etaTrue I e σ := by
  classical
  let obs : Finset (Simplex P.N_Ω) := Finset.univ.image σ
  have hobs_sub : obs ⊆ (I.dist e).suppQ P.hΩ := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨i, _, rfl⟩
    exact hsub i
  let SW : Simplex P.N_Ω → ℝ :=
    fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ)
  have hSW_on : ∀ i : Fin m, SW (σ i) = dot (coordW P.hΩ x i) (σ i) := by
    intro i
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j _ => hx.2.2.2 i j)
    · exact Finset.le_sup' (fun j => dot (coordW P.hΩ x j) (σ i)) (Finset.mem_univ i)
  have hSW_bounds : ∀ τ : Simplex P.N_Ω, 0 ≤ SW τ ∧ SW τ ≤ P.B_S := by
    intro τ
    constructor
    · exact le_trans (dot_nonneg (fun ω => (hx.2.2.1 ⟨0, hm⟩ ω).1) τ)
        (Finset.le_sup' (fun j => dot (coordW P.hΩ x j) τ) (Finset.mem_univ ⟨0, hm⟩))
    · refine Finset.sup'_le _ _ (fun j _ => ?_)
      have h1 : dot (coordW P.hΩ x j) τ ≤ (1 - coordAlpha P.hΩ x) * P.B_S :=
        dot_le_bound (fun ω => (hx.2.2.1 j ω).2) τ
      have h2 : (1 - coordAlpha P.hΩ x) * P.B_S ≤ P.B_S := by nlinarith [hx.1, P.hBS]
      linarith
  let rem : ℝ := ∑ τ ∈ (I.dist e).suppQ P.hΩ \ obs, (I.dist e).qMass P.hΩ τ * SW τ
  have hrem_nn : 0 ≤ rem :=
    Finset.sum_nonneg (fun τ _ => mul_nonneg ((I.dist e).qMass_nonneg P.hΩ τ) (hSW_bounds τ).1)
  have hrem_le : rem ≤ etaTrue I e σ := by
    unfold etaTrue
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun τ _ => ?_)
    have hq := (I.dist e).qMass_nonneg P.hΩ τ
    have hb := (hSW_bounds τ).2
    nlinarith
  have hterm : ∀ e' : Fin P.K,
      (agentUtil I e (ruleT I.pub e hm σ x) - agentUtil I e' (ruleT I.pub e hm σ x)) =
      fFun I e hm σ e' x + rem := by
    intro e'
    unfold agentUtil agentUtilOf fFun
    have hexpT : ∀ e'' : Fin P.K,
        (I.dist e'').expQ P.hΩ (ruleT I.pub e hm σ x).expected =
        coordAlpha P.hΩ x * (I.dist e'').expQ P.hΩ (I.pub.witness e).expected +
        (I.dist e'').expQ P.hΩ SW := by
      intro e''
      have hfun : (ruleT I.pub e hm σ x).expected =
          fun τ => coordAlpha P.hΩ x * (I.pub.witness e).expected τ + SW τ := by
        funext τ
        exact ruleT_expected I.pub e hm σ hx τ
      rw [hfun, JointDist.expQ_add, JointDist.expQ_smul]
    rw [hexpT e, hexpT e']
    have hsplit : (I.dist e).expQ P.hΩ SW =
        (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) + rem := by
      rw [(I.dist e).expQ_eq_sum_suppQ P.hΩ SW]
      rw [← Finset.sum_sdiff hobs_sub]
      rw [add_comm]
      congr 1
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hSW_on i]
    rw [hsplit]
    ring
  unfold GTrue FFun
  constructor
  · refine Finset.le_inf' _ _ (fun e' he' => ?_)
    rw [hterm e']
    have hle := Finset.inf'_le (fun e'' => fFun I e hm σ e'' x) he'
    linarith
  · have hsum : (Finset.univ.erase e).inf' (erase_nonempty hK2 e)
        (fun e' => agentUtil I e (ruleT I.pub e hm σ x) - agentUtil I e' (ruleT I.pub e hm σ x)) ≤
        (Finset.univ.erase e).inf' (erase_nonempty hK2 e) (fun e' => fFun I e hm σ e' x) + rem := by
      have hle : ∀ e' ∈ Finset.univ.erase e,
          (Finset.univ.erase e).inf' (erase_nonempty hK2 e)
            (fun e'' => agentUtil I e (ruleT I.pub e hm σ x) -
              agentUtil I e'' (ruleT I.pub e hm σ x)) - rem ≤
          fFun I e hm σ e' x := by
        intro e' he'
        have h1 := Finset.inf'_le
          (fun e'' => agentUtil I e (ruleT I.pub e hm σ x) -
            agentUtil I e'' (ruleT I.pub e hm σ x)) he'
        rw [hterm e'] at h1
        linarith
      have h2 := Finset.le_inf' (erase_nonempty hK2 e) (fun e' => fFun I e hm σ e' x) hle
      linarith
    linarith

-- Lemma 3.1(4): Uniform linear lower bound on F.
lemma FFun_basePoint {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    FFun hK2 I e hm σ (basePoint (m := m) P.hΩ) =
      GTrue hK2 I e hm σ (basePoint (m := m) P.hΩ) ∧
    P.γ < FFun hK2 I e hm σ (basePoint (m := m) P.hΩ) := by
  have heq : ∀ e' : Fin P.K,
      fFun I e hm σ e' (basePoint (m := m) P.hΩ) =
      agentUtil I e (I.pub.witness e) - agentUtil I e' (I.pub.witness e) := by
    intro e'
    unfold fFun agentUtil agentUtilOf
    rw [coordAlpha_basePoint, one_mul]
    have hW0 : ∀ j τ, dot (coordW P.hΩ (basePoint (m := m) P.hΩ) j) τ = 0 := by
      intro j τ
      unfold dot
      refine Finset.sum_eq_zero (fun ω _ => ?_)
      rw [coordW_basePoint, zero_mul]
    have hsup0 : (fun τ => Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun j => dot (coordW P.hΩ (basePoint (m := m) P.hΩ) j) τ)) = fun _ => 0 := by
      funext τ
      apply le_antisymm
      · refine Finset.sup'_le _ _ (fun j _ => by rw [hW0])
      · have h := Finset.le_sup' (fun j => dot (coordW P.hΩ (basePoint (m := m) P.hΩ) j) τ)
          (Finset.mem_univ ⟨0, hm⟩)
        rwa [hW0] at h
    rw [hsup0, JointDist.expQ_const]
    simp only [hW0, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    ring
  constructor
  · unfold FFun GTrue
    congr 1
    funext e'
    rw [heq e', ruleT_basePoint]
  · unfold FFun
    rw [Finset.lt_inf'_iff]
    intro e' he'
    rw [heq e']
    have hne : e ≠ e' := (Finset.mem_erase.mp he').1.symm
    exact I.margin e e' hne

lemma FFun_lower_bound {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    P.γ - 2 * (1 - coordAlpha P.hΩ x) * P.B_S < FFun hK2 I e hm σ x := by
  unfold FFun
  rw [Finset.lt_inf'_iff]
  intro e' he'
  have hne : e ≠ e' := (Finset.mem_erase.mp he').1.symm
  have hmarg : P.γ < agentUtil I e (I.pub.witness e) - agentUtil I e' (I.pub.witness e) :=
    I.margin e e' hne
  have hcost : I.cost e - I.cost e' < P.B_S - P.γ := cost_diff_lt_of_ne I hne
  have hsum_nn : 0 ≤ ∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg ((I.dist e).qMass_nonneg P.hΩ (σ i))
      (dot_nonneg (fun ω => (hx.2.2.1 i ω).1) (σ i)))
  have hsup_le : (I.dist e').expQ P.hΩ (fun τ =>
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ)) ≤
      (1 - coordAlpha P.hΩ x) * P.B_S := by
    calc (I.dist e').expQ P.hΩ _
        ≤ (I.dist e').expQ P.hΩ (fun _ => (1 - coordAlpha P.hΩ x) * P.B_S) :=
          JointDist.expQ_mono P.hΩ (I.dist e') (fun τ =>
            Finset.sup'_le _ _ (fun j _ => dot_le_bound (fun ω => (hx.2.2.1 j ω).2) τ))
      _ = (1 - coordAlpha P.hΩ x) * P.B_S := JointDist.expQ_const _ _ _
  have hrew : fFun I e hm σ e' x =
      coordAlpha P.hΩ x * (agentUtil I e (I.pub.witness e) - agentUtil I e' (I.pub.witness e)) -
      (1 - coordAlpha P.hΩ x) * (I.cost e - I.cost e') +
      (∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (coordW P.hΩ x i) (σ i)) -
      (I.dist e').expQ P.hΩ (fun τ =>
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (coordW P.hΩ x j) τ)) := by
    unfold fFun agentUtil agentUtilOf
    ring
  rw [hrew]
  have hα0 := hx.1
  have hα1 := hx.2.1
  by_cases hαeq : coordAlpha P.hΩ x = 0
  · rw [hαeq]
    have h1 : 0 * (agentUtil I e (I.pub.witness e) - agentUtil I e' (I.pub.witness e)) = 0 := zero_mul _
    rw [hαeq] at hsup_le
    linarith
  · have hαpos : 0 < coordAlpha P.hΩ x := lt_of_le_of_ne hα0 (Ne.symm hαeq)
    have h1 : coordAlpha P.hΩ x * P.γ <
        coordAlpha P.hΩ x * (agentUtil I e (I.pub.witness e) - agentUtil I e' (I.pub.witness e)) :=
      mul_lt_mul_of_pos_left hmarg hαpos
    have h2 : (1 - coordAlpha P.hΩ x) * (I.cost e - I.cost e') ≤
        (1 - coordAlpha P.hΩ x) * (P.B_S - P.γ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hcost) (by linarith)
    linarith

-- Closed convex feasible set K_+ = {x in P : F(x) >= 0}.
def KPlus {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    Set (Fin (1 + m * P.N_Ω) → ℝ) :=
  { x ∈ polyP P.hΩ σ P.B_S | 0 ≤ FFun hK2 I e hm σ x }

lemma basePoint_mem_KPlus {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    basePoint (m := m) P.hΩ ∈ KPlus hK2 I e hm σ :=
  ⟨basePoint_mem_polyP P.hΩ σ P.B_S, le_of_lt (lt_trans P.hγ (FFun_basePoint hK2 I e hm σ).2)⟩

lemma KPlus_compact {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    IsCompact (KPlus hK2 I e hm σ) := by
  refine (polyP_compact P.hΩ σ (le_of_lt P.hBS)).inter_right ?_
  exact isClosed_le continuous_const (FFun_continuous hK2 I e hm σ)

lemma KPlus_convex {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    Convex ℝ (KPlus hK2 I e hm σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨polyP_convex P.hΩ σ P.B_S hx.1 hy.1 ha hb hab, ?_⟩
  have hconc := (FFun_concaveOn hK2 I e hm σ).2 hx.1 hy.1 ha hb hab
  simp only [smul_eq_mul] at hconc
  have hnn : 0 ≤ a * FFun hK2 I e hm σ x + b * FFun hK2 I e hm σ y := by
    nlinarith [hx.2, hy.2]
  linarith

-- Lemma 3.1(5): Approximation of any S in V_e inside K_+.
lemma exists_approx_in_KPlus {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    {η : ℝ} (hη : etaTrue I e σ ≤ η)
    {S : ProperScore P.N_Ω P.B_S} (hS : S ∈ icRegion I e)
    (w : Fin m → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1) :
    ∃ xStar ∈ KPlus hK2 I e hm σ,
      ∑ i : Fin m, w i * (ruleT I.pub e hm σ xStar).expected (σ i) ≤
        (∑ i : Fin m, w i * S.expected (σ i)) + P.B_S * η / P.γ := by
  classical
  have hη_nn : 0 ≤ η := le_trans (etaTrue_nonneg I e σ) hη
  let V : Fin m → Fin P.N_Ω → ℝ := fun i => S.score (σ i)
  let xV : Fin (1 + m * P.N_Ω) → ℝ := packX P.hΩ 0 V
  have hxV_mem : xV ∈ polyP P.hΩ σ P.B_S := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [coordAlpha_packX]
    · rw [coordAlpha_packX]; linarith
    · intro j ω
      rw [coordW_packX, coordAlpha_packX]
      simp only [sub_zero, one_mul]
      exact ⟨S.nonneg (σ j) ω, S.le_bound (σ j) ω⟩
    · intro i j
      have h1 : coordW P.hΩ xV j = S.score (σ j) := by funext ω; exact coordW_packX P.hΩ 0 V j ω
      have h2 : coordW P.hΩ xV i = S.score (σ i) := by funext ω; exact coordW_packX P.hΩ 0 V i ω
      rw [h1, h2]
      exact S.proper (σ i) (σ j)
  have hF_xV : -η ≤ FFun hK2 I e hm σ xV := by
    unfold FFun
    refine Finset.le_inf' _ _ (fun e' _ => ?_)
    unfold fFun
    rw [coordAlpha_packX, zero_mul, zero_add]
    have hW_eq : ∀ j, coordW P.hΩ xV j = S.score (σ j) := by
      intro j; funext ω; exact coordW_packX P.hΩ 0 V j ω
    simp_rw [hW_eq]
    have hsup_le : ∀ τ : Simplex P.N_Ω,
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (S.score (σ j)) τ) ≤
        S.expected τ := by
      intro τ
      refine Finset.sup'_le _ _ (fun j _ => S.proper τ (σ j))
    have hexp_e' : (I.dist e').expQ P.hΩ (fun τ =>
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => dot (S.score (σ j)) τ)) ≤
        (I.dist e').expQ P.hΩ S.expected :=
      JointDist.expQ_mono P.hΩ (I.dist e') hsup_le
    let obs : Finset (Simplex P.N_Ω) := Finset.univ.image σ
    have hobs_sub : obs ⊆ (I.dist e).suppQ P.hΩ := by
      intro τ hτ
      rcases Finset.mem_image.mp hτ with ⟨i, _, rfl⟩
      exact hsub i
    have hsum_e : (I.dist e).expQ P.hΩ S.expected - etaTrue I e σ ≤
        ∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (S.score (σ i)) (σ i) := by
      rw [(I.dist e).expQ_eq_sum_suppQ P.hΩ S.expected, ← Finset.sum_sdiff hobs_sub]
      have himg : ∑ τ ∈ obs, (I.dist e).qMass P.hΩ τ * S.expected τ =
          ∑ i : Fin m, (I.dist e).qMass P.hΩ (σ i) * dot (S.score (σ i)) (σ i) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        rfl
      rw [himg]
      have hrem : ∑ τ ∈ (I.dist e).suppQ P.hΩ \ obs, (I.dist e).qMass P.hΩ τ * S.expected τ ≤
          etaTrue I e σ := by
        unfold etaTrue
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun τ _ => ?_)
        have hq := (I.dist e).qMass_nonneg P.hΩ τ
        have hs := S.expected_le τ
        nlinarith
      linarith
    have hic : 0 ≤ agentUtil I e S - agentUtil I e' S := by linarith [hS e']
    unfold agentUtil agentUtilOf at hic
    linarith
  have hden_pos : 0 < P.γ + η := by linarith [P.hγ]
  let αStar : ℝ := η / (P.γ + η)
  have hα_nn : 0 ≤ αStar := div_nonneg hη_nn (le_of_lt hden_pos)
  have hα_le : αStar ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith [P.hγ]
  let xStar : Fin (1 + m * P.N_Ω) → ℝ := αStar • basePoint (m := m) P.hΩ + (1 - αStar) • xV
  have hxStar_P : xStar ∈ polyP P.hΩ σ P.B_S :=
    polyP_convex P.hΩ σ P.B_S (basePoint_mem_polyP P.hΩ σ P.B_S) hxV_mem hα_nn (by linarith) (by ring)
  have hxStar_K : xStar ∈ KPlus hK2 I e hm σ := by
    refine ⟨hxStar_P, ?_⟩
    have h1m : 0 ≤ 1 - αStar := by linarith
    have hconc := (FFun_concaveOn hK2 I e hm σ).2
      (basePoint_mem_polyP P.hΩ σ P.B_S) hxV_mem hα_nn h1m (by ring)
    simp only [smul_eq_mul] at hconc
    have hF0 : P.γ < FFun hK2 I e hm σ (basePoint (m := m) P.hΩ) :=
      (FFun_basePoint hK2 I e hm σ).2
    have hlin : αStar * P.γ + (1 - αStar) * (-η) = 0 := by
      dsimp only [αStar]
      field_simp [ne_of_gt hden_pos]
      ring
    have h1 : αStar * P.γ ≤ αStar * FFun hK2 I e hm σ (basePoint (m := m) P.hΩ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hF0) hα_nn
    have h2 : (1 - αStar) * (-η) ≤ (1 - αStar) * FFun hK2 I e hm σ xV :=
      mul_le_mul_of_nonneg_left hF_xV (by linarith)
    linarith
  refine ⟨xStar, hxStar_K, ?_⟩
  have hpt : ∀ i : Fin m,
      (ruleT I.pub e hm σ xStar).expected (σ i) ≤ S.expected (σ i) + αStar * P.B_S := by
    intro i
    rw [ruleT_expected_on_support I.pub e hm σ hxStar_P i]
    have hA : coordAlpha P.hΩ xStar = αStar := by
      change αStar * coordAlpha P.hΩ (basePoint (m := m) P.hΩ) + (1 - αStar) * coordAlpha P.hΩ xV = αStar
      rw [coordAlpha_basePoint, coordAlpha_packX]
      ring
    have hW : dot (coordW P.hΩ xStar i) (σ i) = (1 - αStar) * S.expected (σ i) := by
      have hvec : coordW P.hΩ xStar i = fun ω => (1 - αStar) * S.score (σ i) ω := by
        funext ω
        change αStar * coordW P.hΩ (basePoint (m := m) P.hΩ) i ω +
          (1 - αStar) * coordW P.hΩ xV i ω = (1 - αStar) * S.score (σ i) ω
        rw [coordW_basePoint, coordW_packX]
        ring
      rw [hvec, dot_smul]
      rfl
    rw [hA, hW]
    have h1 : (I.pub.witness e).expected (σ i) ≤ P.B_S := (I.pub.witness e).expected_le (σ i)
    have h2 : 0 ≤ S.expected (σ i) := S.expected_nonneg (σ i)
    nlinarith
  have hα_bound : αStar * P.B_S ≤ P.B_S * η / P.γ := by
    dsimp only [αStar]
    have h1 : η / (P.γ + η) ≤ η / P.γ := by
      rw [div_le_div_iff₀ hden_pos P.hγ]
      nlinarith
    calc η / (P.γ + η) * P.B_S ≤ η / P.γ * P.B_S :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt P.hBS)
      _ = P.B_S * η / P.γ := by ring
  calc ∑ i : Fin m, w i * (ruleT I.pub e hm σ xStar).expected (σ i)
      ≤ ∑ i : Fin m, w i * (S.expected (σ i) + αStar * P.B_S) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw_nn i))
    _ = (∑ i : Fin m, w i * S.expected (σ i)) + (∑ i : Fin m, w i) * (αStar * P.B_S) := by
        simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ i : Fin m, w i * S.expected (σ i)) + αStar * P.B_S := by rw [hw_sum, one_mul]
    _ ≤ (∑ i : Fin m, w i * S.expected (σ i)) + P.B_S * η / P.γ := by linarith

-- Section 3.2: Radial gauge function mu and sandwiched binary search.
def rayPt {D : ℕ} (x0 x : Fin D → ℝ) (lam : ℝ) : Fin D → ℝ :=
  (1 - lam) • x0 + lam • x

lemma rayPt_mem_polyP {N_Ω m : ℕ} (hΩ : 0 < N_Ω) (σ : Fin m → Simplex N_Ω) (B_S : ℝ)
    {x : Fin (1 + m * N_Ω) → ℝ} (hx : x ∈ polyP hΩ σ B_S)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    rayPt (basePoint (m := m) hΩ) x lam ∈ polyP hΩ σ B_S :=
  polyP_convex hΩ σ B_S (basePoint_mem_polyP hΩ σ B_S) hx (by linarith) h0 (by ring)

lemma rayPt_zero {D : ℕ} (x0 x : Fin D → ℝ) : rayPt x0 x 0 = x0 := by
  simp [rayPt]

lemma rayPt_one {D : ℕ} (x0 x : Fin D → ℝ) : rayPt x0 x 1 = x := by
  simp [rayPt]

lemma rayPt_continuous {D : ℕ} (x0 x : Fin D → ℝ) :
    Continuous (fun lam : ℝ => rayPt x0 x lam) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

def raySetLevel {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (level : ℝ) (x : Fin (1 + m * P.N_Ω) → ℝ) : Set ℝ :=
  { lam ∈ Set.Icc (0 : ℝ) 1 | level ≤ FFun hK2 I e hm σ (rayPt (basePoint (m := m) P.hΩ) x lam) }

lemma raySetLevel_compact {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (level : ℝ) (x : Fin (1 + m * P.N_Ω) → ℝ) :
    IsCompact (raySetLevel hK2 I e hm σ level x) := by
  refine isCompact_Icc.inter_right ?_
  exact isClosed_le continuous_const
    ((FFun_continuous hK2 I e hm σ).comp (rayPt_continuous _ _))

noncomputable def lambdaLevel {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (level : ℝ) (x : Fin (1 + m * P.N_Ω) → ℝ) : ℝ :=
  sSup (raySetLevel hK2 I e hm σ level x)

noncomputable def lambdaPlus {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (x : Fin (1 + m * P.N_Ω) → ℝ) : ℝ :=
  lambdaLevel hK2 I e hm σ 0 x

noncomputable def mu {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (x : Fin (1 + m * P.N_Ω) → ℝ) : ℝ :=
  (lambdaPlus hK2 I e hm σ x)⁻¹

lemma lambdaLevel_mem {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {level : ℝ} (hlevel : level ≤ 0) (x : Fin (1 + m * P.N_Ω) → ℝ) :
    lambdaLevel hK2 I e hm σ level x ∈ raySetLevel hK2 I e hm σ level x := by
  have h0 : (0 : ℝ) ∈ raySetLevel hK2 I e hm σ level x := by
    refine ⟨⟨le_refl 0, by linarith⟩, ?_⟩
    rw [rayPt_zero]
    linarith [P.hγ, (FFun_basePoint hK2 I e hm σ).2]
  have hcomp := raySetLevel_compact hK2 I e hm σ level x
  exact hcomp.sSup_mem ⟨0, h0⟩

lemma le_lambdaLevel {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {level : ℝ} (x : Fin (1 + m * P.N_Ω) → ℝ)
    {lam : ℝ} (hlam : lam ∈ raySetLevel hK2 I e hm σ level x) :
    lam ≤ lambdaLevel hK2 I e hm σ level x := by
  have hbdd : BddAbove (raySetLevel hK2 I e hm σ level x) :=
    ⟨1, fun t ht => ht.1.2⟩
  exact le_csSup hbdd hlam

-- Lemma 3.2(1): Uniform bounds on lambda_+ and mu.
lemma lambdaPlus_bounds {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    P.γ / (2 * P.B_S) ≤ lambdaPlus hK2 I e hm σ x ∧ lambdaPlus hK2 I e hm σ x ≤ 1 := by
  have hγ_lt : P.γ < P.B_S := gamma_lt_BS_of_two_le hK2 I
  let lam0 : ℝ := P.γ / (2 * P.B_S)
  have hlam0_nn : 0 ≤ lam0 := div_nonneg (le_of_lt P.hγ) (by linarith [P.hBS])
  have hlam0_le1 : lam0 ≤ 1 := by
    rw [div_le_one (by linarith [P.hBS])]
    linarith [P.hBS]
  have hlam0_mem : lam0 ∈ raySetLevel hK2 I e hm σ 0 x := by
    refine ⟨⟨hlam0_nn, hlam0_le1⟩, ?_⟩
    have hpt := rayPt_mem_polyP P.hΩ σ P.B_S hx hlam0_nn hlam0_le1
    have hlb := FFun_lower_bound hK2 I e hm σ hpt
    have hA : coordAlpha P.hΩ (rayPt (basePoint (m := m) P.hΩ) x lam0) =
        1 - lam0 * (1 - coordAlpha P.hΩ x) := by
      change (1 - lam0) * coordAlpha P.hΩ (basePoint (m := m) P.hΩ) +
        lam0 * coordAlpha P.hΩ x = 1 - lam0 * (1 - coordAlpha P.hΩ x)
      rw [coordAlpha_basePoint]
      ring
    have h1 : 1 - coordAlpha P.hΩ (rayPt (basePoint (m := m) P.hΩ) x lam0) ≤ lam0 := by
      rw [hA]
      nlinarith [hx.1, hlam0_nn]
    have h2 : 2 * lam0 * P.B_S = P.γ := by
      dsimp only [lam0]
      field_simp [ne_of_gt P.hBS]
    have h3 : 2 * (1 - coordAlpha P.hΩ (rayPt (basePoint (m := m) P.hΩ) x lam0)) * P.B_S ≤
        2 * lam0 * P.B_S := by
      nlinarith [P.hBS]
    linarith
  exact ⟨le_lambdaLevel hK2 I e hm σ x hlam0_mem, (lambdaLevel_mem hK2 I e hm σ (le_refl 0) x).1.2⟩

lemma lambdaPlus_pos {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    0 < lambdaPlus hK2 I e hm σ x := by
  have h := (lambdaPlus_bounds hK2 I e hm σ hx).1
  have hpos : 0 < P.γ / (2 * P.B_S) := div_pos P.hγ (by linarith [P.hBS])
  linarith

lemma mu_bounds {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    1 ≤ mu hK2 I e hm σ x ∧ mu hK2 I e hm σ x ≤ 2 * P.B_S / P.γ := by
  unfold mu
  have hb := lambdaPlus_bounds hK2 I e hm σ hx
  have hpos := lambdaPlus_pos hK2 I e hm σ hx
  have hpos0 : 0 < P.γ / (2 * P.B_S) := div_pos P.hγ (by linarith [P.hBS])
  constructor
  · exact one_le_inv₀ hpos |>.mpr hb.2
  · calc (lambdaPlus hK2 I e hm σ x)⁻¹ ≤ (P.γ / (2 * P.B_S))⁻¹ :=
          inv_anti₀ hpos0 hb.1
      _ = 2 * P.B_S / P.γ := by rw [inv_div]

-- Lemma 3.2(2): Characterization of K_+ and strict interior along rays.
lemma mem_KPlus_iff_mu_eq_one {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    x ∈ KPlus hK2 I e hm σ ↔ mu hK2 I e hm σ x = 1 := by
  have hpos := lambdaPlus_pos hK2 I e hm σ hx
  have hle1 := (lambdaPlus_bounds hK2 I e hm σ hx).2
  constructor
  · intro hxK
    have h1mem : (1 : ℝ) ∈ raySetLevel hK2 I e hm σ 0 x := by
      refine ⟨⟨by linarith, le_refl 1⟩, ?_⟩
      rw [rayPt_one]
      exact hxK.2
    have hge1 : 1 ≤ lambdaPlus hK2 I e hm σ x := le_lambdaLevel hK2 I e hm σ x h1mem
    have heq : lambdaPlus hK2 I e hm σ x = 1 := le_antisymm hle1 hge1
    unfold mu
    rw [heq, inv_one]
  · intro hmu
    unfold mu at hmu
    have heq : lambdaPlus hK2 I e hm σ x = 1 := by
      have := congrArg Inv.inv hmu
      simpa using this
    have hmem := lambdaLevel_mem hK2 I e hm σ (le_refl 0) x
    change lambdaPlus hK2 I e hm σ x ∈ raySetLevel hK2 I e hm σ 0 x at hmem
    have h2 : 0 ≤ FFun hK2 I e hm σ (rayPt (basePoint (m := m) P.hΩ) x (lambdaPlus hK2 I e hm σ x)) := hmem.2
    rw [heq, rayPt_one] at h2
    exact ⟨hx, h2⟩

lemma mu_basePoint {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    mu hK2 I e hm σ (basePoint (m := m) P.hΩ) = 1 :=
  (mem_KPlus_iff_mu_eq_one hK2 I e hm σ (basePoint_mem_polyP P.hΩ σ P.B_S)).mp
    (basePoint_mem_KPlus hK2 I e hm σ)

lemma FFun_pos_of_lt_lambdaPlus {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    (e : Fin P.K) {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_lt : lam < lambdaPlus hK2 I e hm σ x) :
    0 < FFun hK2 I e hm σ (rayPt (basePoint (m := m) P.hΩ) x lam) := by
  have hlpos := lambdaPlus_pos hK2 I e hm σ hx
  have hmem := lambdaLevel_mem hK2 I e hm σ (le_refl 0) x
  change lambdaPlus hK2 I e hm σ x ∈ raySetLevel hK2 I e hm σ 0 x at hmem
  let θ : ℝ := lam / lambdaPlus hK2 I e hm σ x
  have hθ0 : 0 ≤ θ := div_nonneg hlam0 (le_of_lt hlpos)
  have hθ1 : θ < 1 := (div_lt_one hlpos).mpr hlam_lt
  have hpt_eq : rayPt (basePoint (m := m) P.hΩ) x lam =
      (1 - θ) • basePoint (m := m) P.hΩ +
      θ • rayPt (basePoint (m := m) P.hΩ) x (lambdaPlus hK2 I e hm σ x) := by
    ext k
    simp only [rayPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : θ * lambdaPlus hK2 I e hm σ x = lam := div_mul_cancel₀ lam (ne_of_gt hlpos)
    calc (1 - lam) * basePoint (m := m) P.hΩ k + lam * x k
        = (1 - θ * lambdaPlus hK2 I e hm σ x) * basePoint (m := m) P.hΩ k +
          (θ * lambdaPlus hK2 I e hm σ x) * x k := by rw [hmul]
      _ = (1 - θ) * basePoint (m := m) P.hΩ k +
          θ * ((1 - lambdaPlus hK2 I e hm σ x) * basePoint (m := m) P.hΩ k +
               lambdaPlus hK2 I e hm σ x * x k) := by ring
  rw [hpt_eq]
  have hpt_mem : rayPt (basePoint (m := m) P.hΩ) x (lambdaPlus hK2 I e hm σ x) ∈
      polyP P.hΩ σ P.B_S :=
    rayPt_mem_polyP P.hΩ σ P.B_S hx hmem.1.1 hmem.1.2
  have h1mθ : 0 ≤ 1 - θ := by linarith
  have hconc := (FFun_concaveOn hK2 I e hm σ).2
    (basePoint_mem_polyP P.hΩ σ P.B_S) hpt_mem h1mθ hθ0 (by ring)
  simp only [smul_eq_mul] at hconc
  have hF0 : 0 < FFun hK2 I e hm σ (basePoint (m := m) P.hΩ) :=
    lt_trans P.hγ (FFun_basePoint hK2 I e hm σ).2
  have h1 : 0 < (1 - θ) * FFun hK2 I e hm σ (basePoint (m := m) P.hΩ) :=
    mul_pos (by linarith) hF0
  have h2 : 0 ≤ θ * FFun hK2 I e hm σ (rayPt (basePoint (m := m) P.hΩ) x (lambdaPlus hK2 I e hm σ x)) :=
    mul_nonneg hθ0 hmem.2
  linarith

lemma bestEffort_eq_of_FFun_pos {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    (e : Fin P.K) {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S)
    (hpos : 0 < FFun hK2 I e hm σ x) :
    bestEffort I (ruleT I.pub e hm σ x) = e := by
  have hG : 0 < GTrue hK2 I e hm σ x :=
    lt_of_lt_of_le hpos (FFun_sandwich hK2 I e hm σ hinj hsub hx).1
  refine bestEffort_eq_of_strict I (ruleT I.pub e hm σ x) e (fun e' hne => ?_)
  have hmem : e' ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e'⟩
  have hle : GTrue hK2 I e hm σ x ≤
      agentUtil I e (ruleT I.pub e hm σ x) - agentUtil I e' (ruleT I.pub e hm σ x) :=
    Finset.inf'_le _ hmem
  linarith

-- Lemma 3.2(3): Exact convexity of mu on P.
lemma mu_convexOn {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) :
    ConvexOn ℝ (polyP P.hΩ σ P.B_S) (mu hK2 I e hm σ) := by
  refine ⟨polyP_convex P.hΩ σ P.B_S, ?_⟩
  intro x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθsum
  set a := mu hK2 I e hm σ x
  set b := mu hK2 I e hm σ y
  have ha : 1 ≤ a := (mu_bounds hK2 I e hm σ hx).1
  have hb : 1 ≤ b := (mu_bounds hK2 I e hm σ hy).1
  have hden_pos : 0 < θ₁ * a + θ₂ * b := by nlinarith
  have hden_ge1 : 1 ≤ θ₁ * a + θ₂ * b := by nlinarith
  let x' := rayPt (basePoint (m := m) P.hΩ) x (lambdaPlus hK2 I e hm σ x)
  let y' := rayPt (basePoint (m := m) P.hΩ) y (lambdaPlus hK2 I e hm σ y)
  have hx' : x' ∈ KPlus hK2 I e hm σ := by
    have hm' := lambdaLevel_mem hK2 I e hm σ (le_refl 0) x
    exact ⟨rayPt_mem_polyP P.hΩ σ P.B_S hx hm'.1.1 hm'.1.2, hm'.2⟩
  have hy' : y' ∈ KPlus hK2 I e hm σ := by
    have hm' := lambdaLevel_mem hK2 I e hm σ (le_refl 0) y
    exact ⟨rayPt_mem_polyP P.hΩ σ P.B_S hy hm'.1.1 hm'.1.2, hm'.2⟩
  let w₁ : ℝ := (θ₁ * a) / (θ₁ * a + θ₂ * b)
  let w₂ : ℝ := (θ₂ * b) / (θ₁ * a + θ₂ * b)
  have hw₁ : 0 ≤ w₁ := div_nonneg (by nlinarith) (le_of_lt hden_pos)
  have hw₂ : 0 ≤ w₂ := div_nonneg (by nlinarith) (le_of_lt hden_pos)
  have hwsum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [← add_div, div_self (ne_of_gt hden_pos)]
  have hcomb : w₁ • x' + w₂ • y' ∈ KPlus hK2 I e hm σ :=
    KPlus_convex hK2 I e hm σ hx' hy' hw₁ hw₂ hwsum
  let lamC : ℝ := (θ₁ * a + θ₂ * b)⁻¹
  have hlamC_eq : rayPt (basePoint (m := m) P.hΩ) (θ₁ • x + θ₂ • y) lamC = w₁ • x' + w₂ • y' := by
    have hax : a * lambdaPlus hK2 I e hm σ x = 1 :=
      inv_mul_cancel₀ (ne_of_gt (lambdaPlus_pos hK2 I e hm σ hx))
    have hby : b * lambdaPlus hK2 I e hm σ y = 1 :=
      inv_mul_cancel₀ (ne_of_gt (lambdaPlus_pos hK2 I e hm σ hy))
    ext k
    simp only [rayPt, x', y', Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂, lamC]
    have h1 : θ₁ * a / (θ₁ * a + θ₂ * b) * lambdaPlus hK2 I e hm σ x =
        (θ₁ * a + θ₂ * b)⁻¹ * θ₁ := by
      have : θ₁ * a * lambdaPlus hK2 I e hm σ x = θ₁ := by
        calc θ₁ * a * lambdaPlus hK2 I e hm σ x = θ₁ * (a * lambdaPlus hK2 I e hm σ x) := by ring
          _ = θ₁ := by rw [hax, mul_one]
      rw [div_mul_eq_mul_div, this, div_eq_inv_mul]
    have h2 : θ₂ * b / (θ₁ * a + θ₂ * b) * lambdaPlus hK2 I e hm σ y =
        (θ₁ * a + θ₂ * b)⁻¹ * θ₂ := by
      have : θ₂ * b * lambdaPlus hK2 I e hm σ y = θ₂ := by
        calc θ₂ * b * lambdaPlus hK2 I e hm σ y = θ₂ * (b * lambdaPlus hK2 I e hm σ y) := by ring
          _ = θ₂ := by rw [hby, mul_one]
      rw [div_mul_eq_mul_div, this, div_eq_inv_mul]
    have h3 : θ₁ * a / (θ₁ * a + θ₂ * b) * (1 - lambdaPlus hK2 I e hm σ x) +
        θ₂ * b / (θ₁ * a + θ₂ * b) * (1 - lambdaPlus hK2 I e hm σ y) =
        1 - (θ₁ * a + θ₂ * b)⁻¹ := by
      calc θ₁ * a / (θ₁ * a + θ₂ * b) * (1 - lambdaPlus hK2 I e hm σ x) +
            θ₂ * b / (θ₁ * a + θ₂ * b) * (1 - lambdaPlus hK2 I e hm σ y)
          = (θ₁ * a / (θ₁ * a + θ₂ * b) + θ₂ * b / (θ₁ * a + θ₂ * b)) -
            (θ₁ * a / (θ₁ * a + θ₂ * b) * lambdaPlus hK2 I e hm σ x +
             θ₂ * b / (θ₁ * a + θ₂ * b) * lambdaPlus hK2 I e hm σ y) := by ring
        _ = 1 - ((θ₁ * a + θ₂ * b)⁻¹ * θ₁ + (θ₁ * a + θ₂ * b)⁻¹ * θ₂) := by
            rw [← add_div, div_self (ne_of_gt hden_pos), h1, h2]
        _ = 1 - (θ₁ * a + θ₂ * b)⁻¹ * (θ₁ + θ₂) := by ring
        _ = 1 - (θ₁ * a + θ₂ * b)⁻¹ := by rw [hθsum, mul_one]
    calc (1 - (θ₁ * a + θ₂ * b)⁻¹) * basePoint (m := m) P.hΩ k +
          (θ₁ * a + θ₂ * b)⁻¹ * (θ₁ * x k + θ₂ * y k)
        = (θ₁ * a / (θ₁ * a + θ₂ * b) * (1 - lambdaPlus hK2 I e hm σ x) +
           θ₂ * b / (θ₁ * a + θ₂ * b) * (1 - lambdaPlus hK2 I e hm σ y)) *
            basePoint (m := m) P.hΩ k +
          ((θ₁ * a + θ₂ * b)⁻¹ * θ₁) * x k + ((θ₁ * a + θ₂ * b)⁻¹ * θ₂) * y k := by
            rw [h3]; ring
      _ = (θ₁ * a / (θ₁ * a + θ₂ * b) * (1 - lambdaPlus hK2 I e hm σ x) +
           θ₂ * b / (θ₁ * a + θ₂ * b) * (1 - lambdaPlus hK2 I e hm σ y)) *
            basePoint (m := m) P.hΩ k +
          (θ₁ * a / (θ₁ * a + θ₂ * b) * lambdaPlus hK2 I e hm σ x) * x k +
          (θ₂ * b / (θ₁ * a + θ₂ * b) * lambdaPlus hK2 I e hm σ y) * y k := by
            rw [← h1, ← h2]
      _ = _ := by ring
  have hlamC_mem : lamC ∈ raySetLevel hK2 I e hm σ 0 (θ₁ • x + θ₂ • y) := by
    refine ⟨⟨le_of_lt (inv_pos.mpr hden_pos), inv_le_one_of_one_le₀ hden_ge1⟩, ?_⟩
    rw [hlamC_eq]
    exact hcomb.2
  have hle : lamC ≤ lambdaPlus hK2 I e hm σ (θ₁ • x + θ₂ • y) :=
    le_lambdaLevel hK2 I e hm σ (θ₁ • x + θ₂ • y) hlamC_mem
  unfold mu
  simp only [smul_eq_mul]
  calc (lambdaPlus hK2 I e hm σ (θ₁ • x + θ₂ • y))⁻¹ ≤ lamC⁻¹ :=
        inv_anti₀ (inv_pos.mpr hden_pos) hle
    _ = θ₁ * a + θ₂ * b := inv_inv _

-- Lemma 3.2(4): Binary search approximate value oracle muHatProg.
noncomputable def binarySearchRay {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (x : Fin (1 + m * P.N_Ω) → ℝ) : ℕ → ℝ → ℝ → QueryProg (ProperScore P.N_Ω P.B_S) ℝ
  | 0, L, _ => .pure L⁻¹
  | s + 1, L, R =>
      let mid := (L + R) / 2
      .ask (ruleT pub e hm σ (rayPt (basePoint (m := m) P.hΩ) x mid)) (fun ans =>
        if ans then binarySearchRay pub e hm σ x s mid R
        else binarySearchRay pub e hm σ x s L mid)

noncomputable def muHatProg {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (M_bs : ℕ) (x : Fin (1 + m * P.N_Ω) → ℝ) : QueryProg (ProperScore P.N_Ω P.B_S) ℝ :=
  .ask (ruleT pub e hm σ x) (fun ans =>
    if ans then .pure 1
    else binarySearchRay pub e hm σ x M_bs (P.γ / (2 * P.B_S)) 1)

lemma binarySearchRay_depth {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (x : Fin (1 + m * P.N_Ω) → ℝ) :
    ∀ (s : ℕ) (L R : ℝ), (binarySearchRay pub e hm σ x s L R).depth = s := by
  intro s
  induction s with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro L R
      simp only [binarySearchRay, QueryProg.depth, Bool.false_eq_true, ↓reduceIte, ih, max_self]
      omega

lemma muHatProg_depth {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (M_bs : ℕ) (x : Fin (1 + m * P.N_Ω) → ℝ) :
    (muHatProg pub e hm σ M_bs x).depth ≤ 1 + M_bs := by
  simp [muHatProg, QueryProg.depth, binarySearchRay_depth]

-- Helper: relation between lambda_-(x) = lambdaLevel (-eta) and lambda_+(x).
lemma lambdaMinus_le_mul_lambdaPlus {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    (e : Fin P.K) {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S)
    {η : ℝ} (hη : 0 ≤ η) :
    lambdaLevel hK2 I e hm σ (-η) x ≤ (1 + η / P.γ) * lambdaPlus hK2 I e hm σ x := by
  set lm := lambdaLevel hK2 I e hm σ (-η) x
  have hlm_mem : lm ∈ raySetLevel hK2 I e hm σ (-η) x :=
    lambdaLevel_mem hK2 I e hm σ (by linarith) x
  have hden : 0 < P.γ + η := by linarith [P.hγ]
  let c : ℝ := P.γ / (P.γ + η)
  have hc0 : 0 ≤ c := div_nonneg (le_of_lt P.hγ) (le_of_lt hden)
  have hc1 : c ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hpt : rayPt (basePoint (m := m) P.hΩ) x (c * lm) =
      (1 - c) • basePoint (m := m) P.hΩ + c • rayPt (basePoint (m := m) P.hΩ) x lm := by
    ext k
    simp only [rayPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hclm_mem : c * lm ∈ raySetLevel hK2 I e hm σ 0 x := by
    refine ⟨⟨mul_nonneg hc0 hlm_mem.1.1, by nlinarith [hlm_mem.1.1, hlm_mem.1.2]⟩, ?_⟩
    rw [hpt]
    have h1mc : 0 ≤ 1 - c := by linarith
    have hconc := (FFun_concaveOn hK2 I e hm σ).2
      (basePoint_mem_polyP P.hΩ σ P.B_S)
      (rayPt_mem_polyP P.hΩ σ P.B_S hx hlm_mem.1.1 hlm_mem.1.2)
      h1mc hc0 (by ring)
    simp only [smul_eq_mul] at hconc
    have hF0 : P.γ < FFun hK2 I e hm σ (basePoint (m := m) P.hΩ) :=
      (FFun_basePoint hK2 I e hm σ).2
    have h1 : (1 - c) * P.γ ≤ (1 - c) * FFun hK2 I e hm σ (basePoint (m := m) P.hΩ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hF0) (by linarith)
    have h2 : c * (-η) ≤ c * FFun hK2 I e hm σ (rayPt (basePoint (m := m) P.hΩ) x lm) :=
      mul_le_mul_of_nonneg_left hlm_mem.2 hc0
    have h3 : (1 - c) * P.γ + c * (-η) = 0 := by
      dsimp only [c]
      field_simp [ne_of_gt hden]
      ring
    linarith
  have hle : c * lm ≤ lambdaPlus hK2 I e hm σ x := le_lambdaLevel hK2 I e hm σ x hclm_mem
  have hinv : (1 + η / P.γ) * c = 1 := by
    dsimp only [c]
    field_simp [ne_of_gt P.hγ, ne_of_gt hden]
  have hγpos := P.hγ
  calc lm = (1 + η / P.γ) * (c * lm) := by rw [← mul_assoc, hinv, one_mul]
    _ ≤ (1 + η / P.γ) * lambdaPlus hK2 I e hm σ x :=
      mul_le_mul_of_nonneg_left hle (by positivity)

-- Oracle implications for O(S) = decide (bestEffort I S = e).
lemma oracle_true_imp_FFun_ge {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    (e : Fin P.K) {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    {η : ℝ} (hη : etaTrue I e σ ≤ η)
    {y : Fin (1 + m * P.N_Ω) → ℝ} (hy : y ∈ polyP P.hΩ σ P.B_S)
    (htrue : bestEffort I (ruleT I.pub e hm σ y) = e) :
    -η ≤ FFun hK2 I e hm σ y := by
  have hmem : e ∈ bestEffortSet I (ruleT I.pub e hm σ y) := by
    have h0 := bestEffort_mem_bestEffortSet I (ruleT I.pub e hm σ y)
    rwa [htrue] at h0
  rw [mem_bestEffortSet_iff] at hmem
  have hG : 0 ≤ GTrue hK2 I e hm σ y := by
    unfold GTrue
    refine Finset.le_inf' _ _ (fun e' _ => ?_)
    linarith [hmem e']
  have hsand := (FFun_sandwich hK2 I e hm σ hinj hsub hy).2
  linarith

lemma oracle_false_imp_FFun_le {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    (e : Fin P.K) {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    {y : Fin (1 + m * P.N_Ω) → ℝ} (hy : y ∈ polyP P.hΩ σ P.B_S)
    (hfalse : bestEffort I (ruleT I.pub e hm σ y) ≠ e) :
    FFun hK2 I e hm σ y ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  exact hfalse (bestEffort_eq_of_FFun_pos hK2 I e hm σ hinj hsub hy hpos)

lemma binarySearchRay_eval_bounds {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    (e : Fin P.K) {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    {η : ℝ} (hη : etaTrue I e σ ≤ η)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    ∀ (s : ℕ) (L R : ℝ),
      P.γ / (2 * P.B_S) ≤ L →
      L ≤ lambdaLevel hK2 I e hm σ (-η) x →
      lambdaPlus hK2 I e hm σ x ≤ R →
      L ≤ R →
      R ≤ 1 →
      ∃ Lf : ℝ,
        (binarySearchRay I.pub e hm σ x s L R).eval (fun S => decide (bestEffort I S = e)) = Lf⁻¹ ∧
        P.γ / (2 * P.B_S) ≤ Lf ∧
        Lf ≤ lambdaLevel hK2 I e hm σ (-η) x ∧
        lambdaPlus hK2 I e hm σ x - (R - L) * (2 : ℝ)⁻¹ ^ s ≤ Lf := by
  intro s
  induction s with
  | zero =>
      intro L R hL0 hLm hRp _ _
      refine ⟨L, rfl, hL0, hLm, ?_⟩
      simp only [pow_zero, mul_one]
      linarith
  | succ k ih =>
      intro L R hL0 hLm hRp hLR hR1
      set mid := (L + R) / 2
      have hmid0 : 0 ≤ mid := by
        have hpos : 0 < P.γ / (2 * P.B_S) := div_pos P.hγ (by linarith [P.hBS])
        dsimp only [mid]; linarith
      have hmid1 : mid ≤ 1 := by dsimp only [mid]; linarith
      have hmid_poly : rayPt (basePoint (m := m) P.hΩ) x mid ∈ polyP P.hΩ σ P.B_S :=
        rayPt_mem_polyP P.hΩ σ P.B_S hx hmid0 hmid1
      have hmid_step : (binarySearchRay I.pub e hm σ x (k + 1) L R).eval
            (fun S => decide (bestEffort I S = e)) =
          if decide (bestEffort I (ruleT I.pub e hm σ (rayPt (basePoint (m := m) P.hΩ) x mid)) = e) then
            (binarySearchRay I.pub e hm σ x k mid R).eval (fun S => decide (bestEffort I S = e))
          else
            (binarySearchRay I.pub e hm σ x k L mid).eval (fun S => decide (bestEffort I S = e)) := by
        simp only [binarySearchRay, QueryProg.eval]
        split_ifs <;> rfl
      rw [hmid_step]
      by_cases hdec : bestEffort I (ruleT I.pub e hm σ (rayPt (basePoint (m := m) P.hΩ) x mid)) = e
      · simp only [hdec, decide_true, ↓reduceIte]
        have hFge := oracle_true_imp_FFun_ge hK2 I e hm σ hinj hsub hη hmid_poly hdec
        have hmid_le_lm : mid ≤ lambdaLevel hK2 I e hm σ (-η) x :=
          le_lambdaLevel hK2 I e hm σ x ⟨⟨hmid0, hmid1⟩, hFge⟩
        rcases ih mid R (by dsimp only [mid]; linarith) hmid_le_lm hRp (by dsimp only [mid]; linarith) hR1 with
          ⟨Lf, hev, h1, h2, h3⟩
        refine ⟨Lf, hev, h1, h2, ?_⟩
        have hhalf : (R - mid) * (2 : ℝ)⁻¹ ^ k = (R - L) * (2 : ℝ)⁻¹ ^ (k + 1) := by
          dsimp only [mid]
          rw [pow_succ']
          ring
        linarith
      · simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hFle := oracle_false_imp_FFun_le hK2 I e hm σ hinj hsub hmid_poly hdec
        have hlp_le_mid : lambdaPlus hK2 I e hm σ x ≤ mid := by
          by_contra hlt
          push_neg at hlt
          have hFpos := FFun_pos_of_lt_lambdaPlus hK2 I e hm σ hx hmid0 hlt
          linarith
        rcases ih L mid hL0 hLm hlp_le_mid (by dsimp only [mid]; linarith) hmid1 with
          ⟨Lf, hev, h1, h2, h3⟩
        refine ⟨Lf, hev, h1, h2, ?_⟩
        have hhalf : (mid - L) * (2 : ℝ)⁻¹ ^ k = (R - L) * (2 : ℝ)⁻¹ ^ (k + 1) := by
          dsimp only [mid]
          rw [pow_succ']
          ring
        linarith

lemma muHatProg_accuracy {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    (e : Fin P.K) {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    {η : ℝ} (hη : etaTrue I e σ ≤ η) (M_bs : ℕ)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    |(muHatProg I.pub e hm σ M_bs x).eval (fun S => decide (bestEffort I S = e)) -
      mu hK2 I e hm σ x| ≤
      2 * P.B_S * η / P.γ ^ 2 + 4 * P.B_S ^ 2 / P.γ ^ 2 * (2 : ℝ)⁻¹ ^ M_bs := by
  have hγpos := P.hγ
  have hBSpos := P.hBS
  have hη_nn : 0 ≤ η := le_trans (etaTrue_nonneg I e σ) hη
  have hγ_lt : P.γ < P.B_S := gamma_lt_BS_of_two_le hK2 I
  have hlp_b := lambdaPlus_bounds hK2 I e hm σ hx
  have hlp_pos := lambdaPlus_pos hK2 I e hm σ hx
  have hmu_b := mu_bounds hK2 I e hm σ hx
  have hlm_rel := lambdaMinus_le_mul_lambdaPlus hK2 I e hm σ hx hη_nn
  have hstep : (muHatProg I.pub e hm σ M_bs x).eval (fun S => decide (bestEffort I S = e)) =
      if decide (bestEffort I (ruleT I.pub e hm σ x) = e) then 1
      else (binarySearchRay I.pub e hm σ x M_bs (P.γ / (2 * P.B_S)) 1).eval
        (fun S => decide (bestEffort I S = e)) := by
    simp only [muHatProg, QueryProg.eval]
    split_ifs <;> rfl
  rw [hstep]
  by_cases hdec : bestEffort I (ruleT I.pub e hm σ x) = e
  · simp only [hdec, decide_true, ↓reduceIte]
    have hFge := oracle_true_imp_FFun_ge hK2 I e hm σ hinj hsub hη hx hdec
    have h1mem : (1 : ℝ) ∈ raySetLevel hK2 I e hm σ (-η) x := by
      refine ⟨⟨by linarith, le_refl 1⟩, ?_⟩
      rw [rayPt_one]
      exact hFge
    have h1le : 1 ≤ lambdaLevel hK2 I e hm σ (-η) x := le_lambdaLevel hK2 I e hm σ x h1mem
    have hmu_le : mu hK2 I e hm σ x ≤ 1 + η / P.γ := by
      unfold mu
      have h1 : 1 ≤ (1 + η / P.γ) * lambdaPlus hK2 I e hm σ x := le_trans h1le hlm_rel
      calc (lambdaPlus hK2 I e hm σ x)⁻¹
          = (lambdaPlus hK2 I e hm σ x)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (lambdaPlus hK2 I e hm σ x)⁻¹ * ((1 + η / P.γ) * lambdaPlus hK2 I e hm σ x) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hlp_pos))
        _ = 1 + η / P.γ := by
            field_simp [ne_of_gt hlp_pos]
    rw [abs_of_nonpos (by linarith [hmu_b.1])]
    have hterm1 : η / P.γ ≤ 2 * P.B_S * η / P.γ ^ 2 := by
      have hfac : 1 ≤ 2 * P.B_S / P.γ := by
        rw [one_le_div P.hγ]; linarith
      calc η / P.γ = (η / P.γ) * 1 := (mul_one _).symm
        _ ≤ (η / P.γ) * (2 * P.B_S / P.γ) := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = 2 * P.B_S * η / P.γ ^ 2 := by ring
    have hterm2 : 0 ≤ 4 * P.B_S ^ 2 / P.γ ^ 2 * (2 : ℝ)⁻¹ ^ M_bs := by positivity
    linarith
  · simp only [hdec, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hL0_le_lm : P.γ / (2 * P.B_S) ≤ lambdaLevel hK2 I e hm σ (-η) x := by
      have hsub_set : raySetLevel hK2 I e hm σ 0 x ⊆ raySetLevel hK2 I e hm σ (-η) x :=
        fun t ht => ⟨ht.1, by linarith [ht.2]⟩
      have hlp_le_lm : lambdaPlus hK2 I e hm σ x ≤ lambdaLevel hK2 I e hm σ (-η) x :=
        le_lambdaLevel hK2 I e hm σ x (hsub_set (lambdaLevel_mem hK2 I e hm σ (le_refl 0) x))
      linarith [hlp_b.1]
    have hL0_le1 : P.γ / (2 * P.B_S) ≤ 1 := by
      rw [div_le_one (by linarith [P.hBS])]; linarith [P.hBS]
    rcases binarySearchRay_eval_bounds hK2 I e hm σ hinj hsub hη hx M_bs
        (P.γ / (2 * P.B_S)) 1 (le_refl _) hL0_le_lm hlp_b.2 hL0_le1 (le_refl 1) with
      ⟨Lf, hev, hLf_lb, hLf_lm, hLf_gap⟩
    rw [hev]
    have hLf_pos : 0 < Lf := lt_of_lt_of_le (div_pos P.hγ (by linarith [P.hBS])) hLf_lb
    have h1_sub_le : 1 - P.γ / (2 * P.B_S) ≤ 1 := by
      have : 0 < P.γ / (2 * P.B_S) := div_pos P.hγ (by linarith [P.hBS])
      linarith
    have hgap2 : lambdaPlus hK2 I e hm σ x - (2 : ℝ)⁻¹ ^ M_bs ≤ Lf := by
      have hpow : 0 ≤ (2 : ℝ)⁻¹ ^ M_bs := by positivity
      have hmul : (1 - P.γ / (2 * P.B_S)) * (2 : ℝ)⁻¹ ^ M_bs ≤ 1 * (2 : ℝ)⁻¹ ^ M_bs :=
        mul_le_mul_of_nonneg_right h1_sub_le hpow
      linarith
    rw [abs_le]
    constructor
    · -- Lower bound: -(...) <= Lf⁻¹ - mu(x), i.e., mu(x) - Lf⁻¹ <= 2 B_S eta / gamma^2
      have hLf_le : Lf ≤ (1 + η / P.γ) * lambdaPlus hK2 I e hm σ x := le_trans hLf_lm hlm_rel
      have hden_pos : 0 < 1 + η / P.γ := by positivity
      have hinv_ge : (1 + η / P.γ)⁻¹ * mu hK2 I e hm σ x ≤ Lf⁻¹ := by
        unfold mu
        rw [← mul_inv]
        exact inv_anti₀ hLf_pos (by linarith [hLf_le])
      have hdiff_le : mu hK2 I e hm σ x - Lf⁻¹ ≤ 2 * P.B_S * η / P.γ ^ 2 := by
        have h1 : mu hK2 I e hm σ x - (1 + η / P.γ)⁻¹ * mu hK2 I e hm σ x =
            (η / P.γ) / (1 + η / P.γ) * mu hK2 I e hm σ x := by
          field_simp [ne_of_gt hden_pos]
          ring
        have h2 : (η / P.γ) / (1 + η / P.γ) ≤ η / P.γ := by
          rw [div_le_iff₀ hden_pos]
          have : 0 ≤ (η / P.γ) * (η / P.γ) := by positivity
          linarith
        have h3 : (η / P.γ) / (1 + η / P.γ) * mu hK2 I e hm σ x ≤
            (η / P.γ) * (2 * P.B_S / P.γ) :=
          mul_le_mul h2 hmu_b.2 (by linarith [hmu_b.1]) (by positivity)
        have h4 : (η / P.γ) * (2 * P.B_S / P.γ) = 2 * P.B_S * η / P.γ ^ 2 := by ring
        linarith
      have hterm2 : 0 ≤ 4 * P.B_S ^ 2 / P.γ ^ 2 * (2 : ℝ)⁻¹ ^ M_bs := by positivity
      linarith
    · -- Upper bound: Lf⁻¹ - mu(x) <= 4 B_S^2 / gamma^2 * 2^(-M_bs)
      have hdiff : Lf⁻¹ - mu hK2 I e hm σ x =
          (lambdaPlus hK2 I e hm σ x - Lf) / (Lf * lambdaPlus hK2 I e hm σ x) := by
        unfold mu
        field_simp [ne_of_gt hLf_pos, ne_of_gt hlp_pos]
      have hprod_ge : (P.γ / (2 * P.B_S)) ^ 2 ≤ Lf * lambdaPlus hK2 I e hm σ x := by
        rw [sq]
        exact mul_le_mul hLf_lb hlp_b.1 (le_of_lt (div_pos P.hγ (by linarith [P.hBS]))) (le_of_lt hLf_pos)
      have hprod_pos : 0 < Lf * lambdaPlus hK2 I e hm σ x := mul_pos hLf_pos hlp_pos
      have hnum_le : lambdaPlus hK2 I e hm σ x - Lf ≤ (2 : ℝ)⁻¹ ^ M_bs := by linarith
      have hbound : Lf⁻¹ - mu hK2 I e hm σ x ≤ 4 * P.B_S ^ 2 / P.γ ^ 2 * (2 : ℝ)⁻¹ ^ M_bs := by
        rw [hdiff]
        calc (lambdaPlus hK2 I e hm σ x - Lf) / (Lf * lambdaPlus hK2 I e hm σ x)
            ≤ (2 : ℝ)⁻¹ ^ M_bs / (Lf * lambdaPlus hK2 I e hm σ x) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hprod_pos)
          _ ≤ (2 : ℝ)⁻¹ ^ M_bs / (P.γ / (2 * P.B_S)) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
          _ = 4 * P.B_S ^ 2 / P.γ ^ 2 * (2 : ℝ)⁻¹ ^ M_bs := by
              field_simp [ne_of_gt P.hγ, ne_of_gt P.hBS]
              ring
      have hterm1 : 0 ≤ 2 * P.B_S * η / P.γ ^ 2 := by positivity
      linarith

end Stage2_Gauge

section Stage3_ConvexOpt
open scoped BigOperators

-- Elementary Cauchy-Schwarz on Finset without extra imports.
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have hsq : ∀ j, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

-- Euclidean l2 norm and closed balls on Fin d -> R.
def l2Sq {d : ℕ} (z : Fin d → ℝ) : ℝ := ∑ i : Fin d, (z i) ^ 2

noncomputable def l2Norm {d : ℕ} (z : Fin d → ℝ) : ℝ := Real.sqrt (l2Sq z)

def ball2 (d : ℕ) (center : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  { z | l2Norm (z - center) ≤ r }

lemma l2Sq_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ l2Sq z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma l2Norm_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ l2Norm z := Real.sqrt_nonneg _

lemma sq_l2Norm {d : ℕ} (z : Fin d → ℝ) : (l2Norm z) ^ 2 = l2Sq z :=
  Real.sq_sqrt (l2Sq_nonneg z)

lemma l2Norm_zero {d : ℕ} : l2Norm (0 : Fin d → ℝ) = 0 := by
  simp [l2Norm, l2Sq]

lemma l2Norm_smul {d : ℕ} (c : ℝ) (z : Fin d → ℝ) : l2Norm (c • z) = |c| * l2Norm z := by
  unfold l2Norm l2Sq
  have h : ∑ i : Fin d, (c * z i) ^ 2 = c ^ 2 * ∑ i : Fin d, (z i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma l2Norm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : l2Norm (u - v) = l2Norm (v - u) := by
  unfold l2Norm l2Sq
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.sub_apply]
  ring

lemma l2Norm_eq_zero_iff {d : ℕ} (z : Fin d → ℝ) : l2Norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsq : l2Sq z = 0 := by rw [← sq_l2Norm, h, zero_pow two_ne_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).mp hsq
    funext i
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  · rintro rfl
    exact l2Norm_zero

lemma abs_coord_le_l2Norm {d : ℕ} (z : Fin d → ℝ) (i : Fin d) : |z i| ≤ l2Norm z := by
  unfold l2Norm l2Sq
  have hle : (z i) ^ 2 ≤ ∑ j : Fin d, (z j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  calc |z i| = Real.sqrt ((z i) ^ 2) := (Real.sqrt_sq_eq_abs (z i)).symm
    _ ≤ Real.sqrt (∑ j : Fin d, (z j) ^ 2) := Real.sqrt_le_sqrt hle

lemma sum_le_sqrt_mul_l2Norm {d : ℕ} (z : Fin d → ℝ) :
    ∑ i : Fin d, z i ≤ Real.sqrt (d : ℝ) * l2Norm z := by
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin d)) z
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  calc ∑ i : Fin d, z i ≤ |∑ i : Fin d, z i| := le_abs_self _
    _ = Real.sqrt ((∑ i : Fin d, z i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((d : ℝ) * l2Sq z) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (d : ℝ) * l2Norm z := Real.sqrt_mul (Nat.cast_nonneg d) _

lemma l2Norm_le_of_coord_bound {d : ℕ} (z : Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |z i| ≤ B) :
    l2Norm z ≤ Real.sqrt (d : ℝ) * B := by
  unfold l2Norm l2Sq
  have hsum : ∑ i : Fin d, (z i) ^ 2 ≤ (d : ℝ) * B ^ 2 := by
    calc ∑ i : Fin d, (z i) ^ 2
        ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum (fun i _ => by
          rw [← sq_abs (z i)]
          exact sq_le_sq' (by linarith [abs_nonneg (z i), h i]) (h i))
      _ = (d : ℝ) * B ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, (z i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (d : ℝ) * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt (d : ℝ) * B := by rw [Real.sqrt_sq hB]

-- Two elementary matrix determinant identities for Lemma 4.1.
lemma det_updateCol_one {d : ℕ} (j₀ : Fin d) (v : Fin d → ℝ) :
    (Matrix.updateCol (1 : Matrix (Fin d) (Fin d) ℝ) j₀ v).det = v j₀ := by
  classical
  rw [Matrix.det_apply]
  have hzero : ∀ σ : Equiv.Perm (Fin d), σ ≠ 1 →
      Equiv.Perm.sign σ • ∏ j : Fin d,
        Matrix.updateCol (1 : Matrix (Fin d) (Fin d) ℝ) j₀ v (σ j) j = 0 := by
    intro σ hne
    have hex : ∃ j : Fin d, j ≠ j₀ ∧ σ j ≠ j := by
      by_contra hall
      push_neg at hall
      apply hne
      apply Equiv.ext
      intro x
      by_cases hx : x = j₀
      · rw [hx]
        by_contra hσ
        have hfix : σ (σ j₀) = σ j₀ := hall (σ j₀) hσ
        exact hσ (σ.injective hfix)
      · exact hall x hx
    rcases hex with ⟨j, hjne, hσj⟩
    have hfac : Matrix.updateCol (1 : Matrix (Fin d) (Fin d) ℝ) j₀ v (σ j) j = 0 := by
      rw [Matrix.updateCol_ne hjne]
      simp [hσj]
    have hprod : ∏ i : Fin d, Matrix.updateCol (1 : Matrix (Fin d) (Fin d) ℝ) j₀ v (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hfac
    rw [hprod, smul_zero]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d)) (fun σ _ hne => hzero σ hne)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
  rw [Finset.prod_eq_single j₀]
  · simp [Matrix.updateCol_self]
  · intro j _ hjne
    rw [Matrix.updateCol_ne hjne]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma det_one_sub_rankOne {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.of fun i j : Fin d => (if i = j then (1 : ℝ) else 0) - v i).det =
      1 - ∑ i : Fin d, v i := by
  let F : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - v i
  let rOne : Matrix Unit (Fin d) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let rNeg : Matrix Unit (Fin d) ℝ := Matrix.of fun _ _ => (-1 : ℝ)
  let cV : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ => v i
  let cNegV : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ => -v i
  let A : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ := Matrix.fromBlocks 1 rNeg 0 1
  let B : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ := Matrix.fromBlocks 1 rOne cV 1
  let C : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ := Matrix.fromBlocks 1 0 cNegV 1
  have hA : A.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hC : C.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hAB : A * B = Matrix.fromBlocks (Matrix.of fun _ _ => 1 - ∑ i : Fin d, v i) 0 cV 1 := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext _ _
      simp [Matrix.mul_apply, rNeg, cV, sub_eq_add_neg]
    · ext _ j
      simp [rNeg, rOne]
    · ext i _
      simp [cV]
    · ext i j
      simp
  have hCB : C * B = Matrix.fromBlocks 1 rOne 0 F := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext _ _; simp
    · ext _ j; simp
    · ext i _
      simp [cNegV, cV]
    · ext i j
      simp [Matrix.mul_apply, cNegV, rOne, F, Matrix.one_apply, sub_eq_add_neg, add_comm]
  have h1 : (A * B).det = 1 - ∑ i : Fin d, v i := by
    rw [hAB, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_unique]
    rfl
  have h2 : (C * B).det = F.det := by
    rw [hCB, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  calc F.det = (C * B).det := h2.symm
    _ = C.det * B.det := Matrix.det_mul C B
    _ = A.det * B.det := by rw [hC, hA]
    _ = (A * B).det := (Matrix.det_mul A B).symm
    _ = 1 - ∑ i : Fin d, v i := h1

-- Lemma 4.1: Elementary Max-Volume Simplex Rounding.
lemma exists_simplex_rounding {D : ℕ} {Q : Set (Fin D → ℝ)}
    (hQne : Q.Nonempty) (hQcomp : IsCompact Q) (hQconv : Convex ℝ Q) :
    ∃ (d : ℕ) (_hd : d ≤ D),
      (d = 0 ∧ ∃ x0 ∈ Q, ∀ x ∈ Q, x = x0) ∨
      (0 < d ∧ ∃ (fwd : (Fin d → ℝ) → (Fin D → ℝ)) (Qtilde : Set (Fin d → ℝ)),
        (∀ z₁ z₂ (a b : ℝ), a + b = 1 → fwd (a • z₁ + b • z₂) = a • fwd z₁ + b • fwd z₂) ∧
        Function.Injective fwd ∧
        Continuous fwd ∧
        Qtilde = fwd ⁻¹' Q ∧
        fwd '' Qtilde = Q ∧
        IsCompact Qtilde ∧
        Convex ℝ Qtilde ∧
        ball2 d 0 1 ⊆ Qtilde ∧
        Qtilde ⊆ ball2 d 0 ((d : ℝ) * (d + 2))) := by
  classical
  rcases hQne with ⟨q0, hq0⟩
  let Sdiff : Set (Fin D → ℝ) := (fun x => x - q0) '' Q
  let W : Submodule ℝ (Fin D → ℝ) := Submodule.span ℝ Sdiff
  let d : ℕ := Module.finrank ℝ W
  have hd_le : d ≤ D := by
    have h1 : Module.finrank ℝ W ≤ Module.finrank ℝ (Fin D → ℝ) := Submodule.finrank_le W
    simpa [Module.finrank_fin_fun] using h1
  refine ⟨d, hd_le, ?_⟩
  by_cases hd0 : d = 0
  · left
    refine ⟨hd0, q0, hq0, fun x hx => ?_⟩
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hd0
    have hmem : x - q0 ∈ W := Submodule.subset_span ⟨x, hx, rfl⟩
    rw [hWbot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  · right
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    refine ⟨hd_pos, ?_⟩
    have hfr : Module.finrank ℝ W = Module.finrank ℝ (Fin d → ℝ) := by
      simp [d]
    let eW : W ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq W (Fin d → ℝ) hfr
    let L : (Fin d → ℝ) →ₗ[ℝ] (Fin D → ℝ) := W.subtype.comp eW.symm.toLinearMap
    have hLinj : Function.Injective L := Subtype.val_injective.comp eW.symm.injective
    rcases L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hLinj) with ⟨R, hRL⟩
    have hR_app : ∀ z, R (L z) = z := fun z => by
      have := LinearMap.congr_fun hRL z
      simpa using this
    let fwd0 : (Fin d → ℝ) → (Fin D → ℝ) := fun z => q0 + L z
    have hfwd0_inj : Function.Injective fwd0 := fun z₁ z₂ h => hLinj (add_left_cancel h)
    let Q' : Set (Fin d → ℝ) := fwd0 ⁻¹' Q
    have hQ'_eq_img : Q' = (fun x => R (x - q0)) '' Q := by
      ext z
      constructor
      · intro hz
        refine ⟨fwd0 z, hz, ?_⟩
        simp [fwd0, hR_app]
      · rintro ⟨x, hx, rfl⟩
        have hmemW : x - q0 ∈ W := Submodule.subset_span ⟨x, hx, rfl⟩
        have hLx : L (eW ⟨x - q0, hmemW⟩) = x - q0 := by
          simp [L]
        have hRx : R (x - q0) = eW ⟨x - q0, hmemW⟩ :=
          calc R (x - q0) = R (L (eW ⟨x - q0, hmemW⟩)) := congrArg R hLx.symm
            _ = eW ⟨x - q0, hmemW⟩ := hR_app _
        show q0 + L (R (x - q0)) ∈ Q
        rw [hRx, hLx, add_sub_cancel]
        exact hx
    have hQ'_compact : IsCompact Q' := by
      rw [hQ'_eq_img]
      have hcont : Continuous (fun x : Fin D → ℝ => R (x - q0)) :=
        (R.continuous_of_finiteDimensional).comp (continuous_id.sub continuous_const)
      exact hQcomp.image hcont
    have hQ'_convex : Convex ℝ Q' := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      show q0 + L (a • z₁ + b • z₂) ∈ Q
      have heq : q0 + L (a • z₁ + b • z₂) = a • (q0 + L z₁) + b • (q0 + L z₂) := by
        rw [map_add, map_smul, map_smul]
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hq : q0 k = (a + b) * q0 k := by rw [hab, one_mul]
        linarith
      rw [heq]
      exact hQconv hz₁ hz₂ ha hb hab
    have h0_mem : (0 : Fin d → ℝ) ∈ Q' := by
      show q0 + L 0 ∈ Q
      simp [hq0]
    have hspan_Q' : Submodule.span ℝ Q' = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hw : (eW.symm z).1 ∈ W := (eW.symm z).2
      have hmap : Submodule.map R W ≤ Submodule.span ℝ Q' := by
        rw [Submodule.map_span_le]
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.subset_span (by rw [hQ'_eq_img]; exact ⟨x, hx, rfl⟩)
      have hRz : R (eW.symm z).1 = z := by
        change R (L z) = z
        exact hR_app z
      rw [← hRz]
      exact hmap ⟨(eW.symm z).1, hw, rfl⟩
    -- Construct a non-degenerate simplex in Q' via a basis drawn from Q'.
    rcases exists_linearIndependent ℝ Q' with ⟨bset, hbsub, hbspan, hblind⟩
    rw [hspan_Q'] at hbspan
    let bBasis : Module.Basis bset ℝ (Fin d → ℝ) := Module.Basis.mk hblind (by
      rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hbspan])
    haveI : Finite bset := Module.Finite.finite_basis bBasis
    haveI : Fintype bset := Fintype.ofFinite bset
    have hcard : Fintype.card bset = d := by
      have h1 := Module.finrank_eq_card_basis bBasis
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let bEquiv : Fin d ≃ bset := (Fintype.equivFinOfCardEq hcard).symm
    let pInit : Fin (d + 1) → (Fin d → ℝ) :=
      Fin.cases (0 : Fin d → ℝ) (fun j => (bEquiv j).1)
    have hpInit_mem : pInit ∈ Set.pi Set.univ (fun _ => Q') := by
      intro k _
      refine Fin.cases ?_ ?_ k
      · exact h0_mem
      · intro j
        exact hbsub (bEquiv j).2
    let matOf : (Fin (d + 1) → (Fin d → ℝ)) → Matrix (Fin d) (Fin d) ℝ :=
      fun p i j => p j.succ i - p 0 i
    have hdet_init : (matOf pInit).det ≠ 0 := by
      let bFin : Module.Basis (Fin d) ℝ (Fin d → ℝ) := bBasis.reindex bEquiv.symm
      have hmat : matOf pInit = (Pi.basisFun ℝ (Fin d)).toMatrix bFin := by
        ext i j
        simp [matOf, pInit, bFin, bBasis, Module.Basis.toMatrix_apply]
      rw [hmat]
      have hmul := (Pi.basisFun ℝ (Fin d)).toMatrix_mul_toMatrix_flip bFin
      intro hzero
      have hdet := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one, hzero, zero_mul] at hdet
      exact zero_ne_one hdet
    -- Maximize |det(matOf p)| over compact (Q')^(d+1).
    let Sprod : Set (Fin (d + 1) → (Fin d → ℝ)) := Set.pi Set.univ (fun _ => Q')
    have hSprod_compact : IsCompact Sprod := isCompact_univ_pi (fun _ => hQ'_compact)
    have hdet_cont : Continuous (fun p : Fin (d + 1) → (Fin d → ℝ) => |(matOf p).det|) := by
      have hmat_cont : Continuous matOf :=
        continuous_pi (fun i => continuous_pi (fun j =>
          ((continuous_apply i).comp (continuous_apply j.succ)).sub
            ((continuous_apply i).comp (continuous_apply 0))))
      have hdet_eq : (fun p : Fin (d + 1) → (Fin d → ℝ) => (matOf p).det) =
          fun p => ∑ σ : Equiv.Perm (Fin d),
            Equiv.Perm.sign σ • ∏ j : Fin d, matOf p (σ j) j := by
        funext p; exact Matrix.det_apply (matOf p)
      have hdet_cont' : Continuous (fun p : Fin (d + 1) → (Fin d → ℝ) => (matOf p).det) := by
        rw [hdet_eq]
        exact continuous_finset_sum _ (fun σ _ =>
          continuous_const.smul (continuous_finset_prod _ (fun j _ =>
            ((continuous_apply j).comp ((continuous_apply (σ j)).comp hmat_cont)))))
      exact continuous_abs.comp hdet_cont'
    rcases hSprod_compact.exists_isMaxOn ⟨pInit, hpInit_mem⟩ hdet_cont.continuousOn with
      ⟨pStar, hpStar_mem, hpStar_max⟩
    let T : Matrix (Fin d) (Fin d) ℝ := matOf pStar
    have hTdet_pos : 0 < |T.det| := by
      have h1 : |(matOf pInit).det| ≤ |T.det| := hpStar_max hpInit_mem
      exact lt_of_lt_of_le (abs_pos.mpr hdet_init) h1
    have hTdet_ne : T.det ≠ 0 := abs_pos.mp hTdet_pos
    have hTunit : IsUnit T.det := isUnit_iff_ne_zero.mpr hTdet_ne
    have hTmul : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTunit
    have hTmul' : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTunit
    have hTinj : Function.Injective T.mulVec := fun u v huv => by
      have := congrArg T⁻¹.mulVec huv
      simp [Matrix.mulVec_mulVec, hTmul'] at this
      exact this
    -- Barycentric coordinate bound |lam_k| <= 1 for all q in Q'.
    have hbary_bound : ∀ q ∈ Q',
        let lam := T⁻¹.mulVec (q - pStar 0)
        (∀ j : Fin d, |lam j| ≤ 1) ∧ |1 - ∑ j : Fin d, lam j| ≤ 1 := by
      intro q hq
      dsimp only
      set lam := T⁻¹.mulVec (q - pStar 0)
      have hTlam : T.mulVec lam = q - pStar 0 := by
        simp [lam, Matrix.mulVec_mulVec, hTmul]
      constructor
      · intro j₀
        let p' : Fin (d + 1) → (Fin d → ℝ) := Function.update pStar j₀.succ q
        have hp'_mem : p' ∈ Sprod := by
          intro k _
          by_cases hk : k = j₀.succ
          · subst hk; simp [p', hq]
          · simp [p', hk, hpStar_mem k (Set.mem_univ k)]
        have hmat_eq : matOf p' = T * Matrix.updateCol 1 j₀ lam := by
          ext i j
          by_cases hj : j = j₀
          · subst hj
            have h0ne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            have hp0 : p' 0 = pStar 0 := Function.update_of_ne h0ne q pStar
            have hpj : p' j.succ = q := Function.update_self j.succ q pStar
            simp only [matOf, hp0, hpj]
            rw [Matrix.mul_apply]
            have hsum : ∑ k : Fin d, T i k * Matrix.updateCol (1 : Matrix (Fin d) (Fin d) ℝ) j lam k j =
                (T.mulVec lam) i := by
              simp [Matrix.mulVec, dotProduct, Matrix.updateCol_self]
            rw [hsum, hTlam]
            rfl
          · have hjne : j.succ ≠ j₀.succ := fun h => hj (Fin.succ_injective _ h)
            have h0ne : (0 : Fin (d + 1)) ≠ j₀.succ := (Fin.succ_ne_zero j₀).symm
            have hp0 : p' 0 = pStar 0 := Function.update_of_ne h0ne q pStar
            have hpj : p' j.succ = pStar j.succ := Function.update_of_ne hjne q pStar
            simp only [matOf, hp0, hpj]
            rw [Matrix.mul_apply]
            have hcol : ∀ k, Matrix.updateCol (1 : Matrix (Fin d) (Fin d) ℝ) j₀ lam k j =
                (1 : Matrix (Fin d) (Fin d) ℝ) k j := fun k => by rw [Matrix.updateCol_ne hj]
            simp_rw [hcol]
            rw [← Matrix.mul_apply, Matrix.mul_one]
        have hdet_le : |(matOf p').det| ≤ |T.det| := hpStar_max hp'_mem
        rw [hmat_eq, Matrix.det_mul, det_updateCol_one, abs_mul] at hdet_le
        nlinarith
      · let p' : Fin (d + 1) → (Fin d → ℝ) := Function.update pStar 0 q
        have hp'_mem : p' ∈ Sprod := by
          intro k _
          by_cases hk : k = 0
          · subst hk; simp [p', hq]
          · simp [p', hk, hpStar_mem k (Set.mem_univ k)]
        let Fmat : Matrix (Fin d) (Fin d) ℝ :=
          Matrix.of fun k j => (if k = j then (1 : ℝ) else 0) - lam k
        have hmat_eq : matOf p' = T * Fmat := by
          ext i j
          have hne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
          have hp0 : p' 0 = q := Function.update_self 0 q pStar
          have hpj : p' j.succ = pStar j.succ := Function.update_of_ne hne0 q pStar
          simp only [matOf, hp0, hpj]
          rw [Matrix.mul_apply]
          have hsum : ∑ k : Fin d, T i k * Fmat k j = T i j - (T.mulVec lam) i := by
            simp only [Fmat, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rfl
          rw [hsum, hTlam]
          simp [T, matOf]
        have hdet_le : |(matOf p').det| ≤ |T.det| := hpStar_max hp'_mem
        rw [hmat_eq, Matrix.det_mul, det_one_sub_rankOne, abs_mul] at hdet_le
        nlinarith
    -- Define the final rounding affine map fwd : R^d -> R^D.
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_real_pos
    let rd : ℝ := 1 / (((d : ℝ) + 1) * Real.sqrt (d : ℝ))
    have hrd_pos : 0 < rd := by positivity
    let bvec : Fin d → ℝ := fun _ => 1 / ((d : ℝ) + 1)
    let aff : (Fin d → ℝ) → (Fin d → ℝ) := fun z => pStar 0 + T.mulVec (rd • z + bvec)
    let fwd : (Fin d → ℝ) → (Fin D → ℝ) := fun z => fwd0 (aff z)
    let Qtilde : Set (Fin d → ℝ) := fwd ⁻¹' Q
    have hfwd_aff : ∀ z₁ z₂ (a b : ℝ), a + b = 1 →
        fwd (a • z₁ + b • z₂) = a • fwd z₁ + b • fwd z₂ := by
      intro z₁ z₂ a b hab
      have haff : aff (a • z₁ + b • z₂) = a • aff z₁ + b • aff z₂ := by
        have harg : rd • (a • z₁ + b • z₂) + bvec =
            a • (rd • z₁ + bvec) + b • (rd • z₂ + bvec) := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hb : bvec j = (a + b) * bvec j := by rw [hab, one_mul]
          linarith
        dsimp only [aff]
        rw [harg, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hp : pStar 0 j = (a + b) * pStar 0 j := by rw [hab, one_mul]
        linarith
      dsimp only [fwd, fwd0]
      rw [haff, map_add, map_smul, map_smul]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hq : q0 k = (a + b) * q0 k := by rw [hab, one_mul]
      linarith
    have haff_inj : Function.Injective aff := fun z₁ z₂ h => by
      have h1 := hTinj (add_left_cancel h)
      have h2 : rd • z₁ = rd • z₂ := add_right_cancel h1
      ext j
      have hj := congrFun h2 j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      exact mul_left_cancel₀ (ne_of_gt hrd_pos) hj
    have hfwd_inj : Function.Injective fwd := hfwd0_inj.comp haff_inj
    have hT_cont : Continuous T.mulVec := (Matrix.mulVecLin T).continuous_of_finiteDimensional
    have hfwd_cont : Continuous fwd := by
      have haff_cont : Continuous aff :=
        continuous_const.add (hT_cont.comp ((continuous_const.smul continuous_id).add continuous_const))
      have hfwd0_cont : Continuous fwd0 := continuous_const.add L.continuous_of_finiteDimensional
      exact hfwd0_cont.comp haff_cont
    have hQtilde_eq_aff : Qtilde = aff ⁻¹' Q' := rfl
    have hinv_aff : ∀ q, aff (rd⁻¹ • (T⁻¹.mulVec (q - pStar 0) - bvec)) = q := by
      intro q
      dsimp only [aff]
      have h1 : rd • (rd⁻¹ • (T⁻¹.mulVec (q - pStar 0) - bvec)) + bvec =
          T⁻¹.mulVec (q - pStar 0) := by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hrd_pos), one_mul, sub_add_cancel]
      rw [h1, Matrix.mulVec_mulVec, hTmul, Matrix.one_mulVec, add_sub_cancel]
    have hQtilde_img : fwd '' Qtilde = Q := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hx
        have hmemQ' : R (x - q0) ∈ Q' := by rw [hQ'_eq_img]; exact ⟨x, hx, rfl⟩
        set z := rd⁻¹ • (T⁻¹.mulVec (R (x - q0) - pStar 0) - bvec)
        have hfz : fwd z = x := by
          dsimp only [fwd]
          rw [hinv_aff]
          have hmemW : x - q0 ∈ W := Submodule.subset_span ⟨x, hx, rfl⟩
          have hLx : L (eW ⟨x - q0, hmemW⟩) = x - q0 := by simp [L]
          have hRx : R (x - q0) = eW ⟨x - q0, hmemW⟩ :=
            calc R (x - q0) = R (L (eW ⟨x - q0, hmemW⟩)) := congrArg R hLx.symm
              _ = eW ⟨x - q0, hmemW⟩ := hR_app _
          dsimp only [fwd0]
          rw [hRx, hLx, add_sub_cancel]
        exact ⟨z, by show fwd z ∈ Q; rw [hfz]; exact hx, hfz⟩
    have hQtilde_compact : IsCompact Qtilde := by
      have hinv_cont : Continuous (fun q : Fin d → ℝ => rd⁻¹ • (T⁻¹.mulVec (q - pStar 0) - bvec)) :=
        continuous_const.smul
          (((Matrix.mulVecLin T⁻¹).continuous_of_finiteDimensional.comp
            (continuous_id.sub continuous_const)).sub continuous_const)
      have heq : Qtilde = (fun q => rd⁻¹ • (T⁻¹.mulVec (q - pStar 0) - bvec)) '' Q' := by
        ext z
        constructor
        · intro hz
          refine ⟨aff z, hz, ?_⟩
          have hsub : aff z - pStar 0 = T.mulVec (rd • z + bvec) := add_sub_cancel_left _ _
          have hmv : T⁻¹.mulVec (aff z - pStar 0) = rd • z + bvec := by
            rw [hsub, Matrix.mulVec_mulVec, hTmul', Matrix.one_mulVec]
          dsimp only
          rw [hmv]
          ext j
          simp only [Pi.smul_apply, smul_eq_mul, add_sub_cancel_right]
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hrd_pos), one_mul]
        · rintro ⟨q, hq, rfl⟩
          show aff (rd⁻¹ • (T⁻¹.mulVec (q - pStar 0) - bvec)) ∈ Q'
          rw [hinv_aff]
          exact hq
      rw [heq]
      exact hQ'_compact.image hinv_cont
    have hQtilde_convex : Convex ℝ Qtilde := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      show fwd (a • z₁ + b • z₂) ∈ Q
      rw [hfwd_aff z₁ z₂ a b hab]
      exact hQconv hz₁ hz₂ ha hb hab
    -- Inscribed ball: B_2(0, 1) <= Qtilde.
    have hinsc : ball2 d 0 1 ⊆ Qtilde := by
      intro z hz
      show aff z ∈ Q'
      have hznorm : l2Norm z ≤ 1 := by simpa [ball2] using hz
      let y : Fin d → ℝ := rd • z + bvec
      have hy_nn : ∀ j, 0 ≤ y j := by
        intro j
        have habs : |z j| ≤ 1 := le_trans (abs_coord_le_l2Norm z j) hznorm
        have hzj : -1 ≤ z j := (abs_le.mp habs).1
        have hsqrt_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hd1
        have hrd_le : rd ≤ 1 / ((d : ℝ) + 1) := by
          dsimp only [rd]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
        change 0 ≤ rd * z j + 1 / ((d : ℝ) + 1)
        nlinarith
      have hy_sum : ∑ j : Fin d, y j ≤ 1 := by
        have hsum_z : ∑ j : Fin d, z j ≤ Real.sqrt (d : ℝ) := by
          calc ∑ j : Fin d, z j ≤ Real.sqrt (d : ℝ) * l2Norm z := sum_le_sqrt_mul_l2Norm z
            _ ≤ Real.sqrt (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hznorm (le_of_lt hsqrt_pos)
            _ = Real.sqrt (d : ℝ) := mul_one _
        have h1 : ∑ j : Fin d, y j = rd * (∑ j : Fin d, z j) + (d : ℝ) / ((d : ℝ) + 1) := by
          simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bvec, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        have h2 : rd * (∑ j : Fin d, z j) ≤ 1 / ((d : ℝ) + 1) := by
          calc rd * (∑ j : Fin d, z j) ≤ rd * Real.sqrt (d : ℝ) :=
                mul_le_mul_of_nonneg_left hsum_z (le_of_lt hrd_pos)
            _ = 1 / ((d : ℝ) + 1) := by
                dsimp only [rd]
                field_simp [ne_of_gt hsqrt_pos]
        have h3 : 1 / ((d : ℝ) + 1) + (d : ℝ) / ((d : ℝ) + 1) = 1 := by
          field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
          ring
        linarith
      let w : Fin (d + 1) → ℝ := Fin.cases (1 - ∑ j : Fin d, y j) y
      have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w k := by
        intro k _
        refine Fin.cases ?_ ?_ k
        · change 0 ≤ 1 - ∑ j : Fin d, y j; linarith
        · intro j; exact hy_nn j
      have hw_sum : ∑ k ∈ (Finset.univ : Finset (Fin (d + 1))), w k = 1 := by
        rw [Fin.sum_univ_succ]
        dsimp only [w]
        simp
      have hcomb_eq : ∑ k ∈ (Finset.univ : Finset (Fin (d + 1))), w k • pStar k = aff z := by
        rw [Fin.sum_univ_succ]
        ext i
        simp only [w, Fin.cases_zero, Fin.cases_succ, aff, Matrix.mulVec, dotProduct, T, matOf,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, y]
        have hsub : ∑ j : Fin d, (pStar j.succ i - pStar 0 i) * (rd * z j + bvec j) =
            (∑ j : Fin d, (rd * z j + bvec j) * pStar j.succ i) -
            (∑ j : Fin d, (rd * z j + bvec j)) * pStar 0 i := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsub]
        ring
      rw [← hcomb_eq]
      exact hQ'_convex.sum_mem hw_nn hw_sum (fun k _ => hpStar_mem k (Set.mem_univ k))
    -- Circumscribed ball: Qtilde <= B_2(0, d*(d+2)).
    have hcirc : Qtilde ⊆ ball2 d 0 ((d : ℝ) * (d + 2)) := by
      intro z hz
      show l2Norm (z - 0) ≤ (d : ℝ) * (d + 2)
      rw [sub_zero]
      have hq : aff z ∈ Q' := hz
      have hlam_eq : T⁻¹.mulVec (aff z - pStar 0) = rd • z + bvec := by
        have hsub : aff z - pStar 0 = T.mulVec (rd • z + bvec) := add_sub_cancel_left _ _
        rw [hsub, Matrix.mulVec_mulVec, hTmul', Matrix.one_mulVec]
      have hbound := (hbary_bound (aff z) hq).1
      rw [hlam_eq] at hbound
      have hcoord : ∀ j : Fin d, |z j| ≤ Real.sqrt (d : ℝ) * ((d : ℝ) + 2) := by
        intro j
        have hj : |rd * z j + 1 / ((d : ℝ) + 1)| ≤ 1 := hbound j
        have h1 : |rd * z j| ≤ 1 + 1 / ((d : ℝ) + 1) := by
          have htri := abs_add_le (rd * z j + 1 / ((d : ℝ) + 1)) (-(1 / ((d : ℝ) + 1)))
          have hpos : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
          rw [add_neg_cancel_right, abs_neg, abs_of_nonneg hpos] at htri
          linarith
        rw [abs_mul, abs_of_pos hrd_pos] at h1
        have hinv : rd⁻¹ * (1 + 1 / ((d : ℝ) + 1)) = Real.sqrt (d : ℝ) * ((d : ℝ) + 2) := by
          dsimp only [rd]
          field_simp [ne_of_gt hsqrt_pos, show (d : ℝ) + 1 ≠ 0 by positivity]
          ring
        calc |z j| = rd⁻¹ * (rd * |z j|) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hrd_pos), one_mul]
          _ ≤ rd⁻¹ * (1 + 1 / ((d : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr hrd_pos))
          _ = Real.sqrt (d : ℝ) * ((d : ℝ) + 2) := hinv
      calc l2Norm z ≤ Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) * ((d : ℝ) + 2)) :=
            l2Norm_le_of_coord_bound z (by positivity) hcoord
        _ = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * ((d : ℝ) + 2) := by ring
        _ = (d : ℝ) * ((d : ℝ) + 2) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
    exact ⟨fwd, Qtilde, hfwd_aff, hfwd_inj, hfwd_cont, rfl, hQtilde_img, hQtilde_compact,
      hQtilde_convex, hinsc, hcirc⟩

-- Lemma 4.2: 1D Noisy Convex Trisection.
noncomputable def trisectLoop {Score : Type} (evalPt : ℝ → QueryProg Score ℝ) :
    ℕ → ℝ → ℝ → QueryProg Score (ℝ × ℝ)
  | 0, l, r =>
      let tHat := (l + r) / 2
      (evalPt tHat).map (fun v => (tHat, v))
  | s + 1, l, r =>
      let m1 := l + (r - l) / 3
      let m2 := l + 2 * (r - l) / 3
      (evalPt m1).bind fun v1 =>
        (evalPt m2).bind fun v2 =>
          if v1 ≤ v2 then trisectLoop evalPt s l m2
          else trisectLoop evalPt s m1 r

lemma trisectLoop_depth {Score : Type} (evalPt : ℝ → QueryProg Score ℝ) (B : ℕ)
    (hB : ∀ t, (evalPt t).depth ≤ B) :
    ∀ (s : ℕ) (l r : ℝ), (trisectLoop evalPt s l r).depth ≤ (2 * s + 1) * B := by
  intro s
  induction s with
  | zero =>
      intro l r
      simp only [trisectLoop, QueryProg.depth_map, mul_zero, zero_add, one_mul]
      exact hB _
  | succ k ih =>
      intro l r
      unfold trisectLoop
      have h1 : ∀ v1 : ℝ,
          ((evalPt (l + 2 * (r - l) / 3)).bind fun v2 =>
            if v1 ≤ v2 then trisectLoop evalPt k l (l + 2 * (r - l) / 3)
            else trisectLoop evalPt k (l + (r - l) / 3) r).depth ≤
          B + (2 * k + 1) * B := by
        intro v1
        have h2 := QueryProg.depth_bind_le (evalPt (l + 2 * (r - l) / 3))
          (fun v2 => if v1 ≤ v2 then trisectLoop evalPt k l (l + 2 * (r - l) / 3)
            else trisectLoop evalPt k (l + (r - l) / 3) r)
          ((2 * k + 1) * B) (fun v2 => by dsimp only; split_ifs <;> exact ih _ _)
        have h3 := hB (l + 2 * (r - l) / 3)
        omega
      have h4 := QueryProg.depth_bind_le (evalPt (l + (r - l) / 3))
        (fun v1 => (evalPt (l + 2 * (r - l) / 3)).bind fun v2 =>
          if v1 ≤ v2 then trisectLoop evalPt k l (l + 2 * (r - l) / 3)
          else trisectLoop evalPt k (l + (r - l) / 3) r)
        (B + (2 * k + 1) * B) h1
      have h5 := hB (l + (r - l) / 3)
      calc _ ≤ (evalPt (l + (r - l) / 3)).depth + (B + (2 * k + 1) * B) := h4
        _ ≤ B + (B + (2 * k + 1) * B) := Nat.add_le_add_right h5 _
        _ = (2 * (k + 1) + 1) * B := by ring

-- Helper: continuous function on compact interval attains its minimum.
lemma exists_min_on_Icc {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc a b)) :
    ∃ tStar ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, h tStar ≤ h t := by
  rcases isCompact_Icc.exists_isMinOn ⟨a, ⟨le_refl a, hab⟩⟩ hcont with ⟨tStar, htStar, hmin⟩
  exact ⟨tStar, htStar, fun t ht => hmin ht⟩

lemma continuousOn_of_lipschitz_Icc {a b L : ℝ} {h : ℝ → ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |h s - h t| ≤ L * |s - t|) :
    ContinuousOn h (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (L + 1), by positivity, fun y hy hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 := hlip y hy x hx
  have h2 : L * |y - x| < (L + 1) * (ε / (L + 1)) := by
    have hpos : 0 < L + 1 := by linarith
    calc L * |y - x| ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist hpos
  have h3 : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ ε (by linarith)
  linarith

-- Single trisection step invariant (4.1).
lemma trisect_step_invariant {a b l r : ℝ} (hla : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
    {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Icc a b) h)
    {hTilde : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ t ∈ Set.Icc a b, |hTilde t - h t| ≤ ε)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc l r) :
    let m1 := l + (r - l) / 3
    let m2 := l + 2 * (r - l) / 3
    (hTilde m1 ≤ hTilde m2 → ∃ t' ∈ Set.Icc l m2, h t' ≤ h tStar + 2 * ε) ∧
    (¬ hTilde m1 ≤ hTilde m2 → ∃ t' ∈ Set.Icc m1 r, h t' ≤ h tStar + 2 * ε) := by
  dsimp only
  set m1 := l + (r - l) / 3
  set m2 := l + 2 * (r - l) / 3
  have hm1_ab : m1 ∈ Set.Icc a b := ⟨by dsimp only [m1]; linarith, by dsimp only [m1]; linarith⟩
  have hm2_ab : m2 ∈ Set.Icc a b := ⟨by dsimp only [m2]; linarith, by dsimp only [m2]; linarith⟩
  have htStar_ab : tStar ∈ Set.Icc a b := ⟨by linarith [htStar.1], by linarith [htStar.2]⟩
  constructor
  · intro hle
    by_cases hmem : tStar ≤ m2
    · exact ⟨tStar, ⟨htStar.1, hmem⟩, by linarith⟩
    · push_neg at hmem
      refine ⟨m2, ⟨by dsimp only [m2]; linarith, le_refl m2⟩, ?_⟩
      have ha1 := (abs_le.mp (happrox m1 hm1_ab)).1
      have ha2 := (abs_le.mp (happrox m2 hm2_ab)).2
      have hm12 : h m1 ≤ h m2 + 2 * ε := by linarith
      have hden_pos : 0 < tStar - m1 := by
        have hgt' : m2 < tStar := hmem
        dsimp only [m1, m2] at hgt' ⊢
        linarith
      let θ : ℝ := (m2 - m1) / (tStar - m1)
      have hθ_ge : (1 : ℝ) / 2 ≤ θ := by
        dsimp only [θ]
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        dsimp only [m1, m2]
        linarith [htStar.2]
      have hθ_pos : 0 < θ := by linarith
      have hθ_le1 : θ ≤ 1 := by
        dsimp only [θ]
        rw [div_le_one hden_pos]
        linarith
      have h1mθ : 0 ≤ 1 - θ := by linarith
      have hcomb : (1 - θ) * m1 + θ * tStar = m2 := by
        dsimp only [θ]
        field_simp [ne_of_gt hden_pos]
        ring
      have hcv := hconv.2 hm1_ab htStar_ab h1mθ (le_of_lt hθ_pos) (by ring)
      simp only [smul_eq_mul] at hcv
      rw [hcomb] at hcv
      have hstep : h m2 ≤ (1 - θ) * (h m2 + 2 * ε) + θ * h tStar := by nlinarith
      have hrearr : θ * h m2 ≤ θ * h tStar + 2 * (1 - θ) * ε := by linarith
      have h2m : 2 * (1 - θ) * ε ≤ θ * (2 * ε) := by nlinarith
      nlinarith
  · intro hgt
    push_neg at hgt
    by_cases hmem : m1 ≤ tStar
    · exact ⟨tStar, ⟨hmem, htStar.2⟩, by linarith⟩
    · push_neg at hmem
      refine ⟨m1, ⟨le_refl m1, by dsimp only [m1]; linarith⟩, ?_⟩
      have ha1 := (abs_le.mp (happrox m1 hm1_ab)).2
      have ha2 := (abs_le.mp (happrox m2 hm2_ab)).1
      have hm21 : h m2 ≤ h m1 + 2 * ε := by linarith
      have hden_pos : 0 < m2 - tStar := by
        have hlt' : tStar < m1 := hmem
        dsimp only [m1, m2] at hlt' ⊢
        linarith
      let θ : ℝ := (m2 - m1) / (m2 - tStar)
      have hθ_ge : (1 : ℝ) / 2 ≤ θ := by
        dsimp only [θ]
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        dsimp only [m1, m2]
        linarith [htStar.1]
      have hθ_pos : 0 < θ := by linarith
      have hθ_le1 : θ ≤ 1 := by
        dsimp only [θ]
        rw [div_le_one hden_pos]
        linarith
      have h1mθ : 0 ≤ 1 - θ := by linarith
      have hcomb : θ * tStar + (1 - θ) * m2 = m1 := by
        dsimp only [θ]
        field_simp [ne_of_gt hden_pos]
        ring
      have hcv := hconv.2 htStar_ab hm2_ab (le_of_lt hθ_pos) h1mθ (by ring)
      simp only [smul_eq_mul] at hcv
      rw [hcomb] at hcv
      have hstep : h m1 ≤ θ * h tStar + (1 - θ) * (h m1 + 2 * ε) := by nlinarith
      have hrearr : θ * h m1 ≤ θ * h tStar + 2 * (1 - θ) * ε := by linarith
      have h2m : 2 * (1 - θ) * ε ≤ θ * (2 * ε) := by nlinarith
      nlinarith

lemma trisectLoop_correct {Score : Type} (O : Score → Bool)
    (evalPt : ℝ → QueryProg Score ℝ)
    {a b L ε : ℝ} (_hab : a ≤ b) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Icc a b) h)
    (hlip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |h s - h t| ≤ L * |s - t|)
    (happrox : ∀ t ∈ Set.Icc a b, |(evalPt t).eval O - h t| ≤ ε) :
    ∀ (s : ℕ) (l r : ℝ), a ≤ l → l ≤ r → r ≤ b →
      let res := (trisectLoop evalPt s l r).eval O
      res.1 ∈ Set.Icc l r ∧
      (∀ t ∈ Set.Icc l r,
        h res.1 ≤ h t + 2 * (s : ℝ) * ε + L * (r - l) / 2 * (2 / 3 : ℝ) ^ s) ∧
      (∀ tMin ∈ Set.Icc l r, (∀ t ∈ Set.Icc l r, h tMin ≤ h t) →
        |res.2 - h tMin| ≤ (2 * (s : ℝ) + 1) * ε + L * (r - l) / 2 * (2 / 3 : ℝ) ^ s) := by
  intro s
  induction s with
  | zero =>
      intro l r hla hlr hrb
      dsimp only [trisectLoop]
      rw [QueryProg.eval_map]
      set tHat := (l + r) / 2
      have htHat_lr : tHat ∈ Set.Icc l r := ⟨by dsimp only [tHat]; linarith, by dsimp only [tHat]; linarith⟩
      have htHat_ab : tHat ∈ Set.Icc a b := ⟨by linarith [htHat_lr.1], by linarith [htHat_lr.2]⟩
      refine ⟨htHat_lr, ?_, ?_⟩
      · intro t ht
        have ht_ab : t ∈ Set.Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hdist : |tHat - t| ≤ (r - l) / 2 := by
          rw [abs_le]; dsimp only [tHat]; constructor <;> linarith [ht.1, ht.2]
        have h1 := (abs_le.mp (hlip tHat htHat_ab t ht_ab)).2
        have h2 : L * |tHat - t| ≤ L * ((r - l) / 2) := mul_le_mul_of_nonneg_left hdist hL
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, mul_one]
        linarith
      · intro tMin htMin hmin
        have h1 : h tMin ≤ h tHat := hmin tHat htHat_lr
        have hdist : |tHat - tMin| ≤ (r - l) / 2 := by
          rw [abs_le]; dsimp only [tHat]; constructor <;> linarith [htMin.1, htMin.2]
        have h2 := (abs_le.mp (hlip tHat htHat_ab tMin ⟨by linarith [htMin.1], by linarith [htMin.2]⟩)).2
        have h3 : L * |tHat - tMin| ≤ L * ((r - l) / 2) := mul_le_mul_of_nonneg_left hdist hL
        have hap := abs_le.mp (happrox tHat htHat_ab)
        simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero, mul_one]
        rw [abs_le]
        constructor <;> linarith
  | succ k ih =>
      intro l r hla hlr hrb
      set m1 := l + (r - l) / 3
      set m2 := l + 2 * (r - l) / 3
      have hstep_ev : (trisectLoop evalPt (k + 1) l r).eval O =
          if (evalPt m1).eval O ≤ (evalPt m2).eval O then
            (trisectLoop evalPt k l m2).eval O
          else
            (trisectLoop evalPt k m1 r).eval O := by
        conv_lhs => unfold trisectLoop
        simp only [QueryProg.eval_bind, m1, m2]
        split_ifs <;> rfl
      have hcont := continuousOn_of_lipschitz_Icc hL hlip
      rw [hstep_ev]
      by_cases hle : (evalPt m1).eval O ≤ (evalPt m2).eval O
      · simp only [hle, ↓reduceIte]
        have hlm2 : l ≤ m2 := by dsimp only [m2]; linarith
        have hm2b : m2 ≤ b := by dsimp only [m2]; linarith
        have hih := ih l m2 hla hlm2 hm2b
        have hlen : L * (m2 - l) / 2 * (2 / 3 : ℝ) ^ k = L * (r - l) / 2 * (2 / 3 : ℝ) ^ (k + 1) := by
          dsimp only [m2]; rw [pow_succ']; ring
        refine ⟨⟨hih.1.1, by dsimp only [m2] at hih; linarith [hih.1.2]⟩, ?_, ?_⟩
        · intro t ht
          rcases (trisect_step_invariant hla hlr hrb hconv hε happrox ht).1 hle with ⟨t', ht', hht'⟩
          have h1 := hih.2.1 t' ht'
          push_cast
          linarith
        · intro tMin htMin hmin
          rcases exists_min_on_Icc hlm2
              (hcont.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)) with
            ⟨tMin', htMin', hmin'⟩
          rcases (trisect_step_invariant hla hlr hrb hconv hε happrox htMin).1 hle with ⟨t', ht', hht'⟩
          have hmin_ge : h tMin ≤ h tMin' := hmin tMin' ⟨htMin'.1, by dsimp only [m2] at htMin'; linarith [htMin'.2]⟩
          have hmin_le : h tMin' ≤ h t' := hmin' t' ht'
          have h2 := abs_le.mp (hih.2.2 tMin' htMin' hmin')
          push_cast
          rw [abs_le]
          constructor <;> linarith
      · simp only [hle, ↓reduceIte]
        have hm1r : m1 ≤ r := by dsimp only [m1]; linarith
        have ham1 : a ≤ m1 := by dsimp only [m1]; linarith
        have hih := ih m1 r ham1 hm1r hrb
        have hlen : L * (r - m1) / 2 * (2 / 3 : ℝ) ^ k = L * (r - l) / 2 * (2 / 3 : ℝ) ^ (k + 1) := by
          dsimp only [m1]; rw [pow_succ']; ring
        refine ⟨⟨by dsimp only [m1] at hih; linarith [hih.1.1], hih.1.2⟩, ?_, ?_⟩
        · intro t ht
          rcases (trisect_step_invariant hla hlr hrb hconv hε happrox ht).2 hle with ⟨t', ht', hht'⟩
          have h1 := hih.2.1 t' ht'
          push_cast
          linarith
        · intro tMin htMin hmin
          rcases exists_min_on_Icc hm1r
              (hcont.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)) with
            ⟨tMin', htMin', hmin'⟩
          rcases (trisect_step_invariant hla hlr hrb hconv hε happrox htMin).2 hle with ⟨t', ht', hht'⟩
          have hmin_ge : h tMin ≤ h tMin' := hmin tMin' ⟨by dsimp only [m1] at htMin'; linarith [htMin'.1], htMin'.2⟩
          have hmin_le : h tMin' ≤ h t' := hmin' t' ht'
          have h2 := abs_le.mp (hih.2.2 tMin' htMin' hmin')
          push_cast
          rw [abs_le]
          constructor <;> linarith

-- Lemma 4.3: Bounded convex functions are Lipschitz on interior balls.
lemma convex_lipschitz_on_interior {k : ℕ} {U V : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ}
    {M_mu κ : ℝ} (hM : 0 < M_mu) (hκ : 0 < κ)
    (hconv : ConvexOn ℝ U f)
    (hbd : ∀ x ∈ U, 1 ≤ f x ∧ f x ≤ M_mu)
    (hVU : V ⊆ U)
    (hball : ∀ v ∈ V, ball2 k v κ ⊆ U) :
    ∀ u ∈ V, ∀ v ∈ V, |f u - f v| ≤ (M_mu / κ) * l2Norm (u - v) := by
  have hone : ∀ u ∈ V, ∀ v ∈ V, f v - f u ≤ (M_mu / κ) * l2Norm (u - v) := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      simp [l2Norm_zero]
    · set r := l2Norm (u - v)
      have hr_pos : 0 < r := lt_of_le_of_ne (l2Norm_nonneg _)
        (fun h => huv (sub_eq_zero.mp ((l2Norm_eq_zero_iff _).mp h.symm)))
      let w : Fin k → ℝ := v + (κ / r) • (v - u)
      have hw_mem : w ∈ U := by
        apply hball v hv
        show l2Norm (w - v) ≤ κ
        have hsub : w - v = (κ / r) • (v - u) := add_sub_cancel_left v _
        rw [hsub, l2Norm_smul, abs_of_pos (div_pos hκ hr_pos), l2Norm_sub_comm]
        exact le_of_eq (div_mul_cancel₀ κ (ne_of_gt hr_pos))
      have hden_pos : 0 < κ + r := by linarith
      have hv_comb : (κ / (κ + r)) • u + (r / (κ + r)) • w = v := by
        ext i
        simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hden_pos, ne_of_gt hr_pos]
        ring
      have hc1 : 0 ≤ κ / (κ + r) := div_nonneg (le_of_lt hκ) (le_of_lt hden_pos)
      have hc2 : 0 ≤ r / (κ + r) := div_nonneg (le_of_lt hr_pos) (le_of_lt hden_pos)
      have hcv := hconv.2 (hVU hu) hw_mem hc1 hc2 (by rw [← add_div, div_self (ne_of_gt hden_pos)])
      simp only [smul_eq_mul] at hcv
      rw [hv_comb] at hcv
      have hdiff_le : f w - f u ≤ M_mu := by linarith [(hbd w hw_mem).2, (hbd u (hVU hu)).1]
      have hstep : f v - f u ≤ (r / (κ + r)) * (f w - f u) := by
        have h1 : κ / (κ + r) * f u + r / (κ + r) * f w - f u = (r / (κ + r)) * (f w - f u) := by
          field_simp [ne_of_gt hden_pos]
          ring
        linarith
      have h2 : (r / (κ + r)) * (f w - f u) ≤ (r / (κ + r)) * M_mu :=
        mul_le_mul_of_nonneg_left hdiff_le (div_nonneg (le_of_lt hr_pos) (le_of_lt hden_pos))
      have h3 : (r / (κ + r)) * M_mu ≤ (M_mu / κ) * r := by
        have hdiv : r / (κ + r) ≤ r / κ := by
          rw [div_le_div_iff₀ hden_pos hκ]
          nlinarith
        calc (r / (κ + r)) * M_mu ≤ (r / κ) * M_mu := mul_le_mul_of_nonneg_right hdiv (le_of_lt hM)
          _ = (M_mu / κ) * r := by ring
      linarith
  intro u hu v hv
  rw [abs_le]
  constructor
  · have h := hone u hu v hv
    linarith
  · have h := hone v hv u hu
    rw [l2Norm_sub_comm] at h
    linarith

-- Lemma 4.4: Nested-Shrinking Recursive Minimization and Telescoping Point Recovery.
def projCoord {d : ℕ} (k : ℕ) (hk : k ≤ d) (z : Fin d → ℝ) : Fin k → ℝ :=
  fun i => z ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

def padZero {d : ℕ} (k : ℕ) (_hk : k ≤ d) (u : Fin k → ℝ) : Fin d → ℝ :=
  fun i => if h : i.1 < k then u ⟨i.1, h⟩ else 0

lemma projCoord_padZero {d : ℕ} (k : ℕ) (hk : k ≤ d) (u : Fin k → ℝ) :
    projCoord k hk (padZero k hk u) = u := by
  funext i
  simp [projCoord, padZero, i.2]

lemma l2Sq_padZero {d : ℕ} (k : ℕ) (hk : k ≤ d) (u : Fin k → ℝ) :
    l2Sq (padZero k hk u) = l2Sq u := by
  unfold l2Sq padZero
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin d => i.1 < k)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.1 < k),
      (if h : i.1 < k then u ⟨i.1, h⟩ else 0) ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hnot : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
    simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.filter (fun i : Fin d => i.1 < k)) =>
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    (fun i hi => by simp [(Finset.mem_filter.mp hi).2])

lemma l2Sq_projCoord_le {d : ℕ} (k : ℕ) (hk : k ≤ d) (z : Fin d → ℝ) :
    l2Sq (projCoord k hk z) ≤ l2Sq z := by
  classical
  unfold l2Sq projCoord
  let emb : Fin k → Fin d := fun a => ⟨a.1, Nat.lt_of_lt_of_le a.2 hk⟩
  have hinj : Set.InjOn emb (Finset.univ : Finset (Fin k)) :=
    fun _ _ _ _ h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have heq : ∑ a : Fin k, (z (emb a)) ^ 2 = ∑ j ∈ Finset.univ.image emb, (z j) ^ 2 :=
    (Finset.sum_image (f := fun j => (z j) ^ 2) hinj).symm
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma projCoord_continuous {d : ℕ} (k : ℕ) (hk : k ≤ d) :
    Continuous (projCoord k hk) :=
  continuous_pi (fun i => continuous_apply (⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ : Fin d))

lemma projCoord_add {d : ℕ} (k : ℕ) (hk : k ≤ d) (x y : Fin d → ℝ) :
    projCoord k hk (x + y) = projCoord k hk x + projCoord k hk y := rfl

lemma projCoord_smul {d : ℕ} (k : ℕ) (hk : k ≤ d) (c : ℝ) (x : Fin d → ℝ) :
    projCoord k hk (c • x) = c • projCoord k hk x := rfl

lemma projCoord_snoc_init {d : ℕ} (k : ℕ) (hk : k + 1 ≤ d) (z : Fin d → ℝ) :
    Fin.snoc (α := fun _ => ℝ) (projCoord k (Nat.le_of_succ_le hk) z) (z ⟨k, hk⟩) =
      projCoord (k + 1) hk z := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last, projCoord]
  · intro j
    simp [Fin.snoc_castSucc, projCoord]

-- Shrunk projected sets and slice intervals for nested recursive minimization.
def projSet {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (k : ℕ) (hk : k ≤ d) : Set (Fin k → ℝ) :=
  projCoord k hk '' Qtilde

def shrinkSet {k : ℕ} (α : ℝ) (S : Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  (fun x => α • x) '' S

lemma ball2_subset_projSet {d : ℕ} {Qtilde : Set (Fin d → ℝ)}
    (hinsc : ball2 d 0 1 ⊆ Qtilde) (k : ℕ) (hk : k ≤ d) :
    ball2 k 0 1 ⊆ projSet Qtilde k hk := by
  intro u hu
  refine ⟨padZero k hk u, ?_, projCoord_padZero k hk u⟩
  apply hinsc
  show l2Norm (padZero k hk u - 0) ≤ 1
  rw [sub_zero]
  unfold l2Norm
  rw [l2Sq_padZero]
  simpa [ball2, l2Norm] using hu

lemma projSet_subset_ball2 {d : ℕ} {Qtilde : Set (Fin d → ℝ)} {R : ℝ}
    (hcirc : Qtilde ⊆ ball2 d 0 R) (k : ℕ) (hk : k ≤ d) :
    projSet Qtilde k hk ⊆ ball2 k 0 R := by
  rintro _ ⟨z, hz, rfl⟩
  show l2Norm (projCoord k hk z - 0) ≤ R
  rw [sub_zero]
  have h1 : l2Norm (projCoord k hk z) ≤ l2Norm z :=
    Real.sqrt_le_sqrt (l2Sq_projCoord_le k hk z)
  have h2 : l2Norm z ≤ R := by simpa [ball2] using hcirc hz
  linarith

lemma projSet_compact {d : ℕ} {Qtilde : Set (Fin d → ℝ)} (hc : IsCompact Qtilde)
    (k : ℕ) (hk : k ≤ d) : IsCompact (projSet Qtilde k hk) :=
  hc.image (projCoord_continuous k hk)

lemma projSet_convex {d : ℕ} {Qtilde : Set (Fin d → ℝ)} (hconv : Convex ℝ Qtilde)
    (k : ℕ) (hk : k ≤ d) : Convex ℝ (projSet Qtilde k hk) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hconv hx hy ha hb hab, rfl⟩

lemma shrinkSet_compact {k : ℕ} {S : Set (Fin k → ℝ)} (hc : IsCompact S) (α : ℝ) :
    IsCompact (shrinkSet α S) :=
  hc.image (continuous_const.smul continuous_id)

lemma shrinkSet_convex {k : ℕ} {S : Set (Fin k → ℝ)} (hconv : Convex ℝ S) (α : ℝ) :
    Convex ℝ (shrinkSet α S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma shrinkSet_mono {k : ℕ} {S : Set (Fin k → ℝ)} (hconv : Convex ℝ S) (h0 : 0 ∈ S)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : 0 < β) :
    shrinkSet α S ⊆ shrinkSet β S := by
  rintro _ ⟨x, hx, rfl⟩
  have hdiv : 0 ≤ α / β := div_nonneg hα (le_of_lt hβ)
  have hle1 : α / β ≤ 1 := (div_le_one hβ).mpr hαβ
  refine ⟨(1 - α / β) • 0 + (α / β) • x, hconv h0 hx (by linarith) hdiv (by ring), ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
  field_simp [ne_of_gt hβ]

lemma ball2_subset_shrinkSet {k : ℕ} {S : Set (Fin k → ℝ)} (hconv : Convex ℝ S)
    (hinsc : ball2 k 0 1 ⊆ S) {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hακ : κ < α) :
    ∀ v ∈ shrinkSet (α - κ) S, ball2 k v κ ⊆ shrinkSet α S := by
  rintro _ ⟨p, hp, rfl⟩ z hz
  let w : Fin k → ℝ := z - (α - κ) • p
  have hw_le : l2Norm w ≤ κ := hz
  let q : Fin k → ℝ := κ⁻¹ • w
  have hq_mem : q ∈ S := by
    apply hinsc
    show l2Norm (q - 0) ≤ 1
    rw [sub_zero, l2Norm_smul, abs_of_pos (inv_pos.mpr hκ)]
    calc κ⁻¹ * l2Norm w ≤ κ⁻¹ * κ := mul_le_mul_of_nonneg_left hw_le (le_of_lt (inv_pos.mpr hκ))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hκ)
  have hcomb : ((α - κ) / α) • p + (κ / α) • q ∈ S :=
    hconv hp hq_mem (div_nonneg (by linarith) (le_of_lt hα)) (div_nonneg (le_of_lt hκ) (le_of_lt hα))
      (by rw [← add_div, sub_add_cancel, div_self (ne_of_gt hα)])
  refine ⟨((α - κ) / α) • p + (κ / α) • q, hcomb, ?_⟩
  ext i
  simp only [q, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [ne_of_gt hα, ne_of_gt hκ]
  ring

-- Slice interval I_{k+1}(u) = { y | snoc u y in shrinkSet alpha (projSet Qtilde (k+1)) }.
def sliceSet {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (α : ℝ) (k : ℕ) (hk : k + 1 ≤ d)
    (u : Fin k → ℝ) : Set ℝ :=
  { y : ℝ | Fin.snoc (α := fun _ => ℝ) u y ∈ shrinkSet α (projSet Qtilde (k + 1) hk) }

lemma sliceSet_nonempty {d : ℕ} {Qtilde : Set (Fin d → ℝ)} {α : ℝ} (k : ℕ) (hk : k + 1 ≤ d)
    {u : Fin k → ℝ} (hu : u ∈ shrinkSet α (projSet Qtilde k (Nat.le_of_succ_le hk))) :
    (sliceSet Qtilde α k hk u).Nonempty := by
  rcases hu with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨α * z ⟨k, hk⟩, ?_⟩
  show Fin.snoc (α := fun _ => ℝ) (α • projCoord k (Nat.le_of_succ_le hk) z) (α * z ⟨k, hk⟩) ∈
    shrinkSet α (projSet Qtilde (k + 1) hk)
  refine ⟨projCoord (k + 1) hk z, ⟨z, hz, rfl⟩, ?_⟩
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last, projCoord]
  · intro j
    simp [Fin.snoc_castSucc, projCoord]

lemma sliceSet_compact {d : ℕ} {Qtilde : Set (Fin d → ℝ)} (hc : IsCompact Qtilde)
    {R : ℝ} (hcirc : Qtilde ⊆ ball2 d 0 R) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (k : ℕ) (hk : k + 1 ≤ d) (u : Fin k → ℝ) :
    IsCompact (sliceSet Qtilde α k hk u) ∧ sliceSet Qtilde α k hk u ⊆ Set.Icc (-R) R := by
  have hsub : sliceSet Qtilde α k hk u ⊆ Set.Icc (-R) R := by
    intro y hy
    rcases hy with ⟨p, hp, hpeq⟩
    have hp_norm : l2Norm p ≤ R := by simpa [ball2] using projSet_subset_ball2 hcirc (k + 1) hk hp
    have hy_eq : y = α * p (Fin.last k) := by
      have := congrFun hpeq (Fin.last k)
      simpa [Fin.snoc_last] using this.symm
    have hpy : |p (Fin.last k)| ≤ R := le_trans (abs_coord_le_l2Norm p (Fin.last k)) hp_norm
    have hRnn : 0 ≤ R := le_trans (abs_nonneg _) hpy
    rw [Set.mem_Icc, ← abs_le, hy_eq, abs_mul, abs_of_nonneg hα0]
    nlinarith
  have hclosed : IsClosed (sliceSet Qtilde α k hk u) := by
    have hcomp : IsCompact (shrinkSet α (projSet Qtilde (k + 1) hk)) :=
      shrinkSet_compact (projSet_compact hc (k + 1) hk) α
    have hsnoc_cont : Continuous (fun y : ℝ => Fin.snoc (α := fun _ => ℝ) u y) := by
      refine continuous_pi (fun i => ?_)
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]; exact continuous_id
      · intro j; simp only [Fin.snoc_castSucc]; exact continuous_const
    exact hcomp.isClosed.preimage hsnoc_cont
  exact ⟨isCompact_Icc.of_isClosed_subset hclosed hsub, hsub⟩

lemma sliceSet_convex {d : ℕ} {Qtilde : Set (Fin d → ℝ)} (hconv : Convex ℝ Qtilde)
    (α : ℝ) (k : ℕ) (hk : k + 1 ≤ d) (u : Fin k → ℝ) :
    Convex ℝ (sliceSet Qtilde α k hk u) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  show Fin.snoc (α := fun _ => ℝ) u (a * y₁ + b * y₂) ∈ shrinkSet α (projSet Qtilde (k + 1) hk)
  have heq : Fin.snoc (α := fun _ => ℝ) u (a * y₁ + b * y₂) =
      a • Fin.snoc (α := fun _ => ℝ) u y₁ + b • Fin.snoc (α := fun _ => ℝ) u y₂ := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hu : u j = (a + b) * u j := by rw [hab, one_mul]
      linarith
  rw [heq]
  exact shrinkSet_convex (projSet_convex hconv (k + 1) hk) α hy₁ hy₂ ha hb hab

noncomputable def sliceLeft {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (α : ℝ) (k : ℕ) (hk : k + 1 ≤ d)
    (u : Fin k → ℝ) : ℝ := sInf (sliceSet Qtilde α k hk u)

noncomputable def sliceRight {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (α : ℝ) (k : ℕ) (hk : k + 1 ≤ d)
    (u : Fin k → ℝ) : ℝ := sSup (sliceSet Qtilde α k hk u)

lemma sliceSet_eq_Icc {d : ℕ} {Qtilde : Set (Fin d → ℝ)} (hc : IsCompact Qtilde)
    (hconv : Convex ℝ Qtilde) {R : ℝ} (hcirc : Qtilde ⊆ ball2 d 0 R)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) (hk : k + 1 ≤ d)
    {u : Fin k → ℝ} (hu : u ∈ shrinkSet α (projSet Qtilde k (Nat.le_of_succ_le hk))) :
    let a := sliceLeft Qtilde α k hk u
    let b := sliceRight Qtilde α k hk u
    sliceSet Qtilde α k hk u = Set.Icc a b ∧ -R ≤ a ∧ a ≤ b ∧ b ≤ R := by
  dsimp only
  have hne := sliceSet_nonempty k hk hu
  have hcs := sliceSet_compact hc hcirc hα0 hα1 k hk u
  have hcv := sliceSet_convex hconv α k hk u
  have ha_mem : sliceLeft Qtilde α k hk u ∈ sliceSet Qtilde α k hk u := hcs.1.sInf_mem hne
  have hb_mem : sliceRight Qtilde α k hk u ∈ sliceSet Qtilde α k hk u := hcs.1.sSup_mem hne
  have hbdd_below : BddBelow (sliceSet Qtilde α k hk u) := ⟨-R, fun y hy => (hcs.2 hy).1⟩
  have hbdd_above : BddAbove (sliceSet Qtilde α k hk u) := ⟨R, fun y hy => (hcs.2 hy).2⟩
  have hab : sliceLeft Qtilde α k hk u ≤ sliceRight Qtilde α k hk u :=
    csInf_le hbdd_below hb_mem
  refine ⟨?_, (hcs.2 ha_mem).1, hab, (hcs.2 hb_mem).2⟩
  ext y
  constructor
  · intro hy
    exact ⟨csInf_le hbdd_below hy, le_csSup hbdd_above hy⟩
  · intro hy
    by_cases hEq : sliceLeft Qtilde α k hk u = sliceRight Qtilde α k hk u
    · have : y = sliceLeft Qtilde α k hk u := by linarith [hy.1, hy.2]
      rwa [this]
    · have hpos : 0 < sliceRight Qtilde α k hk u - sliceLeft Qtilde α k hk u :=
        sub_pos.mpr (lt_of_le_of_ne hab hEq)
      let θ : ℝ := (y - sliceLeft Qtilde α k hk u) /
        (sliceRight Qtilde α k hk u - sliceLeft Qtilde α k hk u)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hy.1]) (le_of_lt hpos)
      have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith [hy.2])
      have hy_eq : (1 - θ) * sliceLeft Qtilde α k hk u + θ * sliceRight Qtilde α k hk u = y := by
        dsimp only [θ]; field_simp [ne_of_gt hpos]; ring
      have h1mθ : 0 ≤ 1 - θ := by linarith
      have hmem := hcv ha_mem hb_mem h1mθ hθ0 (by ring)
      simp only [smul_eq_mul] at hmem
      rwa [hy_eq] at hmem

-- Exact partial-minimization functions hPart (indexed by remaining depth m = d - k).
noncomputable def hPart {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (κ : ℝ) (f : (Fin d → ℝ) → ℝ) :
    (m : ℕ) → (k : ℕ) → (hk : k + m = d) → (Fin k → ℝ) → ℝ
  | 0, k, hk, u => f (fun i => u ⟨i.1, by omega⟩)
  | m + 1, k, hk, u =>
      sInf ((fun y => hPart Qtilde κ f m (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u y)) ''
        sliceSet Qtilde (1 - ((m + 1 : ℕ) : ℝ) * κ) k (by omega) u)

-- Recursive approximate evaluator and point recovery using QueryProg.
noncomputable def recApprox {Score : Type} {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (κ : ℝ) (N : ℕ)
    (evalOracle : (Fin d → ℝ) → QueryProg Score ℝ) :
    (m : ℕ) → (k : ℕ) → (hk : k + m = d) → (Fin k → ℝ) → QueryProg Score ℝ
  | 0, k, hk, u => evalOracle (fun i => u ⟨i.1, by omega⟩)
  | m + 1, k, hk, u =>
      let α := 1 - ((m + 1 : ℕ) : ℝ) * κ
      let a := sliceLeft Qtilde α k (by omega) u
      let b := sliceRight Qtilde α k (by omega) u
      (trisectLoop (fun y => recApprox Qtilde κ N evalOracle m (k + 1) (by omega)
        (Fin.snoc (α := fun _ => ℝ) u y)) N a b).map Prod.snd

noncomputable def recoverPt {Score : Type} {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (κ : ℝ) (N : ℕ)
    (evalOracle : (Fin d → ℝ) → QueryProg Score ℝ) :
    (m : ℕ) → (k : ℕ) → (hk : k + m = d) → (Fin k → ℝ) → QueryProg Score (ℝ × (Fin d → ℝ))
  | 0, k, hk, u => .pure (0, fun i => u ⟨i.1, by omega⟩)
  | m + 1, k, hk, u =>
      let α := 1 - ((m + 1 : ℕ) : ℝ) * κ
      let a := sliceLeft Qtilde α k (by omega) u
      let b := sliceRight Qtilde α k (by omega) u
      (trisectLoop (fun y => recApprox Qtilde κ N evalOracle m (k + 1) (by omega)
        (Fin.snoc (α := fun _ => ℝ) u y)) N a b).bind fun res =>
          (recoverPt Qtilde κ N evalOracle m (k + 1) (by omega)
            (Fin.snoc (α := fun _ => ℝ) u res.1)).map fun sub => (res.2, sub.2)

lemma recApprox_depth {Score : Type} {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (κ : ℝ) (N : ℕ)
    (evalOracle : (Fin d → ℝ) → QueryProg Score ℝ) (B : ℕ)
    (hB : ∀ z, (evalOracle z).depth ≤ B) :
    ∀ (m k : ℕ) (hk : k + m = d) (u : Fin k → ℝ),
      (recApprox Qtilde κ N evalOracle m k hk u).depth ≤ (2 * N + 1) ^ m * B := by
  intro m
  induction m with
  | zero =>
      intro k hk u
      simp only [recApprox, pow_zero, one_mul]
      exact hB _
  | succ m' ih =>
      intro k hk u
      unfold recApprox
      rw [QueryProg.depth_map]
      let α := 1 - ((m' + 1 : ℕ) : ℝ) * κ
      have h1 := trisectLoop_depth
        (fun y => recApprox Qtilde κ N evalOracle m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u y))
        ((2 * N + 1) ^ m' * B)
        (fun y => ih (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u y))
        N (sliceLeft Qtilde α k (by omega) u) (sliceRight Qtilde α k (by omega) u)
      calc _ ≤ (2 * N + 1) * ((2 * N + 1) ^ m' * B) := h1
        _ = (2 * N + 1) ^ (m' + 1) * B := by rw [pow_succ']; ring

lemma recoverPt_depth {Score : Type} {d : ℕ} (Qtilde : Set (Fin d → ℝ)) (κ : ℝ) (N : ℕ)
    (evalOracle : (Fin d → ℝ) → QueryProg Score ℝ) (B : ℕ) (hN : 1 ≤ N)
    (hB : ∀ z, (evalOracle z).depth ≤ B) :
    ∀ (m k : ℕ) (hk : k + m = d) (u : Fin k → ℝ),
      (recoverPt Qtilde κ N evalOracle m k hk u).depth ≤ 2 * (2 * N + 1) ^ m * B := by
  intro m
  induction m with
  | zero =>
      intro k hk u
      simp [recoverPt, QueryProg.depth]
  | succ m' ih =>
      intro k hk u
      unfold recoverPt
      let α := 1 - ((m' + 1 : ℕ) : ℝ) * κ
      have htri := trisectLoop_depth
        (fun y => recApprox Qtilde κ N evalOracle m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u y))
        ((2 * N + 1) ^ m' * B)
        (fun y => recApprox_depth Qtilde κ N evalOracle B hB m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u y))
        N (sliceLeft Qtilde α k (by omega) u) (sliceRight Qtilde α k (by omega) u)
      have hsub := QueryProg.depth_bind_le
        (trisectLoop (fun y => recApprox Qtilde κ N evalOracle m' (k + 1) (by omega)
          (Fin.snoc (α := fun _ => ℝ) u y)) N (sliceLeft Qtilde α k (by omega) u)
          (sliceRight Qtilde α k (by omega) u))
        (fun res : ℝ × ℝ => (recoverPt Qtilde κ N evalOracle m' (k + 1) (by omega)
          (Fin.snoc (α := fun _ => ℝ) u res.1)).map fun sub => (res.2, sub.2))
        (2 * (2 * N + 1) ^ m' * B) (fun res => by
          rw [QueryProg.depth_map]
          exact ih (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u res.1))
      have hstep : (2 * N + 1) * ((2 * N + 1) ^ m' * B) + 2 * (2 * N + 1) ^ m' * B ≤
          2 * (2 * N + 1) ^ (m' + 1) * B := by
        have h3 : 3 ≤ 2 * N + 1 := by omega
        have hmul : (2 * N + 1 + 2) * ((2 * N + 1) ^ m' * B) ≤
            (2 * (2 * N + 1)) * ((2 * N + 1) ^ m' * B) :=
          Nat.mul_le_mul_right _ (by omega)
        calc (2 * N + 1) * ((2 * N + 1) ^ m' * B) + 2 * (2 * N + 1) ^ m' * B
            = (2 * N + 1 + 2) * ((2 * N + 1) ^ m' * B) := by ring
          _ ≤ (2 * (2 * N + 1)) * ((2 * N + 1) ^ m' * B) := hmul
          _ = 2 * (2 * N + 1) ^ (m' + 1) * B := by rw [pow_succ']; ring
      dsimp only
      calc _ ≤ (trisectLoop (fun y => recApprox Qtilde κ N evalOracle m' (k + 1) (by omega)
            (Fin.snoc (α := fun _ => ℝ) u y)) N (sliceLeft Qtilde α k (by omega) u)
            (sliceRight Qtilde α k (by omega) u)).depth + 2 * (2 * N + 1) ^ m' * B := hsub
        _ ≤ (2 * N + 1) * ((2 * N + 1) ^ m' * B) + 2 * (2 * N + 1) ^ m' * B :=
            Nat.add_le_add_right htri _
        _ ≤ 2 * (2 * N + 1) ^ (m' + 1) * B := hstep

-- Error sequence epsRec m for remaining depth m.
def epsRec (N : ℕ) (eps_in delta : ℝ) : ℕ → ℝ
  | 0 => eps_in
  | m + 1 => (2 * (N : ℝ) + 1) * epsRec N eps_in delta m + delta

lemma epsRec_nonneg (N : ℕ) {eps_in delta : ℝ} (he : 0 ≤ eps_in) (hd : 0 ≤ delta) :
    ∀ m : ℕ, 0 ≤ epsRec N eps_in delta m
  | 0 => he
  | m + 1 => add_nonneg (mul_nonneg (by positivity) (epsRec_nonneg N he hd m)) hd

lemma epsRec_le {N : ℕ} (hN : 1 ≤ N) {eps_in delta : ℝ} (_he : 0 ≤ eps_in) (hd : 0 ≤ delta) :
    ∀ m : ℕ, epsRec N eps_in delta m ≤ (2 * (N : ℝ) + 1) ^ m * (eps_in + delta) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hclosed : ∀ n : ℕ, epsRec N eps_in delta n ≤
      (2 * (N : ℝ) + 1) ^ n * eps_in + (((2 * (N : ℝ) + 1) ^ n - 1) / (2 * (N : ℝ))) * delta := by
    intro n
    induction n with
    | zero => simp [epsRec]
    | succ k ihk =>
        unfold epsRec
        have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
        have halg : (2 * (N : ℝ) + 1) * (((2 * (N : ℝ) + 1) ^ k - 1) / (2 * (N : ℝ))) + 1 =
            ((2 * (N : ℝ) + 1) ^ (k + 1) - 1) / (2 * (N : ℝ)) := by
          rw [pow_succ']
          field_simp [ne_of_gt hNpos]
          ring
        have hmul := mul_le_mul_of_nonneg_left ihk (by linarith : (0 : ℝ) ≤ 2 * (N : ℝ) + 1)
        calc (2 * (N : ℝ) + 1) * epsRec N eps_in delta k + delta
            ≤ (2 * (N : ℝ) + 1) * ((2 * (N : ℝ) + 1) ^ k * eps_in +
                (((2 * (N : ℝ) + 1) ^ k - 1) / (2 * (N : ℝ))) * delta) + delta := by linarith
          _ = (2 * (N : ℝ) + 1) ^ (k + 1) * eps_in +
                ((2 * (N : ℝ) + 1) * (((2 * (N : ℝ) + 1) ^ k - 1) / (2 * (N : ℝ))) + 1) * delta := by
              rw [pow_succ']; ring
          _ = (2 * (N : ℝ) + 1) ^ (k + 1) * eps_in +
                (((2 * (N : ℝ) + 1) ^ (k + 1) - 1) / (2 * (N : ℝ))) * delta := by rw [halg]
  intro m
  have hc := hclosed m
  have hfrac : ((2 * (N : ℝ) + 1) ^ m - 1) / (2 * (N : ℝ)) ≤ (2 * (N : ℝ) + 1) ^ m := by
    rw [div_le_iff₀ (by linarith)]
    have hpow_nn : (0 : ℝ) ≤ (2 * (N : ℝ) + 1) ^ m := by positivity
    nlinarith
  have hd_mul := mul_le_mul_of_nonneg_right hfrac hd
  have h_eq : (2 * (N : ℝ) + 1) ^ m * (eps_in + delta) =
      (2 * (N : ℝ) + 1) ^ m * eps_in + (2 * (N : ℝ) + 1) ^ m * delta := by ring
  linarith

-- Properties of exact partial minima hPart by induction on remaining depth m.
lemma hPart_props {d : ℕ} {Qtilde : Set (Fin d → ℝ)}
    (hc : IsCompact Qtilde) (hconvQ : Convex ℝ Qtilde)
    (hinsc : ball2 d 0 1 ⊆ Qtilde) {R : ℝ} (hcirc : Qtilde ⊆ ball2 d 0 R)
    {M_mu κ : ℝ} (hM : 2 < M_mu) (hκ : 0 < κ) (hdκ : (d : ℝ) * κ ≤ 1 / 4)
    {f : (Fin d → ℝ) → ℝ} (hconvf : ConvexOn ℝ Qtilde f)
    (hbd : ∀ z ∈ Qtilde, 1 ≤ f z ∧ f z ≤ M_mu) :
    ∀ (m k : ℕ) (hk : k + m = d),
      ConvexOn ℝ (shrinkSet (1 - (m : ℝ) * κ) (projSet Qtilde k (by omega))) (hPart Qtilde κ f m k hk) ∧
      (∀ u ∈ shrinkSet (1 - (m : ℝ) * κ) (projSet Qtilde k (by omega)),
        1 ≤ hPart Qtilde κ f m k hk u ∧ hPart Qtilde κ f m k hk u ≤ M_mu) := by
  intro m
  induction m with
  | zero =>
      intro k hk
      have hcast : ∀ u : Fin k → ℝ,
          u ∈ shrinkSet (1 - ((0 : ℕ) : ℝ) * κ) (projSet Qtilde k (by omega)) ↔
          (fun i : Fin d => u ⟨i.1, by omega⟩) ∈ Qtilde := by
        intro u
        simp only [Nat.cast_zero, zero_mul, sub_zero, shrinkSet, one_smul, Set.mem_image, projSet]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          have : (fun i : Fin d => projCoord k (by omega) z ⟨i.1, by omega⟩) = z := by
            funext i; rfl
          rwa [this]
        · intro hu
          refine ⟨u, ⟨fun i : Fin d => u ⟨i.1, by omega⟩, hu, ?_⟩, rfl⟩
          funext j; rfl
      constructor
      · refine ⟨shrinkSet_convex (projSet_convex hconvQ k (by omega)) _, ?_⟩
        intro u hu v hv a b ha hb hab
        have hu' := (hcast u).mp hu
        have hv' := (hcast v).mp hv
        exact hconvf.2 hu' hv' ha hb hab
      · intro u hu
        exact hbd _ ((hcast u).mp hu)
  | succ m' ih =>
      intro k hk
      have hih := ih (k + 1) (by omega)
      set α_prev : ℝ := 1 - (m' : ℝ) * κ
      set α_cur : ℝ := 1 - ((m' + 1 : ℕ) : ℝ) * κ
      have hm_le_d : ((m' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : m' + 1 ≤ d)
      have hα_cur_ge : 3 / 4 ≤ α_cur := by
        dsimp only [α_cur]
        have : ((m' + 1 : ℕ) : ℝ) * κ ≤ (d : ℝ) * κ := mul_le_mul_of_nonneg_right hm_le_d (le_of_lt hκ)
        linarith
      have hα_prev_pos : 0 < α_prev := by dsimp only [α_prev, α_cur] at *; push_cast at hα_cur_ge; linarith
      have hα_cur_eq : α_cur = α_prev - κ := by dsimp only [α_cur, α_prev]; push_cast; ring
      have hα_cur_le1 : α_cur ≤ 1 := by
        dsimp only [α_cur]
        have : 0 ≤ ((m' + 1 : ℕ) : ℝ) * κ := by positivity
        linarith
      have h0_in_proj : (0 : Fin (k + 1) → ℝ) ∈ projSet Qtilde (k + 1) (by omega) :=
        ball2_subset_projSet hinsc (k + 1) (by omega) (by simp [ball2, l2Norm_zero])
      have hsub_prev : shrinkSet α_cur (projSet Qtilde (k + 1) (by omega)) ⊆
          shrinkSet α_prev (projSet Qtilde (k + 1) (by omega)) :=
        shrinkSet_mono (projSet_convex hconvQ _ _) h0_in_proj (by linarith) (by linarith) hα_prev_pos
      have hball_prev : ∀ v ∈ shrinkSet α_cur (projSet Qtilde (k + 1) (by omega)),
          ball2 (k + 1) v κ ⊆ shrinkSet α_prev (projSet Qtilde (k + 1) (by omega)) := by
        rw [hα_cur_eq]
        exact ball2_subset_shrinkSet (projSet_convex hconvQ _ _) (ball2_subset_projSet hinsc _ _)
          hα_prev_pos hκ (by linarith)
      have hlip_prev := convex_lipschitz_on_interior (by linarith) hκ hih.1 hih.2 hsub_prev hball_prev
      have hattain : ∀ u ∈ shrinkSet α_cur (projSet Qtilde k (by omega)),
          ∃ yStar ∈ sliceSet Qtilde α_cur k (by omega) u,
            hPart Qtilde κ f (m' + 1) k hk u =
              hPart Qtilde κ f m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u yStar) ∧
            ∀ y ∈ sliceSet Qtilde α_cur k (by omega) u,
              hPart Qtilde κ f (m' + 1) k hk u ≤
                hPart Qtilde κ f m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u y) := by
        intro u hu
        have hI := sliceSet_eq_Icc hc hconvQ hcirc (by linarith) hα_cur_le1 k (by omega) hu
        have hlip1D : ∀ s ∈ Set.Icc (sliceLeft Qtilde α_cur k (by omega) u)
              (sliceRight Qtilde α_cur k (by omega) u),
            ∀ t ∈ Set.Icc (sliceLeft Qtilde α_cur k (by omega) u)
              (sliceRight Qtilde α_cur k (by omega) u),
            |hPart Qtilde κ f m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u s) -
             hPart Qtilde κ f m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u t)| ≤
            (M_mu / κ) * |s - t| := by
          intro s hs t ht
          rw [← hI.1] at hs ht
          have h1 := hlip_prev (Fin.snoc (α := fun _ => ℝ) u s) hs (Fin.snoc (α := fun _ => ℝ) u t) ht
          have hnorm : l2Norm (Fin.snoc (α := fun _ => ℝ) u s - Fin.snoc (α := fun _ => ℝ) u t) = |s - t| := by
            unfold l2Norm l2Sq
            rw [Fin.sum_univ_castSucc]
            have h0 : ∑ i : Fin k, ((Fin.snoc (α := fun _ => ℝ) u s -
                Fin.snoc (α := fun _ => ℝ) u t) i.castSucc) ^ 2 = 0 := by
              refine Finset.sum_eq_zero (fun i _ => ?_)
              simp [Fin.snoc_castSucc]
            rw [h0, zero_add]
            simp [Fin.snoc_last, Real.sqrt_sq_eq_abs]
          rwa [hnorm] at h1
        have hcont1D := continuousOn_of_lipschitz_Icc (div_nonneg (by linarith) (le_of_lt hκ)) hlip1D
        rcases exists_min_on_Icc hI.2.2.1 hcont1D with ⟨yStar, hyStar_I, hmin⟩
        have hyStar : yStar ∈ sliceSet Qtilde α_cur k (by omega) u := by rwa [hI.1]
        have heq_inf : hPart Qtilde κ f (m' + 1) k hk u =
            hPart Qtilde κ f m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u yStar) := by
          conv_lhs => unfold hPart
          apply le_antisymm
          · refine csInf_le ⟨1, ?_⟩ ⟨yStar, hyStar, rfl⟩
            rintro _ ⟨y, hy, rfl⟩
            exact (hih.2 _ (hsub_prev hy)).1
          · refine le_csInf ⟨_, ⟨yStar, hyStar, rfl⟩⟩ ?_
            rintro _ ⟨y, hy, rfl⟩
            exact hmin y (by rwa [← hI.1])
        refine ⟨yStar, hyStar, heq_inf, fun y hy => ?_⟩
        rw [heq_inf]
        exact hmin y (by rwa [← hI.1])
      constructor
      · refine ⟨shrinkSet_convex (projSet_convex hconvQ k (by omega)) _, ?_⟩
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        rcases hattain u₁ hu₁ with ⟨y₁, hy₁, heq₁, _⟩
        rcases hattain u₂ hu₂ with ⟨y₂, hy₂, heq₂, _⟩
        have hu_comb : a • u₁ + b • u₂ ∈ shrinkSet α_cur (projSet Qtilde k (by omega)) :=
          shrinkSet_convex (projSet_convex hconvQ k (by omega)) _ hu₁ hu₂ ha hb hab
        rcases hattain (a • u₁ + b • u₂) hu_comb with ⟨_, _, _, hle_all⟩
        have hy_comb : a * y₁ + b * y₂ ∈ sliceSet Qtilde α_cur k (by omega) (a • u₁ + b • u₂) := by
          show Fin.snoc (α := fun _ => ℝ) (a • u₁ + b • u₂) (a * y₁ + b * y₂) ∈
            shrinkSet α_cur (projSet Qtilde (k + 1) (by omega))
          have hsnoc : Fin.snoc (α := fun _ => ℝ) (a • u₁ + b • u₂) (a * y₁ + b * y₂) =
              a • Fin.snoc (α := fun _ => ℝ) u₁ y₁ + b • Fin.snoc (α := fun _ => ℝ) u₂ y₂ := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc]
          rw [hsnoc]
          exact shrinkSet_convex (projSet_convex hconvQ (k + 1) (by omega)) _ hy₁ hy₂ ha hb hab
        have hstep1 := hle_all (a * y₁ + b * y₂) hy_comb
        have hsnoc : Fin.snoc (α := fun _ => ℝ) (a • u₁ + b • u₂) (a * y₁ + b * y₂) =
            a • Fin.snoc (α := fun _ => ℝ) u₁ y₁ + b • Fin.snoc (α := fun _ => ℝ) u₂ y₂ := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc]
        rw [hsnoc] at hstep1
        have hstep2 := hih.1.2 (hsub_prev hy₁) (hsub_prev hy₂) ha hb hab
        rw [heq₁, heq₂]
        exact le_trans hstep1 hstep2
      · intro u hu
        rcases hattain u hu with ⟨yStar, hyStar, heq, _⟩
        rw [heq]
        exact hih.2 _ (hsub_prev hyStar)

-- Relation between hPart d 0 rfl Fin.elim0 and sInf (f '' Qtilde).
lemma hPart_zero_bounds {d : ℕ} {Qtilde : Set (Fin d → ℝ)}
    (hc : IsCompact Qtilde) (hconvQ : Convex ℝ Qtilde)
    (hinsc : ball2 d 0 1 ⊆ Qtilde) {R : ℝ} (hcirc : Qtilde ⊆ ball2 d 0 R)
    {M_mu κ : ℝ} (hM : 2 < M_mu) (hκ : 0 < κ) (hdκ : (d : ℝ) * κ ≤ 1 / 4)
    {f : (Fin d → ℝ) → ℝ} (hconvf : ConvexOn ℝ Qtilde f)
    (hbd : ∀ z ∈ Qtilde, 1 ≤ f z ∧ f z ≤ M_mu) :
    sInf (f '' Qtilde) ≤ hPart Qtilde κ f d 0 (zero_add d) Fin.elim0 ∧
    hPart Qtilde κ f d 0 (zero_add d) Fin.elim0 ≤ sInf (f '' Qtilde) + (d : ℝ) * κ * M_mu := by
  have h0_mem : (0 : Fin d → ℝ) ∈ Qtilde := hinsc (by simp [ball2, l2Norm_zero])
  have hQne : Qtilde.Nonempty := ⟨0, h0_mem⟩
  have hprops := hPart_props hc hconvQ hinsc hcirc hM hκ hdκ hconvf hbd
  -- Lower bound: by induction on m, every u in shrinkSet (1 - m*k) Q_k has sInf(f '' Qtilde) <= hPart m k u.
  have hlb_all : ∀ (m k : ℕ) (hk : k + m = d) (u : Fin k → ℝ),
      u ∈ shrinkSet (1 - (m : ℝ) * κ) (projSet Qtilde k (by omega)) →
      sInf (f '' Qtilde) ≤ hPart Qtilde κ f m k hk u := by
    intro m
    induction m with
    | zero =>
        intro k hk u hu
        unfold hPart
        rcases hu with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hz_eq : (fun i : Fin d => ((1 - ((0 : ℕ) : ℝ) * κ) • projCoord k (by omega) z)
            ⟨i.1, by omega⟩) = z := by
          funext i; simp [projCoord]
        rw [hz_eq]
        exact csInf_le ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact (hbd w hw).1⟩ ⟨z, hz, rfl⟩
    | succ m' ih =>
        intro k hk u hu
        have hne := sliceSet_nonempty k (by omega) hu
        unfold hPart
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        have hm_le_d : ((m' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : m' + 1 ≤ d)
        have hα_cur_nn : 0 ≤ 1 - ((m' + 1 : ℕ) : ℝ) * κ := by
          have : ((m' + 1 : ℕ) : ℝ) * κ ≤ (d : ℝ) * κ :=
            mul_le_mul_of_nonneg_right hm_le_d (le_of_lt hκ)
          linarith
        have hα_prev_pos : 0 < 1 - (m' : ℝ) * κ := by push_cast at hα_cur_nn; linarith
        have h0_proj : (0 : Fin (k + 1) → ℝ) ∈ projSet Qtilde (k + 1) (by omega) :=
          ball2_subset_projSet hinsc (k + 1) (by omega) (by simp [ball2, l2Norm_zero])
        have hsub := shrinkSet_mono (projSet_convex hconvQ _ _) h0_proj hα_cur_nn
          (by push_cast; linarith) hα_prev_pos
        exact ih (k + 1) (by omega) _ (hsub hy)
  -- Upper bound: for every z in Qtilde, hPart m k (proj_k ((1 - d*κ) • z)) <= f ((1 - d*κ) • z).
  have hub_all : ∀ (z : Fin d → ℝ) (hz : z ∈ Qtilde),
      ∀ (m k : ℕ) (hk : k + m = d),
        hPart Qtilde κ f m k hk (projCoord k (by omega) ((1 - (d : ℝ) * κ) • z)) ≤
          f ((1 - (d : ℝ) * κ) • z) := by
    intro z hz m
    induction m with
    | zero =>
        intro k hk
        unfold hPart
        have heq : (fun i : Fin d => projCoord k (by omega) ((1 - (d : ℝ) * κ) • z) ⟨i.1, by omega⟩) =
            (1 - (d : ℝ) * κ) • z := by
          funext i; rfl
        rw [heq]
    | succ m' ih =>
        intro k hk
        set w := (1 - (d : ℝ) * κ) • z
        have hmem_slice : w ⟨k, by omega⟩ ∈
            sliceSet Qtilde (1 - ((m' + 1 : ℕ) : ℝ) * κ) k (by omega) (projCoord k (by omega) w) := by
          show Fin.snoc (α := fun _ => ℝ) (projCoord k (by omega) w) (w ⟨k, by omega⟩) ∈
            shrinkSet (1 - ((m' + 1 : ℕ) : ℝ) * κ) (projSet Qtilde (k + 1) (by omega))
          rw [projCoord_snoc_init k (by omega) w]
          have hmem_d : projCoord (k + 1) (by omega) w ∈
              shrinkSet (1 - (d : ℝ) * κ) (projSet Qtilde (k + 1) (by omega)) :=
            ⟨projCoord (k + 1) (by omega) z, ⟨z, hz, rfl⟩, rfl⟩
          have hm_le_d : ((m' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : m' + 1 ≤ d)
          have h0_proj : (0 : Fin (k + 1) → ℝ) ∈ projSet Qtilde (k + 1) (by omega) :=
            ball2_subset_projSet hinsc (k + 1) (by omega) (by simp [ball2, l2Norm_zero])
          have hle_α : 1 - (d : ℝ) * κ ≤ 1 - ((m' + 1 : ℕ) : ℝ) * κ := by
            have := mul_le_mul_of_nonneg_right hm_le_d (le_of_lt hκ)
            linarith
          exact shrinkSet_mono (projSet_convex hconvQ _ _) h0_proj (by linarith) hle_α (by linarith) hmem_d
        have hsnoc_eq : Fin.snoc (α := fun _ => ℝ) (projCoord k (by omega) w) (w ⟨k, by omega⟩) =
            projCoord (k + 1) (by omega) w := projCoord_snoc_init k (by omega) w
        have hbdd_b : BddBelow ((fun y => hPart Qtilde κ f m' (k + 1) (by omega)
              (Fin.snoc (α := fun _ => ℝ) (projCoord k (by omega) w) y)) ''
            sliceSet Qtilde (1 - ((m' + 1 : ℕ) : ℝ) * κ) k (by omega) (projCoord k (by omega) w)) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          have hm_le_d : ((m' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : m' + 1 ≤ d)
          have hα_cur_nn : 0 ≤ 1 - ((m' + 1 : ℕ) : ℝ) * κ := by
            have := mul_le_mul_of_nonneg_right hm_le_d (le_of_lt hκ); linarith
          have hα_prev_pos : 0 < 1 - (m' : ℝ) * κ := by push_cast at hα_cur_nn; linarith
          have h0_proj : (0 : Fin (k + 1) → ℝ) ∈ projSet Qtilde (k + 1) (by omega) :=
            ball2_subset_projSet hinsc (k + 1) (by omega) (by simp [ball2, l2Norm_zero])
          have hsub := shrinkSet_mono (projSet_convex hconvQ _ _) h0_proj hα_cur_nn
            (by push_cast; linarith) hα_prev_pos
          exact ((hprops m' (k + 1) (by omega)).2 _ (hsub hy)).1
        unfold hPart
        calc sInf _ ≤ hPart Qtilde κ f m' (k + 1) (by omega)
              (Fin.snoc (α := fun _ => ℝ) (projCoord k (by omega) w) (w ⟨k, by omega⟩)) :=
              csInf_le hbdd_b ⟨w ⟨k, by omega⟩, hmem_slice, rfl⟩
          _ = hPart Qtilde κ f m' (k + 1) (by omega) (projCoord (k + 1) (by omega) w) := by
              rw [hsnoc_eq]
          _ ≤ f w := ih (k + 1) (by omega)
  constructor
  · have h0_in : Fin.elim0 ∈ shrinkSet (1 - (d : ℝ) * κ) (projSet Qtilde 0 (Nat.zero_le d)) :=
      ⟨Fin.elim0, ⟨0, h0_mem, by funext i; exact Fin.elim0 i⟩, by funext i; exact Fin.elim0 i⟩
    exact hlb_all d 0 (zero_add d) Fin.elim0 h0_in
  · have hle_all : ∀ z ∈ Qtilde,
        hPart Qtilde κ f d 0 (zero_add d) Fin.elim0 - (d : ℝ) * κ * M_mu ≤ f z := by
      intro z hz
      have h1 := hub_all z hz d 0 (zero_add d)
      have helim : projCoord 0 (Nat.zero_le d) ((1 - (d : ℝ) * κ) • z) = Fin.elim0 := by
        funext i; exact Fin.elim0 i
      rw [helim] at h1
      have h1md : 0 ≤ 1 - (d : ℝ) * κ := by linarith
      have hdκ_nn : 0 ≤ (d : ℝ) * κ := by positivity
      have hcv := hconvf.2 hz h0_mem h1md hdκ_nn (by ring)
      simp only [smul_eq_mul, smul_zero, add_zero] at hcv
      have hf0 : f 0 ≤ M_mu := (hbd 0 h0_mem).2
      have hfz : 0 ≤ f z := by linarith [(hbd z hz).1]
      nlinarith
    have hinf := le_csInf (hQne.image f) (by rintro _ ⟨z, hz, rfl⟩; exact hle_all z hz)
    linarith

-- Main induction for recApprox and recoverPt correctness (Lemma 4.4 core).
lemma recApprox_and_recoverPt_correct {Score : Type} (O : Score → Bool)
    {d : ℕ} {Qtilde : Set (Fin d → ℝ)}
    (hc : IsCompact Qtilde) (hconvQ : Convex ℝ Qtilde)
    (hinsc : ball2 d 0 1 ⊆ Qtilde) {R : ℝ} (hcirc : Qtilde ⊆ ball2 d 0 R)
    {M_mu κ eps_in : ℝ} (hM : 2 < M_mu) (hκ : 0 < κ) (hdκ : (d : ℝ) * κ ≤ 1 / 4)
    (heps : 0 ≤ eps_in) (N : ℕ)
    {f : (Fin d → ℝ) → ℝ} (hconvf : ConvexOn ℝ Qtilde f)
    (hbd : ∀ z ∈ Qtilde, 1 ≤ f z ∧ f z ≤ M_mu)
    (evalOracle : (Fin d → ℝ) → QueryProg Score ℝ)
    (happrox : ∀ z ∈ Qtilde, |(evalOracle z).eval O - f z| ≤ eps_in) :
    let delta : ℝ := (M_mu / κ) * R * (2 / 3 : ℝ) ^ N
    ∀ (m k : ℕ) (hk : k + m = d) (u : Fin k → ℝ),
      u ∈ shrinkSet (1 - (m : ℝ) * κ) (projSet Qtilde k (by omega)) →
      |(recApprox Qtilde κ N evalOracle m k hk u).eval O - hPart Qtilde κ f m k hk u| ≤
        epsRec N eps_in delta m ∧
      (let res := (recoverPt Qtilde κ N evalOracle m k hk u).eval O
       res.2 ∈ Qtilde ∧
       f res.2 ≤ hPart Qtilde κ f m k hk u + (epsRec N eps_in delta m - eps_in) ∧
       (0 < m → res.1 = (recApprox Qtilde κ N evalOracle m k hk u).eval O)) := by
  intro delta m
  have hprops := hPart_props hc hconvQ hinsc hcirc hM hκ hdκ hconvf hbd
  have hRnn : 0 ≤ R := by
    have h0 : (0 : Fin d → ℝ) ∈ Qtilde := hinsc (by simp [ball2, l2Norm_zero])
    exact le_trans (l2Norm_nonneg 0) (by simpa [ball2] using hcirc h0)
  have hdelta_nn : 0 ≤ delta := by positivity
  induction m with
  | zero =>
      intro k hk u hu
      have hz_mem : (fun i : Fin d => u ⟨i.1, by omega⟩) ∈ Qtilde := by
        rcases hu with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have : (fun i : Fin d => ((1 - ((0 : ℕ) : ℝ) * κ) • projCoord k (by omega) z)
            ⟨i.1, by omega⟩) = z := by
          funext i; simp [projCoord]
        rwa [this]
      refine ⟨?_, hz_mem, ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
      · exact happrox _ hz_mem
      · simp [recoverPt, QueryProg.eval, hPart, epsRec]
  | succ m' ih =>
      intro k hk u hu
      set α_prev : ℝ := 1 - (m' : ℝ) * κ
      set α_cur : ℝ := 1 - ((m' + 1 : ℕ) : ℝ) * κ
      have hm_le_d : ((m' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : m' + 1 ≤ d)
      have hα_cur_ge : 3 / 4 ≤ α_cur := by
        dsimp only [α_cur]
        have := mul_le_mul_of_nonneg_right hm_le_d (le_of_lt hκ); linarith
      have hα_prev_pos : 0 < α_prev := by dsimp only [α_prev, α_cur] at *; push_cast at hα_cur_ge; linarith
      have hα_cur_eq : α_cur = α_prev - κ := by dsimp only [α_cur, α_prev]; push_cast; ring
      have hα_cur_le1 : α_cur ≤ 1 := by
        dsimp only [α_cur]
        have : 0 ≤ ((m' + 1 : ℕ) : ℝ) * κ := by positivity
        linarith
      have h0_proj : (0 : Fin (k + 1) → ℝ) ∈ projSet Qtilde (k + 1) (by omega) :=
        ball2_subset_projSet hinsc (k + 1) (by omega) (by simp [ball2, l2Norm_zero])
      have hsub_prev : shrinkSet α_cur (projSet Qtilde (k + 1) (by omega)) ⊆
          shrinkSet α_prev (projSet Qtilde (k + 1) (by omega)) :=
        shrinkSet_mono (projSet_convex hconvQ _ _) h0_proj (by linarith) (by linarith) hα_prev_pos
      have hball_prev : ∀ v ∈ shrinkSet α_cur (projSet Qtilde (k + 1) (by omega)),
          ball2 (k + 1) v κ ⊆ shrinkSet α_prev (projSet Qtilde (k + 1) (by omega)) := by
        rw [hα_cur_eq]
        exact ball2_subset_shrinkSet (projSet_convex hconvQ _ _) (ball2_subset_projSet hinsc _ _)
          hα_prev_pos hκ (by linarith)
      have hih_prop := hprops m' (k + 1) (by omega)
      have hlip_prev := convex_lipschitz_on_interior (by linarith) hκ hih_prop.1 hih_prop.2 hsub_prev hball_prev
      have hI := sliceSet_eq_Icc hc hconvQ hcirc (by linarith) hα_cur_le1 k (by omega) hu
      set a := sliceLeft Qtilde α_cur k (by omega) u
      set b := sliceRight Qtilde α_cur k (by omega) u
      let g : ℝ → ℝ := fun y => hPart Qtilde κ f m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u y)
      have hg_conv : ConvexOn ℝ (Set.Icc a b) g := by
        refine ⟨convex_Icc a b, ?_⟩
        intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hcsum
        rw [← hI.1] at hy₁ hy₂
        have hsnoc : Fin.snoc (α := fun _ => ℝ) u (c₁ * y₁ + c₂ * y₂) =
            c₁ • Fin.snoc (α := fun _ => ℝ) u y₁ + c₂ • Fin.snoc (α := fun _ => ℝ) u y₂ := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j
            simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have : u j = (c₁ + c₂) * u j := by rw [hcsum, one_mul]
            linarith
        dsimp only [g]
        simp only [smul_eq_mul]
        rw [hsnoc]
        exact hih_prop.1.2 (hsub_prev hy₁) (hsub_prev hy₂) hc₁ hc₂ hcsum
      have hg_lip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |g s - g t| ≤ (M_mu / κ) * |s - t| := by
        intro s hs t ht
        rw [← hI.1] at hs ht
        have h1 := hlip_prev (Fin.snoc (α := fun _ => ℝ) u s) hs (Fin.snoc (α := fun _ => ℝ) u t) ht
        have hnorm : l2Norm (Fin.snoc (α := fun _ => ℝ) u s - Fin.snoc (α := fun _ => ℝ) u t) = |s - t| := by
          unfold l2Norm l2Sq
          rw [Fin.sum_univ_castSucc]
          have h0 : ∑ i : Fin k, ((Fin.snoc (α := fun _ => ℝ) u s -
              Fin.snoc (α := fun _ => ℝ) u t) i.castSucc) ^ 2 = 0 := by
            refine Finset.sum_eq_zero (fun i _ => ?_)
            simp [Fin.snoc_castSucc]
          rw [h0, zero_add]
          simp [Fin.snoc_last, Real.sqrt_sq_eq_abs]
        rwa [hnorm] at h1
      have hM_pos : 0 < M_mu := by linarith
      have hdelta_nn' : 0 ≤ delta := by positivity
      have heps_m'_nn : 0 ≤ epsRec N eps_in delta m' :=
        epsRec_nonneg N heps hdelta_nn' m'
      have hg_approx : ∀ t ∈ Set.Icc a b,
          |(recApprox Qtilde κ N evalOracle m' (k + 1) (by omega)
            (Fin.snoc (α := fun _ => ℝ) u t)).eval O - g t| ≤ epsRec N eps_in delta m' := by
        intro t ht
        rw [← hI.1] at ht
        exact (ih (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u t) (hsub_prev ht)).1
      have htri := trisectLoop_correct O
        (fun y => recApprox Qtilde κ N evalOracle m' (k + 1) (by omega) (Fin.snoc (α := fun _ => ℝ) u y))
        hI.2.2.1 (div_nonneg (by linarith) (le_of_lt hκ)) heps_m'_nn hg_conv hg_lip hg_approx
        N a b (le_refl a) hI.2.2.1 (le_refl b)
      set triRes := (trisectLoop (fun y => recApprox Qtilde κ N evalOracle m' (k + 1) (by omega)
        (Fin.snoc (α := fun _ => ℝ) u y)) N a b).eval O
      have hcont := continuousOn_of_lipschitz_Icc (div_nonneg (by linarith) (le_of_lt hκ)) hg_lip
      rcases exists_min_on_Icc hI.2.2.1 hcont with ⟨yMin, hyMin, hmin⟩
      have hhPart_eq : hPart Qtilde κ f (m' + 1) k hk u = g yMin := by
        unfold hPart
        rw [hI.1]
        apply le_antisymm
        · refine csInf_le ⟨1, ?_⟩ ⟨yMin, hyMin, rfl⟩
          rintro _ ⟨y, hy, rfl⟩
          have hy' : y ∈ sliceSet Qtilde α_cur k (by omega) u := by rwa [hI.1]
          exact (hih_prop.2 _ (hsub_prev hy')).1
        · refine le_csInf ⟨g yMin, ⟨yMin, hyMin, rfl⟩⟩ ?_
          rintro _ ⟨y, hy, rfl⟩
          exact hmin y hy
      have hlen_le : (M_mu / κ) * (b - a) / 2 * (2 / 3 : ℝ) ^ N ≤ delta := by
        have hba : (b - a) / 2 ≤ R := by linarith [hI.2.1, hI.2.2.2]
        have h1 : (M_mu / κ) * (b - a) / 2 = (M_mu / κ) * ((b - a) / 2) := by ring
        rw [h1]
        have h2 : (M_mu / κ) * ((b - a) / 2) ≤ (M_mu / κ) * R :=
          mul_le_mul_of_nonneg_left hba (div_nonneg (by linarith) (le_of_lt hκ))
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have hrec_ev : (recApprox Qtilde κ N evalOracle (m' + 1) k hk u).eval O = triRes.2 := by
        unfold recApprox
        rw [QueryProg.eval_map]
      have hrec_err : |triRes.2 - hPart Qtilde κ f (m' + 1) k hk u| ≤ epsRec N eps_in delta (m' + 1) := by
        rw [hhPart_eq]
        have h1 := htri.2.2 yMin hyMin hmin
        unfold epsRec
        linarith
      have hyHat_mem : Fin.snoc (α := fun _ => ℝ) u triRes.1 ∈
          shrinkSet α_prev (projSet Qtilde (k + 1) (by omega)) := by
        have hmem_cur : triRes.1 ∈ sliceSet Qtilde α_cur k (by omega) u := by
          rw [hI.1]; exact htri.1
        exact hsub_prev hmem_cur
      have hsub_ih := ih (k + 1) (by omega) (Fin.snoc u triRes.1) hyHat_mem
      have hrecPt_ev : (recoverPt Qtilde κ N evalOracle (m' + 1) k hk u).eval O =
          (triRes.2, ((recoverPt Qtilde κ N evalOracle m' (k + 1) (by omega)
            (Fin.snoc (α := fun _ => ℝ) u triRes.1)).eval O).2) := by
        conv_lhs => unfold recoverPt
        rw [QueryProg.eval_bind, QueryProg.eval_map]
      refine ⟨by rwa [hrec_ev], ?_, ?_, ?_⟩
      · rw [hrecPt_ev]; exact hsub_ih.2.1
      · rw [hrecPt_ev]
        have h1 := hsub_ih.2.2.1
        have h2 := htri.2.1 yMin hyMin
        rw [hhPart_eq]
        unfold epsRec
        linarith
      · intro _
        rw [hrecPt_ev, hrec_ev]

-- Complete Lemma 4.4 wrapper via a bundled RoundedBody (avoids duplicate Classical.choose).
inductive RoundedBody (D : ℕ) (Q : Set (Fin D → ℝ)) where
  | singleton (x0 : Fin D → ℝ) (hx0 : x0 ∈ Q) (huniq : ∀ x ∈ Q, x = x0)
  | full (d : ℕ) (hd_pos : 0 < d) (hd_le : d ≤ D)
      (fwd : (Fin d → ℝ) → (Fin D → ℝ)) (Qtilde : Set (Fin d → ℝ))
      (haff : ∀ z₁ z₂ (a b : ℝ), a + b = 1 → fwd (a • z₁ + b • z₂) = a • fwd z₁ + b • fwd z₂)
      (hpre : Qtilde = fwd ⁻¹' Q)
      (himg : fwd '' Qtilde = Q)
      (hcomp : IsCompact Qtilde)
      (hconv : Convex ℝ Qtilde)
      (hinsc : ball2 d 0 1 ⊆ Qtilde)
      (hcirc : Qtilde ⊆ ball2 d 0 ((d : ℝ) * (d + 2)))

noncomputable def chooseRounding {D : ℕ} {Q : Set (Fin D → ℝ)}
    (hQne : Q.Nonempty) (hQcomp : IsCompact Q) (hQconv : Convex ℝ Q) : RoundedBody D Q := by
  classical
  have hround := exists_simplex_rounding hQne hQcomp hQconv
  let d := Classical.choose hround
  have hd_le : d ≤ D := Classical.choose (Classical.choose_spec hround)
  have hspec := Classical.choose_spec (Classical.choose_spec hround)
  exact
    if h0 : d = 0 then
      have hsing := (hspec.resolve_right (fun h => by have := h.1; omega)).2
      RoundedBody.singleton (Classical.choose hsing) (Classical.choose_spec hsing).1
        (Classical.choose_spec hsing).2
    else
      have hpos_spec := hspec.resolve_left (fun h => h0 h.1)
      let fwd := Classical.choose hpos_spec.2
      have hfwd_ex := Classical.choose_spec hpos_spec.2
      let Qtilde := Classical.choose hfwd_ex
      have hprops := Classical.choose_spec hfwd_ex
      RoundedBody.full d hpos_spec.1 hd_le fwd Qtilde hprops.1 hprops.2.2.2.1 hprops.2.2.2.2.1
        hprops.2.2.2.2.2.1 hprops.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.1 hprops.2.2.2.2.2.2.2.2

noncomputable def kappaParam (Dmax : ℕ) (M_mu : ℝ) (T : ℕ) : ℝ :=
  1 / (2 * (Dmax : ℝ) * M_mu * (T : ℝ))

noncomputable def lipParam (Dmax : ℕ) (M_mu : ℝ) (T : ℕ) : ℝ :=
  M_mu / kappaParam Dmax M_mu T

noncomputable def deltaParam (Dmax : ℕ) (M_mu : ℝ) (T N : ℕ) : ℝ :=
  lipParam Dmax M_mu T * ((Dmax : ℝ) * ((Dmax : ℝ) + 2)) * (2 / 3 : ℝ) ^ N

noncomputable def recMinProg {Score : Type} {D : ℕ}
    (Q : Set (Fin D → ℝ)) (hQne : Q.Nonempty) (hQcomp : IsCompact Q) (hQconv : Convex ℝ Q)
    (Dmax T N : ℕ) (M_mu : ℝ)
    (evalOracle : (Fin D → ℝ) → QueryProg Score ℝ) : QueryProg Score (ℝ × (Fin D → ℝ)) :=
  match chooseRounding hQne hQcomp hQconv with
  | .singleton x0 _ _ => (evalOracle x0).map (fun v => (v, x0))
  | .full d _ _ fwd Qtilde _ _ _ _ _ _ _ =>
      (recoverPt Qtilde (kappaParam Dmax M_mu T) N (fun z => evalOracle (fwd z))
        d 0 (zero_add d) Fin.elim0).map (fun res => (res.1, fwd res.2))

lemma recMinProg_depth {Score : Type} {D Dmax T N : ℕ} (hD : D ≤ Dmax) (hN : 1 ≤ N)
    (M_mu : ℝ) {Q : Set (Fin D → ℝ)}
    (hQne : Q.Nonempty) (hQcomp : IsCompact Q) (hQconv : Convex ℝ Q)
    (evalOracle : (Fin D → ℝ) → QueryProg Score ℝ) (B : ℕ)
    (hB : ∀ x, (evalOracle x).depth ≤ B) :
    (recMinProg Q hQne hQcomp hQconv Dmax T N M_mu evalOracle).depth ≤
      2 * (2 * N + 1) ^ Dmax * B := by
  unfold recMinProg
  cases hrb : chooseRounding hQne hQcomp hQconv with
  | singleton x0 _ _ =>
      rw [QueryProg.depth_map]
      have hpow : 1 ≤ (2 * N + 1) ^ Dmax := Nat.one_le_pow _ _ (by omega)
      have h1 := hB x0
      calc _ ≤ 1 * B := by simpa using h1
        _ ≤ 2 * (2 * N + 1) ^ Dmax * B := Nat.mul_le_mul_right B (by omega)
  | full d _ hd_le_D fwd Qtilde _ _ _ _ _ _ _ =>
      rw [QueryProg.depth_map]
      have hd_le : d ≤ Dmax := le_trans hd_le_D hD
      have hrec := recoverPt_depth Qtilde (kappaParam Dmax M_mu T) N
        (fun z => evalOracle (fwd z)) B hN (fun z => hB (fwd z)) d 0 (zero_add d) Fin.elim0
      have hpow_le : (2 * N + 1) ^ d ≤ (2 * N + 1) ^ Dmax :=
        Nat.pow_le_pow_right (by omega) hd_le
      calc _ ≤ 2 * (2 * N + 1) ^ d * B := hrec
        _ ≤ 2 * (2 * N + 1) ^ Dmax * B :=
          Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hpow_le)

lemma recMinProg_correct {Score : Type} (O : Score → Bool)
    {D Dmax T N : ℕ} (hD : D ≤ Dmax) (hDmax : 1 ≤ Dmax) (hT : 1 ≤ T) (hN : 1 ≤ N)
    {M_mu eps_in : ℝ} (hM : 2 < M_mu) (heps : 0 ≤ eps_in)
    {Q : Set (Fin D → ℝ)} (hQne : Q.Nonempty) (hQcomp : IsCompact Q) (hQconv : Convex ℝ Q)
    {f : (Fin D → ℝ) → ℝ} (hconvf : ConvexOn ℝ Q f)
    (hbd : ∀ x ∈ Q, 1 ≤ f x ∧ f x ≤ M_mu)
    (evalOracle : (Fin D → ℝ) → QueryProg Score ℝ)
    (happrox : ∀ x ∈ Q, |(evalOracle x).eval O - f x| ≤ eps_in) :
    let res := (recMinProg Q hQne hQcomp hQconv Dmax T N M_mu evalOracle).eval O
    let vQ := sInf (f '' Q)
    let eps0 := (2 * (N : ℝ) + 1) ^ Dmax * (eps_in + deltaParam Dmax M_mu T N)
    res.2 ∈ Q ∧
    vQ - eps0 ≤ res.1 ∧
    res.1 ≤ vQ + 1 / (2 * (T : ℝ)) + eps0 ∧
    f res.2 ≤ vQ + 1 / (2 * (T : ℝ)) + eps0 ∧
    f res.2 ≤ res.1 + 2 * eps0 := by
  dsimp only
  have hDmax_pos : (0 : ℝ) < (Dmax : ℝ) := Nat.cast_pos.mpr hDmax
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hMpos : 0 < M_mu := by linarith
  have hκ_pos : 0 < kappaParam Dmax M_mu T := by unfold kappaParam; positivity
  have hdelta_nn : 0 ≤ deltaParam Dmax M_mu T N := by
    unfold deltaParam lipParam; positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 * (N : ℝ) + 1) ^ Dmax := one_le_pow₀ (by linarith)
  have heps_le_eps0 : eps_in ≤ (2 * (N : ℝ) + 1) ^ Dmax * (eps_in + deltaParam Dmax M_mu T N) := by
    nlinarith
  have heps0_nn : 0 ≤ (2 * (N : ℝ) + 1) ^ Dmax * (eps_in + deltaParam Dmax M_mu T N) := by
    nlinarith
  unfold recMinProg
  cases hrb : chooseRounding hQne hQcomp hQconv with
  | singleton x0 hx0_mem huniq =>
      rw [QueryProg.eval_map]
      dsimp only
      have hQ_eq : Q = {x0} := by
        ext x
        constructor
        · intro hx; exact Set.mem_singleton_iff.mpr (huniq x hx)
        · rintro rfl; exact hx0_mem
      have hvQ : sInf (f '' Q) = f x0 := by
        rw [hQ_eq, Set.image_singleton, csInf_singleton]
      have hap := abs_le.mp (happrox x0 hx0_mem)
      have hinvT : (0 : ℝ) ≤ 1 / (2 * (T : ℝ)) := by positivity
      rw [hvQ]
      exact ⟨hx0_mem, by linarith, by linarith, by linarith, by linarith⟩
  | full d hd_pos hd_le_D fwd Qtilde hfwd_aff hQt_pre hQt_img hQt_comp hQt_conv hQt_insc hQt_circ =>
      rw [QueryProg.eval_map]
      dsimp only
      have hd_le : d ≤ Dmax := le_trans hd_le_D hD
      let ft : (Fin d → ℝ) → ℝ := fun z => f (fwd z)
      have hft_conv : ConvexOn ℝ Qtilde ft := by
        refine ⟨hQt_conv, ?_⟩
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        dsimp only [ft]
        rw [hfwd_aff z₁ z₂ a b hab]
        have hz₁' : fwd z₁ ∈ Q := by rw [hQt_pre] at hz₁; exact hz₁
        have hz₂' : fwd z₂ ∈ Q := by rw [hQt_pre] at hz₂; exact hz₂
        exact hconvf.2 hz₁' hz₂' ha hb hab
      have hft_bd : ∀ z ∈ Qtilde, 1 ≤ ft z ∧ ft z ≤ M_mu := by
        intro z hz
        rw [hQt_pre] at hz
        exact hbd (fwd z) hz
      have hft_approx : ∀ z ∈ Qtilde, |(evalOracle (fwd z)).eval O - ft z| ≤ eps_in := by
        intro z hz
        rw [hQt_pre] at hz
        exact happrox (fwd z) hz
      have himg_eq : ft '' Qtilde = f '' Q := by
        rw [← hQt_img, Set.image_image]
      have hd_real_le : (d : ℝ) ≤ (Dmax : ℝ) := by exact_mod_cast hd_le
      have hR_le : (d : ℝ) * ((d : ℝ) + 2) ≤ (Dmax : ℝ) * ((Dmax : ℝ) + 2) := by
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
      have hQt_circ' : Qtilde ⊆ ball2 d 0 ((Dmax : ℝ) * ((Dmax : ℝ) + 2)) :=
        fun z hz => le_trans (hQt_circ hz) hR_le
      have hdκ_le : (d : ℝ) * kappaParam Dmax M_mu T ≤ 1 / 4 := by
        unfold kappaParam
        have h1 : (d : ℝ) / (2 * (Dmax : ℝ) * M_mu * (T : ℝ)) ≤
            (Dmax : ℝ) / (2 * (Dmax : ℝ) * M_mu * (T : ℝ)) :=
          div_le_div_of_nonneg_right hd_real_le (by positivity)
        have h2 : (Dmax : ℝ) / (2 * (Dmax : ℝ) * M_mu * (T : ℝ)) = 1 / (2 * M_mu * (T : ℝ)) := by
          field_simp [ne_of_gt hDmax_pos]
        have h3 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
        have h4 : 1 / (2 * M_mu * (T : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        calc (d : ℝ) * (1 / (2 * (Dmax : ℝ) * M_mu * (T : ℝ)))
            = (d : ℝ) / (2 * (Dmax : ℝ) * M_mu * (T : ℝ)) := by ring
          _ ≤ 1 / 4 := by linarith
      have hdκM_le : (d : ℝ) * kappaParam Dmax M_mu T * M_mu ≤ 1 / (2 * (T : ℝ)) := by
        unfold kappaParam
        have h1 : (d : ℝ) * (1 / (2 * (Dmax : ℝ) * M_mu * (T : ℝ))) * M_mu =
            ((d : ℝ) / (Dmax : ℝ)) * (1 / (2 * (T : ℝ))) := by
          field_simp [ne_of_gt hDmax_pos, show M_mu ≠ 0 by linarith, ne_of_gt hT_pos]
        rw [h1]
        have h2 : (d : ℝ) / (Dmax : ℝ) ≤ 1 := (div_le_one hDmax_pos).mpr hd_real_le
        have h3 : (0 : ℝ) ≤ 1 / (2 * (T : ℝ)) := by positivity
        nlinarith
      have hh0 := hPart_zero_bounds hQt_comp hQt_conv hQt_insc hQt_circ' hM hκ_pos hdκ_le hft_conv hft_bd
      rw [himg_eq] at hh0
      have h0_mem : (0 : Fin d → ℝ) ∈ Qtilde := hQt_insc (by simp [ball2, l2Norm_zero])
      have h0_elim : Fin.elim0 ∈ shrinkSet (1 - (d : ℝ) * kappaParam Dmax M_mu T)
          (projSet Qtilde 0 (Nat.zero_le d)) :=
        ⟨Fin.elim0, ⟨0, h0_mem, by funext i; exact Fin.elim0 i⟩, by funext i; exact Fin.elim0 i⟩
      have hcore := recApprox_and_recoverPt_correct O hQt_comp hQt_conv hQt_insc hQt_circ'
        hM hκ_pos hdκ_le heps N hft_conv hft_bd (fun z => evalOracle (fwd z)) hft_approx
        d 0 (zero_add d) Fin.elim0 h0_elim
      have hdelta_eq : (M_mu / kappaParam Dmax M_mu T) * ((Dmax : ℝ) * ((Dmax : ℝ) + 2)) * (2 / 3 : ℝ) ^ N =
          deltaParam Dmax M_mu T N := rfl
      rw [hdelta_eq] at hcore
      have heps_rec_le : epsRec N eps_in (deltaParam Dmax M_mu T N) d ≤
          (2 * (N : ℝ) + 1) ^ Dmax * (eps_in + deltaParam Dmax M_mu T N) := by
        have h1 := epsRec_le hN heps hdelta_nn d
        have h2 : (2 * (N : ℝ) + 1) ^ d ≤ (2 * (N : ℝ) + 1) ^ Dmax :=
          pow_le_pow_right₀ (by linarith) hd_le
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ eps_in + deltaParam Dmax M_mu T N)
        linarith
      set res := (recoverPt Qtilde (kappaParam Dmax M_mu T) N
        (fun z => evalOracle (fwd z)) d 0 (zero_add d) Fin.elim0).eval O
      have hres1 : res.1 = (recApprox Qtilde (kappaParam Dmax M_mu T) N
          (fun z => evalOracle (fwd z)) d 0 (zero_add d) Fin.elim0).eval O := hcore.2.2.2 hd_pos
      have hcore1 := hcore.1
      rw [← hres1] at hcore1
      have herr_v := abs_le.mp hcore1
      have hmemQ : fwd res.2 ∈ Q := by
        have hz : res.2 ∈ Qtilde := hcore.2.1
        rw [hQt_pre] at hz
        exact hz
      have hfx : f (fwd res.2) ≤ hPart Qtilde (kappaParam Dmax M_mu T) ft d 0 (zero_add d) Fin.elim0 +
          (epsRec N eps_in (deltaParam Dmax M_mu T N) d - eps_in) := hcore.2.2.1
      refine ⟨hmemQ, ?_, ?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
      · linarith

end Stage3_ConvexOpt

section Stage4_Opt
open scoped BigOperators

-- Elementary logarithmic inequalities for Proposition 4.5.
lemma two_fifths_lt_log_three_halves : (2 : ℝ) / 5 < Real.log (3 / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hb := Real.exp_bound (x := (2 : ℝ) / 5) (by norm_num) (n := 4) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, ((2 : ℝ) / 5) ^ m / (m.factorial : ℝ) = 1118 / 750 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hrem : |(2 : ℝ) / 5| ^ 4 * (((4 : ℕ).succ : ℝ) / ((4 : ℕ).factorial * (4 : ℕ))) = 1 / 750 := by
    simp [Nat.factorial]
    norm_num
  rw [hsum, hrem] at hb
  have hle := (abs_le.mp hb).2
  linarith

lemma log_le_div_add_log_sub_one {u a : ℝ} (hu : 0 < u) (ha : 0 < a) :
    Real.log u ≤ u / a + Real.log a - 1 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu ha)
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt ha)] at h1
  linarith

-- Explicit global integer parameters (4.7)-(4.8) of Proposition 4.5.
noncomputable def NParam (P : Params) (T : ℕ) : ℕ :=
  Nat.ceil (10 * (P.Dmax : ℝ) * Real.log (20 * (P.Dmax : ℝ)) + 1 +
    5 * Real.log (32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * P.B_S ^ 2 * (T : ℝ) ^ 2 / P.γ ^ 2))

noncomputable def MbsParam (P : Params) (T : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (16 * P.B_S ^ 2 * (T : ℝ) / P.γ ^ 2) +
    (P.Dmax : ℝ) * Real.logb 2 (2 * (NParam P T : ℝ) + 1))

noncomputable def MoutParam (P : Params) (T : ℕ) : ℕ :=
  max 1 (Nat.ceil (Real.logb 2 (P.B_S * (T : ℝ))))

noncomputable def QEpoch (P : Params) (T : ℕ) : ℕ :=
  2 * MoutParam P T * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax

noncomputable def epsTot (P : Params) (T : ℕ) (η : ℝ) : ℝ :=
  (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (2 * P.B_S * η / P.γ ^ 2) + 1 / (2 * (T : ℝ))

noncomputable def deltaMu (P : Params) (T : ℕ) (η : ℝ) : ℝ :=
  1 / (2 * (T : ℝ)) + 3 * epsTot P T η

noncomputable def errOpt (P : Params) (T : ℕ) (η : ℝ) : ℝ :=
  (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (7 * P.B_S ^ 2 * η / P.γ ^ 2) + (3 * P.B_S + 1) / (T : ℝ)

lemma Params.Dmax_ge_two (P : Params) : 2 ≤ P.Dmax := by
  unfold Params.Dmax
  have h1 : 1 ≤ P.C_O * P.N_Ω := Nat.mul_pos P.hO P.hΩ
  omega

lemma one_le_NParam (P : Params) {T : ℕ} (hT : 1 ≤ T) (hγBS : P.γ < P.B_S) :
    1 ≤ NParam P T := by
  unfold NParam
  have hD2 : (2 : ℝ) ≤ (P.Dmax : ℝ) := by exact_mod_cast P.Dmax_ge_two
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hBSpos := P.hBS
  have hγpos := P.hγ
  have hlog1 : 0 ≤ Real.log (20 * (P.Dmax : ℝ)) := Real.log_nonneg (by linarith)
  have harg2 : 1 ≤ 32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * P.B_S ^ 2 * (T : ℝ) ^ 2 / P.γ ^ 2 := by
    rw [one_le_div (by positivity)]
    have hsq : P.γ ^ 2 ≤ P.B_S ^ 2 := by nlinarith
    have hDsq : (4 : ℝ) ≤ (P.Dmax : ℝ) ^ 2 := by nlinarith
    have hTsq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    have hDT : (1 : ℝ) ≤ 32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * (T : ℝ) ^ 2 := by
      have h1 : (16 : ℝ) ≤ (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) := by nlinarith
      nlinarith
    nlinarith [sq_nonneg P.B_S]
  have hlog2 : 0 ≤ Real.log (32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * P.B_S ^ 2 * (T : ℝ) ^ 2 / P.γ ^ 2) :=
    Real.log_nonneg harg2
  have hge1 : (1 : ℝ) ≤ 10 * (P.Dmax : ℝ) * Real.log (20 * (P.Dmax : ℝ)) + 1 +
      5 * Real.log (32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * P.B_S ^ 2 * (T : ℝ) ^ 2 / P.γ ^ 2) := by
    nlinarith
  exact Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.le_ceil (10 * (P.Dmax : ℝ) * Real.log (20 * (P.Dmax : ℝ)) + 1 +
      5 * Real.log (32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * P.B_S ^ 2 * (T : ℝ) ^ 2 / P.γ ^ 2))
    rw [h0] at hle
    norm_num at hle
    linarith)

-- Verification of inequalities (4.10) from Proposition 4.5.
lemma prop45_delta_bound (P : Params) {T : ℕ} (hT : 1 ≤ T) (hγBS : P.γ < P.B_S) :
    (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * deltaParam P.Dmax (2 * P.B_S / P.γ) T (NParam P T) ≤
      1 / (4 * (T : ℝ)) := by
  have hD2 : (2 : ℝ) ≤ (P.Dmax : ℝ) := by exact_mod_cast P.Dmax_ge_two
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hBSpos := P.hBS
  have hγpos := P.hγ
  have hN1 : 1 ≤ NParam P T := one_le_NParam P hT hγBS
  have hN1_real : (1 : ℝ) ≤ (NParam P T : ℝ) := Nat.one_le_cast.mpr hN1
  set N : ℝ := (NParam P T : ℝ)
  set D : ℝ := (P.Dmax : ℝ)
  set C : ℝ := 32 * D ^ 2 * (D + 2) * P.B_S ^ 2 * (T : ℝ) ^ 2 / P.γ ^ 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hC_ge1 : 1 ≤ C := by
    dsimp only [C]
    rw [one_le_div (by positivity)]
    have hsq : P.γ ^ 2 ≤ P.B_S ^ 2 := by nlinarith
    have hDsq : (4 : ℝ) ≤ D ^ 2 := by nlinarith
    have hTsq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    have hDT : (1 : ℝ) ≤ 32 * D ^ 2 * (D + 2) * (T : ℝ) ^ 2 := by
      have h1 : (16 : ℝ) ≤ D ^ 2 * (D + 2) := by nlinarith
      nlinarith
    nlinarith [sq_nonneg P.B_S]
  have hN_ge : 10 * D * Real.log (20 * D) + 1 + 5 * Real.log C ≤ N := Nat.le_ceil _
  have hlog20_nn : 0 ≤ Real.log (20 * D) := Real.log_nonneg (by linarith)
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC_ge1
  have hlog32 : (2 : ℝ) / 5 < Real.log (3 / 2) := two_fifths_lt_log_three_halves
  have hpart1 : D * Real.log (2 * N + 1) ≤ N / 5 := by
    have h1 := log_le_div_add_log_sub_one (u := 2 * N + 1) (a := 20 * D) (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ D)
    have halg : D * ((2 * N + 1) / (20 * D) + Real.log (20 * D) - 1) =
        N / 10 + 1 / 20 + D * Real.log (20 * D) - D := by
      field_simp [show D ≠ 0 by linarith]
      ring
    rw [halg] at hmul
    linarith
  have hpart2 : Real.log C ≤ N / 5 := by nlinarith
  have hlog_sum : D * Real.log (2 * N + 1) + Real.log C ≤ N * Real.log (3 / 2) := by
    have h1 : N * (2 / 5 : ℝ) ≤ N * Real.log (3 / 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog32) (by linarith)
    linarith
  have hexp_le : (2 * N + 1) ^ P.Dmax * C ≤ (3 / 2 : ℝ) ^ NParam P T := by
    have hLHS_pos : 0 < (2 * N + 1) ^ P.Dmax * C := by positivity
    have hRHS_pos : 0 < (3 / 2 : ℝ) ^ NParam P T := by positivity
    rw [← Real.log_le_log_iff hLHS_pos hRHS_pos, Real.log_mul (by positivity) (ne_of_gt hC_pos),
      Real.log_pow, Real.log_pow]
    exact hlog_sum
  have hdelta_eq : deltaParam P.Dmax (2 * P.B_S / P.γ) T (NParam P T) =
      (C / (4 * (T : ℝ))) * ((3 / 2 : ℝ) ^ NParam P T)⁻¹ := by
    unfold deltaParam lipParam kappaParam
    dsimp only [C, D]
    have hpow : ((2 : ℝ) / 3) ^ NParam P T = ((3 / 2 : ℝ) ^ NParam P T)⁻¹ := by
      rw [← inv_pow]
      congr 1
      norm_num
    rw [hpow]
    field_simp [ne_of_gt hBSpos, ne_of_gt hγpos, show (T : ℝ) ≠ 0 by linarith,
      show (P.Dmax : ℝ) ≠ 0 by linarith]
    ring
  rw [hdelta_eq]
  have h32_pos : 0 < (3 / 2 : ℝ) ^ NParam P T := by positivity
  calc (2 * N + 1) ^ P.Dmax * ((C / (4 * (T : ℝ))) * ((3 / 2 : ℝ) ^ NParam P T)⁻¹)
      = ((2 * N + 1) ^ P.Dmax * C) * ((3 / 2 : ℝ) ^ NParam P T)⁻¹ / (4 * (T : ℝ)) := by ring
    _ ≤ ((3 / 2 : ℝ) ^ NParam P T) * ((3 / 2 : ℝ) ^ NParam P T)⁻¹ / (4 * (T : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = 1 / (4 * (T : ℝ)) := by rw [mul_inv_cancel₀ (ne_of_gt h32_pos)]

lemma prop45_bs_bound (P : Params) {T : ℕ} (hT : 1 ≤ T) :
    (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (4 * P.B_S ^ 2 / P.γ ^ 2) * (2 : ℝ)⁻¹ ^ MbsParam P T ≤
      1 / (4 * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hBSpos := P.hBS
  have hγpos := P.hγ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : Real.logb 2 (16 * P.B_S ^ 2 * (T : ℝ) / P.γ ^ 2) +
      (P.Dmax : ℝ) * Real.logb 2 (2 * (NParam P T : ℝ) + 1) ≤ (MbsParam P T : ℝ) :=
    Nat.le_ceil _
  have hmul_log2 : Real.log (16 * P.B_S ^ 2 * (T : ℝ) / P.γ ^ 2) +
      (P.Dmax : ℝ) * Real.log (2 * (NParam P T : ℝ) + 1) ≤ (MbsParam P T : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hM (le_of_lt hlog2_pos)
    simp only [Real.logb, add_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos), mul_div_assoc'] at h1
    exact h1
  have hpow_ge : (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (16 * P.B_S ^ 2 * (T : ℝ) / P.γ ^ 2) ≤
      (2 : ℝ) ^ MbsParam P T := by
    have hLHS_pos : 0 < (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (16 * P.B_S ^ 2 * (T : ℝ) / P.γ ^ 2) := by
      positivity
    have hRHS_pos : 0 < (2 : ℝ) ^ MbsParam P T := by positivity
    rw [← Real.log_le_log_iff hLHS_pos hRHS_pos, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    linarith
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ MbsParam P T := by positivity
  rw [inv_pow]
  calc (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (4 * P.B_S ^ 2 / P.γ ^ 2) * ((2 : ℝ) ^ MbsParam P T)⁻¹
      = ((2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (16 * P.B_S ^ 2 * (T : ℝ) / P.γ ^ 2)) *
          ((2 : ℝ) ^ MbsParam P T)⁻¹ / (4 * (T : ℝ)) := by
        field_simp [ne_of_gt hT_pos, ne_of_gt hγpos, ne_of_gt h2_pos]
        ring
    _ ≤ (2 : ℝ) ^ MbsParam P T * ((2 : ℝ) ^ MbsParam P T)⁻¹ / (4 * (T : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hpow_ge (by positivity)
    _ = 1 / (4 * (T : ℝ)) := by rw [mul_inv_cancel₀ (ne_of_gt h2_pos)]

lemma prop45_outer_gap (P : Params) {T : ℕ} (hT : 1 ≤ T) :
    P.B_S * (2 : ℝ)⁻¹ ^ MoutParam P T ≤ 1 / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hBSpos := P.hBS
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_ge : Real.logb 2 (P.B_S * (T : ℝ)) ≤ (MoutParam P T : ℝ) := by
    have h1 : Real.logb 2 (P.B_S * (T : ℝ)) ≤ (Nat.ceil (Real.logb 2 (P.B_S * (T : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.logb 2 (P.B_S * (T : ℝ))) : ℝ) ≤ (MoutParam P T : ℝ) := by
      exact_mod_cast le_max_right 1 _
    linarith
  have hpow_ge : P.B_S * (T : ℝ) ≤ (2 : ℝ) ^ MoutParam P T := by
    have h1 := mul_le_mul_of_nonneg_right hM_ge (le_of_lt hlog2_pos)
    rw [Real.logb, div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h1
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact h1
  rw [inv_pow]
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ MoutParam P T := by positivity
  calc P.B_S * ((2 : ℝ) ^ MoutParam P T)⁻¹
      = (P.B_S * (T : ℝ)) * ((2 : ℝ) ^ MoutParam P T)⁻¹ / (T : ℝ) := by
        field_simp [ne_of_gt hT_pos, ne_of_gt h2_pos]
    _ ≤ (2 : ℝ) ^ MoutParam P T * ((2 : ℝ) ^ MoutParam P T)⁻¹ / (T : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hT_pos)
        exact mul_le_mul_of_nonneg_right hpow_ge (by positivity)
    _ = 1 / (T : ℝ) := by rw [mul_inv_cancel₀ (ne_of_gt h2_pos)]

-- Known linear objective <c, x> = E_{q_hat}[T(x)] and polytope slices P_tau.
def linObj {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ)
    (x : Fin (1 + m * P.N_Ω) → ℝ) : ℝ :=
  coordAlpha P.hΩ x * (∑ i : Fin m, w i * (pub.witness e).expected (σ i)) +
    ∑ i : Fin m, w i * dot (coordW P.hΩ x i) (σ i)

lemma linObj_eq_expected {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    linObj pub e σ w x = ∑ i : Fin m, w i * (ruleT pub e hm σ x).expected (σ i) := by
  unfold linObj
  simp_rw [ruleT_expected_on_support pub e hm σ hx]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma linObj_continuous {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ) :
    Continuous (linObj pub e σ w) := by
  unfold linObj
  have h1 : Continuous (fun x : Fin (1 + m * P.N_Ω) → ℝ => coordAlpha P.hΩ x) := continuous_apply _
  have h2 : ∀ i, Continuous (fun x : Fin (1 + m * P.N_Ω) → ℝ => dot (coordW P.hΩ x i) (σ i)) :=
    fun i => continuous_finset_sum _ (fun ω _ => (continuous_apply _).mul continuous_const)
  exact (h1.mul continuous_const).add
    (continuous_finset_sum _ (fun i _ => continuous_const.mul (h2 i)))

lemma linObj_affine {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ)
    (x y : Fin (1 + m * P.N_Ω) → ℝ) (a b : ℝ) :
    linObj pub e σ w (a • x + b • y) = a * linObj pub e σ w x + b * linObj pub e σ w y := by
  unfold linObj
  rw [coordAlpha_add, coordAlpha_smul, coordAlpha_smul]
  have hsum : ∑ i : Fin m, w i * dot (coordW P.hΩ (a • x + b • y) i) (σ i) =
      a * (∑ i : Fin m, w i * dot (coordW P.hΩ x i) (σ i)) +
      b * (∑ i : Fin m, w i * dot (coordW P.hΩ y i) (σ i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coordW_add, coordW_smul, coordW_smul, dot_add, dot_smul, dot_smul]
    ring
  rw [hsum]
  ring

lemma linObj_bounds {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) {w : Fin m → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1)
    {x : Fin (1 + m * P.N_Ω) → ℝ} (hx : x ∈ polyP P.hΩ σ P.B_S) :
    0 ≤ linObj pub e σ w x ∧ linObj pub e σ w x ≤ P.B_S := by
  rw [linObj_eq_expected pub e hm σ w hx]
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw_nn i) ((ruleT pub e hm σ x).expected_nonneg (σ i)))
  · calc ∑ i : Fin m, w i * (ruleT pub e hm σ x).expected (σ i)
        ≤ ∑ i : Fin m, w i * P.B_S :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((ruleT pub e hm σ x).expected_le (σ i)) (hw_nn i))
      _ = (∑ i : Fin m, w i) * P.B_S := by rw [← Finset.sum_mul]
      _ = P.B_S := by rw [hw_sum, one_mul]

def polySlice {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ) (τ : ℝ) :
    Set (Fin (1 + m * P.N_Ω) → ℝ) :=
  { x ∈ polyP P.hΩ σ P.B_S | linObj pub e σ w x ≤ τ }

lemma polySlice_compact {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ) (τ : ℝ) :
    IsCompact (polySlice pub e σ w τ) :=
  (polyP_compact P.hΩ σ (le_of_lt P.hBS)).inter_right
    (isClosed_le (linObj_continuous pub e σ w) continuous_const)

lemma polySlice_convex {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ) (τ : ℝ) :
    Convex ℝ (polySlice pub e σ w τ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨polyP_convex P.hΩ σ P.B_S hx.1 hy.1 ha hb hab, ?_⟩
  rw [linObj_affine]
  have h1 : a * linObj pub e σ w x ≤ a * τ := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 : b * linObj pub e σ w y ≤ b * τ := mul_le_mul_of_nonneg_left hy.2 hb
  have h3 : a * τ + b * τ = τ := by calc a * τ + b * τ = (a + b) * τ := by ring
    _ = τ := by rw [hab, one_mul]
  linarith

-- Certified linear minimization subroutine Opt (Proposition 4.5).
noncomputable def optLoop {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ)
    (T : ℕ) (η : ℝ) : ℕ → ℝ → ℝ → (Fin (1 + m * P.N_Ω) → ℝ) →
    QueryProg (ProperScore P.N_Ω P.B_S) (Fin (1 + m * P.N_Ω) → ℝ)
  | 0, _, _, xBest => .pure xBest
  | r + 1, τMin, τMax, xBest => by
      classical
      let τ := (τMin + τMax) / 2
      let Q := polySlice pub e σ w τ
      exact
        if hne : Q.Nonempty then
          (recMinProg Q hne (polySlice_compact pub e σ w τ) (polySlice_convex pub e σ w τ)
            P.Dmax T (NParam P T) (2 * P.B_S / P.γ)
            (muHatProg pub e hm σ (MbsParam P T))).bind fun res =>
            if res.1 ≤ 1 + 1 / (2 * (T : ℝ)) + epsTot P T η then
              optLoop pub e hm σ w T η r τMin τ res.2
            else
              optLoop pub e hm σ w T η r τ τMax xBest
        else
          optLoop pub e hm σ w T η r τ τMax xBest

noncomputable def optProg {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ)
    (T : ℕ) (η : ℝ) : QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S) :=
  (optLoop pub e hm σ w T η (MoutParam P T) 0 P.B_S (basePoint (m := m) P.hΩ)).map fun xBest =>
    let lam := 1 / (1 + deltaMu P T η + 1 / (T : ℝ))
    ruleT pub e hm σ (rayPt (basePoint (m := m) P.hΩ) xBest lam)

-- Proposition 4.5(1): Query complexity <= QEpoch.
lemma optLoop_depth {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (hm_le : m ≤ P.C_O) (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ)
    {T : ℕ} (hT : 1 ≤ T) (hγBS : P.γ < P.B_S) (η : ℝ) :
    ∀ (r : ℕ) (τMin τMax : ℝ) (xBest : Fin (1 + m * P.N_Ω) → ℝ),
      (optLoop pub e hm σ w T η r τMin τMax xBest).depth ≤
        r * (2 * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax) := by
  have hD_le : 1 + m * P.N_Ω ≤ P.Dmax := by
    unfold Params.Dmax
    have hmul := Nat.mul_le_mul_right P.N_Ω hm_le
    omega
  have hN1 : 1 ≤ NParam P T := one_le_NParam P hT hγBS
  intro r
  induction r with
  | zero => intro _ _ _; simp [optLoop, QueryProg.depth]
  | succ k ih =>
      intro τMin τMax xBest
      conv_lhs => unfold optLoop
      dsimp only
      split_ifs with hne
      · have hrec := recMinProg_depth (T := T) hD_le hN1 (2 * P.B_S / P.γ)
          hne (polySlice_compact pub e σ w ((τMin + τMax) / 2))
          (polySlice_convex pub e σ w ((τMin + τMax) / 2))
          (muHatProg pub e hm σ (MbsParam P T)) (1 + MbsParam P T)
          (fun x => muHatProg_depth pub e hm σ (MbsParam P T) x)
        have hbind := QueryProg.depth_bind_le
          (recMinProg (polySlice pub e σ w ((τMin + τMax) / 2)) hne
            (polySlice_compact pub e σ w ((τMin + τMax) / 2))
            (polySlice_convex pub e σ w ((τMin + τMax) / 2))
            P.Dmax T (NParam P T) (2 * P.B_S / P.γ)
            (muHatProg pub e hm σ (MbsParam P T)))
          (fun res : ℝ × (Fin (1 + m * P.N_Ω) → ℝ) =>
            if res.1 ≤ 1 + 1 / (2 * (T : ℝ)) + epsTot P T η then
              optLoop pub e hm σ w T η k τMin ((τMin + τMax) / 2) res.2
            else
              optLoop pub e hm σ w T η k ((τMin + τMax) / 2) τMax xBest)
          (k * (2 * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax))
          (fun res => by dsimp only; split_ifs <;> exact ih _ _ _)
        calc _ ≤ (recMinProg _ hne _ _ P.Dmax T (NParam P T) (2 * P.B_S / P.γ)
              (muHatProg pub e hm σ (MbsParam P T))).depth +
              k * (2 * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax) := hbind
          _ ≤ 2 * (2 * NParam P T + 1) ^ P.Dmax * (1 + MbsParam P T) +
              k * (2 * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax) :=
              Nat.add_le_add_right hrec _
          _ = (k + 1) * (2 * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax) := by ring
      · calc _ ≤ k * (2 * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax) := ih _ _ _
          _ ≤ (k + 1) * (2 * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax) :=
              Nat.mul_le_mul_right _ (Nat.le_succ k)

lemma optProg_depth {P : Params} (pub : PublicInput P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (hm_le : m ≤ P.C_O) (σ : Fin m → Simplex P.N_Ω) (w : Fin m → ℝ)
    {T : ℕ} (hT : 1 ≤ T) (hγBS : P.γ < P.B_S) (η : ℝ) :
    (optProg pub e hm σ w T η).depth ≤ QEpoch P T := by
  unfold optProg QEpoch
  rw [QueryProg.depth_map]
  have h := optLoop_depth pub e hm hm_le σ w hT hγBS η (MoutParam P T) 0 P.B_S (basePoint (m := m) P.hΩ)
  calc _ ≤ MoutParam P T * (2 * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax) := h
    _ = 2 * MoutParam P T * (1 + MbsParam P T) * (2 * NParam P T + 1) ^ P.Dmax := by ring

-- Outer binary search loop invariant (4.11) relative to any reference point xK in K_+.
lemma optLoop_invariant {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (hm_le : m ≤ P.C_O) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    (w : Fin m → ℝ) {T : ℕ} (hT : 1 ≤ T)
    {η : ℝ} (hη : etaTrue I e σ ≤ η)
    {xK : Fin (1 + m * P.N_Ω) → ℝ} (hxK : xK ∈ KPlus hK2 I e hm σ) :
    let O : ProperScore P.N_Ω P.B_S → Bool := fun S => decide (bestEffort I S = e)
    let τK : ℝ := linObj I.pub e σ w xK
    ∀ (r : ℕ) (τMin τMax : ℝ) (xBest : Fin (1 + m * P.N_Ω) → ℝ),
      τMin ≤ τK →
      τMin ≤ τMax →
      xBest ∈ polySlice I.pub e σ w τMax →
      mu hK2 I e hm σ xBest ≤ 1 + deltaMu P T η →
      let xOut := (optLoop I.pub e hm σ w T η r τMin τMax xBest).eval O
      xOut ∈ polyP P.hΩ σ P.B_S ∧
      linObj I.pub e σ w xOut ≤ τK + (τMax - τMin) * (2 : ℝ)⁻¹ ^ r ∧
      mu hK2 I e hm σ xOut ≤ 1 + deltaMu P T η := by
  classical
  have hγBS : P.γ < P.B_S := gamma_lt_BS_of_two_le hK2 I
  have hD_le : 1 + m * P.N_Ω ≤ P.Dmax := by
    unfold Params.Dmax
    have := Nat.mul_le_mul_right P.N_Ω hm_le
    omega
  have hN1 : 1 ≤ NParam P T := one_le_NParam P hT hγBS
  have hM_gt2 : 2 < 2 * P.B_S / P.γ := by
    rw [lt_div_iff₀ P.hγ]
    linarith
  have hη_nn : 0 ≤ η := le_trans (etaTrue_nonneg I e σ) hη
  have hBSpos := P.hBS
  have hγpos := P.hγ
  set eps_in : ℝ := 2 * P.B_S * η / P.γ ^ 2 + 4 * P.B_S ^ 2 / P.γ ^ 2 * (2 : ℝ)⁻¹ ^ MbsParam P T
  have heps_in_nn : 0 ≤ eps_in := by dsimp only [eps_in]; positivity
  have heps0_le : (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
        (eps_in + deltaParam P.Dmax (2 * P.B_S / P.γ) T (NParam P T)) ≤ epsTot P T η := by
    have h1 := prop45_delta_bound P hT hγBS
    have h2 := prop45_bs_bound P hT
    unfold epsTot
    dsimp only [eps_in]
    have hexp : (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
        (2 * P.B_S * η / P.γ ^ 2 + 4 * P.B_S ^ 2 / P.γ ^ 2 * (2 : ℝ)⁻¹ ^ MbsParam P T +
          deltaParam P.Dmax (2 * P.B_S / P.γ) T (NParam P T)) =
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (2 * P.B_S * η / P.γ ^ 2) +
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (4 * P.B_S ^ 2 / P.γ ^ 2) * (2 : ℝ)⁻¹ ^ MbsParam P T +
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * deltaParam P.Dmax (2 * P.B_S / P.γ) T (NParam P T) := by
      ring
    rw [hexp]
    have hhalf : (1 : ℝ) / (4 * (T : ℝ)) + 1 / (4 * (T : ℝ)) = 1 / (2 * (T : ℝ)) := by ring
    linarith
  intro O τK r
  induction r with
  | zero =>
      intro τMin τMax xBest hmin hle hxB hmuB
      simp only [optLoop, QueryProg.eval_pure, pow_zero, mul_one]
      exact ⟨hxB.1, by linarith [hxB.2], hmuB⟩
  | succ k ih =>
      intro τMin τMax xBest hmin hle hxB hmuB
      set τ := (τMin + τMax) / 2
      set Q := polySlice I.pub e σ w τ
      have hstep : (optLoop I.pub e hm σ w T η (k + 1) τMin τMax xBest).eval O =
          if hne : Q.Nonempty then
            let res := (recMinProg Q hne (polySlice_compact I.pub e σ w τ)
              (polySlice_convex I.pub e σ w τ) P.Dmax T (NParam P T) (2 * P.B_S / P.γ)
              (muHatProg I.pub e hm σ (MbsParam P T))).eval O
            if res.1 ≤ 1 + 1 / (2 * (T : ℝ)) + epsTot P T η then
              (optLoop I.pub e hm σ w T η k τMin τ res.2).eval O
            else
              (optLoop I.pub e hm σ w T η k τ τMax xBest).eval O
          else
            (optLoop I.pub e hm σ w T η k τ τMax xBest).eval O := by
        conv_lhs => unfold optLoop
        dsimp only [τ, Q]
        by_cases hne : (polySlice I.pub e σ w ((τMin + τMax) / 2)).Nonempty
        · simp only [hne, ↓reduceDIte]
          rw [QueryProg.eval_bind]
          split_ifs <;> rfl
        · simp only [hne, ↓reduceDIte]
      rw [hstep]
      have hhalf1 : (τ - τMin) * (2 : ℝ)⁻¹ ^ k = (τMax - τMin) * (2 : ℝ)⁻¹ ^ (k + 1) := by
        dsimp only [τ]; rw [pow_succ']; ring
      have hhalf2 : (τMax - τ) * (2 : ℝ)⁻¹ ^ k = (τMax - τMin) * (2 : ℝ)⁻¹ ^ (k + 1) := by
        dsimp only [τ]; rw [pow_succ']; ring
      by_cases hne : Q.Nonempty
      · simp only [hne, ↓reduceDIte]
        have hrec := recMinProg_correct O hD_le P.Dmax_pos hT hN1 hM_gt2 heps_in_nn hne
          (polySlice_compact I.pub e σ w τ) (polySlice_convex I.pub e σ w τ)
          ((mu_convexOn hK2 I e hm σ).subset (fun x hx => hx.1) (polySlice_convex I.pub e σ w τ))
          (fun x hx => mu_bounds hK2 I e hm σ hx.1)
          (muHatProg I.pub e hm σ (MbsParam P T))
          (fun x hx => muHatProg_accuracy hK2 I e hm σ hinj hsub hη (MbsParam P T) hx.1)
        set res := (recMinProg Q hne (polySlice_compact I.pub e σ w τ)
          (polySlice_convex I.pub e σ w τ) P.Dmax T (NParam P T) (2 * P.B_S / P.γ)
          (muHatProg I.pub e hm σ (MbsParam P T))).eval O
        by_cases hacc : res.1 ≤ 1 + 1 / (2 * (T : ℝ)) + epsTot P T η
        · simp only [hacc, ↓reduceIte]
          have hmu_new : mu hK2 I e hm σ res.2 ≤ 1 + deltaMu P T η := by
            have h1 : mu hK2 I e hm σ res.2 ≤ res.1 + 2 *
                ((2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
                  (eps_in + deltaParam P.Dmax (2 * P.B_S / P.γ) T (NParam P T))) := hrec.2.2.2.2
            unfold deltaMu
            linarith
          have hih := ih τMin τ res.2 hmin (by dsimp only [τ]; linarith) hrec.1 hmu_new
          rw [hhalf1] at hih
          exact hih
        · simp only [hacc, ↓reduceIte]
          push_neg at hacc
          have hvQ_gt1 : 1 < sInf (mu hK2 I e hm σ '' Q) := by
            have h1 : res.1 ≤ sInf (mu hK2 I e hm σ '' Q) + 1 / (2 * (T : ℝ)) +
                (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
                  (eps_in + deltaParam P.Dmax (2 * P.B_S / P.γ) T (NParam P T)) := hrec.2.2.1
            linarith
          have hτ_le : τ ≤ τK := by
            by_contra hlt
            push_neg at hlt
            have hxK_Q : xK ∈ Q := ⟨hxK.1, le_of_lt hlt⟩
            have hmu1 : mu hK2 I e hm σ xK = 1 :=
              (mem_KPlus_iff_mu_eq_one hK2 I e hm σ hxK.1).mp hxK
            have hinf_le : sInf (mu hK2 I e hm σ '' Q) ≤ mu hK2 I e hm σ xK :=
              csInf_le ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (mu_bounds hK2 I e hm σ hy.1).1⟩
                ⟨xK, hxK_Q, rfl⟩
            linarith
          have hih := ih τ τMax xBest hτ_le (by dsimp only [τ]; linarith) hxB hmuB
          rw [hhalf2] at hih
          exact hih
      · simp only [hne, ↓reduceDIte]
        have hτ_le : τ ≤ τK := by
          by_contra hlt
          push_neg at hlt
          exact hne ⟨xK, ⟨hxK.1, le_of_lt hlt⟩⟩
        have hih := ih τ τMax xBest hτ_le (by dsimp only [τ]; linarith) hxB hmuB
        rw [hhalf2] at hih
        exact hih

-- Proposition 4.5(2): Strict feasibility and near-optimality of optProg.
lemma optProg_correct {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    {m : ℕ} (hm : 0 < m) (hm_le : m ≤ P.C_O) (σ : Fin m → Simplex P.N_Ω)
    (hinj : Function.Injective σ) (hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    {w : Fin m → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : etaTrue I e σ ≤ η) :
    let O : ProperScore P.N_Ω P.B_S → Bool := fun S => decide (bestEffort I S = e)
    let Shat := (optProg I.pub e hm σ w T η).eval O
    bestEffort I Shat = e ∧
    ∀ S ∈ icRegion I e,
      ∑ i : Fin m, w i * Shat.expected (σ i) ≤
        (∑ i : Fin m, w i * S.expected (σ i)) + errOpt P T η := by
  have hγBS : P.γ < P.B_S := gamma_lt_BS_of_two_le hK2 I
  have hη_nn : 0 ≤ η := le_trans (etaTrue_nonneg I e σ) hη
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hBSpos := P.hBS
  have hγpos := P.hγ
  have hN1 : 1 ≤ NParam P T := one_le_NParam P hT hγBS
  have hdelta_nn : 0 ≤ deltaMu P T η := by unfold deltaMu epsTot; positivity
  let O : ProperScore P.N_Ω P.B_S → Bool := fun S => decide (bestEffort I S = e)
  set xBest := (optLoop I.pub e hm σ w T η (MoutParam P T) 0 P.B_S (basePoint (m := m) P.hΩ)).eval O
  set lam : ℝ := 1 / (1 + deltaMu P T η + 1 / (T : ℝ))
  have hden_pos : 0 < 1 + deltaMu P T η + 1 / (T : ℝ) := by positivity
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    rw [div_le_one hden_pos]
    have : 0 ≤ 1 / (T : ℝ) := by positivity
    linarith
  have hShat_eq : (optProg I.pub e hm σ w T η).eval O =
      ruleT I.pub e hm σ (rayPt (basePoint (m := m) P.hΩ) xBest lam) := by
    unfold optProg
    rw [QueryProg.eval_map]
  have hx0_slice : basePoint (m := m) P.hΩ ∈ polySlice I.pub e σ w P.B_S :=
    ⟨basePoint_mem_polyP P.hΩ σ P.B_S,
      (linObj_bounds I.pub e hm σ hw_nn hw_sum (basePoint_mem_polyP P.hΩ σ P.B_S)).2⟩
  have hx0_mu : mu hK2 I e hm σ (basePoint (m := m) P.hΩ) ≤ 1 + deltaMu P T η := by
    rw [mu_basePoint]; linarith
  -- Apply invariant to x0 in KPlus first for strict feasibility.
  have hinv0 := optLoop_invariant hK2 I e hm hm_le σ hinj hsub w hT hη
    (basePoint_mem_KPlus hK2 I e hm σ) (MoutParam P T) 0 P.B_S (basePoint (m := m) P.hΩ)
    (linObj_bounds I.pub e hm σ hw_nn hw_sum (basePoint_mem_polyP P.hΩ σ P.B_S)).1
    (le_of_lt P.hBS) hx0_slice hx0_mu
  have hxBest_P : xBest ∈ polyP P.hΩ σ P.B_S := hinv0.1
  have hxBest_mu : mu hK2 I e hm σ xBest ≤ 1 + deltaMu P T η := hinv0.2.2
  have hxTilde_P : rayPt (basePoint (m := m) P.hΩ) xBest lam ∈ polyP P.hΩ σ P.B_S :=
    rayPt_mem_polyP P.hΩ σ P.B_S hxBest_P hlam0 hlam1
  dsimp only
  rw [hShat_eq]
  constructor
  · -- Strict feasibility: lam < lambdaPlus xBest => F(xTilde) > 0 => bestEffort = e.
    have hlam_lt : lam < lambdaPlus hK2 I e hm σ xBest := by
      have hlp_pos := lambdaPlus_pos hK2 I e hm σ hxBest_P
      have h1 : 1 / (1 + deltaMu P T η + 1 / (T : ℝ)) < 1 / (1 + deltaMu P T η) := by
        rw [div_lt_div_iff₀ hden_pos (by linarith)]
        have : 0 < 1 / (T : ℝ) := by positivity
        linarith
      have h2 : 1 / (1 + deltaMu P T η) ≤ lambdaPlus hK2 I e hm σ xBest := by
        rw [div_le_iff₀ (by linarith)]
        have hmu_eq : mu hK2 I e hm σ xBest = (lambdaPlus hK2 I e hm σ xBest)⁻¹ := rfl
        rw [hmu_eq] at hxBest_mu
        calc (1 : ℝ) = lambdaPlus hK2 I e hm σ xBest * (lambdaPlus hK2 I e hm σ xBest)⁻¹ :=
              (mul_inv_cancel₀ (ne_of_gt hlp_pos)).symm
          _ ≤ lambdaPlus hK2 I e hm σ xBest * (1 + deltaMu P T η) :=
              mul_le_mul_of_nonneg_left hxBest_mu (le_of_lt hlp_pos)
      exact lt_of_lt_of_le h1 h2
    have hFpos := FFun_pos_of_lt_lambdaPlus hK2 I e hm σ hxBest_P hlam0 hlam_lt
    exact bestEffort_eq_of_FFun_pos hK2 I e hm σ hinj hsub hxTilde_P hFpos
  · -- Near-optimality against any S in V_e.
    intro S hS
    rcases exists_approx_in_KPlus hK2 I e hm σ hinj hsub hη hS w hw_nn hw_sum with
      ⟨xStar, hxStar_K, hxStar_obj⟩
    have hxStar_lin : linObj I.pub e σ w xStar =
        ∑ i : Fin m, w i * (ruleT I.pub e hm σ xStar).expected (σ i) :=
      linObj_eq_expected I.pub e hm σ w hxStar_K.1
    have hinvS := optLoop_invariant hK2 I e hm hm_le σ hinj hsub w hT hη hxStar_K
      (MoutParam P T) 0 P.B_S (basePoint (m := m) P.hΩ)
      (linObj_bounds I.pub e hm σ hw_nn hw_sum hxStar_K.1).1
      (le_of_lt P.hBS) hx0_slice hx0_mu
    have houter := prop45_outer_gap P hT
    have hxBest_lin : linObj I.pub e σ w xBest ≤ linObj I.pub e σ w xStar + 1 / (T : ℝ) := by
      have h1 := hinvS.2.1
      rw [sub_zero] at h1
      linarith
    have hlin_tilde : linObj I.pub e σ w (rayPt (basePoint (m := m) P.hΩ) xBest lam) =
        (1 - lam) * linObj I.pub e σ w (basePoint (m := m) P.hΩ) +
        lam * linObj I.pub e σ w xBest := by
      unfold rayPt
      exact linObj_affine I.pub e σ w _ _ _ _
    have h1mlam : 1 - lam ≤ deltaMu P T η + 1 / (T : ℝ) := by
      dsimp only [lam]
      have hsub : 1 - 1 / (1 + deltaMu P T η + 1 / (T : ℝ)) =
          (deltaMu P T η + 1 / (T : ℝ)) / (1 + deltaMu P T η + 1 / (T : ℝ)) := by
        field_simp [ne_of_gt hden_pos]
        ring
      rw [hsub, div_le_iff₀ hden_pos]
      have ha : 0 ≤ deltaMu P T η + 1 / (T : ℝ) := by positivity
      nlinarith
    have hobj0 := linObj_bounds I.pub e hm σ hw_nn hw_sum (basePoint_mem_polyP P.hΩ σ P.B_S)
    have hobjB := linObj_bounds I.pub e hm σ hw_nn hw_sum hxBest_P
    have hpow_ge1 : (1 : ℝ) ≤ (2 * (NParam P T : ℝ) + 1) ^ P.Dmax :=
      one_le_pow₀ (by have : (1 : ℝ) ≤ (NParam P T : ℝ) := Nat.one_le_cast.mpr hN1; linarith)
    have hterm_eta : P.B_S * η / P.γ ≤ (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (P.B_S ^ 2 * η / P.γ ^ 2) := by
      have hfac : 1 ≤ P.B_S / P.γ := (one_le_div P.hγ).mpr (le_of_lt hγBS)
      have h1 : P.B_S * η / P.γ ≤ P.B_S ^ 2 * η / P.γ ^ 2 := by
        calc P.B_S * η / P.γ = (P.B_S * η / P.γ) * 1 := (mul_one _).symm
          _ ≤ (P.B_S * η / P.γ) * (P.B_S / P.γ) := mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = P.B_S ^ 2 * η / P.γ ^ 2 := by ring
      have h2 : 0 ≤ P.B_S ^ 2 * η / P.γ ^ 2 := by positivity
      nlinarith
    have hdelta_eq : deltaMu P T η =
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (6 * P.B_S * η / P.γ ^ 2) + 2 / (T : ℝ) := by
      unfold deltaMu epsTot
      ring
    rw [← linObj_eq_expected I.pub e hm σ w hxTilde_P, hlin_tilde]
    have hstep1 : (1 - lam) * linObj I.pub e σ w (basePoint (m := m) P.hΩ) ≤
        (deltaMu P T η + 1 / (T : ℝ)) * P.B_S := by nlinarith
    have hstep2 : lam * linObj I.pub e σ w xBest ≤ linObj I.pub e σ w xBest := by nlinarith
    have hstep3 : (deltaMu P T η + 1 / (T : ℝ)) * P.B_S =
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (6 * P.B_S ^ 2 * η / P.γ ^ 2) + 3 * P.B_S / (T : ℝ) := by
      rw [hdelta_eq]; ring
    unfold errOpt
    have halg : (3 * P.B_S + 1) / (T : ℝ) = 3 * P.B_S / (T : ℝ) + 1 / (T : ℝ) := by ring
    have halg2 : (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (7 * P.B_S ^ 2 * η / P.γ ^ 2) =
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (6 * P.B_S ^ 2 * η / P.γ ^ 2) +
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax * (P.B_S ^ 2 * η / P.γ ^ 2) := by ring
    linarith

end Stage4_Opt

section Stage5A_TapeConc
open scoped BigOperators Classical

-- Section 5.1–5.2: Parameters (5.1), random-tape space, coupling, and concentration (Lemma 5.1).

noncomputable def etaParam (P : Params) (T n : ℕ) : ℝ :=
  P.B_S * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ)

noncomputable def deltaQParam (P : Params) (T n : ℕ) : ℝ :=
  Real.sqrt (2 * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) / (n : ℝ))

lemma etaParam_nonneg (P : Params) {T : ℕ} (hT : 1 ≤ T) (n : ℕ) :
    0 ≤ etaParam P T n := by
  unfold etaParam
  have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := Nat.one_le_cast.mpr P.hK
  have hO1 : (1 : ℝ) ≤ (P.C_O : ℝ) := Nat.one_le_cast.mpr P.hO
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have harg : (1 : ℝ) ≤ 2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (P.K : ℝ) * (P.C_O : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hlog : 0 ≤ Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) := Real.log_nonneg harg
  have hBS := P.hBS
  positivity

lemma deltaQParam_nonneg (P : Params) (T n : ℕ) :
    0 ≤ deltaQParam P T n := Real.sqrt_nonneg _

-- Empirical distribution helpers for finite samples and lists.
noncomputable def empSupp {N_Ω n : ℕ} (xs : Fin n → Simplex N_Ω) : Finset (Simplex N_Ω) := by
  classical
  exact Finset.univ.image xs

noncomputable def empMass {N_Ω n : ℕ} (xs : Fin n → Simplex N_Ω) (σ : Simplex N_Ω) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun r : Fin n => xs r = σ)).card : ℝ) / (n : ℝ)

noncomputable def empExp {N_Ω n : ℕ} (xs : Fin n → Simplex N_Ω) (f : Simplex N_Ω → ℝ) : ℝ :=
  (∑ r : Fin n, f (xs r)) / (n : ℝ)

noncomputable def empExpList {N_Ω : ℕ} (ls : List (Simplex N_Ω)) (f : Simplex N_Ω → ℝ) : ℝ :=
  (ls.map f).sum / (ls.length : ℝ)

lemma empMass_nonneg {N_Ω n : ℕ} (xs : Fin n → Simplex N_Ω) (σ : Simplex N_Ω) :
    0 ≤ empMass xs σ := by
  classical
  unfold empMass
  positivity

lemma empMass_eq_zero_of_not_mem {N_Ω n : ℕ} (xs : Fin n → Simplex N_Ω)
    {σ : Simplex N_Ω} (hnot : σ ∉ empSupp xs) :
    empMass xs σ = 0 := by
  classical
  unfold empMass empSupp at *
  have hemp : Finset.univ.filter (fun r : Fin n => xs r = σ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _ hr
    exact hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
  rw [hemp]
  simp

lemma sum_empMass_eq_one {N_Ω n : ℕ} (hn : 0 < n) (xs : Fin n → Simplex N_Ω)
    {S : Finset (Simplex N_Ω)} (hsub : empSupp xs ⊆ S) :
    ∑ σ ∈ S, empMass xs σ = 1 := by
  classical
  unfold empMass
  rw [← Finset.sum_div]
  have hcard : (∑ σ ∈ S, ((Finset.univ.filter (fun r : Fin n => xs r = σ)).card : ℝ)) = (n : ℝ) := by
    norm_cast
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
      (t := S) (g := xs)
    rw [h1]
    have hfilt : Finset.univ.filter (fun r : Fin n => xs r ∈ S) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro r _
      exact hsub (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

lemma empExp_eq_sum_empMass {N_Ω n : ℕ} (xs : Fin n → Simplex N_Ω)
    {S : Finset (Simplex N_Ω)} (hsub : empSupp xs ⊆ S) (f : Simplex N_Ω → ℝ) :
    empExp xs f = ∑ σ ∈ S, empMass xs σ * f σ := by
  classical
  unfold empExp empMass
  have h1 : ∑ r : Fin n, f (xs r) =
      ∑ σ ∈ S, ((Finset.univ.filter (fun r : Fin n => xs r = σ)).card : ℝ) * f σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := xs) (t := S)
      (fun r _ => hsub (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hconst : ∑ r ∈ Finset.univ.filter (fun r : Fin n => xs r = σ), f (xs r) =
        ∑ _r ∈ Finset.univ.filter (fun r : Fin n => xs r = σ), f σ :=
      Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2])
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.sum_div]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  ring

lemma empExpList_ofFn {N_Ω n : ℕ} (xs : Fin n → Simplex N_Ω) (f : Simplex N_Ω → ℝ) :
    empExpList (List.ofFn xs) f = empExp xs f := by
  unfold empExpList empExp
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

lemma toFinset_ofFn {N_Ω n : ℕ} [DecidableEq (Simplex N_Ω)] (xs : Fin n → Simplex N_Ω) :
    (List.ofFn xs).toFinset = empSupp xs := by
  classical
  ext σ
  simp [empSupp, List.mem_ofFn]

lemma count_ofFn {N_Ω n : ℕ} [DecidableEq (Simplex N_Ω)] (xs : Fin n → Simplex N_Ω)
    (σ : Simplex N_Ω) :
    (List.ofFn xs).count σ = (Finset.univ.filter (fun r : Fin n => xs r = σ)).card := by
  classical
  induction n with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.count_cons, ih]
      have hcard : (Finset.univ.filter (fun r : Fin (k + 1) => xs r = σ)).card =
          (Finset.univ.filter (fun r : Fin k => xs r.succ = σ)).card +
            if xs 0 = σ then 1 else 0 := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, add_comm]
      rw [hcard]
      by_cases h : xs 0 = σ
      · simp [h]
      · simp [h]

-- Finite 2K-tape probability space.
abbrev TapeCell (P : Params) (T : ℕ) := Bool × Fin P.K × Fin T
abbrev TapeSpace (P : Params) (T : ℕ) := TapeCell P T → Fin P.C_O × Fin P.N_Ω

noncomputable def tapeProb {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (tape : TapeSpace P T) : ℝ :=
  ∏ c : TapeCell P T, (I.dist c.2.1).prob (tape c).1 (tape c).2

lemma tapeProb_nonneg {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (tape : TapeSpace P T) : 0 ≤ tapeProb I tape :=
  Finset.prod_nonneg (fun c _ => (I.dist c.2.1).nonneg _ _)

lemma sum_tapeProb_eq_one {P : Params} {T : ℕ} (I : AdmissibleInstance P) :
    ∑ tape : TapeSpace P T, tapeProb I tape = 1 := by
  unfold tapeProb
  have hps := (Fintype.prod_sum (fun (c : TapeCell P T) (x : Fin P.C_O × Fin P.N_Ω) =>
    (I.dist c.2.1).prob x.1 x.2)).symm
  rw [hps]
  refine Finset.prod_eq_one (fun c _ => ?_)
  rw [Fintype.sum_prod_type]
  exact (I.dist c.2.1).sum_eq_one

-- Independence of one unread cell c0 from any function H depending only on cells != c0.
lemma indep_cell_expect {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (c₀ : TapeCell P T) (H : TapeSpace P T → ℝ)
    (hH : ∀ t₁ t₂ : TapeSpace P T, (∀ c, c ≠ c₀ → t₁ c = t₂ c) → H t₁ = H t₂)
    (g : Fin P.C_O × Fin P.N_Ω → ℝ) :
    ∑ tape : TapeSpace P T, tapeProb I tape * (H tape * g (tape c₀)) =
      (∑ tape : TapeSpace P T, tapeProb I tape * H tape) *
        (∑ x : Fin P.C_O × Fin P.N_Ω, (I.dist c₀.2.1).prob x.1 x.2 * g x) := by
  classical
  let eSplit : TapeSpace P T ≃
      (Fin P.C_O × Fin P.N_Ω) × ({c : TapeCell P T // c ≠ c₀} → Fin P.C_O × Fin P.N_Ω) :=
    Equiv.piSplitAt c₀ (fun _ => Fin P.C_O × Fin P.N_Ω)
  have hprod : ∀ tape : TapeSpace P T,
      tapeProb I tape =
        (I.dist c₀.2.1).prob (tape c₀).1 (tape c₀).2 *
          ∏ c : {c : TapeCell P T // c ≠ c₀}, (I.dist c.1.2.1).prob (tape c.1).1 (tape c.1).2 := by
    intro tape
    unfold tapeProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
    congr 1
    exact Finset.prod_subtype (Finset.univ.erase c₀) (p := fun c => c ≠ c₀)
      (fun c => by simp) (fun c => (I.dist c.2.1).prob (tape c).1 (tape c).2)
  have hH_indep : ∀ (x y : Fin P.C_O × Fin P.N_Ω)
      (rest : {c : TapeCell P T // c ≠ c₀} → Fin P.C_O × Fin P.N_Ω),
      H (eSplit.symm (x, rest)) = H (eSplit.symm (y, rest)) := by
    intro x y rest
    apply hH
    intro c hc
    change (Equiv.piSplitAt c₀ (fun _ => Fin P.C_O × Fin P.N_Ω)).symm (x, rest) c =
      (Equiv.piSplitAt c₀ (fun _ => Fin P.C_O × Fin P.N_Ω)).symm (y, rest) c
    simp [Equiv.piSplitAt_symm_apply, hc]
  let x0 : Fin P.C_O × Fin P.N_Ω := (⟨0, P.hO⟩, ⟨0, P.hΩ⟩)
  have hrewrite : ∀ (k : Fin P.C_O × Fin P.N_Ω → ℝ),
      ∑ tape : TapeSpace P T, tapeProb I tape * (H tape * k (tape c₀)) =
      (∑ rest : {c : TapeCell P T // c ≠ c₀} → Fin P.C_O × Fin P.N_Ω,
        (∏ c : {c : TapeCell P T // c ≠ c₀}, (I.dist c.1.2.1).prob (rest c).1 (rest c).2) *
          H (eSplit.symm (x0, rest))) *
      (∑ x : Fin P.C_O × Fin P.N_Ω, (I.dist c₀.2.1).prob x.1 x.2 * k x) := by
    intro k
    rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ x : Fin P.C_O × Fin P.N_Ω,
        ∑ rest : {c : TapeCell P T // c ≠ c₀} → Fin P.C_O × Fin P.N_Ω,
          tapeProb I (eSplit.symm (x, rest)) *
            (H (eSplit.symm (x, rest)) * k (eSplit.symm (x, rest) c₀)) =
        ((I.dist c₀.2.1).prob x.1 x.2 * k x) *
          ∑ rest : {c : TapeCell P T // c ≠ c₀} → Fin P.C_O × Fin P.N_Ω,
            (∏ c : {c : TapeCell P T // c ≠ c₀}, (I.dist c.1.2.1).prob (rest c).1 (rest c).2) *
              H (eSplit.symm (x0, rest)) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun rest _ => ?_)
      rw [hprod]
      have hc0 : eSplit.symm (x, rest) c₀ = x := by
        change (Equiv.piSplitAt c₀ (fun _ => Fin P.C_O × Fin P.N_Ω)).symm (x, rest) c₀ = x
        simp [Equiv.piSplitAt_symm_apply]
      have hne : ∀ c : {c : TapeCell P T // c ≠ c₀}, eSplit.symm (x, rest) c.1 = rest c := by
        intro c
        change (Equiv.piSplitAt c₀ (fun _ => Fin P.C_O × Fin P.N_Ω)).symm (x, rest) c.1 = rest c
        simp [Equiv.piSplitAt_symm_apply, c.2]
      rw [hc0, hH_indep x x0 rest]
      simp_rw [hne]
      ring
    simp_rw [hinner, ← Finset.sum_mul, mul_comm]
  rw [hrewrite g]
  have h1 := hrewrite (fun _ => 1)
  simp only [mul_one] at h1
  have hsum1 : ∑ x : Fin P.C_O × Fin P.N_Ω, (I.dist c₀.2.1).prob x.1 x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    exact (I.dist c₀.2.1).sum_eq_one
  rw [hsum1, mul_one] at h1
  rw [h1]

-- Marginalization of tapeProb onto the first n cells of the data tape of effort e.
lemma tapeProb_marginal_data {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (e : Fin P.K) (n : ℕ) (hn : n ≤ T)
    (f : (Fin n → Fin P.C_O × Fin P.N_Ω) → ℝ) :
    ∑ tape : TapeSpace P T,
      tapeProb I tape * f (fun r : Fin n => tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 hn⟩)) =
    ∑ xs : Fin n → Fin P.C_O × Fin P.N_Ω,
      (∏ r : Fin n, (I.dist e).prob (xs r).1 (xs r).2) * f xs := by
  classical
  let pred : TapeCell P T → Prop := fun c => c.1 = false ∧ c.2.1 = e ∧ c.2.2.1 < n
  let eSub : {c : TapeCell P T // pred c} ≃ Fin n :=
    { toFun := fun c => ⟨c.1.2.2.1, c.2.2.2⟩
      invFun := fun r => ⟨(false, e, ⟨r.1, lt_of_lt_of_le r.2 hn⟩), ⟨rfl, rfl, r.2⟩⟩
      left_inv := fun ⟨⟨b, e', t⟩, hb, he', _⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · exact hb.symm
        · apply Prod.ext
          · exact he'.symm
          · ext; rfl
      right_inv := fun r => by ext; rfl }
  let ePi : TapeSpace P T ≃
      ({c : TapeCell P T // pred c} → Fin P.C_O × Fin P.N_Ω) ×
      ({c : TapeCell P T // ¬ pred c} → Fin P.C_O × Fin P.N_Ω) :=
    Equiv.piEquivPiSubtypeProd pred (fun _ => Fin P.C_O × Fin P.N_Ω)
  let eFinal : TapeSpace P T ≃
      (Fin n → Fin P.C_O × Fin P.N_Ω) ×
      ({c : TapeCell P T // ¬ pred c} → Fin P.C_O × Fin P.N_Ω) :=
    ePi.trans (Equiv.prodCongr (Equiv.arrowCongr eSub (Equiv.refl _)) (Equiv.refl _))
  rw [← Fintype.sum_equiv eFinal.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun xs _ => ?_)
  have hfactor : ∀ rest : {c : TapeCell P T // ¬ pred c} → Fin P.C_O × Fin P.N_Ω,
      tapeProb I (eFinal.symm (xs, rest)) *
        f (fun r : Fin n => eFinal.symm (xs, rest) (false, e, ⟨r.1, lt_of_lt_of_le r.2 hn⟩)) =
      ((∏ r : Fin n, (I.dist e).prob (xs r).1 (xs r).2) * f xs) *
        ∏ c : {c : TapeCell P T // ¬ pred c}, (I.dist c.1.2.1).prob (rest c).1 (rest c).2 := by
    intro rest
    have hval_in : ∀ r : Fin n,
        eFinal.symm (xs, rest) (false, e, ⟨r.1, lt_of_lt_of_le r.2 hn⟩) = xs r := by
      intro r
      have hmem : pred (false, e, ⟨r.1, lt_of_lt_of_le r.2 hn⟩) := ⟨rfl, rfl, r.2⟩
      simp [eFinal, ePi, eSub, hmem]
    have hval_out : ∀ c : {c : TapeCell P T // ¬ pred c},
        eFinal.symm (xs, rest) c.1 = rest c := by
      intro c
      simp [eFinal, ePi, c.2]
    have harg : (fun r : Fin n => eFinal.symm (xs, rest) (false, e, ⟨r.1, lt_of_lt_of_le r.2 hn⟩)) = xs := by
      funext r; exact hval_in r
    rw [harg]
    have hprod : tapeProb I (eFinal.symm (xs, rest)) =
        (∏ r : Fin n, (I.dist e).prob (xs r).1 (xs r).2) *
          ∏ c : {c : TapeCell P T // ¬ pred c}, (I.dist c.1.2.1).prob (rest c).1 (rest c).2 := by
      unfold tapeProb
      rw [← Fintype.prod_subtype_mul_prod_subtype pred]
      congr 1
      · exact (Fintype.prod_equiv eSub.symm
          (fun r : Fin n => (I.dist e).prob (xs r).1 (xs r).2)
          (fun c : {c : TapeCell P T // pred c} =>
            (I.dist c.1.2.1).prob (eFinal.symm (xs, rest) c.1).1 (eFinal.symm (xs, rest) c.1).2)
          (fun r => by
            dsimp only [eSub, Equiv.coe_fn_symm_mk]
            rw [hval_in r])).symm
      · refine Finset.prod_congr rfl (fun c _ => ?_)
        rw [hval_out c]
    rw [hprod]
    ring
  simp_rw [hfactor, ← Finset.mul_sum]
  have hsum_rest :
      ∑ rest : {c : TapeCell P T // ¬ pred c} → Fin P.C_O × Fin P.N_Ω,
        ∏ c : {c : TapeCell P T // ¬ pred c}, (I.dist c.1.2.1).prob (rest c).1 (rest c).2 = 1 := by
    have hps := (Fintype.prod_sum (fun (c : {c : TapeCell P T // ¬ pred c})
      (x : Fin P.C_O × Fin P.N_Ω) => (I.dist c.1.2.1).prob x.1 x.2)).symm
    rw [hps]
    refine Finset.prod_eq_one (fun c _ => ?_)
    rw [Fintype.sum_prod_type]
    exact (I.dist c.1.2.1).sum_eq_one
  rw [hsum_rest, mul_one]

-- General random-tape coupling (Lemma 5.1(1)) for any deterministic policy and auxiliary classifier.
def histCellCount {P : Params} {T : ℕ}
    (isAux : ∀ (t : Fin T), (Fin t.1 → RoundRecord P) → Bool)
    (t : ℕ) (ht : t ≤ T) (h : Fin t → RoundRecord P)
    (b : Bool) (e : Fin P.K) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin t =>
    (h i).effort = e ∧
      isAux ⟨i.1, lt_of_lt_of_le i.2 ht⟩ (fun j : Fin i.1 => h ⟨j.1, lt_trans j.2 i.2⟩) = b)).card

lemma histCellCount_le {P : Params} {T : ℕ}
    (isAux : ∀ (t : Fin T), (Fin t.1 → RoundRecord P) → Bool)
    (t : ℕ) (ht : t ≤ T) (h : Fin t → RoundRecord P)
    (b : Bool) (e : Fin P.K) :
    histCellCount isAux t ht h b e ≤ t := by
  classical
  unfold histCellCount
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
    _ = t := Fintype.card_fin t

lemma histCellCount_succ {P : Params} {T : ℕ}
    (isAux : ∀ (t : Fin T), (Fin t.1 → RoundRecord P) → Bool)
    (m : ℕ) (hm : m + 1 ≤ T) (h : Fin (m + 1) → RoundRecord P)
    (b : Bool) (e : Fin P.K) :
    histCellCount isAux (m + 1) hm h b e =
      histCellCount isAux m (Nat.le_of_succ_le hm) (Fin.init h) b e +
        if (h (Fin.last m)).effort = e ∧ isAux ⟨m, hm⟩ (Fin.init h) = b then 1 else 0 := by
  classical
  unfold histCellCount
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
  rfl

noncomputable def tapeSeq {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T)
    (isAux : ∀ (t : Fin T), (Fin t.1 → RoundRecord P) → Bool)
    (tape : TapeSpace P T) :
    ∀ (t : ℕ), t ≤ T → (Fin t → Fin P.C_O × Fin P.N_Ω)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
      let pref := tapeSeq I π isAux tape m (Nat.le_of_succ_le hm)
      let h := execHistPrefix I π m (Nat.le_of_succ_le hm) pref
      let S := π.choose I.pub ⟨m, hm⟩ h
      let e := bestEffort I S
      let b := isAux ⟨m, hm⟩ h
      let idx := histCellCount isAux m (Nat.le_of_succ_le hm) h b e
      let hidx : idx < T := lt_of_le_of_lt (histCellCount_le isAux m (Nat.le_of_succ_le hm) h b e) hm
      Fin.snoc pref (tape (b, e, ⟨idx, hidx⟩))

lemma tapeSeq_eq_depends_only_below {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T)
    (isAux : ∀ (t : Fin T), (Fin t.1 → RoundRecord P) → Bool) :
    ∀ (t : ℕ) (ht : t ≤ T) (seq : Fin t → Fin P.C_O × Fin P.N_Ω)
      (t₁ t₂ : TapeSpace P T),
      (∀ (b : Bool) (e : Fin P.K) (r : Fin T),
        r.1 < histCellCount isAux t ht (execHistPrefix I π t ht seq) b e →
          t₁ (b, e, r) = t₂ (b, e, r)) →
      tapeSeq I π isAux t₁ t ht = seq →
      tapeSeq I π isAux t₂ t ht = seq := by
  intro t
  induction t with
  | zero =>
      intro ht seq _ _ _ h1
      rw [← h1]; funext i; exact Fin.elim0 i
  | succ m ih =>
      intro hm seq t₁ t₂ hagree h1
      set pref : Fin m → Fin P.C_O × Fin P.N_Ω := Fin.init seq
      set x : Fin P.C_O × Fin P.N_Ω := seq (Fin.last m)
      have hseq_eq : seq = Fin.snoc pref x := (Fin.snoc_init_self seq).symm
      have h1_init : tapeSeq I π isAux t₁ m (Nat.le_of_succ_le hm) = pref := by
        have := congrArg Fin.init h1
        simpa [tapeSeq, pref, fin_init_snoc] using this
      have hhist_init : Fin.init (execHistPrefix I π (m + 1) hm seq) =
          execHistPrefix I π m (Nat.le_of_succ_le hm) pref := by
        funext i
        simp [Fin.init, execHistPrefix, pref]
      have hhist_last : execHistPrefix I π (m + 1) hm seq (Fin.last m) =
          ⟨π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref),
           bestEffort I (π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)),
           (I.dist (bestEffort I (π.choose I.pub ⟨m, hm⟩
             (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)))).postMap P.hΩ x.1,
           x.2⟩ := by
        simp [execHistPrefix, pref, x]
      have hcount_ge : ∀ (b : Bool) (e : Fin P.K),
          histCellCount isAux m (Nat.le_of_succ_le hm)
            (execHistPrefix I π m (Nat.le_of_succ_le hm) pref) b e ≤
          histCellCount isAux (m + 1) hm (execHistPrefix I π (m + 1) hm seq) b e := by
        intro b e
        rw [histCellCount_succ, hhist_init]
        exact Nat.le_add_right _ _
      have h2_init : tapeSeq I π isAux t₂ m (Nat.le_of_succ_le hm) = pref :=
        ih (Nat.le_of_succ_le hm) pref t₁ t₂
          (fun b e r hr => hagree b e r (lt_of_lt_of_le hr (hcount_ge b e))) h1_init
      have h1_last :
          t₁ (isAux ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref),
              bestEffort I (π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)),
              ⟨histCellCount isAux m (Nat.le_of_succ_le hm)
                (execHistPrefix I π m (Nat.le_of_succ_le hm) pref)
                (isAux ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref))
                (bestEffort I (π.choose I.pub ⟨m, hm⟩ (execHistPrefix I π m (Nat.le_of_succ_le hm) pref))),
               lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩) = x := by
        have := congrArg (fun f => f (Fin.last m)) h1
        simpa [tapeSeq, h1_init, x, Fin.snoc_last] using this
      set hpref := execHistPrefix I π m (Nat.le_of_succ_le hm) pref
      set eM := bestEffort I (π.choose I.pub ⟨m, hm⟩ hpref)
      set bM := isAux ⟨m, hm⟩ hpref
      set idxM := histCellCount isAux m (Nat.le_of_succ_le hm) hpref bM eM
      have hlt_count : idxM < histCellCount isAux (m + 1) hm (execHistPrefix I π (m + 1) hm seq) bM eM := by
        rw [histCellCount_succ, hhist_init, hhist_last]
        simp only [eM, bM, hpref, idxM, and_self, ↓reduceIte]
        omega
      have hcell_eq : t₁ (bM, eM, ⟨idxM, lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩) =
          t₂ (bM, eM, ⟨idxM, lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩) :=
        hagree bM eM ⟨idxM, lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩ hlt_count
      rw [hseq_eq]
      simp only [tapeSeq, h2_init]
      congr 1
      rw [← hcell_eq]
      exact h1_last

lemma tape_coupling_prefix {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T)
    (isAux : ∀ (t : Fin T), (Fin t.1 → RoundRecord P) → Bool) :
    ∀ (t : ℕ) (ht : t ≤ T) (seq : Fin t → Fin P.C_O × Fin P.N_Ω),
      (∑ tape : TapeSpace P T,
        if tapeSeq I π isAux tape t ht = seq then tapeProb I tape else 0) =
      trajProbPrefix I π t ht seq := by
  classical
  intro t
  induction t with
  | zero =>
      intro ht seq
      have hall : ∀ tape : TapeSpace P T, tapeSeq I π isAux tape 0 ht = seq := by
        intro tape; funext i; exact Fin.elim0 i
      simp only [hall, ↓reduceIte]
      rw [sum_tapeProb_eq_one]
      simp [trajProbPrefix]
  | succ m ih =>
      intro hm seq
      set pref : Fin m → Fin P.C_O × Fin P.N_Ω := Fin.init seq
      set x : Fin P.C_O × Fin P.N_Ω := seq (Fin.last m)
      have hseq_eq : seq = Fin.snoc pref x := (Fin.snoc_init_self seq).symm
      set hpref := execHistPrefix I π m (Nat.le_of_succ_le hm) pref
      set eM := bestEffort I (π.choose I.pub ⟨m, hm⟩ hpref)
      set bM := isAux ⟨m, hm⟩ hpref
      set idxM := histCellCount isAux m (Nat.le_of_succ_le hm) hpref bM eM
      set c₀ : TapeCell P T := (bM, eM, ⟨idxM, lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩)
      let H : TapeSpace P T → ℝ := fun tape =>
        if tapeSeq I π isAux tape m (Nat.le_of_succ_le hm) = pref then 1 else 0
      let g : Fin P.C_O × Fin P.N_Ω → ℝ := fun y => if y = x then 1 else 0
      have hH_indep : ∀ t₁ t₂ : TapeSpace P T, (∀ c, c ≠ c₀ → t₁ c = t₂ c) → H t₁ = H t₂ := by
        intro t₁ t₂ hne
        have hiff : tapeSeq I π isAux t₁ m (Nat.le_of_succ_le hm) = pref ↔
            tapeSeq I π isAux t₂ m (Nat.le_of_succ_le hm) = pref := by
          constructor
          · intro h1
            refine tapeSeq_eq_depends_only_below I π isAux m (Nat.le_of_succ_le hm) pref t₁ t₂ ?_ h1
            intro b e r hr
            apply hne (b, e, r)
            intro heq
            have h1' : b = bM := congrArg Prod.fst heq
            have h2' : e = eM := congrArg (fun p => p.2.1) heq
            have h3' : r.1 = idxM := congrArg (fun p => p.2.2.1) heq
            subst h1'; subst h2'
            rw [h3'] at hr
            exact lt_irrefl idxM hr
          · intro h2
            refine tapeSeq_eq_depends_only_below I π isAux m (Nat.le_of_succ_le hm) pref t₂ t₁ ?_ h2
            intro b e r hr
            symm
            apply hne (b, e, r)
            intro heq
            have h1' : b = bM := congrArg Prod.fst heq
            have h2' : e = eM := congrArg (fun p => p.2.1) heq
            have h3' : r.1 = idxM := congrArg (fun p => p.2.2.1) heq
            subst h1'; subst h2'
            rw [h3'] at hr
            exact lt_irrefl idxM hr
        simp only [H, hiff]
      have hterm : ∀ tape : TapeSpace P T,
          (if tapeSeq I π isAux tape (m + 1) hm = seq then tapeProb I tape else 0) =
          tapeProb I tape * (H tape * g (tape c₀)) := by
        intro tape
        have hiff : tapeSeq I π isAux tape (m + 1) hm = seq ↔
            tapeSeq I π isAux tape m (Nat.le_of_succ_le hm) = pref ∧ tape c₀ = x := by
          rw [hseq_eq]
          constructor
          · intro h
            have hinit : tapeSeq I π isAux tape m (Nat.le_of_succ_le hm) = pref := by
              have := congrArg Fin.init h
              simpa [tapeSeq, fin_init_snoc] using this
            have hlast : tape c₀ = x := by
              have := congrArg (fun f => f (Fin.last m)) h
              simpa [tapeSeq, hinit, c₀, bM, eM, idxM, hpref, Fin.snoc_last] using this
            exact ⟨hinit, hlast⟩
          · rintro ⟨hinit, hlast⟩
            simp only [tapeSeq, hinit]
            congr 1
        dsimp only [H, g]
        by_cases h1 : tapeSeq I π isAux tape m (Nat.le_of_succ_le hm) = pref <;>
        by_cases h2 : tape c₀ = x <;>
        simp [hiff, h1, h2]
      simp_rw [hterm]
      rw [indep_cell_expect I c₀ H hH_indep g]
      have hleft : ∑ tape : TapeSpace P T, tapeProb I tape * H tape =
          trajProbPrefix I π m (Nat.le_of_succ_le hm) pref := by
        rw [← ih (Nat.le_of_succ_le hm) pref]
        refine Finset.sum_congr rfl (fun tape _ => ?_)
        dsimp only [H]; split_ifs <;> ring
      have hright : ∑ y : Fin P.C_O × Fin P.N_Ω, (I.dist c₀.2.1).prob y.1 y.2 * g y =
          (I.dist eM).prob x.1 x.2 := by
        dsimp only [g, c₀]
        simp
      rw [hleft, hright, hseq_eq, trajProbPrefix_succ]

lemma tape_coupling_expect {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T)
    (isAux : ∀ (t : Fin T), (Fin t.1 → RoundRecord P) → Bool)
    (F : (Fin T → Fin P.C_O × Fin P.N_Ω) → ℝ) :
    ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω, trajProb I π seq * F seq =
      ∑ tape : TapeSpace P T, tapeProb I tape * F (tapeSeq I π isAux tape T le_rfl) := by
  classical
  calc ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω, trajProb I π seq * F seq
      = ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
          (∑ tape : TapeSpace P T,
            if tapeSeq I π isAux tape T le_rfl = seq then tapeProb I tape else 0) * F seq := by
        refine Finset.sum_congr rfl (fun seq _ => ?_)
        rw [← trajProbPrefix_T, tape_coupling_prefix I π isAux T le_rfl seq]
    _ = ∑ tape : TapeSpace P T, ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
          (if tapeSeq I π isAux tape T le_rfl = seq then tapeProb I tape * F seq else 0) := by
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        exact Finset.sum_comm
    _ = ∑ tape : TapeSpace P T, tapeProb I tape * F (tapeSeq I π isAux tape T le_rfl) := by
        refine Finset.sum_congr rfl (fun tape _ => ?_)
        simp

-- Elementary MVT monotonicity helper (reusable in both Hoeffding and Pinsker proofs).
lemma le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnonpos : ∀ x ∈ Set.Ico a b, f' x ≤ 0) : f b ≤ f a :=
  image_le_of_deriv_right_le_deriv_boundary
    (B := fun _ => f a) (B' := fun _ => 0)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    le_rfl continuousOn_const
    (fun x _ => hasDerivWithinAt_const x (Set.Ici x) (f a))
    hnonpos (Set.right_mem_Icc.mpr hab)

-- Elementary Bernoulli MGF bound (Hoeffding's lemma): (1 - p) + p e^lam <= exp(lam p + lam^2 / 8).
lemma bernoulli_mgf_le {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 ≤ lam) :
    (1 - p) + p * Real.exp lam ≤ Real.exp (lam * p + lam ^ 2 / 8) := by
  have hden_pos : ∀ x : ℝ, 0 < (1 - p) + p * Real.exp x := by
    intro x
    by_cases hp : p = 0
    · rw [hp]; norm_num
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hexp : 0 < p * Real.exp x := mul_pos hp_pos (Real.exp_pos x)
      linarith
  let g : ℝ → ℝ := fun x => Real.log ((1 - p) + p * Real.exp x) - p * x - x ^ 2 / 8
  let h : ℝ → ℝ := fun x => p * Real.exp x / ((1 - p) + p * Real.exp x) - p - x / 4
  have hh_deriv : ∀ x : ℝ, HasDerivAt h
      ((p * Real.exp x / ((1 - p) + p * Real.exp x)) *
        (1 - p * Real.exp x / ((1 - p) + p * Real.exp x)) - 1 / 4) x := by
    intro x
    have hnum : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun y => (1 - p) + p * Real.exp y) (p * Real.exp x) x := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden (ne_of_gt (hden_pos x))
    have hq' : (p * Real.exp x * ((1 - p) + p * Real.exp x) - p * Real.exp x * (p * Real.exp x)) /
        ((1 - p) + p * Real.exp x) ^ 2 =
        (p * Real.exp x / ((1 - p) + p * Real.exp x)) *
          (1 - p * Real.exp x / ((1 - p) + p * Real.exp x)) := by
      have hd : (1 - p) + p * Real.exp x ≠ 0 := ne_of_gt (hden_pos x)
      field_simp [hd]
    rw [hq'] at hq
    have hlin : HasDerivAt (fun y => p + y / 4) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const 4).const_add p
    have hsub := hq.sub hlin
    convert hsub using 1
    ext y
    dsimp only [h, Pi.sub_apply, Pi.div_apply]
    ring
  have hh_nonpos : ∀ x : ℝ, 0 ≤ x → h x ≤ 0 := by
    intro x hx
    have hle := le_of_hasDerivAt_nonpos hx (fun y _ => hh_deriv y) (fun y _ => by
      set q := p * Real.exp y / ((1 - p) + p * Real.exp y)
      nlinarith [sq_nonneg (q - 1 / 2)])
    have h0 : h 0 = 0 := by dsimp only [h]; simp
    linarith
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (h x) x := by
    intro x
    have hnum : HasDerivAt (fun y => p * Real.exp y) (p * Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun y => (1 - p) + p * Real.exp y) (p * Real.exp x) x := by
      simpa using hnum.const_add (1 - p)
    have hlog := hden.log (ne_of_gt (hden_pos x))
    have hpx : HasDerivAt (fun y => p * y) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have hsq : HasDerivAt (fun y => y ^ 2 / 8) (x / 4) x := by
      have h2 := (hasDerivAt_pow 2 x).div_const 8
      convert h2 using 1
      ring
    exact (hlog.sub hpx).sub hsq
  have hg_nonpos : g lam ≤ 0 := by
    have hle := le_of_hasDerivAt_nonpos hlam (fun y _ => hg_deriv y)
      (fun y hy => hh_nonpos y hy.1)
    have h0 : g 0 = 0 := by dsimp only [g]; simp
    linarith
  have hlog_le : Real.log ((1 - p) + p * Real.exp lam) ≤ lam * p + lam ^ 2 / 8 := by
    dsimp only [g] at hg_nonpos
    linarith
  calc (1 - p) + p * Real.exp lam
      = Real.exp (Real.log ((1 - p) + p * Real.exp lam)) := (Real.exp_log (hden_pos lam)).symm
    _ ≤ Real.exp (lam * p + lam ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

-- Finite i.i.d. Bernoulli Hoeffding upper-tail inequality on JointDist.
lemma fin_bernoulli_hoeffding {C_O N_Ω : ℕ} (D : JointDist C_O N_Ω)
    (pred : Fin C_O → Prop) [DecidablePred pred]
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    let p : ℝ := ∑ o ∈ Finset.univ.filter pred, D.margO o
    (∑ xs : Fin n → Fin C_O × Fin N_Ω,
      if ((Finset.univ.filter (fun r : Fin n => pred (xs r).1)).card : ℝ) / (n : ℝ) - p > t then
        ∏ r : Fin n, D.prob (xs r).1 (xs r).2
      else 0) ≤ Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp0 : 0 ≤ p := Finset.sum_nonneg (fun o _ => D.margO_nonneg o)
  have hp1 : p ≤ 1 := by
    calc p ≤ ∑ o : Fin C_O, D.margO o :=
          Finset.sum_le_univ_sum_of_nonneg (fun o => D.margO_nonneg o)
      _ = 1 := D.sum_margO
  set lam : ℝ := 4 * t
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity
  have hstep1 : ∀ x : Fin C_O × Fin N_Ω,
      D.prob x.1 x.2 * Real.exp (lam * ((if pred x.1 then (1 : ℝ) else 0) - p)) =
      D.prob x.1 x.2 * (Real.exp (-lam * p) * (if pred x.1 then Real.exp lam else 1)) := by
    intro x
    split_ifs
    · rw [← Real.exp_add]; congr 2; ring
    · rw [mul_one]; congr 2; ring
  have h1D : ∑ x : Fin C_O × Fin N_Ω,
      D.prob x.1 x.2 * Real.exp (lam * ((if pred x.1 then (1 : ℝ) else 0) - p)) ≤
      Real.exp (lam ^ 2 / 8) := by
    simp_rw [hstep1]
    rw [Fintype.sum_prod_type]
    have hsumO : ∑ o : Fin C_O, ∑ ω : Fin N_Ω,
        D.prob o ω * (Real.exp (-lam * p) * (if pred o then Real.exp lam else 1)) =
        Real.exp (-lam * p) * ((1 - p) + p * Real.exp lam) := by
      have hinner : ∀ o : Fin C_O,
          ∑ ω : Fin N_Ω, D.prob o ω * (Real.exp (-lam * p) * (if pred o then Real.exp lam else 1)) =
          Real.exp (-lam * p) * (D.margO o * (if pred o then Real.exp lam else 1)) := by
        intro o
        rw [← Finset.sum_mul]
        unfold JointDist.margO
        ring
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin C_O)) pred
        (fun o => D.margO o * (if pred o then Real.exp lam else 1))).symm
      rw [hsplit]
      have hpos : ∑ o ∈ Finset.univ.filter pred, D.margO o * (if pred o then Real.exp lam else 1) =
          p * Real.exp lam := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun o ho => ?_)
        simp [(Finset.mem_filter.mp ho).2]
      have hneg : ∑ o ∈ Finset.univ.filter (fun o => ¬ pred o),
          D.margO o * (if pred o then Real.exp lam else 1) = 1 - p := by
        have hsum_not : ∑ o ∈ Finset.univ.filter (fun o => ¬ pred o), D.margO o = 1 - p := by
          have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin C_O)) pred
            (fun o => D.margO o)
          rw [D.sum_margO] at this
          linarith
        rw [← hsum_not]
        refine Finset.sum_congr rfl (fun o ho => ?_)
        simp [(Finset.mem_filter.mp ho).2]
      rw [hpos, hneg]; ring
    rw [hsumO]
    calc Real.exp (-lam * p) * ((1 - p) + p * Real.exp lam)
        ≤ Real.exp (-lam * p) * Real.exp (lam * p + lam ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (bernoulli_mgf_le hp0 hp1 hlam) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (lam ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring
  have hprod_bound : ∑ xs : Fin n → Fin C_O × Fin N_Ω,
      (∏ r : Fin n, D.prob (xs r).1 (xs r).2) *
        Real.exp (lam * (((Finset.univ.filter (fun r : Fin n => pred (xs r).1)).card : ℝ) - (n : ℝ) * p)) ≤
      Real.exp ((n : ℝ) * (lam ^ 2 / 8)) := by
    have hfactor : ∀ xs : Fin n → Fin C_O × Fin N_Ω,
        (∏ r : Fin n, D.prob (xs r).1 (xs r).2) *
          Real.exp (lam * (((Finset.univ.filter (fun r : Fin n => pred (xs r).1)).card : ℝ) - (n : ℝ) * p)) =
        ∏ r : Fin n, D.prob (xs r).1 (xs r).2 * Real.exp (lam * ((if pred (xs r).1 then (1 : ℝ) else 0) - p)) := by
      intro xs
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 2
      rw [Finset.card_filter]
      push_cast
      rfl
    simp_rw [hfactor]
    have hps := (Fintype.prod_sum (fun (_r : Fin n) (x : Fin C_O × Fin N_Ω) =>
      D.prob x.1 x.2 * Real.exp (lam * ((if pred x.1 then (1 : ℝ) else 0) - p)))).symm
    rw [hps]
    calc ∏ _r : Fin n, (∑ x : Fin C_O × Fin N_Ω,
            D.prob x.1 x.2 * Real.exp (lam * ((if pred x.1 then (1 : ℝ) else 0) - p)))
        ≤ ∏ _r : Fin n, Real.exp (lam ^ 2 / 8) :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            mul_nonneg (D.nonneg _ _) (le_of_lt (Real.exp_pos _)))) (fun _ _ => h1D)
      _ = Real.exp ((n : ℝ) * (lam ^ 2 / 8)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have hmarkov : Real.exp (lam * (n : ℝ) * t) *
      (∑ xs : Fin n → Fin C_O × Fin N_Ω,
        if ((Finset.univ.filter (fun r : Fin n => pred (xs r).1)).card : ℝ) / (n : ℝ) - p > t then
          ∏ r : Fin n, D.prob (xs r).1 (xs r).2
        else 0) ≤
      Real.exp ((n : ℝ) * (lam ^ 2 / 8)) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun xs _ => ?_)) hprod_bound
    split_ifs with hgt
    · have hdiff : (n : ℝ) * t <
          ((Finset.univ.filter (fun r : Fin n => pred (xs r).1)).card : ℝ) - (n : ℝ) * p := by
        have h1 : t * (n : ℝ) <
            (((Finset.univ.filter (fun r : Fin n => pred (xs r).1)).card : ℝ) / (n : ℝ) - p) * (n : ℝ) :=
          mul_lt_mul_of_pos_right hgt hn_pos
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hn_pos)] at h1
        linarith
      have hexp_le : Real.exp (lam * (n : ℝ) * t) ≤
          Real.exp (lam * (((Finset.univ.filter (fun r : Fin n => pred (xs r).1)).card : ℝ) - (n : ℝ) * p)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_of_lt hdiff) hlam
      have hpr_nn : 0 ≤ ∏ r : Fin n, D.prob (xs r).1 (xs r).2 :=
        Finset.prod_nonneg (fun _ _ => D.nonneg _ _)
      calc Real.exp (lam * (n : ℝ) * t) * ∏ r : Fin n, D.prob (xs r).1 (xs r).2
          = (∏ r : Fin n, D.prob (xs r).1 (xs r).2) * Real.exp (lam * (n : ℝ) * t) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp_le hpr_nn
    · rw [mul_zero]
      exact mul_nonneg (Finset.prod_nonneg (fun _ _ => D.nonneg _ _)) (le_of_lt (Real.exp_pos _))
  have hexp_pos : 0 < Real.exp (lam * (n : ℝ) * t) := Real.exp_pos _
  rw [← le_div_iff₀' hexp_pos] at hmarkov
  calc _ ≤ Real.exp ((n : ℝ) * (lam ^ 2 / 8)) / Real.exp (lam * (n : ℝ) * t) := hmarkov
    _ = Real.exp (-2 * (n : ℝ) * t ^ 2) := by
        rw [← Real.exp_sub]
        congr 1
        dsimp only [lam]
        ring

-- Scheffe's l1 identity on a finite set S.
lemma scheffe_l1_eq {α : Type*} [DecidableEq α] (S : Finset α) (p q : α → ℝ)
    (hsum : ∑ x ∈ S, p x = ∑ x ∈ S, q x) :
    ∑ x ∈ S, |p x - q x| = 2 * ∑ x ∈ S.filter (fun x => q x ≤ p x), (p x - q x) := by
  let A := S.filter (fun x => q x ≤ p x)
  let B := S.filter (fun x => ¬ q x ≤ p x)
  have hsplit : ∑ x ∈ S, |p x - q x| = (∑ x ∈ A, |p x - q x|) + ∑ x ∈ B, |p x - q x| :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => q x ≤ p x) (fun x => |p x - q x|)).symm
  have hA : ∑ x ∈ A, |p x - q x| = ∑ x ∈ A, (p x - q x) :=
    Finset.sum_congr rfl (fun x hx => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2))
  have hB : ∑ x ∈ B, |p x - q x| = ∑ x ∈ B, (q x - p x) :=
    Finset.sum_congr rfl (fun x hx => by
      have hlt : p x < q x := not_le.mp (Finset.mem_filter.mp hx).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub])
  have hzero : (∑ x ∈ A, (p x - q x)) + ∑ x ∈ B, (p x - q x) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_sub_distrib, hsum, sub_self]
  have hB_eq : ∑ x ∈ B, (q x - p x) = ∑ x ∈ A, (p x - q x) := by
    have hneg : ∑ x ∈ B, (q x - p x) = - ∑ x ∈ B, (p x - q x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => by ring)
    linarith
  rw [hsplit, hA, hB, hB_eq]; ring

-- Missing-mass single-atom probability bound: (1 - q(sigma))^n <= exp(-n * q(sigma)).
lemma fin_missing_atom_prob {C_O N_Ω : ℕ} (hΩ : 0 < N_Ω) (D : JointDist C_O N_Ω)
    (σ : Simplex N_Ω) (n : ℕ) :
    (∑ xs : Fin n → Fin C_O × Fin N_Ω,
      if ∀ r : Fin n, 0 < D.margO (xs r).1 ∧ D.postMap hΩ (xs r).1 ≠ σ then
        ∏ r : Fin n, D.prob (xs r).1 (xs r).2
      else 0) ≤ Real.exp (-(n : ℝ) * D.qMass hΩ σ) := by
  classical
  have hfactor : ∀ xs : Fin n → Fin C_O × Fin N_Ω,
      (if ∀ r : Fin n, 0 < D.margO (xs r).1 ∧ D.postMap hΩ (xs r).1 ≠ σ then
        ∏ r : Fin n, D.prob (xs r).1 (xs r).2
      else 0) =
      ∏ r : Fin n,
        if 0 < D.margO (xs r).1 ∧ D.postMap hΩ (xs r).1 ≠ σ then D.prob (xs r).1 (xs r).2 else 0 := by
    intro xs
    by_cases h : ∀ r : Fin n, 0 < D.margO (xs r).1 ∧ D.postMap hΩ (xs r).1 ≠ σ
    · rw [if_pos h]
      refine Finset.prod_congr rfl (fun r _ => by rw [if_pos (h r)])
    · rw [if_neg h]
      push_neg at h
      rcases h with ⟨r₀, hr₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      rw [if_neg]
      intro hc
      exact hc.2 (hr₀ hc.1)
  simp_rw [hfactor]
  have hps := (Fintype.prod_sum (fun (_r : Fin n) (x : Fin C_O × Fin N_Ω) =>
    if 0 < D.margO x.1 ∧ D.postMap hΩ x.1 ≠ σ then D.prob x.1 x.2 else 0)).symm
  rw [hps]
  have h1 : ∑ x : Fin C_O × Fin N_Ω,
      (if 0 < D.margO x.1 ∧ D.postMap hΩ x.1 ≠ σ then D.prob x.1 x.2 else 0) =
      1 - D.qMass hΩ σ := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ o : Fin C_O,
        ∑ ω : Fin N_Ω, (if 0 < D.margO o ∧ D.postMap hΩ o ≠ σ then D.prob o ω else 0) =
        if 0 < D.margO o ∧ D.postMap hΩ o ≠ σ then D.margO o else 0 := by
      intro o
      split_ifs <;> simp [JointDist.margO]
    simp_rw [hinner]
    unfold JointDist.qMass
    have hsplit : ∑ o : Fin C_O, D.margO o =
        (∑ o ∈ Finset.univ.filter (fun o => 0 < D.margO o ∧ D.postMap hΩ o = σ), D.margO o) +
        (∑ o ∈ Finset.univ.filter (fun o => ¬ (0 < D.margO o ∧ D.postMap hΩ o = σ)), D.margO o) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [D.sum_margO] at hsplit
    have heq : ∑ o : Fin C_O, (if 0 < D.margO o ∧ D.postMap hΩ o ≠ σ then D.margO o else 0) =
        ∑ o ∈ Finset.univ.filter (fun o => ¬ (0 < D.margO o ∧ D.postMap hΩ o = σ)), D.margO o := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset (by
        intro o ho
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
        intro hc
        exact ho.2 hc.2) (fun o ho hnot => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho hnot
      have hm0 : ¬ 0 < D.margO o := by
        intro hpos
        by_cases heq' : D.postMap hΩ o = σ
        · exact ho ⟨hpos, heq'⟩
        · exact hnot ⟨hpos, heq'⟩
      exact le_antisymm (not_lt.mp hm0) (D.margO_nonneg o)
    linarith
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1m_nn : 0 ≤ 1 - D.qMass hΩ σ := by
    rw [← h1]
    exact Finset.sum_nonneg (fun x _ => by split_ifs; exact D.nonneg _ _; exact le_rfl)
  calc (1 - D.qMass hΩ σ) ^ n
      ≤ (Real.exp (-D.qMass hΩ σ)) ^ n := by
        refine pow_le_pow_left₀ h1m_nn ?_ n
        linarith [Real.add_one_le_exp (-D.qMass hΩ σ)]
    _ = Real.exp (-(n : ℝ) * D.qMass hΩ σ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

-- Good event E on the 2K-tape probability space and Lemma 5.1(2).
def tapeValid {P : Params} {T : ℕ} (I : AdmissibleInstance P) (tape : TapeSpace P T) : Prop :=
  ∀ c : TapeCell P T, 0 < (I.dist c.2.1).prob (tape c).1 (tape c).2

lemma tapeProb_eq_zero_of_not_valid {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    {tape : TapeSpace P T} (hnot : ¬ tapeValid I tape) :
    tapeProb I tape = 0 := by
  unfold tapeValid at hnot
  push_neg at hnot
  rcases hnot with ⟨c, hc⟩
  have h0 : (I.dist c.2.1).prob (tape c).1 (tape c).2 = 0 :=
    le_antisymm hc ((I.dist c.2.1).nonneg _ _)
  unfold tapeProb
  exact Finset.prod_eq_zero (Finset.mem_univ c) h0

noncomputable def dataTapeVec {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (tape : TapeSpace P T) (e : Fin P.K) (n : ℕ) (hn : n ≤ T) : Fin n → Simplex P.N_Ω :=
  fun r => (I.dist e).postMap P.hΩ (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 hn⟩)).1

lemma dataTapeVec_mem_suppQ {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    {tape : TapeSpace P T} (hval : tapeValid I tape) (e : Fin P.K) (n : ℕ) (hn : n ≤ T)
    (r : Fin n) :
    dataTapeVec I tape e n hn r ∈ (I.dist e).suppQ P.hΩ := by
  classical
  set c : TapeCell P T := (false, e, ⟨r.1, lt_of_lt_of_le r.2 hn⟩)
  have hprob : 0 < (I.dist e).prob (tape c).1 (tape c).2 := hval c
  have hmarg : 0 < (I.dist e).margO (tape c).1 := by
    have hle : (I.dist e).prob (tape c).1 (tape c).2 ≤ (I.dist e).margO (tape c).1 :=
      Finset.single_le_sum (fun ω _ => (I.dist e).nonneg _ ω) (Finset.mem_univ (tape c).2)
    linarith
  unfold dataTapeVec JointDist.suppQ
  exact Finset.mem_image.mpr ⟨(tape c).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmarg⟩, rfl⟩

noncomputable def empL1 {P : Params} (I : AdmissibleInstance P) (e : Fin P.K)
    {n : ℕ} (xs : Fin n → Simplex P.N_Ω) : ℝ :=
  ∑ σ ∈ (I.dist e).suppQ P.hΩ, |empMass xs σ - (I.dist e).qMass P.hΩ σ|

def goodEvent {P : Params} {T : ℕ} (I : AdmissibleInstance P) (tape : TapeSpace P T) : Prop :=
  tapeValid I tape ∧
  ∀ (e : Fin P.K) (n : ℕ) (_hn1 : 1 ≤ n) (hnT : n ≤ T),
    P.B_S * (∑ σ ∈ (I.dist e).suppQ P.hΩ \ empSupp (dataTapeVec I tape e n hnT),
      (I.dist e).qMass P.hΩ σ) ≤ etaParam P T n ∧
    empL1 I e (dataTapeVec I tape e n hnT) ≤ deltaQParam P T n

-- Equation (5.6): l1 concentration gives uniform expectation accuracy with factor (B_u + B_S / 2).
lemma empExp_profit_diff_le {P : Params} (I : AdmissibleInstance P) (e : Fin P.K)
    {n : ℕ} (hn : 0 < n) (xs : Fin n → Simplex P.N_Ω)
    (hsub : ∀ r : Fin n, xs r ∈ (I.dist e).suppQ P.hΩ)
    (S : ProperScore P.N_Ω P.B_S) :
    |empExp xs (fun σ => optUtil P.hA I.pub.u σ - S.expected σ) - effortProfit I e S| ≤
      (P.B_u + P.B_S / 2) * empL1 I e xs := by
  have hsupp_sub : empSupp xs ⊆ (I.dist e).suppQ P.hΩ := by
    classical
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨r, _, rfl⟩
    exact hsub r
  unfold effortProfit
  rw [empExp_eq_sum_empMass xs hsupp_sub, (I.dist e).expQ_eq_sum_suppQ P.hΩ]
  rw [← Finset.sum_sub_distrib]
  have hshift :
      ∑ σ ∈ (I.dist e).suppQ P.hΩ,
        (empMass xs σ * (optUtil P.hA I.pub.u σ - S.expected σ) -
          (I.dist e).qMass P.hΩ σ * (optUtil P.hA I.pub.u σ - S.expected σ)) =
      ∑ σ ∈ (I.dist e).suppQ P.hΩ,
        (empMass xs σ - (I.dist e).qMass P.hΩ σ) *
          (optUtil P.hA I.pub.u σ - (S.expected σ - P.B_S / 2)) := by
    have hzero : ∑ σ ∈ (I.dist e).suppQ P.hΩ,
        (empMass xs σ - (I.dist e).qMass P.hΩ σ) * (P.B_S / 2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib,
        sum_empMass_eq_one hn xs hsupp_sub, (I.dist e).sum_qMass_eq_one P.hΩ, sub_self, zero_mul]
    have hdiff :
        (∑ σ ∈ (I.dist e).suppQ P.hΩ,
          (empMass xs σ - (I.dist e).qMass P.hΩ σ) *
            (optUtil P.hA I.pub.u σ - (S.expected σ - P.B_S / 2))) -
        (∑ σ ∈ (I.dist e).suppQ P.hΩ,
          (empMass xs σ * (optUtil P.hA I.pub.u σ - S.expected σ) -
            (I.dist e).qMass P.hΩ σ * (optUtil P.hA I.pub.u σ - S.expected σ))) =
        ∑ σ ∈ (I.dist e).suppQ P.hΩ,
          (empMass xs σ - (I.dist e).qMass P.hΩ σ) * (P.B_S / 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun σ _ => by ring)
    linarith
  rw [hshift]
  unfold empL1
  rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun σ _ => ?_))
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hu : |optUtil P.hA I.pub.u σ| ≤ P.B_u := abs_optUtil_le I.pub σ
  have hS0 : 0 ≤ S.expected σ := S.expected_nonneg σ
  have hSB : S.expected σ ≤ P.B_S := S.expected_le σ
  have hSabs : |S.expected σ - P.B_S / 2| ≤ P.B_S / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |optUtil P.hA I.pub.u σ - (S.expected σ - P.B_S / 2)|
      ≤ |optUtil P.hA I.pub.u σ| + |S.expected σ - P.B_S / 2| := abs_sub _ _
    _ ≤ P.B_u + P.B_S / 2 := add_le_add hu hSabs

-- Lemma 5.1(2): P(goodEvent^c) <= 1 / T.
lemma badEvent_prob_le {P : Params} {T : ℕ} (hT : 1 ≤ T) (I : AdmissibleInstance P) :
    (∑ tape : TapeSpace P T, if goodEvent I tape then 0 else tapeProb I tape) ≤ 1 / (T : ℝ) := by
  classical
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr P.hK
  have hO_pos : (0 : ℝ) < (P.C_O : ℝ) := Nat.cast_pos.mpr P.hO
  -- Bad missing-mass indicator per (e, n, sigma) and bad l1 indicator per (e, n, A).
  let badMiss (e : Fin P.K) (n : ℕ) (hn : n ≤ T) (σ : Simplex P.N_Ω) (tape : TapeSpace P T) : Prop :=
    tapeValid I tape ∧
    Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ) < (I.dist e).qMass P.hΩ σ ∧
    σ ∉ empSupp (dataTapeVec I tape e n hn)
  let badL1 (e : Fin P.K) (n : ℕ) (hn : n ≤ T) (A : Finset (Simplex P.N_Ω)) (tape : TapeSpace P T) : Prop :=
    tapeValid I tape ∧
    (∑ σ ∈ A, empMass (dataTapeVec I tape e n hn) σ) - (∑ σ ∈ A, (I.dist e).qMass P.hΩ σ) >
      deltaQParam P T n / 2
  -- Step 1: Pointwise union bound over all (e, n, sigma) and (e, n, A).
  have hpointwise : ∀ tape : TapeSpace P T,
      (if goodEvent I tape then 0 else tapeProb I tape) ≤
      (∑ e : Fin P.K, ∑ n : Fin T,
        ∑ σ ∈ (I.dist e).suppQ P.hΩ,
          if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0) +
      (∑ e : Fin P.K, ∑ n : Fin T,
        ∑ A ∈ ((I.dist e).suppQ P.hΩ).powerset,
          if badL1 e (n.1 + 1) n.2 A tape then tapeProb I tape else 0) := by
    intro tape
    have hnn_all : 0 ≤
        (∑ e : Fin P.K, ∑ n : Fin T,
          ∑ σ ∈ (I.dist e).suppQ P.hΩ,
            if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0) +
        (∑ e : Fin P.K, ∑ n : Fin T,
          ∑ A ∈ ((I.dist e).suppQ P.hΩ).powerset,
            if badL1 e (n.1 + 1) n.2 A tape then tapeProb I tape else 0) := by
      refine add_nonneg ?_ ?_ <;>
        exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => by split_ifs; exact tapeProb_nonneg I tape; exact le_rfl)))
    by_cases hgood : goodEvent I tape
    · rw [if_pos hgood]; exact hnn_all
    · rw [if_neg hgood]
      by_cases hval : tapeValid I tape
      · unfold goodEvent at hgood
        push_neg at hgood
        rcases hgood hval with ⟨e, n, hn1, hnT, hfail⟩
        set nIdx : Fin T := ⟨n - 1, by omega⟩
        have hn_eq : nIdx.1 + 1 = n := by dsimp only [nIdx]; omega
        have hvec_eq : dataTapeVec I tape e (nIdx.1 + 1) nIdx.2 =
            fun r => dataTapeVec I tape e n hnT ⟨r.1, by omega⟩ := rfl
        by_cases hmiss : ¬ P.B_S * (∑ σ ∈ (I.dist e).suppQ P.hΩ \ empSupp (dataTapeVec I tape e n hnT),
            (I.dist e).qMass P.hΩ σ) ≤ etaParam P T n
        · -- Some unobserved sigma has qMass > log(2 K C_O T^2) / n.
          push_neg at hmiss
          have hex : ∃ σ ∈ (I.dist e).suppQ P.hΩ,
              Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ) < (I.dist e).qMass P.hΩ σ ∧
              σ ∉ empSupp (dataTapeVec I tape e n hnT) := by
            by_contra hall
            push_neg at hall
            have hsum_le : ∑ σ ∈ (I.dist e).suppQ P.hΩ \ empSupp (dataTapeVec I tape e n hnT),
                (I.dist e).qMass P.hΩ σ ≤
                (P.C_O : ℝ) * (Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ)) := by
              calc ∑ σ ∈ (I.dist e).suppQ P.hΩ \ empSupp (dataTapeVec I tape e n hnT),
                    (I.dist e).qMass P.hΩ σ
                  ≤ ∑ _σ ∈ (I.dist e).suppQ P.hΩ \ empSupp (dataTapeVec I tape e n hnT),
                      (Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ)) := by
                    refine Finset.sum_le_sum (fun σ hσ => ?_)
                    rw [Finset.mem_sdiff] at hσ
                    by_contra hlt
                    push_neg at hlt
                    exact hσ.2 (hall σ hσ.1 hlt)
                _ = (((I.dist e).suppQ P.hΩ \ empSupp (dataTapeVec I tape e n hnT)).card : ℝ) *
                      (Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (P.C_O : ℝ) * (Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ)) := by
                    have hcard : (((I.dist e).suppQ P.hΩ \ empSupp (dataTapeVec I tape e n hnT)).card : ℝ) ≤
                        (P.C_O : ℝ) := by
                      exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset)
                        ((I.dist e).suppQ_card_le P.hΩ)
                    have hlog_nn : 0 ≤ Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ) := by
                      have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := Nat.one_le_cast.mpr P.hK
                      have hO1 : (1 : ℝ) ≤ (P.C_O : ℝ) := Nat.one_le_cast.mpr P.hO
                      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
                      have h1 : (1 : ℝ) ≤ 2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2 := by
                        have : (1 : ℝ) ≤ (P.K : ℝ) * (P.C_O : ℝ) := by nlinarith
                        have : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
                        nlinarith
                      exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
                    exact mul_le_mul_of_nonneg_right hcard hlog_nn
            have hBS_mul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt P.hBS)
            unfold etaParam at hmiss
            linarith [show P.B_S * ((P.C_O : ℝ) *
                (Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ))) =
                P.B_S * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / (n : ℝ) by ring]
          rcases hex with ⟨σ, hσ_mem, hq_gt, hnot_emp⟩
          have hbad : badMiss e (nIdx.1 + 1) nIdx.2 σ tape := by
            refine ⟨hval, ?_, ?_⟩
            · rwa [hn_eq]
            · intro hmem
              apply hnot_emp
              rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
              exact Finset.mem_image.mpr ⟨⟨r.1, by omega⟩, Finset.mem_univ _, hr⟩
          have hle1 : tapeProb I tape ≤
              ∑ e' : Fin P.K, ∑ n' : Fin T, ∑ σ' ∈ (I.dist e').suppQ P.hΩ,
                if badMiss e' (n'.1 + 1) n'.2 σ' tape then tapeProb I tape else 0 := by
            have h1 : tapeProb I tape ≤
                ∑ σ' ∈ (I.dist e).suppQ P.hΩ,
                  if badMiss e (nIdx.1 + 1) nIdx.2 σ' tape then tapeProb I tape else 0 := by
              calc tapeProb I tape
                  = if badMiss e (nIdx.1 + 1) nIdx.2 σ tape then tapeProb I tape else 0 :=
                    (if_pos hbad).symm
                _ ≤ ∑ σ' ∈ (I.dist e).suppQ P.hΩ,
                      if badMiss e (nIdx.1 + 1) nIdx.2 σ' tape then tapeProb I tape else 0 :=
                    Finset.single_le_sum (f := fun σ' =>
                      if badMiss e (nIdx.1 + 1) nIdx.2 σ' tape then tapeProb I tape else 0)
                      (fun _ _ => by dsimp only; split_ifs; exact tapeProb_nonneg I tape; exact le_rfl) hσ_mem
            have h2 : (∑ σ' ∈ (I.dist e).suppQ P.hΩ,
                  if badMiss e (nIdx.1 + 1) nIdx.2 σ' tape then tapeProb I tape else 0) ≤
                ∑ n' : Fin T, ∑ σ' ∈ (I.dist e).suppQ P.hΩ,
                  if badMiss e (n'.1 + 1) n'.2 σ' tape then tapeProb I tape else 0 :=
              Finset.single_le_sum (f := fun n' : Fin T =>
                ∑ σ' ∈ (I.dist e).suppQ P.hΩ,
                  if badMiss e (n'.1 + 1) n'.2 σ' tape then tapeProb I tape else 0)
                (fun _ _ => Finset.sum_nonneg (fun _ _ => by
                  split_ifs; exact tapeProb_nonneg I tape; exact le_rfl)) (Finset.mem_univ nIdx)
            have h3 : (∑ n' : Fin T, ∑ σ' ∈ (I.dist e).suppQ P.hΩ,
                  if badMiss e (n'.1 + 1) n'.2 σ' tape then tapeProb I tape else 0) ≤
                ∑ e' : Fin P.K, ∑ n' : Fin T, ∑ σ' ∈ (I.dist e').suppQ P.hΩ,
                  if badMiss e' (n'.1 + 1) n'.2 σ' tape then tapeProb I tape else 0 :=
              Finset.single_le_sum (f := fun e' : Fin P.K =>
                ∑ n' : Fin T, ∑ σ' ∈ (I.dist e').suppQ P.hΩ,
                  if badMiss e' (n'.1 + 1) n'.2 σ' tape then tapeProb I tape else 0)
                (fun _ _ => Finset.sum_nonneg (fun _ _ =>
                  Finset.sum_nonneg (fun _ _ => by
                    split_ifs; exact tapeProb_nonneg I tape; exact le_rfl))) (Finset.mem_univ e)
            linarith
          have hnn2 : 0 ≤ ∑ e' : Fin P.K, ∑ n' : Fin T, ∑ A ∈ ((I.dist e').suppQ P.hΩ).powerset,
              if badL1 e' (n'.1 + 1) n'.2 A tape then tapeProb I tape else 0 :=
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
              Finset.sum_nonneg (fun _ _ => by split_ifs; exact tapeProb_nonneg I tape; exact le_rfl)))
          linarith
        · -- l1 error failed: Scheffe produces witness subset A in powerset.
          push_neg at hmiss
          have hl1_gt : deltaQParam P T n < empL1 I e (dataTapeVec I tape e n hnT) := hfail hmiss
          have hsupp_sub : empSupp (dataTapeVec I tape e n hnT) ⊆ (I.dist e).suppQ P.hΩ := by
            intro σ hσ
            rcases Finset.mem_image.mp hσ with ⟨r, _, rfl⟩
            exact dataTapeVec_mem_suppQ I hval e n hnT r
          have hsum_eq : ∑ σ ∈ (I.dist e).suppQ P.hΩ, empMass (dataTapeVec I tape e n hnT) σ =
              ∑ σ ∈ (I.dist e).suppQ P.hΩ, (I.dist e).qMass P.hΩ σ := by
            rw [sum_empMass_eq_one hn1 _ hsupp_sub, (I.dist e).sum_qMass_eq_one P.hΩ]
          have hsch := scheffe_l1_eq ((I.dist e).suppQ P.hΩ)
            (empMass (dataTapeVec I tape e n hnT)) ((I.dist e).qMass P.hΩ) hsum_eq
          set A : Finset (Simplex P.N_Ω) :=
            ((I.dist e).suppQ P.hΩ).filter (fun σ =>
              (I.dist e).qMass P.hΩ σ ≤ empMass (dataTapeVec I tape e n hnT) σ)
          have hA_mem : A ∈ ((I.dist e).suppQ P.hΩ).powerset :=
            Finset.mem_powerset.mpr (Finset.filter_subset _ _)
          have hA_gt : (∑ σ ∈ A, empMass (dataTapeVec I tape e n hnT) σ) -
              (∑ σ ∈ A, (I.dist e).qMass P.hΩ σ) > deltaQParam P T n / 2 := by
            rw [← Finset.sum_sub_distrib]
            unfold empL1 at hl1_gt
            linarith
          have hmass_eq : ∀ σ, empMass (dataTapeVec I tape e (nIdx.1 + 1) nIdx.2) σ =
              empMass (dataTapeVec I tape e n hnT) σ := by
            intro σ
            unfold empMass
            congr 1
            · norm_cast
              refine Finset.card_bij (fun r _ => (⟨r.1, by omega⟩ : Fin n))
                (fun r hr => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                  exact hr)
                (fun r₁ _ r₂ _ h => by dsimp only at h; exact Fin.ext (Fin.mk.inj h))
                (fun r hr => ⟨⟨r.1, by omega⟩, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
                  exact hr, by ext; rfl⟩)
            · exact_mod_cast hn_eq
          have hbad : badL1 e (nIdx.1 + 1) nIdx.2 A tape := by
            refine ⟨hval, ?_⟩
            simp_rw [hmass_eq, hn_eq]
            exact hA_gt
          have hle2 : tapeProb I tape ≤
              ∑ e' : Fin P.K, ∑ n' : Fin T, ∑ A' ∈ ((I.dist e').suppQ P.hΩ).powerset,
                if badL1 e' (n'.1 + 1) n'.2 A' tape then tapeProb I tape else 0 := by
            have h1 : tapeProb I tape ≤
                ∑ A' ∈ ((I.dist e).suppQ P.hΩ).powerset,
                  if badL1 e (nIdx.1 + 1) nIdx.2 A' tape then tapeProb I tape else 0 := by
              calc tapeProb I tape
                  = if badL1 e (nIdx.1 + 1) nIdx.2 A tape then tapeProb I tape else 0 :=
                    (if_pos hbad).symm
                _ ≤ ∑ A' ∈ ((I.dist e).suppQ P.hΩ).powerset,
                      if badL1 e (nIdx.1 + 1) nIdx.2 A' tape then tapeProb I tape else 0 :=
                    Finset.single_le_sum (f := fun A' =>
                      if badL1 e (nIdx.1 + 1) nIdx.2 A' tape then tapeProb I tape else 0)
                      (fun _ _ => by dsimp only; split_ifs; exact tapeProb_nonneg I tape; exact le_rfl) hA_mem
            have h2 : (∑ A' ∈ ((I.dist e).suppQ P.hΩ).powerset,
                  if badL1 e (nIdx.1 + 1) nIdx.2 A' tape then tapeProb I tape else 0) ≤
                ∑ n' : Fin T, ∑ A' ∈ ((I.dist e).suppQ P.hΩ).powerset,
                  if badL1 e (n'.1 + 1) n'.2 A' tape then tapeProb I tape else 0 :=
              Finset.single_le_sum (f := fun n' : Fin T =>
                ∑ A' ∈ ((I.dist e).suppQ P.hΩ).powerset,
                  if badL1 e (n'.1 + 1) n'.2 A' tape then tapeProb I tape else 0)
                (fun _ _ => Finset.sum_nonneg (fun _ _ => by
                  split_ifs; exact tapeProb_nonneg I tape; exact le_rfl)) (Finset.mem_univ nIdx)
            have h3 : (∑ n' : Fin T, ∑ A' ∈ ((I.dist e).suppQ P.hΩ).powerset,
                  if badL1 e (n'.1 + 1) n'.2 A' tape then tapeProb I tape else 0) ≤
                ∑ e' : Fin P.K, ∑ n' : Fin T, ∑ A' ∈ ((I.dist e').suppQ P.hΩ).powerset,
                  if badL1 e' (n'.1 + 1) n'.2 A' tape then tapeProb I tape else 0 :=
              Finset.single_le_sum (f := fun e' : Fin P.K =>
                ∑ n' : Fin T, ∑ A' ∈ ((I.dist e').suppQ P.hΩ).powerset,
                  if badL1 e' (n'.1 + 1) n'.2 A' tape then tapeProb I tape else 0)
                (fun _ _ => Finset.sum_nonneg (fun _ _ =>
                  Finset.sum_nonneg (fun _ _ => by
                    split_ifs; exact tapeProb_nonneg I tape; exact le_rfl))) (Finset.mem_univ e)
            linarith
          have hnn1 : 0 ≤ ∑ e' : Fin P.K, ∑ n' : Fin T, ∑ σ' ∈ (I.dist e').suppQ P.hΩ,
              if badMiss e' (n'.1 + 1) n'.2 σ' tape then tapeProb I tape else 0 :=
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
              Finset.sum_nonneg (fun _ _ => by split_ifs; exact tapeProb_nonneg I tape; exact le_rfl)))
          linarith
      · have h0 := tapeProb_eq_zero_of_not_valid I hval
        linarith
  -- Step 2: Sum over tape and bound each of the two union-bound sums by 1 / (2 T).
  have hsum_miss :
      ∑ e : Fin P.K, ∑ n : Fin T, ∑ σ ∈ (I.dist e).suppQ P.hΩ,
        (∑ tape : TapeSpace P T, if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0) ≤
      1 / (2 * (T : ℝ)) := by
    have hsingle : ∀ (e : Fin P.K) (n : Fin T) (σ : Simplex P.N_Ω),
        (∑ tape : TapeSpace P T, if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0) ≤
        1 / (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) := by
      intro e n σ
      by_cases hq : Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / ((n.1 + 1 : ℕ) : ℝ) <
          (I.dist e).qMass P.hΩ σ
      · have hle_marg :
            (∑ tape : TapeSpace P T, if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0) ≤
            ∑ tape : TapeSpace P T, tapeProb I tape *
              (if ∀ r : Fin (n.1 + 1),
                  0 < (I.dist e).margO (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1 ∧
                  (I.dist e).postMap P.hΩ (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1 ≠ σ
                then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum (fun tape _ => ?_)
          by_cases hb : badMiss e (n.1 + 1) n.2 σ tape
          · rw [if_pos hb]
            have hall : ∀ r : Fin (n.1 + 1),
                0 < (I.dist e).margO (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1 ∧
                (I.dist e).postMap P.hΩ (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1 ≠ σ := by
              intro r
              constructor
              · have hp := hb.1 (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)
                have hle : (I.dist e).prob (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1
                    (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).2 ≤
                    (I.dist e).margO (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1 :=
                  Finset.single_le_sum (fun ω _ => (I.dist e).nonneg _ ω)
                    (Finset.mem_univ (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).2)
                linarith
              · intro heq
                exact hb.2.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq⟩)
            rw [if_pos hall, mul_one]
          · rw [if_neg hb]
            refine mul_nonneg (tapeProb_nonneg I tape) ?_
            split_ifs <;> norm_num
        have hmarg := tapeProb_marginal_data I e (n.1 + 1) n.2
          (fun xs => if ∀ r : Fin (n.1 + 1),
            0 < (I.dist e).margO (xs r).1 ∧ (I.dist e).postMap P.hΩ (xs r).1 ≠ σ
            then (1 : ℝ) else 0)
        rw [hmarg] at hle_marg
        have hrew : (∑ xs : Fin (n.1 + 1) → Fin P.C_O × Fin P.N_Ω,
            (∏ r : Fin (n.1 + 1), (I.dist e).prob (xs r).1 (xs r).2) *
              (if ∀ r : Fin (n.1 + 1), 0 < (I.dist e).margO (xs r).1 ∧ (I.dist e).postMap P.hΩ (xs r).1 ≠ σ
                then (1 : ℝ) else 0)) =
            ∑ xs : Fin (n.1 + 1) → Fin P.C_O × Fin P.N_Ω,
              if ∀ r : Fin (n.1 + 1), 0 < (I.dist e).margO (xs r).1 ∧ (I.dist e).postMap P.hΩ (xs r).1 ≠ σ
              then ∏ r : Fin (n.1 + 1), (I.dist e).prob (xs r).1 (xs r).2 else 0 := by
          refine Finset.sum_congr rfl (fun xs _ => by split_ifs <;> ring)
        rw [hrew] at hle_marg
        have hatom := fin_missing_atom_prob P.hΩ (I.dist e) σ (n.1 + 1)
        have hn1_pos : (0 : ℝ) < ((n.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have harg_pos : 0 < 2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2 := by positivity
        have hexp_le : Real.exp (-((n.1 + 1 : ℕ) : ℝ) * (I.dist e).qMass P.hΩ σ) ≤
            1 / (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) := by
          have h1 : Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) <
              ((n.1 + 1 : ℕ) : ℝ) * (I.dist e).qMass P.hΩ σ := by
            rw [div_lt_iff₀ hn1_pos] at hq
            linarith
          calc Real.exp (-((n.1 + 1 : ℕ) : ℝ) * (I.dist e).qMass P.hΩ σ)
              ≤ Real.exp (-Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2)) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = 1 / (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) := by
                rw [Real.exp_neg, Real.exp_log harg_pos, one_div]
        linarith
      · have h0 : (∑ tape : TapeSpace P T, if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0) = 0 :=
          Finset.sum_eq_zero (fun tape _ => by
            rw [if_neg (fun hb => hq hb.2.1)])
        rw [h0]
        positivity
    calc ∑ e : Fin P.K, ∑ n : Fin T, ∑ σ ∈ (I.dist e).suppQ P.hΩ,
          (∑ tape : TapeSpace P T, if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0)
        ≤ ∑ e : Fin P.K, ∑ _n : Fin T, ∑ _σ ∈ (I.dist e).suppQ P.hΩ,
            (1 / (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2)) :=
          Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun n _ =>
            Finset.sum_le_sum (fun σ _ => hsingle e n σ)))
      _ ≤ ∑ _e : Fin P.K, ∑ _n : Fin T,
            (P.C_O : ℝ) * (1 / (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun _ _ => ?_))
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (I.dist e).suppQ_card_le P.hΩ
      _ = (P.K : ℝ) * ((T : ℝ) * ((P.C_O : ℝ) * (1 / (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2)))) := by
          simp [Finset.sum_const]
      _ = 1 / (2 * (T : ℝ)) := by
          field_simp [ne_of_gt hK_pos, ne_of_gt hO_pos, ne_of_gt hT_pos]
  have hsum_l1 :
      ∑ e : Fin P.K, ∑ n : Fin T, ∑ A ∈ ((I.dist e).suppQ P.hΩ).powerset,
        (∑ tape : TapeSpace P T, if badL1 e (n.1 + 1) n.2 A tape then tapeProb I tape else 0) ≤
      1 / (2 * (T : ℝ)) := by
    have hsingle : ∀ (e : Fin P.K) (n : Fin T) (A : Finset (Simplex P.N_Ω)),
        A ⊆ (I.dist e).suppQ P.hΩ →
        (∑ tape : TapeSpace P T, if badL1 e (n.1 + 1) n.2 A tape then tapeProb I tape else 0) ≤
        1 / ((2 : ℝ) ^ P.C_O * (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) := by
      intro e n A hA_sub
      let pred : Fin P.C_O → Prop := fun o => 0 < (I.dist e).margO o ∧ (I.dist e).postMap P.hΩ o ∈ A
      have hp_eq : ∑ o ∈ Finset.univ.filter pred, (I.dist e).margO o =
          ∑ σ ∈ A, (I.dist e).qMass P.hΩ σ := by
        have h1 := (I.dist e).expQ_eq_sum_suppQ P.hΩ (fun σ => if σ ∈ A then (1 : ℝ) else 0)
        have hL : (I.dist e).expQ P.hΩ (fun σ => if σ ∈ A then (1 : ℝ) else 0) =
            ∑ o ∈ Finset.univ.filter pred, (I.dist e).margO o := by
          unfold JointDist.expQ
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun o _ => ?_)
          dsimp only [pred]
          by_cases hpos : 0 < (I.dist e).margO o
          · by_cases hmem : (I.dist e).postMap P.hΩ o ∈ A
            · simp [hpos, hmem]
            · simp [hpos, hmem]
          · have hm0 : (I.dist e).margO o = 0 := le_antisymm (not_lt.mp hpos) ((I.dist e).margO_nonneg o)
            simp [hm0]
        have hR : ∑ σ ∈ (I.dist e).suppQ P.hΩ, (I.dist e).qMass P.hΩ σ * (if σ ∈ A then (1 : ℝ) else 0) =
            ∑ σ ∈ A, (I.dist e).qMass P.hΩ σ := by
          rw [← Finset.sum_subset hA_sub (fun σ _ hnot => by simp [hnot])]
          refine Finset.sum_congr rfl (fun σ hσ => by simp [hσ])
        linarith
      have hle_marg :
          (∑ tape : TapeSpace P T, if badL1 e (n.1 + 1) n.2 A tape then tapeProb I tape else 0) ≤
          ∑ tape : TapeSpace P T, tapeProb I tape *
            (if ((Finset.univ.filter (fun r : Fin (n.1 + 1) =>
                pred (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1)).card : ℝ) / ((n.1 + 1 : ℕ) : ℝ) -
                (∑ o ∈ Finset.univ.filter pred, (I.dist e).margO o) > deltaQParam P T (n.1 + 1) / 2
              then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun tape _ => ?_)
        by_cases hb : badL1 e (n.1 + 1) n.2 A tape
        · rw [if_pos hb]
          have hcard_eq : ∑ σ ∈ A, empMass (dataTapeVec I tape e (n.1 + 1) n.2) σ =
              ((Finset.univ.filter (fun r : Fin (n.1 + 1) =>
                pred (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1)).card : ℝ) / ((n.1 + 1 : ℕ) : ℝ) := by
            unfold empMass
            rw [← Finset.sum_div]
            congr 1
            norm_cast
            rw [Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := A)
              (g := dataTapeVec I tape e (n.1 + 1) n.2)]
            congr 1
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, pred, dataTapeVec]
            have hmarg : 0 < (I.dist e).margO (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1 := by
              have hp := hb.1 (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)
              have hle : (I.dist e).prob (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1
                  (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).2 ≤
                  (I.dist e).margO (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1 :=
                Finset.single_le_sum (fun ω _ => (I.dist e).nonneg _ ω)
                  (Finset.mem_univ (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).2)
              linarith
            exact ⟨fun h => ⟨hmarg, h⟩, fun h => h.2⟩
          have hcond : ((Finset.univ.filter (fun r : Fin (n.1 + 1) =>
              pred (tape (false, e, ⟨r.1, lt_of_lt_of_le r.2 n.2⟩)).1)).card : ℝ) / ((n.1 + 1 : ℕ) : ℝ) -
              (∑ o ∈ Finset.univ.filter pred, (I.dist e).margO o) > deltaQParam P T (n.1 + 1) / 2 := by
            rw [← hcard_eq, hp_eq]
            exact hb.2
          rw [if_pos hcond, mul_one]
        · rw [if_neg hb]
          refine mul_nonneg (tapeProb_nonneg I tape) ?_
          split_ifs <;> norm_num
      have hmarg := tapeProb_marginal_data I e (n.1 + 1) n.2
        (fun xs => if ((Finset.univ.filter (fun r : Fin (n.1 + 1) => pred (xs r).1)).card : ℝ) /
            ((n.1 + 1 : ℕ) : ℝ) - (∑ o ∈ Finset.univ.filter pred, (I.dist e).margO o) >
            deltaQParam P T (n.1 + 1) / 2
          then (1 : ℝ) else 0)
      rw [hmarg] at hle_marg
      have hrew : (∑ xs : Fin (n.1 + 1) → Fin P.C_O × Fin P.N_Ω,
          (∏ r : Fin (n.1 + 1), (I.dist e).prob (xs r).1 (xs r).2) *
            (if ((Finset.univ.filter (fun r : Fin (n.1 + 1) => pred (xs r).1)).card : ℝ) / ((n.1 + 1 : ℕ) : ℝ) -
                (∑ o ∈ Finset.univ.filter pred, (I.dist e).margO o) > deltaQParam P T (n.1 + 1) / 2
              then (1 : ℝ) else 0)) =
          ∑ xs : Fin (n.1 + 1) → Fin P.C_O × Fin P.N_Ω,
            if ((Finset.univ.filter (fun r : Fin (n.1 + 1) => pred (xs r).1)).card : ℝ) / ((n.1 + 1 : ℕ) : ℝ) -
                (∑ o ∈ Finset.univ.filter pred, (I.dist e).margO o) > deltaQParam P T (n.1 + 1) / 2
            then ∏ r : Fin (n.1 + 1), (I.dist e).prob (xs r).1 (xs r).2 else 0 := by
        refine Finset.sum_congr rfl (fun xs _ => by split_ifs <;> ring)
      rw [hrew] at hle_marg
      have hhoeff := fin_bernoulli_hoeffding (I.dist e) pred (Nat.succ_pos n.1)
        (div_nonneg (deltaQParam_nonneg P T (n.1 + 1)) (by norm_num : (0 : ℝ) ≤ 2))
      have hexp_eq : Real.exp (-2 * ((n.1 + 1 : ℕ) : ℝ) * (deltaQParam P T (n.1 + 1) / 2) ^ 2) =
          1 / ((2 : ℝ) ^ P.C_O * (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) := by
        unfold deltaQParam
        have hn1_pos : (0 : ℝ) < ((n.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := Nat.one_le_cast.mpr P.hK
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
        have hlog_nn : 0 ≤ Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2) := by
          apply Real.log_nonneg
          have hTsq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have harg_nn : 0 ≤ 2 * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) /
            ((n.1 + 1 : ℕ) : ℝ) := by positivity
        have hsq : (Real.sqrt (2 * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) /
            ((n.1 + 1 : ℕ) : ℝ)) / 2) ^ 2 =
            (2 * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) /
              ((n.1 + 1 : ℕ) : ℝ)) / 4 := by
          rw [div_pow, Real.sq_sqrt harg_nn]; norm_num
        rw [hsq]
        have halg : -2 * ((n.1 + 1 : ℕ) : ℝ) *
            (2 * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) /
              ((n.1 + 1 : ℕ) : ℝ) / 4) =
            -((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) := by
          field_simp [ne_of_gt hn1_pos]; ring
        rw [halg, Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.exp_log (by positivity : (0 : ℝ) < 2 * (P.K : ℝ) * (T : ℝ) ^ 2), one_div]
      linarith
    calc ∑ e : Fin P.K, ∑ n : Fin T, ∑ A ∈ ((I.dist e).suppQ P.hΩ).powerset,
          (∑ tape : TapeSpace P T, if badL1 e (n.1 + 1) n.2 A tape then tapeProb I tape else 0)
        ≤ ∑ e : Fin P.K, ∑ _n : Fin T, ∑ _A ∈ ((I.dist e).suppQ P.hΩ).powerset,
            (1 / ((2 : ℝ) ^ P.C_O * (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) :=
          Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun n _ =>
            Finset.sum_le_sum (fun A hA => hsingle e n A (Finset.mem_powerset.mp hA))))
      _ ≤ ∑ _e : Fin P.K, ∑ _n : Fin T,
            (2 : ℝ) ^ P.C_O * (1 / ((2 : ℝ) ^ P.C_O * (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun _ _ => ?_))
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hpow : (2 : ℕ) ^ ((I.dist e).suppQ P.hΩ).card ≤ 2 ^ P.C_O :=
            Nat.pow_le_pow_right (by norm_num) ((I.dist e).suppQ_card_le P.hΩ)
          exact_mod_cast hpow
      _ = (P.K : ℝ) * ((T : ℝ) * ((2 : ℝ) ^ P.C_O * (1 / ((2 : ℝ) ^ P.C_O * (2 * (P.K : ℝ) * (T : ℝ) ^ 2))))) := by
          simp [Finset.sum_const]
      _ = 1 / (2 * (T : ℝ)) := by
          have h2pow : (2 : ℝ) ^ P.C_O ≠ 0 := by positivity
          field_simp [h2pow, ne_of_gt hK_pos, ne_of_gt hT_pos]
  -- Combine both sums.
  calc ∑ tape : TapeSpace P T, (if goodEvent I tape then 0 else tapeProb I tape)
      ≤ (∑ tape : TapeSpace P T, ∑ e : Fin P.K, ∑ n : Fin T, ∑ σ ∈ (I.dist e).suppQ P.hΩ,
          if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0) +
        (∑ tape : TapeSpace P T, ∑ e : Fin P.K, ∑ n : Fin T, ∑ A ∈ ((I.dist e).suppQ P.hΩ).powerset,
          if badL1 e (n.1 + 1) n.2 A tape then tapeProb I tape else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun tape _ => hpointwise tape)
    _ = (∑ e : Fin P.K, ∑ n : Fin T, ∑ σ ∈ (I.dist e).suppQ P.hΩ,
          ∑ tape : TapeSpace P T, if badMiss e (n.1 + 1) n.2 σ tape then tapeProb I tape else 0) +
        (∑ e : Fin P.K, ∑ n : Fin T, ∑ A ∈ ((I.dist e).suppQ P.hΩ).powerset,
          ∑ tape : TapeSpace P T, if badL1 e (n.1 + 1) n.2 A tape then tapeProb I tape else 0) := by
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun n _ => Finset.sum_comm)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun n _ => Finset.sum_comm)
    _ ≤ 1 / (2 * (T : ℝ)) + 1 / (2 * (T : ℝ)) := add_le_add hsum_miss hsum_l1
    _ = 1 / (T : ℝ) := by ring

lemma goodEvent_prob_ge {P : Params} {T : ℕ} (hT : 1 ≤ T) (I : AdmissibleInstance P) :
    1 - 1 / (T : ℝ) ≤ ∑ tape : TapeSpace P T, if goodEvent I tape then tapeProb I tape else 0 := by
  classical
  have hsplit : (∑ tape : TapeSpace P T, if goodEvent I tape then tapeProb I tape else 0) +
      (∑ tape : TapeSpace P T, if goodEvent I tape then 0 else tapeProb I tape) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ tape : TapeSpace P T,
        (if goodEvent I tape then tapeProb I tape else 0) +
        (if goodEvent I tape then 0 else tapeProb I tape) = tapeProb I tape := by
      intro tape; split_ifs <;> ring
    simp_rw [h1]
    exact sum_tapeProb_eq_one I
  linarith [badEvent_prob_le hT I]

end Stage5A_TapeConc

section Stage5B_UpperBound
open scoped BigOperators Classical

-- Section 5.1 & 5.3: DOUBLING-GAUGE-UCB state machine, deterministic path analysis, and Theorem 1.

lemma list_ofFn_append_singleton {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    List.ofFn (fun r : Fin n => f ⟨r.1, Nat.lt_succ_of_lt r.2⟩) ++ [f (Fin.last n)] =
      List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h2
    by_cases hi : i < n
    · have hlen : i < (List.ofFn (fun r : Fin n => f ⟨r.1, Nat.lt_succ_of_lt r.2⟩)).length := by
        simpa using hi
      rw [List.getElem_append_left hlen, List.getElem_ofFn, List.getElem_ofFn]
    · have heq : i = n := by omega
      have hge : (List.ofFn (fun r : Fin n => f ⟨r.1, Nat.lt_succ_of_lt r.2⟩)).length ≤ i := by
        simp [heq]
      rw [List.getElem_append_right hge, List.getElem_ofFn]
      simp [heq, Fin.last]

lemma list_ofFn_dataTapeVec_congr {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (tape : TapeSpace P T) (e : Fin P.K) {n₁ n₂ : ℕ} (h : n₁ = n₂) (hn₁ : n₁ ≤ T) (hn₂ : n₂ ≤ T) :
    List.ofFn (dataTapeVec I tape e n₁ hn₁) = List.ofFn (dataTapeVec I tape e n₂ hn₂) := by
  subst h; rfl

-- Deterministic arm selector maximizing ucb(e), breaking ties by smallest index.
noncomputable def selectArm (P : Params) (ucb : Fin P.K → ℝ) : Fin P.K := by
  classical
  let m := Finset.univ.sup' ⟨⟨0, P.hK⟩, Finset.mem_univ _⟩ ucb
  have hne : (Finset.univ.filter (fun e : Fin P.K => ucb e = m)).Nonempty := by
    rcases Finset.exists_mem_eq_sup' ⟨⟨0, P.hK⟩, Finset.mem_univ _⟩ ucb with ⟨e, _, he⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he.symm⟩⟩
  exact (Finset.univ.filter (fun e : Fin P.K => ucb e = m)).min' hne

lemma ucb_le_selectArm (P : Params) (ucb : Fin P.K → ℝ) (e : Fin P.K) :
    ucb e ≤ ucb (selectArm P ucb) := by
  classical
  unfold selectArm
  set m := Finset.univ.sup' ⟨⟨0, P.hK⟩, Finset.mem_univ _⟩ ucb
  have hne : (Finset.univ.filter (fun e' : Fin P.K => ucb e' = m)).Nonempty := by
    rcases Finset.exists_mem_eq_sup' ⟨⟨0, P.hK⟩, Finset.mem_univ _⟩ ucb with ⟨e', _, he'⟩
    exact ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'.symm⟩⟩
  have hmem := Finset.min'_mem (Finset.univ.filter (fun e' : Fin P.K => ucb e' = m)) hne
  have heq : ucb ((Finset.univ.filter (fun e' : Fin P.K => ucb e' = m)).min' hne) = m :=
    (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.le_sup' ucb (Finset.mem_univ e)

-- Invoke Opt from a nonempty sample list ls at epoch j.
noncomputable def makeOptProg {P : Params} (pub : PublicInput P) (T : ℕ) (e : Fin P.K)
    (ls : List (Simplex P.N_Ω)) (hls : 0 < ls.length) (j : ℕ) :
    QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S) := by
  classical
  let S : Finset (Simplex P.N_Ω) := ls.toFinset
  have hSne : S.Nonempty := by
    refine ⟨ls[0]'hls, ?_⟩
    exact List.mem_toFinset.mpr (List.getElem_mem hls)
  have hm : 0 < S.card := Finset.card_pos.mpr hSne
  let σ : Fin S.card → Simplex P.N_Ω := fun i => (S.equivFin.symm i).1
  let w : Fin S.card → ℝ := fun i => (ls.count (σ i) : ℝ) / (ls.length : ℝ)
  exact optProg pub e hm σ w T (etaParam P T (2 ^ j))

noncomputable def computeUCB (P : Params) (pub : PublicInput P) (T j : ℕ)
    (ls : List (Simplex P.N_Ω)) (Shat : ProperScore P.N_Ω P.B_S) : ℝ :=
  empExpList ls (fun σ => optUtil P.hA pub.u σ - Shat.expected σ) +
    (P.B_u + P.B_S / 2) * deltaQParam P T (2 ^ j) +
    errOpt P T (etaParam P T (2 ^ j))

-- Certification predicate for an arm e at epoch j with rule Shat and UCB value u.
def armCertified {P : Params} (I : AdmissibleInstance P) (T j : ℕ) (e : Fin P.K)
    (Shat : ProperScore P.N_Ω P.B_S) (u : ℝ) : Prop :=
  bestEffort I Shat = e ∧
  hStarEffort I e ≤ u ∧
  u - hProfit I Shat ≤ (2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ j) +
    errOpt P T (etaParam P T (2 ^ j))

lemma makeOptProg_depth {P : Params} (pub : PublicInput P) {T : ℕ} (hT : 1 ≤ T)
    (hγBS : P.γ < P.B_S) (e : Fin P.K) (ls : List (Simplex P.N_Ω)) (hls : 0 < ls.length)
    (hcard : ls.toFinset.card ≤ P.C_O) (j : ℕ) :
    (makeOptProg pub T e ls hls j).depth ≤ QEpoch P T := by
  classical
  unfold makeOptProg
  dsimp only
  exact optProg_depth pub e _ hcard _ _ hT hγBS (etaParam P T (2 ^ j))

lemma makeOptProg_certified {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    {T : ℕ} (hT : 1 ≤ T) {tape : TapeSpace P T} (hgood : goodEvent I tape)
    (e : Fin P.K) (j : ℕ) (hj : 2 ^ j ≤ T)
    (ls : List (Simplex P.N_Ω)) (hls : 0 < ls.length)
    (heq_ls : ls = List.ofFn (dataTapeVec I tape e (2 ^ j) hj)) :
    let O : ProperScore P.N_Ω P.B_S → Bool := fun S => decide (bestEffort I S = e)
    let Shat := (makeOptProg I.pub T e ls hls j).eval O
    ls.toFinset.card ≤ P.C_O ∧
    armCertified I T j e Shat (computeUCB P I.pub T j ls Shat) := by
  classical
  set xs := dataTapeVec I tape e (2 ^ j) hj
  have h2j_pos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hxs_sub : ∀ r : Fin (2 ^ j), xs r ∈ (I.dist e).suppQ P.hΩ :=
    fun r => dataTapeVec_mem_suppQ I hgood.1 e (2 ^ j) hj r
  have hS_eq : ls.toFinset = empSupp xs := by rw [heq_ls, toFinset_ofFn]
  have hS_sub : ls.toFinset ⊆ (I.dist e).suppQ P.hΩ := by
    rw [hS_eq]
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨r, _, rfl⟩
    exact hxs_sub r
  have hcard_le : ls.toFinset.card ≤ P.C_O :=
    le_trans (Finset.card_le_card hS_sub) ((I.dist e).suppQ_card_le P.hΩ)
  refine ⟨hcard_le, ?_⟩
  set S : Finset (Simplex P.N_Ω) := ls.toFinset
  have hSne : S.Nonempty := ⟨ls[0]'hls, List.mem_toFinset.mpr (List.getElem_mem hls)⟩
  have hm : 0 < S.card := Finset.card_pos.mpr hSne
  let σ : Fin S.card → Simplex P.N_Ω := fun i => (S.equivFin.symm i).1
  let w : Fin S.card → ℝ := fun i => (ls.count (σ i) : ℝ) / (ls.length : ℝ)
  have hinj : Function.Injective σ := by
    intro i₁ i₂ h
    exact S.equivFin.symm.injective (Subtype.ext h)
  have hsub : ∀ i : Fin S.card, σ i ∈ (I.dist e).suppQ P.hΩ :=
    fun i => hS_sub (S.equivFin.symm i).2
  have hw_nn : ∀ i : Fin S.card, 0 ≤ w i := fun i => by dsimp only [w]; positivity
  have hw_eq : ∀ i : Fin S.card, w i = empMass xs (σ i) := by
    intro i
    dsimp only [w]
    rw [heq_ls, count_ofFn, List.length_ofFn]
    rfl
  have himage_eq : Finset.univ.image σ = empSupp xs := by
    rw [← hS_eq]
    ext τ
    constructor
    · intro hτ
      rcases Finset.mem_image.mp hτ with ⟨i, _, rfl⟩
      exact (S.equivFin.symm i).2
    · intro hτ
      exact Finset.mem_image.mpr ⟨S.equivFin ⟨τ, hτ⟩, Finset.mem_univ _, by
        dsimp only [σ]; simp⟩
  have hsum_w_fun : ∀ f : Simplex P.N_Ω → ℝ,
      ∑ i : Fin S.card, w i * f (σ i) = empExp xs f := by
    intro f
    simp_rw [hw_eq]
    have heq1 : ∑ i : Fin S.card, empMass xs (σ i) * f (σ i) =
        ∑ τ : S, empMass xs τ.1 * f τ.1 :=
      Fintype.sum_equiv S.equivFin.symm _ _ (fun _ => rfl)
    rw [heq1, Finset.sum_coe_sort S (fun τ => empMass xs τ * f τ)]
    rw [hS_eq, empExp_eq_sum_empMass xs (Finset.Subset.refl _)]
  have hw_sum : ∑ i : Fin S.card, w i = 1 := by
    have h1 := hsum_w_fun (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, empExp_eq_sum_empMass xs (Finset.Subset.refl _)]
    simp only [mul_one]
    exact sum_empMass_eq_one h2j_pos xs (Finset.Subset.refl _)
  have hgood_ej := hgood.2 e (2 ^ j) h2j_pos hj
  have hη : etaTrue I e σ ≤ etaParam P T (2 ^ j) := by
    unfold etaTrue
    rw [himage_eq]
    exact hgood_ej.1
  have hopt := optProg_correct hK2 I e hm hcard_le σ hinj hsub hw_nn hw_sum hT hη
  dsimp only at hopt
  have hShat_def : (makeOptProg I.pub T e ls hls j).eval (fun S => decide (bestEffort I S = e)) =
      (optProg I.pub e hm σ w T (etaParam P T (2 ^ j))).eval (fun S => decide (bestEffort I S = e)) := rfl
  set Shat := (makeOptProg I.pub T e ls hls j).eval (fun S => decide (bestEffort I S = e))
  have hbe : bestEffort I Shat = e := by rw [hShat_def]; exact hopt.1
  have hShat_emp : ∀ S' ∈ icRegion I e,
      empExp xs Shat.expected ≤ empExp xs S'.expected + errOpt P T (etaParam P T (2 ^ j)) := by
    intro S' hS'
    rw [← hsum_w_fun Shat.expected, ← hsum_w_fun S'.expected, hShat_def]
    exact hopt.2 S' hS'
  have hconc : ∀ S' : ProperScore P.N_Ω P.B_S,
      |empExp xs (fun τ => optUtil P.hA I.pub.u τ - S'.expected τ) - effortProfit I e S'| ≤
      (P.B_u + P.B_S / 2) * deltaQParam P T (2 ^ j) := by
    intro S'
    calc |empExp xs (fun τ => optUtil P.hA I.pub.u τ - S'.expected τ) - effortProfit I e S'|
        ≤ (P.B_u + P.B_S / 2) * empL1 I e xs := empExp_profit_diff_le I e h2j_pos xs hxs_sub S'
      _ ≤ (P.B_u + P.B_S / 2) * deltaQParam P T (2 ^ j) := by
          have hBu := P.hBu
          have hBS := P.hBS
          exact mul_le_mul_of_nonneg_left hgood_ej.2 (by linarith)
  have hucb_eq : computeUCB P I.pub T j ls Shat =
      empExp xs (fun τ => optUtil P.hA I.pub.u τ - Shat.expected τ) +
        (P.B_u + P.B_S / 2) * deltaQParam P T (2 ^ j) +
        errOpt P T (etaParam P T (2 ^ j)) := by
    unfold computeUCB
    rw [heq_ls, empExpList_ofFn]
  have hopt_ucb : hStarEffort I e ≤ computeUCB P I.pub T j ls Shat := by
    set Sstar := optRuleForEffort I e
    have hSstar_ic : Sstar ∈ icRegion I e := optRuleForEffort_mem_icRegion I e
    have hSstar_val : effortProfit I e Sstar = hStarEffort I e := rfl
    have h1 := (abs_le.mp (hconc Sstar)).1
    have h2 := hShat_emp Sstar hSstar_ic
    have hsub_eq : empExp xs (fun τ => optUtil P.hA I.pub.u τ - Sstar.expected τ) -
        empExp xs (fun τ => optUtil P.hA I.pub.u τ - Shat.expected τ) =
        empExp xs Shat.expected - empExp xs Sstar.expected := by
      unfold empExp
      rw [← sub_div, ← Finset.sum_sub_distrib, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [hucb_eq, ← hSstar_val]
    linarith
  have hprof_lb : computeUCB P I.pub T j ls Shat - hProfit I Shat ≤
      (2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ j) + errOpt P T (etaParam P T (2 ^ j)) := by
    have hprof_eq : hProfit I Shat = effortProfit I e Shat := by
      rw [← effortProfit_bestEffort I Shat, hbe]
    have h1 := (abs_le.mp (hconc Shat)).2
    rw [hucb_eq, hprof_eq]
    linarith
  exact ⟨hbe, hopt_ucb, hprof_lb⟩

-- State machine for DOUBLING-GAUGE-UCB.
inductive DGUPhase (P : Params) where
  | warmupPlay (idx : ℕ) : DGUPhase P
  | warmupOpt (idx : ℕ) (prog : QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S)) : DGUPhase P
  | exploit : DGUPhase P
  | exploitOpt (e : Fin P.K) (prog : QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S)) : DGUPhase P
  | fallback : DGUPhase P

structure DGUState (P : Params) where
  phase : DGUPhase P
  samples : Fin P.K → List (Simplex P.N_Ω)
  epoch : Fin P.K → ℕ
  rule : Fin P.K → ProperScore P.N_Ω P.B_S
  ucb : Fin P.K → ℝ

def initState {P : Params} (pub : PublicInput P) : DGUState P where
  phase := .warmupPlay 0
  samples := fun _ => []
  epoch := fun _ => 0
  rule := pub.witness
  ucb := fun _ => 0

noncomputable def advanceWarmupOpt {P : Params} (pub : PublicInput P) (T : ℕ)
    (st : DGUState P) (idx : ℕ) (hidx : idx < P.K)
    (prog : QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S)) : DGUState P :=
  match prog with
  | .ask S cont => { st with phase := .warmupOpt idx (.ask S cont) }
  | .pure Shat =>
      let e : Fin P.K := ⟨idx, hidx⟩
      let st' : DGUState P :=
        { st with
          rule := Function.update st.rule e Shat
          ucb := Function.update st.ucb e (computeUCB P pub T 0 (st.samples e) Shat) }
      if idx + 1 < P.K then { st' with phase := .warmupPlay (idx + 1) }
      else { st' with phase := .exploit }

noncomputable def advanceExploitOpt {P : Params} (pub : PublicInput P) (T : ℕ)
    (st : DGUState P) (e : Fin P.K)
    (prog : QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S)) : DGUState P :=
  match prog with
  | .ask S cont => { st with phase := .exploitOpt e (.ask S cont) }
  | .pure Shat =>
      { st with
        phase := .exploit
        rule := Function.update st.rule e Shat
        ucb := Function.update st.ucb e (computeUCB P pub T (st.epoch e) (st.samples e) Shat) }

noncomputable def stateScore {P : Params} (pub : PublicInput P) (st : DGUState P) :
    ProperScore P.N_Ω P.B_S :=
  match st.phase with
  | .warmupPlay idx =>
      if h : idx < P.K then pub.witness ⟨idx, h⟩ else pub.witness ⟨0, P.hK⟩
  | .warmupOpt _ (.ask S _) => S
  | .warmupOpt _ (.pure Shat) => Shat
  | .exploit => st.rule (selectArm P st.ucb)
  | .exploitOpt _ (.ask S _) => S
  | .exploitOpt _ (.pure Shat) => Shat
  | .fallback => pub.witness ⟨0, P.hK⟩

noncomputable def stateIsAux {P : Params} (st : DGUState P) (eActual : Fin P.K) : Bool :=
  match st.phase with
  | .warmupPlay idx => decide (¬ (idx < P.K ∧ eActual.1 = idx))
  | .warmupOpt _ _ => true
  | .exploit => decide (eActual ≠ selectArm P st.ucb)
  | .exploitOpt _ _ => true
  | .fallback => true

noncomputable def stepState {P : Params} (pub : PublicInput P) (T : ℕ)
    (st : DGUState P) (rec : RoundRecord P) : DGUState P :=
  match st.phase with
  | .warmupPlay idx =>
      if h : idx < P.K then
        let e : Fin P.K := ⟨idx, h⟩
        let ls := st.samples e ++ [rec.report]
        have hls : 0 < ls.length := by simp [ls]
        let st1 : DGUState P :=
          { st with
            samples := Function.update st.samples e ls
            epoch := Function.update st.epoch e 0 }
        advanceWarmupOpt pub T st1 idx h (makeOptProg pub T e ls hls 0)
      else
        { st with phase := .fallback }
  | .warmupOpt idx (.ask _ cont) =>
      if h : idx < P.K then
        let e : Fin P.K := ⟨idx, h⟩
        advanceWarmupOpt pub T st idx h (cont (decide (rec.effort = e)))
      else
        { st with phase := .fallback }
  | .warmupOpt _ (.pure _) => { st with phase := .fallback }
  | .exploit =>
      let eSel := selectArm P st.ucb
      if rec.effort ≠ eSel then
        { st with phase := .fallback }
      else
        let ls := st.samples eSel ++ [rec.report]
        have hls : 0 < ls.length := by simp [ls]
        let st1 : DGUState P := { st with samples := Function.update st.samples eSel ls }
        if ls.length = 2 ^ (st.epoch eSel + 1) then
          let jNew := st.epoch eSel + 1
          let st2 : DGUState P := { st1 with epoch := Function.update st1.epoch eSel jNew }
          advanceExploitOpt pub T st2 eSel (makeOptProg pub T eSel ls hls jNew)
        else
          st1
  | .exploitOpt e (.ask _ cont) =>
      advanceExploitOpt pub T st e (cont (decide (rec.effort = e)))
  | .exploitOpt _ (.pure _) => { st with phase := .fallback }
  | .fallback => { st with phase := .fallback }

noncomputable def runState {P : Params} (pub : PublicInput P) (T : ℕ) :
    ∀ (t : ℕ), (Fin t → RoundRecord P) → DGUState P
  | 0, _ => initState pub
  | m + 1, hist => stepState pub T (runState pub T m (Fin.init hist)) (hist (Fin.last m))

noncomputable def dguPolicyMain (P : Params) (T : ℕ) : DetPolicy P T where
  choose := fun pub t hist => stateScore pub (runState pub T t.1 hist)

noncomputable def dguIsAux {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (t : Fin T) (hist : Fin t.1 → RoundRecord P) : Bool :=
  stateIsAux (runState I.pub T t.1 hist) (bestEffort I (stateScore I.pub (runState I.pub T t.1 hist)))

noncomputable def doublingGaugeUCB (P : Params) (T : ℕ) : DetPolicy P T :=
  if 2 ≤ P.K ∧ P.γ < P.B_S ∧ 1 ≤ T then dguPolicyMain P T else constZeroPolicy P T

-- Potential functions and round counters for deterministic path analysis on goodEvent.
def remOptDepth {P : Params} : DGUPhase P → ℕ
  | .warmupOpt _ prog => prog.depth
  | .exploitOpt _ prog => prog.depth
  | _ => 0

def warmupDone {P : Params} : DGUPhase P → ℕ
  | .warmupPlay idx => idx
  | .warmupOpt idx _ => idx + 1
  | _ => P.K

def optCallsStarted {P : Params} (st : DGUState P) : ℕ :=
  match st.phase with
  | .warmupPlay idx => idx
  | .warmupOpt idx _ => idx + 1
  | _ => P.K + ∑ e : Fin P.K, st.epoch e

def isWarmupPhase {P : Params} : DGUPhase P → Bool
  | .warmupPlay _ => true
  | _ => false

def isOptPhase {P : Params} : DGUPhase P → Bool
  | .warmupOpt _ _ => true
  | .exploitOpt _ _ => true
  | _ => false

noncomputable def warmupRounds {P : Params} (pub : PublicInput P) (T : ℕ)
    (t : ℕ) (hist : Fin t → RoundRecord P) : ℕ :=
  (Finset.univ.filter (fun i : Fin t =>
    isWarmupPhase (runState pub T i.1 (fun j : Fin i.1 => hist ⟨j.1, lt_trans j.2 i.2⟩)).phase = true)).card

noncomputable def optRounds {P : Params} (pub : PublicInput P) (T : ℕ)
    (t : ℕ) (hist : Fin t → RoundRecord P) : ℕ :=
  (Finset.univ.filter (fun i : Fin t =>
    isOptPhase (runState pub T i.1 (fun j : Fin i.1 => hist ⟨j.1, lt_trans j.2 i.2⟩)).phase = true)).card

lemma warmupRounds_succ {P : Params} (pub : PublicInput P) (T m : ℕ)
    (hist : Fin (m + 1) → RoundRecord P) :
    warmupRounds pub T (m + 1) hist =
      warmupRounds pub T m (Fin.init hist) +
        if isWarmupPhase (runState pub T m (Fin.init hist)).phase = true then 1 else 0 := by
  unfold warmupRounds
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
  rfl

lemma optRounds_succ {P : Params} (pub : PublicInput P) (T m : ℕ)
    (hist : Fin (m + 1) → RoundRecord P) :
    optRounds pub T (m + 1) hist =
      optRounds pub T m (Fin.init hist) +
        if isOptPhase (runState pub T m (Fin.init hist)).phase = true then 1 else 0 := by
  unfold optRounds
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
  rfl

-- Phase-specific structural invariant on goodEvent.
def phaseInv {P : Params} (I : AdmissibleInstance P) (T : ℕ) (st : DGUState P) : Prop :=
  match st.phase with
  | .warmupPlay idx =>
      idx < P.K ∧
      (∀ e : Fin P.K, st.epoch e = 0) ∧
      (∀ e : Fin P.K, e.1 < idx → (st.samples e).length = 1 ∧ armCertified I T 0 e (st.rule e) (st.ucb e)) ∧
      (∀ e : Fin P.K, idx ≤ e.1 → st.samples e = [])
  | .warmupOpt idx prog =>
      ∃ (hidx : idx < P.K) (S : ProperScore P.N_Ω P.B_S)
        (cont : Bool → QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S)),
        prog = .ask S cont ∧
        (∀ e : Fin P.K, st.epoch e = 0) ∧
        (∀ e : Fin P.K, e.1 < idx → (st.samples e).length = 1 ∧ armCertified I T 0 e (st.rule e) (st.ucb e)) ∧
        (st.samples ⟨idx, hidx⟩).length = 1 ∧
        (∀ e : Fin P.K, idx < e.1 → st.samples e = []) ∧
        let e0 : Fin P.K := ⟨idx, hidx⟩
        let Shat := prog.eval (fun S' => decide (bestEffort I S' = e0))
        armCertified I T 0 e0 Shat (computeUCB P I.pub T 0 (st.samples e0) Shat)
  | .exploit =>
      ∀ e : Fin P.K,
        2 ^ st.epoch e ≤ (st.samples e).length ∧
        (st.samples e).length < 2 ^ (st.epoch e + 1) ∧
        armCertified I T (st.epoch e) e (st.rule e) (st.ucb e)
  | .exploitOpt e0 prog =>
      ∃ (S : ProperScore P.N_Ω P.B_S)
        (cont : Bool → QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S)),
        prog = .ask S cont ∧
        (st.samples e0).length = 2 ^ st.epoch e0 ∧
        (∀ e : Fin P.K, e ≠ e0 →
          2 ^ st.epoch e ≤ (st.samples e).length ∧
          (st.samples e).length < 2 ^ (st.epoch e + 1) ∧
          armCertified I T (st.epoch e) e (st.rule e) (st.ucb e)) ∧
        let Shat := prog.eval (fun S' => decide (bestEffort I S' = e0))
        armCertified I T (st.epoch e0) e0 Shat (computeUCB P I.pub T (st.epoch e0) (st.samples e0) Shat)
  | .fallback => False

-- Helper lemma: advancing a certified warmupOpt program preserves phaseInv and potentials.
lemma advanceWarmupOpt_preserves {P : Params} (I : AdmissibleInstance P) (T : ℕ)
    (st : DGUState P) (idx : ℕ) (hidx : idx < P.K)
    (prog : QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S))
    (hepoch : ∀ e : Fin P.K, st.epoch e = 0)
    (hprev : ∀ e : Fin P.K, e.1 < idx →
      (st.samples e).length = 1 ∧ armCertified I T 0 e (st.rule e) (st.ucb e))
    (hcur : (st.samples ⟨idx, hidx⟩).length = 1)
    (hnext : ∀ e : Fin P.K, idx < e.1 → st.samples e = [])
    (hcert : let e0 : Fin P.K := ⟨idx, hidx⟩
      let Shat := prog.eval (fun S' => decide (bestEffort I S' = e0))
      armCertified I T 0 e0 Shat (computeUCB P I.pub T 0 (st.samples e0) Shat)) :
    let st' := advanceWarmupOpt I.pub T st idx hidx prog
    phaseInv I T st' ∧
    st'.samples = st.samples ∧
    warmupDone st'.phase = idx + 1 ∧
    optCallsStarted st' = idx + 1 ∧
    remOptDepth st'.phase ≤ prog.depth := by
  cases prog with
  | ask S cont =>
      dsimp only [advanceWarmupOpt, phaseInv, warmupDone, optCallsStarted, remOptDepth]
      refine ⟨⟨hidx, S, cont, rfl, hepoch, hprev, hcur, hnext, hcert⟩, rfl, rfl, rfl, le_rfl⟩
  | pure Shat =>
      simp only [QueryProg.eval_pure] at hcert
      unfold advanceWarmupOpt
      dsimp only
      set e0 : Fin P.K := ⟨idx, hidx⟩
      by_cases hlt : idx + 1 < P.K
      · rw [if_pos hlt]
        dsimp only [phaseInv, warmupDone, optCallsStarted, remOptDepth]
        refine ⟨⟨hlt, hepoch, ?_, ?_⟩, rfl, rfl, rfl, Nat.zero_le _⟩
        · intro e he
          by_cases heq : e = e0
          · subst heq
            simp only [Function.update_self]
            exact ⟨hcur, hcert⟩
          · have hlt' : e.1 < idx := by
              have hne : e.1 ≠ idx := fun h => heq (Fin.ext h)
              omega
            simp only [Function.update_of_ne heq]
            exact hprev e hlt'
        · intro e he
          exact hnext e (by omega)
      · have hKeq : idx + 1 = P.K := by omega
        rw [if_neg hlt]
        dsimp only [phaseInv, warmupDone, optCallsStarted, remOptDepth]
        have hsum0 : ∑ e : Fin P.K, st.epoch e = 0 := Finset.sum_eq_zero (fun e _ => hepoch e)
        refine ⟨?_, rfl, hKeq.symm, by rw [hsum0, add_zero, hKeq], Nat.zero_le _⟩
        intro e
        by_cases heq : e = e0
        · subst heq
          simp only [hepoch e0, pow_zero, zero_add, pow_one, hcur, Function.update_self]
          exact ⟨le_rfl, by norm_num, hcert⟩
        · have hlt' : e.1 < idx := by
            have hne : e.1 ≠ idx := fun h => heq (Fin.ext h)
            have := e.2
            omega
          simp only [hepoch e, pow_zero, zero_add, pow_one, Function.update_of_ne heq]
          exact ⟨by rw [(hprev e hlt').1], by rw [(hprev e hlt').1]; norm_num, (hprev e hlt').2⟩

-- Helper lemma: advancing a certified exploitOpt program preserves phaseInv and potentials.
lemma advanceExploitOpt_preserves {P : Params} (I : AdmissibleInstance P) (T : ℕ)
    (st : DGUState P) (e0 : Fin P.K)
    (prog : QueryProg (ProperScore P.N_Ω P.B_S) (ProperScore P.N_Ω P.B_S))
    (hlen0 : (st.samples e0).length = 2 ^ st.epoch e0)
    (hother : ∀ e : Fin P.K, e ≠ e0 →
      2 ^ st.epoch e ≤ (st.samples e).length ∧
      (st.samples e).length < 2 ^ (st.epoch e + 1) ∧
      armCertified I T (st.epoch e) e (st.rule e) (st.ucb e))
    (hcert : let Shat := prog.eval (fun S' => decide (bestEffort I S' = e0))
      armCertified I T (st.epoch e0) e0 Shat (computeUCB P I.pub T (st.epoch e0) (st.samples e0) Shat)) :
    let st' := advanceExploitOpt I.pub T st e0 prog
    phaseInv I T st' ∧
    st'.samples = st.samples ∧
    warmupDone st'.phase = P.K ∧
    optCallsStarted st' = P.K + ∑ e : Fin P.K, st.epoch e ∧
    remOptDepth st'.phase ≤ prog.depth := by
  cases prog with
  | ask S cont =>
      dsimp only [advanceExploitOpt, phaseInv, warmupDone, optCallsStarted, remOptDepth]
      refine ⟨⟨S, cont, rfl, hlen0, hother, hcert⟩, rfl, rfl, rfl, le_rfl⟩
  | pure Shat =>
      simp only [QueryProg.eval_pure] at hcert
      dsimp only [advanceExploitOpt, phaseInv, warmupDone, optCallsStarted, remOptDepth]
      refine ⟨?_, rfl, rfl, rfl, Nat.zero_le _⟩
      intro e
      by_cases heq : e = e0
      · subst heq
        simp only [Function.update_self, hlen0]
        refine ⟨le_rfl, ?_, hcert⟩
        have hpos : 0 < 2 ^ st.epoch e := Nat.pos_of_ne_zero (by positivity)
        rw [pow_succ]
        omega
      · simp only [Function.update_of_ne heq]
        exact hother e heq

-- Main deterministic inductive invariant on goodEvent (Section 5.3, Step 3).
lemma dgu_good_invariant {P : Params} (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P)
    {T : ℕ} (hT : 1 ≤ T) {tape : TapeSpace P T} (hgood : goodEvent I tape) :
    let π := dguPolicyMain P T
    let isAux := dguIsAux (T := T) I
    ∀ (t : ℕ) (ht : t ≤ T),
      let seq := tapeSeq I π isAux tape t ht
      let hist := execHistPrefix I π t ht seq
      let st := runState I.pub T t hist
      phaseInv I T st ∧
      (∑ e : Fin P.K, (st.samples e).length) ≤ t ∧
      (∀ e : Fin P.K,
        (st.samples e).length = histCellCount isAux t ht hist false e ∧
        ∃ (hlen : (st.samples e).length ≤ T),
          st.samples e = List.ofFn (dataTapeVec I tape e (st.samples e).length hlen)) ∧
      warmupRounds I.pub T t hist ≤ warmupDone st.phase ∧
      optRounds I.pub T t hist + remOptDepth st.phase ≤ optCallsStarted st * QEpoch P T ∧
      (∑ i : Fin t, (hStar I - hProfit I (hist i).score)) ≤
        ((warmupRounds I.pub T t hist + optRounds I.pub T t hist : ℕ) : ℝ) * (2 * P.B_u + P.B_S) +
        ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (st.samples e).length,
          ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) +
            errOpt P T (etaParam P T (2 ^ Nat.log 2 n))) := by
  have hγBS : P.γ < P.B_S := gamma_lt_BS_of_two_le hK2 I
  intro π isAux t
  induction t with
  | zero =>
      intro ht
      dsimp only [runState, initState, phaseInv, warmupDone, optCallsStarted, remOptDepth]
      have hw0 : warmupRounds I.pub T 0 (execHistPrefix I π 0 ht (tapeSeq I π isAux tape 0 ht)) = 0 := by
        unfold warmupRounds; simp
      have ho0 : optRounds I.pub T 0 (execHistPrefix I π 0 ht (tapeSeq I π isAux tape 0 ht)) = 0 := by
        unfold optRounds; simp
      rw [hw0, ho0]
      refine ⟨⟨P.hK, fun _ => rfl, fun _ h => by omega, fun _ _ => rfl⟩,
        by simp, ?_, le_rfl, by simp, by simp⟩
      intro e
      refine ⟨by simp [histCellCount], Nat.zero_le T, rfl⟩
  | succ m ih =>
      intro hm
      have hm_le : m ≤ T := Nat.le_of_succ_le hm
      rcases ih hm_le with ⟨hph, hsum_len, hdata, hwarm, hopt_pot, hreg⟩
      set seqM := tapeSeq I π isAux tape m hm_le
      set histM := execHistPrefix I π m hm_le seqM
      set stM := runState I.pub T m histM
      set seqS := tapeSeq I π isAux tape (m + 1) hm
      set histS := execHistPrefix I π (m + 1) hm seqS
      set stS := runState I.pub T (m + 1) histS
      have hseqS_init : Fin.init seqS = seqM := by
        dsimp only [seqS, tapeSeq]; exact fin_init_snoc _ _
      have hhistS_init : Fin.init histS = histM := by
        funext i; simp [Fin.init, histS, histM, execHistPrefix, hseqS_init]
      have hS_last : (histS (Fin.last m)).score = stateScore I.pub stM := by
        simp [histS, execHistPrefix, hseqS_init, π, dguPolicyMain, stM, histM]
      have he_last : (histS (Fin.last m)).effort = bestEffort I (stateScore I.pub stM) := by
        simp [histS, execHistPrefix, hseqS_init, π, dguPolicyMain, stM, histM]
      have hstS_eq : stS = stepState I.pub T stM (histS (Fin.last m)) := by
        dsimp only [stS, runState]; rw [hhistS_init]
      have hreg_split : ∑ i : Fin (m + 1), (hStar I - hProfit I (histS i).score) =
          (∑ i : Fin m, (hStar I - hProfit I (histM i).score)) +
            (hStar I - hProfit I (stateScore I.pub stM)) := by
        rw [Fin.sum_univ_castSucc, hS_last]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : histS i.castSucc = histM i := by
          change Fin.init histS i = histM i; rw [hhistS_init]
        rw [hi]
      have hwarm_succ : warmupRounds I.pub T (m + 1) histS =
          warmupRounds I.pub T m histM + if isWarmupPhase stM.phase = true then 1 else 0 := by
        rw [warmupRounds_succ, hhistS_init]
      have hopt_succ : optRounds I.pub T (m + 1) histS =
          optRounds I.pub T m histM + if isOptPhase stM.phase = true then 1 else 0 := by
        rw [optRounds_succ, hhistS_init]
      have hcount_succ : ∀ e : Fin P.K,
          histCellCount isAux (m + 1) hm histS false e =
          histCellCount isAux m hm_le histM false e +
            if (histS (Fin.last m)).effort = e ∧ isAux ⟨m, hm⟩ histM = false then 1 else 0 := by
        intro e
        rw [histCellCount_succ, hhistS_init]
      have hrep_last : (histS (Fin.last m)).report =
          (I.dist (bestEffort I (stateScore I.pub stM))).postMap P.hΩ
            (tape (isAux ⟨m, hm⟩ histM, bestEffort I (stateScore I.pub stM),
              ⟨histCellCount isAux m hm_le histM (isAux ⟨m, hm⟩ histM)
                (bestEffort I (stateScore I.pub stM)),
               lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩)).1 := by
        have hlast_seq : seqS (Fin.last m) =
            tape (isAux ⟨m, hm⟩ histM, bestEffort I (stateScore I.pub stM),
              ⟨histCellCount isAux m hm_le histM (isAux ⟨m, hm⟩ histM)
                (bestEffort I (stateScore I.pub stM)),
               lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩) := by
          dsimp only [seqS, tapeSeq]
          rw [Fin.snoc_last]
          rfl
        dsimp only [histS, execHistPrefix]
        rw [Fin.snoc_last, hseqS_init, hlast_seq]
        rfl
      -- Case split on the phase of stM.
      change phaseInv I T stS ∧
        (∑ e : Fin P.K, (stS.samples e).length) ≤ m + 1 ∧
        (∀ e : Fin P.K,
          (stS.samples e).length = histCellCount isAux (m + 1) hm histS false e ∧
          ∃ (hlen : (stS.samples e).length ≤ T),
            stS.samples e = List.ofFn (dataTapeVec I tape e (stS.samples e).length hlen)) ∧
        warmupRounds I.pub T (m + 1) histS ≤ warmupDone stS.phase ∧
        optRounds I.pub T (m + 1) histS + remOptDepth stS.phase ≤ optCallsStarted stS * QEpoch P T ∧
        (∑ i : Fin (m + 1), (hStar I - hProfit I (histS i).score)) ≤
          ((warmupRounds I.pub T (m + 1) histS + optRounds I.pub T (m + 1) histS : ℕ) : ℝ) * (2 * P.B_u + P.B_S) +
          ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stS.samples e).length,
            ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) +
              errOpt P T (etaParam P T (2 ^ Nat.log 2 n)))
      unfold phaseInv at hph
      unfold warmupDone at hwarm
      unfold optCallsStarted remOptDepth at hopt_pot
      cases hphase : stM.phase with
      | fallback =>
          rw [hphase] at hph; exact False.elim hph
      | warmupPlay idx =>
          rw [hphase] at hph hwarm hopt_pot
          dsimp only at hph hwarm hopt_pot
          rcases hph with ⟨hidx, hepoch, hprev, hnext⟩
          set e0 : Fin P.K := ⟨idx, hidx⟩
          have hscore_eq : stateScore I.pub stM = I.pub.witness e0 := by
            unfold stateScore; rw [hphase]; simp [hidx, e0]
          have heff_eq : bestEffort I (stateScore I.pub stM) = e0 := by
            rw [hscore_eq]
            exact bestEffort_witness I e0
          have haux_false : isAux ⟨m, hm⟩ histM = false := by
            unfold isAux dguIsAux stateIsAux
            change stateIsAux stM (bestEffort I (stateScore I.pub stM)) = false
            unfold stateIsAux
            rw [hphase, heff_eq]
            simp [hidx, e0]
          have hlen_e0_0 : (stM.samples e0).length = 0 := by
            rw [hnext e0 le_rfl]; rfl
          have hrep_eq : (histS (Fin.last m)).report =
              dataTapeVec I tape e0 1 hT ⟨0, by norm_num⟩ := by
            rw [hrep_last, heff_eq, haux_false]
            have hc0 : histCellCount isAux m hm_le histM false e0 = 0 := by
              rw [← (hdata e0).1, hlen_e0_0]
            have hcell : ((false, e0, ⟨histCellCount isAux m hm_le histM false e0,
                lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩) : TapeCell P T) =
                (false, e0, ⟨0, hT⟩) := by
              congr 2; ext; exact hc0
            unfold dataTapeVec
            rw [hcell]
          set ls := stM.samples e0 ++ [(histS (Fin.last m)).report]
          have hls_eq : ls = List.ofFn (dataTapeVec I tape e0 (2 ^ 0) hT) := by
            dsimp only [ls]
            rw [hnext e0 le_rfl, List.nil_append, hrep_eq]
            simp [List.ofFn_succ, dataTapeVec]
          have hls_pos : 0 < ls.length := by rw [hls_eq]; simp
          have hopt_cert := makeOptProg_certified hK2 I hT hgood e0 0 hT ls hls_pos hls_eq
          have hopt_d := makeOptProg_depth I.pub hT hγBS e0 ls hls_pos hopt_cert.1 0
          set st1 : DGUState P :=
            { stM with
              samples := Function.update stM.samples e0 ls
              epoch := Function.update stM.epoch e0 0 }
          have hstS_adv : stS = advanceWarmupOpt I.pub T st1 idx hidx (makeOptProg I.pub T e0 ls hls_pos 0) := by
            rw [hstS_eq]
            unfold stepState
            rw [hphase]
            simp only [hidx, ↓reduceDIte]
            dsimp only [st1, ls, e0]
            rw [← hphase]
          have hadv := advanceWarmupOpt_preserves I T st1 idx hidx (makeOptProg I.pub T e0 ls hls_pos 0)
            (fun e => by
              dsimp only [st1]
              by_cases he : e = e0
              · subst he; simp
              · simp [Function.update_of_ne he, hepoch e])
            (fun e he => by
              have hne : e ≠ e0 := fun h => by rw [h] at he; exact lt_irrefl idx he
              dsimp only [st1]
              simp only [Function.update_of_ne hne]
              exact hprev e he)
            (by dsimp only [st1, e0]; simp [hls_eq])
            (fun e he => by
              have hne : e ≠ e0 := fun h => by rw [h] at he; exact lt_irrefl idx he
              dsimp only [st1]
              simp only [Function.update_of_ne hne]
              exact hnext e (le_of_lt he))
            (by
              dsimp only [st1, e0]
              simp only [Function.update_self]
              exact hopt_cert.2)
          rw [← hstS_adv] at hadv
          have hsamples_S : stS.samples = Function.update stM.samples e0 ls := hadv.2.1
          have hlen_S : ∀ e : Fin P.K, (stS.samples e).length =
              if e = e0 then 1 else (stM.samples e).length := by
            intro e
            rw [hsamples_S]
            by_cases he : e = e0
            · subst he; simp [hls_eq]
            · simp [he]
          refine ⟨hadv.1, ?_, ?_, ?_, ?_, ?_⟩
          · have hsum_eq : ∑ e : Fin P.K, (stS.samples e).length =
                (∑ e : Fin P.K, (stM.samples e).length) + 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
              rw [hlen_S e0, if_pos rfl, hlen_e0_0]
              have hrest : ∑ e ∈ Finset.univ.erase e0, (stS.samples e).length =
                  ∑ e ∈ Finset.univ.erase e0, (stM.samples e).length :=
                Finset.sum_congr rfl (fun e he => by rw [hlen_S e, if_neg (Finset.mem_erase.mp he).1])
              rw [hrest]; omega
            omega
          · intro e
            rw [hcount_succ e, he_last, heff_eq, haux_false]
            by_cases he : e = e0
            · subst he
              rw [hsamples_S, Function.update_self, ← (hdata e0).1, hlen_e0_0]
              simp only [and_self, ↓reduceIte, zero_add]
              refine ⟨by rw [hls_eq]; simp, by rw [hls_eq]; simpa using hT, ?_⟩
              exact hls_eq.trans (list_ofFn_dataTapeVec_congr I tape e0 (by rw [hls_eq]; simp) hT _)
            · rw [hsamples_S, Function.update_of_ne he]
              have hne : e0 ≠ e := Ne.symm he
              simp only [hne, false_and, ↓reduceIte, add_zero]
              exact hdata e
          · rw [hwarm_succ, hphase, hadv.2.2.1]
            simp only [isWarmupPhase, ↓reduceIte]
            omega
          · rw [hopt_succ, hphase, hadv.2.2.2.1]
            simp only [isOptPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
            simp only [add_zero] at hopt_pot
            calc optRounds I.pub T m histM + remOptDepth stS.phase
                ≤ idx * QEpoch P T + QEpoch P T := Nat.add_le_add hopt_pot (le_trans hadv.2.2.2.2 hopt_d)
              _ = (idx + 1) * QEpoch P T := by ring
          · rw [hreg_split, hwarm_succ, hopt_succ, hphase]
            simp only [isWarmupPhase, isOptPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hIco_eq : ∀ e : Fin P.K, Finset.Ico 1 (stS.samples e).length =
                Finset.Ico 1 (stM.samples e).length := by
              intro e
              rw [hlen_S e]
              split_ifs with he
              · subst he; rw [hlen_e0_0]; simp
              · rfl
            simp_rw [hIco_eq]
            have hstep_le := hStar_sub_hProfit_le I (stateScore I.pub stM)
            push_cast at hreg ⊢
            linarith
      | warmupOpt idx prog =>
          rw [hphase] at hph hwarm hopt_pot
          dsimp only at hph hwarm hopt_pot
          rcases hph with ⟨hidx, S, cont, rfl, hepoch, hprev, hcur, hnext, hcert⟩
          set e0 : Fin P.K := ⟨idx, hidx⟩
          have hscore_eq : stateScore I.pub stM = S := by
            unfold stateScore; rw [hphase]
          have haux_true : isAux ⟨m, hm⟩ histM = true := by
            unfold isAux dguIsAux stateIsAux
            change stateIsAux stM (bestEffort I (stateScore I.pub stM)) = true
            unfold stateIsAux; rw [hphase]
          set b := decide (bestEffort I S = e0)
          have hcert_next :
              let Shat := (cont b).eval (fun S' => decide (bestEffort I S' = e0))
              armCertified I T 0 e0 Shat (computeUCB P I.pub T 0 (stM.samples e0) Shat) := by
            simpa [QueryProg.eval, b] using hcert
          have hstS_adv : stS = advanceWarmupOpt I.pub T stM idx hidx (cont b) := by
            rw [hstS_eq]
            unfold stepState
            rw [hphase]
            simp [hidx, he_last, hscore_eq, e0, b]
          have hadv := advanceWarmupOpt_preserves I T stM idx hidx (cont b)
            hepoch hprev hcur hnext hcert_next
          rw [← hstS_adv] at hadv
          have hdepth_drop : (cont b).depth + 1 ≤ (QueryProg.ask S cont).depth := by
            simp only [QueryProg.depth]
            cases b
            · have := le_max_right (cont true).depth (cont false).depth; omega
            · have := le_max_left (cont true).depth (cont false).depth; omega
          refine ⟨hadv.1, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hadv.2.1]; omega
          · intro e
            rw [hadv.2.1, hcount_succ e, haux_true]
            simp only [Bool.true_eq_false, and_false, ↓reduceIte, add_zero]
            exact hdata e
          · rw [hwarm_succ, hphase, hadv.2.2.1]
            simp only [isWarmupPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact hwarm
          · rw [hopt_succ, hphase, hadv.2.2.2.1]
            simp only [isOptPhase, ↓reduceIte]
            have := hadv.2.2.2.2
            omega
          · rw [hreg_split, hwarm_succ, hopt_succ, hphase, hadv.2.1]
            simp only [isWarmupPhase, isOptPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hstep_le := hStar_sub_hProfit_le I (stateScore I.pub stM)
            push_cast at hreg ⊢
            linarith
      | exploit =>
          rw [hphase] at hph hwarm hopt_pot
          dsimp only at hph hwarm hopt_pot
          set eSel := selectArm P stM.ucb
          have hscore_eq : stateScore I.pub stM = stM.rule eSel := by
            unfold stateScore; rw [hphase]
          have hcert_sel := (hph eSel).2.2
          have heff_eq : bestEffort I (stateScore I.pub stM) = eSel := by
            rw [hscore_eq]; exact hcert_sel.1
          have haux_false : isAux ⟨m, hm⟩ histM = false := by
            unfold isAux dguIsAux stateIsAux
            change stateIsAux stM (bestEffort I (stateScore I.pub stM)) = false
            unfold stateIsAux; rw [hphase, heff_eq]
            simp [eSel]
          have hlen_bounds := hph eSel
          set nOld := (stM.samples eSel).length
          have hnOld_pos : 1 ≤ nOld := by
            have hpos : 0 < 2 ^ stM.epoch eSel := Nat.pos_of_ne_zero (by positivity)
            omega
          have hnOld_le_m : nOld ≤ m := by
            have hle : nOld ≤ ∑ e : Fin P.K, (stM.samples e).length :=
              Finset.single_le_sum (f := fun e => (stM.samples e).length)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ eSel)
            omega
          have hnNew_le_T : nOld + 1 ≤ T := by omega
          have hlog_eq : Nat.log 2 nOld = stM.epoch eSel := by
            rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
            exact ⟨hlen_bounds.1, hlen_bounds.2.1⟩
          -- Instantaneous regret bound at this Phase 1 exploit round.
          have hinst_reg : hStar I - hProfit I (stateScore I.pub stM) ≤
              (2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 nOld) +
              errOpt P T (etaParam P T (2 ^ Nat.log 2 nOld)) := by
            rw [hscore_eq, hlog_eq]
            rcases exists_global_optRule I with ⟨Sstar, hSstar_eq, _⟩
            set eStar := bestEffort I Sstar
            have hhstar_le : hStar I ≤ hStarEffort I eStar := by
              rw [← hSstar_eq, ← effortProfit_bestEffort I Sstar]
              exact effortProfit_le_hStarEffort I eStar
                ((mem_bestEffortSet_iff I Sstar eStar).mp (bestEffort_mem_bestEffortSet I Sstar))
            have hopt_star : hStarEffort I eStar ≤ stM.ucb eStar := (hph eStar).2.2.2.1
            have hucb_sel : stM.ucb eStar ≤ stM.ucb eSel := ucb_le_selectArm P stM.ucb eStar
            have hgap := hcert_sel.2.2
            linarith
          -- New sample list equals List.ofFn (dataTapeVec ... (nOld + 1)).
          set ls := stM.samples eSel ++ [(histS (Fin.last m)).report]
          have hls_eq : ls = List.ofFn (dataTapeVec I tape eSel (nOld + 1) hnNew_le_T) := by
            rcases (hdata eSel).2 with ⟨hlenT, hlist_old⟩
            dsimp only [ls]
            rw [hlist_old, hrep_last, heff_eq, haux_false]
            have hc_eq : histCellCount isAux m hm_le histM false eSel = nOld := (hdata eSel).1.symm
            have hrep : (I.dist eSel).postMap P.hΩ
                (tape (false, eSel, ⟨histCellCount isAux m hm_le histM false eSel,
                  lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩)).1 =
                dataTapeVec I tape eSel (nOld + 1) hnNew_le_T (Fin.last nOld) := by
              have hcell : ((false, eSel, ⟨histCellCount isAux m hm_le histM false eSel,
                  lt_of_le_of_lt (histCellCount_le _ _ _ _ _ _) hm⟩) : TapeCell P T) =
                  (false, eSel, ⟨nOld, lt_of_lt_of_le (Fin.last nOld).2 hnNew_le_T⟩) := by
                congr 2; ext; exact hc_eq
              unfold dataTapeVec
              rw [hcell]
              rfl
            rw [hrep]
            have hpref : dataTapeVec I tape eSel nOld hlenT =
                fun r : Fin nOld => dataTapeVec I tape eSel (nOld + 1) hnNew_le_T
                  ⟨r.1, Nat.lt_succ_of_lt r.2⟩ := rfl
            rw [hpref]
            exact list_ofFn_append_singleton _
          have hls_len : ls.length = nOld + 1 := by rw [hls_eq, List.length_ofFn]
          have hls_pos : 0 < ls.length := by omega
          set st1 : DGUState P := { stM with samples := Function.update stM.samples eSel ls }
          have hstep_expl : stS =
              if ls.length = 2 ^ (stM.epoch eSel + 1) then
                let jNew := stM.epoch eSel + 1
                let st2 : DGUState P := { st1 with epoch := Function.update st1.epoch eSel jNew }
                advanceExploitOpt I.pub T st2 eSel (makeOptProg I.pub T eSel ls hls_pos jNew)
              else st1 := by
            rw [hstS_eq]
            unfold stepState
            rw [hphase]
            have hne_false : ¬ ((histS (Fin.last m)).effort ≠ eSel) := by
              rw [he_last, heff_eq]; exact not_not.mpr rfl
            simp only [eSel, hne_false, ↓reduceIte, st1, ls]
            rw [← hphase]
          -- Common properties for both doubling and non-doubling subcases.
          have hreg_step_common :
              ∀ (samplesS : Fin P.K → List (Simplex P.N_Ω)),
              samplesS = Function.update stM.samples eSel ls →
              (∑ i : Fin (m + 1), (hStar I - hProfit I (histS i).score)) ≤
                ((warmupRounds I.pub T (m + 1) histS + optRounds I.pub T (m + 1) histS : ℕ) : ℝ) *
                  (2 * P.B_u + P.B_S) +
                ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (samplesS e).length,
                  ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) +
                    errOpt P T (etaParam P T (2 ^ Nat.log 2 n))) := by
            intro samplesS hsam
            rw [hreg_split, hwarm_succ, hopt_succ, hphase]
            simp only [isWarmupPhase, isOptPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hsum_diff :
                (∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (samplesS e).length,
                  ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) +
                    errOpt P T (etaParam P T (2 ^ Nat.log 2 n)))) =
                (∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stM.samples e).length,
                  ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) +
                    errOpt P T (etaParam P T (2 ^ Nat.log 2 n)))) +
                ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 nOld) +
                  errOpt P T (etaParam P T (2 ^ Nat.log 2 nOld))) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eSel),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ eSel)]
              have hrest : ∑ e ∈ Finset.univ.erase eSel,
                  ∑ n ∈ Finset.Ico 1 (samplesS e).length,
                    ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) +
                      errOpt P T (etaParam P T (2 ^ Nat.log 2 n))) =
                  ∑ e ∈ Finset.univ.erase eSel,
                    ∑ n ∈ Finset.Ico 1 (stM.samples e).length,
                      ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) +
                        errOpt P T (etaParam P T (2 ^ Nat.log 2 n))) :=
                Finset.sum_congr rfl (fun e he => by
                  rw [hsam, Function.update_of_ne (Finset.mem_erase.mp he).1])
              rw [hrest, hsam, Function.update_self, hls_len]
              have hIco_succ : Finset.Ico 1 (nOld + 1) = insert nOld (Finset.Ico 1 nOld) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hIco_succ, Finset.sum_insert (by simp)]
              ring
            rw [hsum_diff]
            linarith
          have hdata_common :
              ∀ (samplesS : Fin P.K → List (Simplex P.N_Ω)),
              samplesS = Function.update stM.samples eSel ls →
              (∑ e : Fin P.K, (samplesS e).length) ≤ m + 1 ∧
              ∀ e : Fin P.K,
                (samplesS e).length = histCellCount isAux (m + 1) hm histS false e ∧
                ∃ (hlen : (samplesS e).length ≤ T),
                  samplesS e = List.ofFn (dataTapeVec I tape e (samplesS e).length hlen) := by
            intro samplesS hsam
            constructor
            · have hsum_eq : ∑ e : Fin P.K, (samplesS e).length =
                  (∑ e : Fin P.K, (stM.samples e).length) + 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eSel),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ eSel)]
                have hrest : ∑ e ∈ Finset.univ.erase eSel, (samplesS e).length =
                    ∑ e ∈ Finset.univ.erase eSel, (stM.samples e).length :=
                  Finset.sum_congr rfl (fun e he => by
                    rw [hsam, Function.update_of_ne (Finset.mem_erase.mp he).1])
                rw [hrest, hsam, Function.update_self, hls_len]
                omega
              omega
            · intro e
              rw [hcount_succ e, he_last, heff_eq, haux_false]
              by_cases he : e = eSel
              · subst he
                rw [hsam, Function.update_self, ← (hdata eSel).1]
                simp only [and_self, ↓reduceIte]
                refine ⟨hls_len, by rw [hls_len]; exact hnNew_le_T, ?_⟩
                exact hls_eq.trans (list_ofFn_dataTapeVec_congr I tape eSel hls_len.symm hnNew_le_T _)
              · rw [hsam, Function.update_of_ne he]
                have hne : eSel ≠ e := Ne.symm he
                simp only [hne, false_and, ↓reduceIte, add_zero]
                exact hdata e
          by_cases hdoub : ls.length = 2 ^ (stM.epoch eSel + 1)
          · -- Doubling trigger!
            set jNew := stM.epoch eSel + 1
            have hjNew_le : 2 ^ jNew ≤ T := by omega
            have hls_eq_pow : ls = List.ofFn (dataTapeVec I tape eSel (2 ^ jNew) hjNew_le) :=
              hls_eq.trans (list_ofFn_dataTapeVec_congr I tape eSel (by omega) hnNew_le_T hjNew_le)
            have hopt_cert := makeOptProg_certified hK2 I hT hgood eSel jNew hjNew_le ls hls_pos hls_eq_pow
            have hopt_d := makeOptProg_depth I.pub hT hγBS eSel ls hls_pos hopt_cert.1 jNew
            set st2 : DGUState P := { st1 with epoch := Function.update st1.epoch eSel jNew }
            have hstS_adv : stS = advanceExploitOpt I.pub T st2 eSel (makeOptProg I.pub T eSel ls hls_pos jNew) := by
              rw [hstep_expl, if_pos hdoub]
            have hadv := advanceExploitOpt_preserves I T st2 eSel (makeOptProg I.pub T eSel ls hls_pos jNew)
              (by dsimp only [st2, st1]; simp [hdoub, jNew])
              (fun e he => by
                dsimp only [st2, st1]
                simp only [Function.update_of_ne he]
                exact hph e)
              (by
                dsimp only [st2, st1]
                simp only [Function.update_self]
                exact hopt_cert.2)
            rw [← hstS_adv] at hadv
            have hsam : stS.samples = Function.update stM.samples eSel ls := hadv.2.1
            have hsum_ep : ∑ e : Fin P.K, st2.epoch e = (∑ e : Fin P.K, stM.epoch e) + 1 := by
              dsimp only [st2, st1]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eSel),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ eSel)]
              simp only [Function.update_self, jNew]
              have hrest : ∑ e ∈ Finset.univ.erase eSel, Function.update stM.epoch eSel (stM.epoch eSel + 1) e =
                  ∑ e ∈ Finset.univ.erase eSel, stM.epoch e :=
                Finset.sum_congr rfl (fun e he => Function.update_of_ne (Finset.mem_erase.mp he).1 _ _)
              rw [hrest]; omega
            refine ⟨hadv.1, (hdata_common stS.samples hsam).1, (hdata_common stS.samples hsam).2, ?_, ?_,
              hreg_step_common stS.samples hsam⟩
            · rw [hwarm_succ, hphase, hadv.2.2.1]
              simp only [isWarmupPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
              exact hwarm
            · rw [hopt_succ, hphase, hadv.2.2.2.1, hsum_ep]
              simp only [isOptPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
              simp only [add_zero] at hopt_pot
              calc optRounds I.pub T m histM + remOptDepth stS.phase
                  ≤ (P.K + ∑ e : Fin P.K, stM.epoch e) * QEpoch P T + QEpoch P T :=
                    Nat.add_le_add hopt_pot (le_trans hadv.2.2.2.2 hopt_d)
                _ = (P.K + ((∑ e : Fin P.K, stM.epoch e) + 1)) * QEpoch P T := by ring
          · -- No doubling trigger: stay in .exploit with updated samples.
            have hstS_1 : stS = st1 := by rw [hstep_expl, if_neg hdoub]
            have hsam : stS.samples = Function.update stM.samples eSel ls := by rw [hstS_1]
            have hphS : phaseInv I T stS := by
              rw [hstS_1]
              dsimp only [st1, phaseInv]
              rw [hphase]
              intro e
              by_cases he : e = eSel
              · subst he
                simp only [Function.update_self, hls_len]
                refine ⟨by omega, ?_, hcert_sel⟩
                have hlt : nOld + 1 ≤ 2 ^ (stM.epoch eSel + 1) := by omega
                have hne : nOld + 1 ≠ 2 ^ (stM.epoch eSel + 1) := by omega
                omega
              · simp only [Function.update_of_ne he]
                exact hph e
            refine ⟨hphS, (hdata_common stS.samples hsam).1, (hdata_common stS.samples hsam).2, ?_, ?_,
              hreg_step_common stS.samples hsam⟩
            · rw [hwarm_succ, hstS_1]
              dsimp only [st1, warmupDone]
              rw [hphase]
              simp only [isWarmupPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
              exact hwarm
            · rw [hopt_succ, hstS_1]
              dsimp only [st1, remOptDepth, optCallsStarted]
              rw [hphase]
              simp only [isOptPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
              exact hopt_pot
      | exploitOpt e0 prog =>
          rw [hphase] at hph hwarm hopt_pot
          dsimp only at hph hwarm hopt_pot
          rcases hph with ⟨S, cont, rfl, hlen0, hother, hcert⟩
          have hscore_eq : stateScore I.pub stM = S := by
            unfold stateScore; rw [hphase]
          have haux_true : isAux ⟨m, hm⟩ histM = true := by
            unfold isAux dguIsAux stateIsAux
            change stateIsAux stM (bestEffort I (stateScore I.pub stM)) = true
            unfold stateIsAux; rw [hphase]
          set b := decide (bestEffort I S = e0)
          have hcert_next :
              let Shat := (cont b).eval (fun S' => decide (bestEffort I S' = e0))
              armCertified I T (stM.epoch e0) e0 Shat
                (computeUCB P I.pub T (stM.epoch e0) (stM.samples e0) Shat) := by
            simpa [QueryProg.eval, b] using hcert
          have hstS_adv : stS = advanceExploitOpt I.pub T stM e0 (cont b) := by
            rw [hstS_eq]
            unfold stepState
            rw [hphase]
            simp [he_last, hscore_eq, b]
          have hadv := advanceExploitOpt_preserves I T stM e0 (cont b) hlen0 hother hcert_next
          rw [← hstS_adv] at hadv
          have hdepth_drop : (cont b).depth + 1 ≤ (QueryProg.ask S cont).depth := by
            simp only [QueryProg.depth]
            cases b
            · have := le_max_right (cont true).depth (cont false).depth; omega
            · have := le_max_left (cont true).depth (cont false).depth; omega
          refine ⟨hadv.1, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hadv.2.1]; omega
          · intro e
            rw [hadv.2.1, hcount_succ e, haux_true]
            simp only [Bool.true_eq_false, and_false, ↓reduceIte, add_zero]
            exact hdata e
          · rw [hwarm_succ, hphase, hadv.2.2.1]
            simp only [isWarmupPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
            exact hwarm
          · rw [hopt_succ, hphase, hadv.2.2.2.1]
            simp only [isOptPhase, ↓reduceIte]
            have := hadv.2.2.2.2
            omega
          · rw [hreg_split, hwarm_succ, hopt_succ, hphase, hadv.2.1]
            simp only [isWarmupPhase, isOptPhase, Bool.false_eq_true, ↓reduceIte, add_zero]
            have hstep_le := hStar_sub_hProfit_le I (stateScore I.pub stM)
            push_cast at hreg ⊢
            linarith

-- Elementary sum-grouping helper for Ico 1 N via dyadic buckets [2^j, 2^(j+1)).
lemma sum_Ico_log2_le {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ n ∈ Finset.Ico 1 N, f (Nat.log 2 n) ≤
      ∑ j ∈ Finset.range (Nat.log 2 (N - 1) + 1), (2 ^ j : ℝ) * f j := by
  let J := Nat.log 2 (N - 1)
  have hsub : Finset.Ico 1 N ⊆ (Finset.range (J + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 n, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : Nat.log 2 n ≤ Nat.log 2 (N - 1) := Nat.log_mono_right (by omega)
      omega
    · rw [Finset.mem_Ico]
      exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (J + 1)) : Set ℕ)
      (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Ico] at hx₁ hx₂
    have h1 : Nat.log 2 x = j₁ := (Nat.log_eq_iff (Or.inr ⟨by norm_num, by
      have : 0 < 2 ^ j₁ := Nat.pos_of_ne_zero (by positivity); omega⟩)).mpr hx₁
    have h2 : Nat.log 2 x = j₂ := (Nat.log_eq_iff (Or.inr ⟨by norm_num, by
      have : 0 < 2 ^ j₂ := Nat.pos_of_ne_zero (by positivity); omega⟩)).mpr hx₂
    exact hne (h1.symm.trans h2)
  calc ∑ n ∈ Finset.Ico 1 N, f (Nat.log 2 n)
      ≤ ∑ n ∈ (Finset.range (J + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))),
          f (Nat.log 2 n) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)
    _ = ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f (Nat.log 2 n) :=
        Finset.sum_biUnion hdisj
    _ = ∑ j ∈ Finset.range (J + 1), (2 ^ j : ℝ) * f j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hconst : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f (Nat.log 2 n) =
            ∑ _n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f j := by
          refine Finset.sum_congr rfl (fun n hn => ?_)
          rw [Finset.mem_Ico] at hn
          have hpos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
          have hlog : Nat.log 2 n = j :=
            (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr hn
          rw [hlog]
        rw [hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        congr 1
        have hdiff : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
        rw [hdiff]
        norm_cast

-- Geometric sum bound: sum_{n in [1, N)} 1 / sqrt(2^(log2 n)) <= 4 * sqrt(N).
lemma sum_Ico_inv_sqrt_pow_log2_le (N : ℕ) :
    ∑ n ∈ Finset.Ico 1 N, (Real.sqrt ((2 ^ Nat.log 2 n : ℕ) : ℝ))⁻¹ ≤ 4 * Real.sqrt (N : ℝ) := by
  by_cases hN : 2 ≤ N
  · have h1 := sum_Ico_log2_le hN (fun j => (Real.sqrt ((2 ^ j : ℕ) : ℝ))⁻¹) (fun _ => by positivity)
    set J := Nat.log 2 (N - 1)
    have hterm : ∀ j : ℕ, (2 ^ j : ℝ) * (Real.sqrt ((2 ^ j : ℕ) : ℝ))⁻¹ = (Real.sqrt 2) ^ j := by
      intro j
      have hsq : Real.sqrt ((2 ^ j : ℕ) : ℝ) = (Real.sqrt 2) ^ j := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        calc Real.sqrt ((2 : ℝ) ^ j)
            = Real.sqrt (((Real.sqrt 2) ^ j) ^ 2) := by
              congr 1; rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          _ = (Real.sqrt 2) ^ j := Real.sqrt_sq (by positivity)
      rw [hsq]
      have hpos : 0 < (Real.sqrt 2) ^ j := by positivity
      have h2eq : (2 : ℝ) ^ j = ((Real.sqrt 2) ^ j) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h2eq, sq, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
    simp_rw [hterm] at h1
    have hgeom : ∑ j ∈ Finset.range (J + 1), (Real.sqrt 2) ^ j =
        ((Real.sqrt 2) ^ (J + 1) - 1) / (Real.sqrt 2 - 1) := by
      have hne : Real.sqrt 2 ≠ 1 := by
        intro heq
        have hsq := congrArg (fun x : ℝ => x ^ 2) heq
        dsimp only at hsq
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
        norm_num at hsq
      have hgs := geom_sum_eq hne (J + 1)
      exact hgs
    have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) < 2 := by norm_num
      simpa using Real.sqrt_lt_sqrt (by norm_num) this
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      have : (2 : ℝ) ≤ 4 := by norm_num
      calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrat : Real.sqrt 2 / (Real.sqrt 2 - 1) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hpowJ_le : (Real.sqrt 2) ^ J ≤ Real.sqrt (N : ℝ) := by
      have h2J : (2 ^ J : ℕ) ≤ N := le_trans (Nat.pow_log_le_self 2 (by omega)) (by omega)
      have h2J_real : ((2 ^ J : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2J
      have hsqJ : (Real.sqrt 2) ^ J = Real.sqrt ((2 ^ J : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        calc (Real.sqrt 2) ^ J
            = Real.sqrt (((Real.sqrt 2) ^ J) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ = Real.sqrt ((2 : ℝ) ^ J) := by
              congr 1; rw [← pow_mul, mul_comm J 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsqJ]
      exact Real.sqrt_le_sqrt h2J_real
    calc ∑ n ∈ Finset.Ico 1 N, (Real.sqrt ((2 ^ Nat.log 2 n : ℕ) : ℝ))⁻¹
        ≤ ((Real.sqrt 2) ^ (J + 1) - 1) / (Real.sqrt 2 - 1) := by rw [← hgeom]; exact h1
      _ ≤ (Real.sqrt 2) ^ (J + 1) / (Real.sqrt 2 - 1) := by
          refine div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (Real.sqrt 2) ^ J := by
          rw [pow_succ]; ring
      _ ≤ 4 * Real.sqrt (N : ℝ) :=
          mul_le_mul hrat hpowJ_le (by positivity) (by norm_num)
  · have hemp : Finset.Ico 1 N = ∅ := by
      rw [Finset.Ico_eq_empty_iff]; omega
    rw [hemp, Finset.sum_empty]
    positivity

-- Helper: deterministic path regret bound on goodEvent (Section 5.3, Step 3).
lemma dgu_good_path_bound {P : Params} (hK2 : 2 ≤ P.K) {T : ℕ} (hT : 1 ≤ T)
    (I : AdmissibleInstance P) {tape : TapeSpace P T} (hgood : goodEvent I tape) :
    let π := dguPolicyMain P T
    let isAux := dguIsAux (T := T) I
    (∑ t : Fin T, (hStar I - hProfit I (execHist I π (tapeSeq I π isAux tape T le_rfl) T le_rfl t).score)) ≤
      4 * (2 * P.B_u + P.B_S) *
        Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) +
      (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) *
        ((2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
          (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
            (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2)) +
      (P.K : ℝ) * (2 * P.B_u + P.B_S) + 3 * P.B_S + 1 := by
  intro π isAux
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hBu_nn := P.hBu
  have hBS_pos := P.hBS
  have hγ_pos := P.hγ
  set B_good : ℝ :=
    4 * (2 * P.B_u + P.B_S) *
      Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) +
    (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) *
      ((2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
          (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2)) +
    (P.K : ℝ) * (2 * P.B_u + P.B_S) + 3 * P.B_S + 1
  change (∑ t : Fin T, (hStar I - hProfit I (execHist I π (tapeSeq I π isAux tape T le_rfl) T le_rfl t).score)) ≤ B_good
  · have hinv := dgu_good_invariant hK2 I hT hgood T le_rfl
    rcases hinv with ⟨hph, hsum_len, _, hwarm, hopt_pot, hreg⟩
    set seqT := tapeSeq I π isAux tape T le_rfl
    set histT := execHistPrefix I π T le_rfl seqT
    set stT := runState I.pub T T histT
    have hhist_eq : execHist I π seqT T le_rfl = histT := by
      have h0 := execHistPrefix_eq_execHist I π seqT T le_rfl
      have heq : (fun i : Fin T => seqT ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩) = seqT := by
        funext i; rfl
      rw [heq] at h0
      exact h0.symm
    rw [hhist_eq]
    -- Bound warmupRounds <= K and optRounds <= K * (Nat.log 2 T + 1) * QEpoch.
    have hwarm_le : warmupRounds I.pub T T histT ≤ P.K := by
      have hd : warmupDone stT.phase ≤ P.K := by
        unfold phaseInv at hph
        cases hp : stT.phase with
        | warmupPlay idx =>
            rw [hp] at hph; dsimp only at hph; simp only [warmupDone]; omega
        | warmupOpt idx _ =>
            rw [hp] at hph; dsimp only at hph; rcases hph with ⟨hidx, _⟩; simp only [warmupDone]; omega
        | exploit => simp [warmupDone]
        | exploitOpt _ _ => simp [warmupDone]
        | fallback => simp [warmupDone]
      exact le_trans hwarm hd
    have hoptCalls_le : optCallsStarted stT ≤ P.K * (Nat.log 2 T + 1) := by
      unfold phaseInv at hph
      unfold optCallsStarted
      cases hp : stT.phase with
      | warmupPlay idx =>
          rw [hp] at hph; dsimp only at hph ⊢
          have : idx ≤ P.K := le_of_lt hph.1
          nlinarith
      | warmupOpt idx _ =>
          rw [hp] at hph; dsimp only at hph ⊢
          rcases hph with ⟨hidx, _⟩
          have : idx + 1 ≤ P.K := hidx
          nlinarith
      | exploit =>
          rw [hp] at hph; dsimp only at hph ⊢
          have hep_le : ∀ e : Fin P.K, stT.epoch e ≤ Nat.log 2 T := by
            intro e
            have hpow : 2 ^ stT.epoch e ≤ T := by
              have h1 := (hph e).1
              have h2 : (stT.samples e).length ≤ ∑ e' : Fin P.K, (stT.samples e').length :=
                Finset.single_le_sum (f := fun e' => (stT.samples e').length)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
              omega
            exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow
          have hsum_ep : ∑ e : Fin P.K, stT.epoch e ≤ P.K * Nat.log 2 T := by
            calc ∑ e : Fin P.K, stT.epoch e
                ≤ ∑ _e : Fin P.K, Nat.log 2 T := Finset.sum_le_sum (fun e _ => hep_le e)
              _ = P.K * Nat.log 2 T := by simp
          linarith
      | exploitOpt e0 prog =>
          rw [hp] at hph; dsimp only at hph ⊢
          rcases hph with ⟨_, _, _, hlen0, hother, _⟩
          have hep_le : ∀ e : Fin P.K, stT.epoch e ≤ Nat.log 2 T := by
            intro e
            have hpow : 2 ^ stT.epoch e ≤ T := by
              have h2 : (stT.samples e).length ≤ ∑ e' : Fin P.K, (stT.samples e').length :=
                Finset.single_le_sum (f := fun e' => (stT.samples e').length)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
              by_cases he : e = e0
              · subst he; omega
              · have h1 := (hother e he).1; omega
            exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow
          have hsum_ep : ∑ e : Fin P.K, stT.epoch e ≤ P.K * Nat.log 2 T := by
            calc ∑ e : Fin P.K, stT.epoch e
                ≤ ∑ _e : Fin P.K, Nat.log 2 T := Finset.sum_le_sum (fun e _ => hep_le e)
              _ = P.K * Nat.log 2 T := by simp
          linarith
      | fallback =>
          rw [hp] at hph; exact False.elim hph
    have hopt_le : optRounds I.pub T T histT ≤ P.K * (Nat.log 2 T + 1) * QEpoch P T :=
      le_trans (Nat.le_add_right _ _) (le_trans hopt_pot (Nat.mul_le_mul_right _ hoptCalls_le))
    -- Bound statistical sum.
    set Lq : ℝ := 2 * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))
    have hLq_nn : 0 ≤ Lq := by
      dsimp only [Lq]
      have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := Nat.one_le_cast.mpr P.hK
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlogK : 0 ≤ Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2) := by
        apply Real.log_nonneg
        have hTsq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
        nlinarith
      positivity
    have hstat_sum :
        ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
          (2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) ≤
        4 * (2 * P.B_u + P.B_S) *
          Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) := by
      have hfactor : ∀ n : ℕ,
          (2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) =
          ((2 * P.B_u + P.B_S) * Real.sqrt Lq) * (Real.sqrt ((2 ^ Nat.log 2 n : ℕ) : ℝ))⁻¹ := by
        intro n
        unfold deltaQParam
        rw [Real.sqrt_div hLq_nn, div_eq_mul_inv]
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      have harm : ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
            (Real.sqrt ((2 ^ Nat.log 2 n : ℕ) : ℝ))⁻¹ ≤
          4 * ∑ e : Fin P.K, Real.sqrt ((stT.samples e).length : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun e _ => sum_Ico_inv_sqrt_pow_log2_le _)
      have hcs : ∑ e : Fin P.K, Real.sqrt ((stT.samples e).length : ℝ) ≤
          Real.sqrt ((P.K : ℝ) * (T : ℝ)) := by
        have hsq := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin P.K))
          (fun e => Real.sqrt ((stT.samples e).length : ℝ))
        simp only [Finset.card_univ, Fintype.card_fin] at hsq
        have hsum_sq : ∑ e : Fin P.K, (Real.sqrt ((stT.samples e).length : ℝ)) ^ 2 ≤ (T : ℝ) := by
          have h1 : ∀ e : Fin P.K, (Real.sqrt ((stT.samples e).length : ℝ)) ^ 2 =
              ((stT.samples e).length : ℝ) :=
            fun e => Real.sq_sqrt (Nat.cast_nonneg _)
          simp_rw [h1]
          exact_mod_cast hsum_len
        have hle_sq : (∑ e : Fin P.K, Real.sqrt ((stT.samples e).length : ℝ)) ^ 2 ≤
            (P.K : ℝ) * (T : ℝ) := by
          calc _ ≤ (P.K : ℝ) * ∑ e : Fin P.K, (Real.sqrt ((stT.samples e).length : ℝ)) ^ 2 := hsq
            _ ≤ (P.K : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
        calc ∑ e : Fin P.K, Real.sqrt ((stT.samples e).length : ℝ)
            = Real.sqrt ((∑ e : Fin P.K, Real.sqrt ((stT.samples e).length : ℝ)) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))).symm
          _ ≤ Real.sqrt ((P.K : ℝ) * (T : ℝ)) := Real.sqrt_le_sqrt hle_sq
      calc ((2 * P.B_u + P.B_S) * Real.sqrt Lq) *
            ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
              (Real.sqrt ((2 ^ Nat.log 2 n : ℕ) : ℝ))⁻¹
          ≤ ((2 * P.B_u + P.B_S) * Real.sqrt Lq) * (4 * Real.sqrt ((P.K : ℝ) * (T : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_trans harm (mul_le_mul_of_nonneg_left hcs (by norm_num)))
              (by positivity)
        _ = 4 * (2 * P.B_u + P.B_S) * (Real.sqrt ((P.K : ℝ) * (T : ℝ)) * Real.sqrt Lq) := by ring
        _ = 4 * (2 * P.B_u + P.B_S) * Real.sqrt (((P.K : ℝ) * (T : ℝ)) * Lq) := by
            rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (P.K : ℝ) * (T : ℝ))]
        _ = 4 * (2 * P.B_u + P.B_S) *
              Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) *
                ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) := by
            congr 2; dsimp only [Lq]; ring
    -- Bound optimization-slack sum.
    set A_opt : ℝ := (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
      (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2)
    have hA_opt_nn : 0 ≤ A_opt := by
      dsimp only [A_opt]
      have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := Nat.one_le_cast.mpr P.hK
      have hO1 : (1 : ℝ) ≤ (P.C_O : ℝ) := Nat.one_le_cast.mpr P.hO
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      have hlog : 0 ≤ Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) := by
        apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ (P.K : ℝ) * (P.C_O : ℝ) := by nlinarith
        have h2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
        nlinarith
      positivity
    have hopt_slack_sum :
        ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
          errOpt P T (etaParam P T (2 ^ Nat.log 2 n)) ≤
        (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) * A_opt + 3 * P.B_S + 1 := by
      have hterm : ∀ n : ℕ, errOpt P T (etaParam P T (2 ^ Nat.log 2 n)) =
          A_opt * ((2 ^ Nat.log 2 n : ℕ) : ℝ)⁻¹ + (3 * P.B_S + 1) / (T : ℝ) := by
        intro n
        unfold errOpt etaParam
        dsimp only [A_opt]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hpart1 :
          ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
            A_opt * ((2 ^ Nat.log 2 n : ℕ) : ℝ)⁻¹ ≤
          (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) * A_opt := by
        have hper_arm : ∀ e : Fin P.K,
            ∑ n ∈ Finset.Ico 1 (stT.samples e).length, A_opt * ((2 ^ Nat.log 2 n : ℕ) : ℝ)⁻¹ ≤
              ((Nat.log 2 T : ℝ) + 1) * A_opt := by
          intro e
          by_cases hN2 : 2 ≤ (stT.samples e).length
          · have h1 := sum_Ico_log2_le hN2 (fun j => A_opt * ((2 ^ j : ℕ) : ℝ)⁻¹)
              (fun _ => by positivity)
            have hcancel : ∀ j : ℕ, (2 ^ j : ℝ) * (A_opt * ((2 ^ j : ℕ) : ℝ)⁻¹) = A_opt := by
              intro j
              rw [Nat.cast_pow, Nat.cast_ofNat]
              have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
              field_simp [ne_of_gt hpos]
            simp_rw [hcancel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
            have hlen_le_T : (stT.samples e).length ≤ T := by
              have hle : (stT.samples e).length ≤ ∑ e' : Fin P.K, (stT.samples e').length :=
                Finset.single_le_sum (f := fun e' => (stT.samples e').length)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
              omega
            have hlog_le : Nat.log 2 ((stT.samples e).length - 1) ≤ Nat.log 2 T :=
              Nat.log_mono_right (by omega)
            have hcast_le : ((Nat.log 2 ((stT.samples e).length - 1) + 1 : ℕ) : ℝ) ≤
                (Nat.log 2 T : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hlog_le 1
            exact le_trans h1 (mul_le_mul_of_nonneg_right hcast_le hA_opt_nn)
          · have hemp : Finset.Ico 1 (stT.samples e).length = ∅ := by
              rw [Finset.Ico_eq_empty_iff]; omega
            rw [hemp, Finset.sum_empty]
            positivity
        calc ∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
              A_opt * ((2 ^ Nat.log 2 n : ℕ) : ℝ)⁻¹
            ≤ ∑ _e : Fin P.K, ((Nat.log 2 T : ℝ) + 1) * A_opt :=
              Finset.sum_le_sum (fun e _ => hper_arm e)
          _ = (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) * A_opt := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hpart2 :
          ∑ e : Fin P.K, ∑ _n ∈ Finset.Ico 1 (stT.samples e).length, (3 * P.B_S + 1) / (T : ℝ) ≤
            3 * P.B_S + 1 := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.sum_mul]
        have hsum_card : (∑ e : Fin P.K, (((stT.samples e).length - 1 : ℕ) : ℝ)) ≤ (T : ℝ) := by
          have hnat : ∑ e : Fin P.K, ((stT.samples e).length - 1) ≤ T :=
            le_trans (Finset.sum_le_sum (fun e _ => Nat.sub_le _ 1)) hsum_len
          exact_mod_cast hnat
        calc (∑ e : Fin P.K, (((stT.samples e).length - 1 : ℕ) : ℝ)) * ((3 * P.B_S + 1) / (T : ℝ))
            ≤ (T : ℝ) * ((3 * P.B_S + 1) / (T : ℝ)) :=
              mul_le_mul_of_nonneg_right hsum_card (by positivity)
          _ = 3 * P.B_S + 1 := mul_div_cancel₀ _ (ne_of_gt hT_pos)
      linarith
    -- Combine warmup, opt, statistical, and opt-slack bounds.
    have hwo_cast : ((warmupRounds I.pub T T histT + optRounds I.pub T T histT : ℕ) : ℝ) ≤
        (P.K : ℝ) + (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) * (QEpoch P T : ℝ) := by
      have hnat : warmupRounds I.pub T T histT + optRounds I.pub T T histT ≤
          P.K + P.K * (Nat.log 2 T + 1) * QEpoch P T := Nat.add_le_add hwarm_le hopt_le
      exact_mod_cast hnat
    have hreg_split_sums :
        (∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
          ((2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n) +
            errOpt P T (etaParam P T (2 ^ Nat.log 2 n)))) =
        (∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
          (2 * P.B_u + P.B_S) * deltaQParam P T (2 ^ Nat.log 2 n)) +
        (∑ e : Fin P.K, ∑ n ∈ Finset.Ico 1 (stT.samples e).length,
          errOpt P T (etaParam P T (2 ^ Nat.log 2 n))) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hreg_split_sums] at hreg
    have hwo_mul :
        ((warmupRounds I.pub T T histT + optRounds I.pub T T histT : ℕ) : ℝ) * (2 * P.B_u + P.B_S) ≤
        ((P.K : ℝ) + (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) * (QEpoch P T : ℝ)) * (2 * P.B_u + P.B_S) :=
      mul_le_mul_of_nonneg_right hwo_cast (by linarith)
    have hB_eq :
        ((P.K : ℝ) + (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) * (QEpoch P T : ℝ)) * (2 * P.B_u + P.B_S) +
        4 * (2 * P.B_u + P.B_S) *
          Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) +
        ((P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) * A_opt + 3 * P.B_S + 1) = B_good := by
      dsimp only [B_good, A_opt]; ring
    linarith only [hreg, hwo_mul, hstat_sum, hopt_slack_sum, hB_eq]

-- Theorem 1 (Explicit non-asymptotic bound (5.2)).
theorem theorem1_explicit {P : Params} (hK2 : 2 ≤ P.K) {T : ℕ} (hT : 1 ≤ T)
    (I : AdmissibleInstance P) :
    detRegret I (doublingGaugeUCB P T) ≤
      4 * (2 * P.B_u + P.B_S) *
        Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) +
      (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) *
        ((2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
          (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
            (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2)) +
      ((P.K : ℝ) + 1) * (2 * P.B_u + P.B_S) + 3 * P.B_S + 1 := by
  have hγBS : P.γ < P.B_S := gamma_lt_BS_of_two_le hK2 I
  have hdgu : doublingGaugeUCB P T = dguPolicyMain P T := by
    unfold doublingGaugeUCB
    rw [if_pos ⟨hK2, hγBS, hT⟩]
  rw [hdgu, detRegret_eq_sum_gap]
  set π := dguPolicyMain P T
  set isAux := dguIsAux (T := T) I
  rw [tape_coupling_expect I π isAux
    (fun seq => ∑ t : Fin T, (hStar I - hProfit I (execHist I π seq T le_rfl t).score))]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hBu_nn := P.hBu
  have hBS_pos := P.hBS
  set B_good : ℝ :=
    4 * (2 * P.B_u + P.B_S) *
      Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) +
    (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) *
      ((2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
        (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
          (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2)) +
    (P.K : ℝ) * (2 * P.B_u + P.B_S) + 3 * P.B_S + 1
  -- Split expectation over goodEvent vs goodEvent^c (Step 2, Eq. (5.5)).
  have hB_good_nn : 0 ≤ B_good := by
    have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := Nat.one_le_cast.mpr P.hK
    have hO1 : (1 : ℝ) ≤ (P.C_O : ℝ) := Nat.one_le_cast.mpr P.hO
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    have hlog : 0 ≤ Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ (P.K : ℝ) * (P.C_O : ℝ) := by nlinarith only [hK1, hO1]
      have h2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT1]
      nlinarith only [h1, h2]
    have h1 : 0 ≤ 4 * (2 * P.B_u + P.B_S) *
        Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) * ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) :=
      mul_nonneg (by linarith only [hBu_nn, hBS_pos]) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) *
        ((2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
          (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
            (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2)) := by
      refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) (Nat.log 2 T)])) ?_
      refine add_nonneg (mul_nonneg (by linarith only [hBu_nn, hBS_pos]) (Nat.cast_nonneg _)) ?_
      refine mul_nonneg (pow_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (NParam P T)]) _) ?_
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hBS_pos) 3))
        (Nat.cast_nonneg _)) hlog) (sq_nonneg _)
    have h3 : 0 ≤ (P.K : ℝ) * (2 * P.B_u + P.B_S) + 3 * P.B_S + 1 := by
      have hKmul : 0 ≤ (P.K : ℝ) * (2 * P.B_u + P.B_S) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith only [hBu_nn, hBS_pos])
      linarith only [hKmul, hBS_pos]
    dsimp only [B_good]; linarith only [h1, h2, h3]
  have hpoint : ∀ tape : TapeSpace P T,
      tapeProb I tape *
        (∑ t : Fin T, (hStar I - hProfit I (execHist I π (tapeSeq I π isAux tape T le_rfl) T le_rfl t).score)) ≤
      tapeProb I tape * B_good +
        (if goodEvent I tape then 0 else tapeProb I tape) * ((T : ℝ) * (2 * P.B_u + P.B_S)) := by
    intro tape
    by_cases hg : goodEvent I tape
    · rw [if_pos hg, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (dgu_good_path_bound hK2 hT I hg) (tapeProb_nonneg I tape)
    · rw [if_neg hg]
      have hbad_sum :
          ∑ t : Fin T, (hStar I - hProfit I (execHist I π (tapeSeq I π isAux tape T le_rfl) T le_rfl t).score) ≤
          (T : ℝ) * (2 * P.B_u + P.B_S) := by
        calc _ ≤ ∑ _t : Fin T, (2 * P.B_u + P.B_S) :=
              Finset.sum_le_sum (fun t _ => hStar_sub_hProfit_le I _)
          _ = (T : ℝ) * (2 * P.B_u + P.B_S) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : tapeProb I tape *
          (∑ t : Fin T, (hStar I - hProfit I (execHist I π (tapeSeq I π isAux tape T le_rfl) T le_rfl t).score)) ≤
          tapeProb I tape * ((T : ℝ) * (2 * P.B_u + P.B_S)) :=
        mul_le_mul_of_nonneg_left hbad_sum (tapeProb_nonneg I tape)
      have h2 : 0 ≤ tapeProb I tape * B_good := mul_nonneg (tapeProb_nonneg I tape) hB_good_nn
      linarith only [h1, h2]
  calc ∑ tape : TapeSpace P T,
        tapeProb I tape *
          (∑ t : Fin T, (hStar I - hProfit I (execHist I π (tapeSeq I π isAux tape T le_rfl) T le_rfl t).score))
      ≤ ∑ tape : TapeSpace P T,
          (tapeProb I tape * B_good +
            (if goodEvent I tape then 0 else tapeProb I tape) * ((T : ℝ) * (2 * P.B_u + P.B_S))) :=
        Finset.sum_le_sum (fun tape _ => hpoint tape)
    _ = (∑ tape : TapeSpace P T, tapeProb I tape) * B_good +
        (∑ tape : TapeSpace P T, if goodEvent I tape then 0 else tapeProb I tape) *
          ((T : ℝ) * (2 * P.B_u + P.B_S)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ 1 * B_good + (1 / (T : ℝ)) * ((T : ℝ) * (2 * P.B_u + P.B_S)) := by
        rw [sum_tapeProb_eq_one I]
        refine add_le_add le_rfl ?_
        exact mul_le_mul_of_nonneg_right (badEvent_prob_le hT I)
          (mul_nonneg (le_of_lt hT_pos) (by linarith only [hBu_nn, hBS_pos]))
    _ = B_good + (2 * P.B_u + P.B_S) := by
        rw [one_mul]
        have hcancel : (1 / (T : ℝ)) * ((T : ℝ) * (2 * P.B_u + P.B_S)) = 2 * P.B_u + P.B_S := by
          field_simp [ne_of_gt hT_pos]
        rw [hcancel]
    _ = _ := by dsimp only [B_good]; ring

-- Elementary polylog-vs-sqrt bound: (log x)^p <= (2p)^p * sqrt x for all x >= 1.
lemma log_pow_le_const_mul_sqrt (p : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ p ≤ ((2 * (p : ℝ)) ^ p) * Real.sqrt x := by
  cases p with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, mul_zero, one_mul]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  | succ k =>
      set p' : ℕ := k + 1
      have hp_pos : (0 : ℝ) < (p' : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      have hu_nn : 0 ≤ Real.log x / (2 * (p' : ℝ)) := by positivity
      have hexp : Real.log x / (2 * (p' : ℝ)) ≤ Real.exp (Real.log x / (2 * (p' : ℝ))) := by
        linarith [Real.add_one_le_exp (Real.log x / (2 * (p' : ℝ)))]
      have hpow : (Real.log x / (2 * (p' : ℝ))) ^ p' ≤
          (Real.exp (Real.log x / (2 * (p' : ℝ)))) ^ p' :=
        pow_le_pow_left₀ hu_nn hexp p'
      have hrhs : (Real.exp (Real.log x / (2 * (p' : ℝ)))) ^ p' = Real.sqrt x := by
        rw [← Real.exp_nat_mul]
        have harg : (p' : ℝ) * (Real.log x / (2 * (p' : ℝ))) = Real.log x / 2 := by
          field_simp [ne_of_gt hp_pos]
        rw [harg]
        have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
        have hsq : Real.exp (Real.log x / 2) ^ 2 = x := by
          rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log x / 2) = Real.log x by norm_num; ring,
            Real.exp_log hx_pos]
        calc Real.exp (Real.log x / 2)
            = Real.sqrt (Real.exp (Real.log x / 2) ^ 2) := (Real.sqrt_sq (le_of_lt (Real.exp_pos _))).symm
          _ = Real.sqrt x := by rw [hsq]
      rw [hrhs, div_pow, div_le_iff₀ (by positivity)] at hpow
      linarith

-- Helper lemma: uniform linear/polylog bounds on NParam, MbsParam, MoutParam, QEpoch in log(2 T).
lemma param_bounds_polylog (P : Params) (hγBS : P.γ < P.B_S) :
    ∃ (c_N2 c_Q : ℝ), 0 < c_N2 ∧ 0 ≤ c_Q ∧
      ∀ (T : ℕ), 1 ≤ T →
        2 * (NParam P T : ℝ) + 1 ≤ c_N2 * Real.log (2 * (T : ℝ)) ∧
        (QEpoch P T : ℝ) ≤ c_Q * (Real.log (2 * (T : ℝ))) ^ (P.Dmax + 2) := by
  have hD2 : (2 : ℝ) ≤ (P.Dmax : ℝ) := by exact_mod_cast P.Dmax_ge_two
  have hBS_pos := P.hBS
  have hγ_pos := P.hγ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c_N0 : ℝ := 10 * (P.Dmax : ℝ) * Real.log (20 * (P.Dmax : ℝ)) + 2 +
    5 * |Real.log (32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * P.B_S ^ 2 / P.γ ^ 2)|
  have hc_N0_nn : 0 ≤ c_N0 := by
    have h1 : 0 ≤ Real.log (20 * (P.Dmax : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  let c_N : ℝ := c_N0 / Real.log 2 + 10
  let c_N2 : ℝ := 2 * c_N + 1 / Real.log 2
  have hc_N2_pos : 0 < c_N2 := by
    have : 0 < c_N := by positivity
    positivity
  let c_bs : ℝ := (|Real.log (16 * P.B_S ^ 2 / P.γ ^ 2)| / Real.log 2 + 2) / Real.log 2 +
    1 / Real.log 2 + (P.Dmax : ℝ) * c_N2 / Real.log 2
  have hc_bs_pos : 0 < c_bs := by positivity
  let c_out : ℝ := (|Real.log P.B_S| / Real.log 2 + 2) / Real.log 2 + 1 / Real.log 2
  have hc_out_pos : 0 < c_out := by positivity
  let c_Q : ℝ := 2 * c_out * (1 / Real.log 2 + c_bs) * c_N2 ^ P.Dmax
  have hc_Q_nn : 0 ≤ c_Q := by positivity
  refine ⟨c_N2, c_Q, hc_N2_pos, hc_Q_nn, ?_⟩
  intro T hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  set L : ℝ := Real.log (2 * (T : ℝ))
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2_pos hL_ge
  have hlogT_le_L : Real.log (T : ℝ) ≤ L := Real.log_le_log hT_pos (by linarith)
  have hL_ge_1_mul : ∀ a : ℝ, 0 ≤ a → a ≤ (a / Real.log 2) * L := by
    intro a ha
    have h1 : a = (a / Real.log 2) * Real.log 2 := by field_simp [ne_of_gt hlog2_pos]
    calc a = (a / Real.log 2) * Real.log 2 := h1
      _ ≤ (a / Real.log 2) * L := mul_le_mul_of_nonneg_left hL_ge (by positivity)
  have hN_le : (NParam P T : ℝ) ≤ c_N * L := by
    unfold NParam
    set A := 32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * P.B_S ^ 2 / P.γ ^ 2
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have harg_eq : 32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * P.B_S ^ 2 * (T : ℝ) ^ 2 / P.γ ^ 2 =
        A * (T : ℝ) ^ 2 := by dsimp only [A]; ring
    have hlog_AT : Real.log (A * (T : ℝ) ^ 2) ≤ |Real.log A| + 2 * L := by
      rw [Real.log_mul (ne_of_gt hA_pos) (by positivity), Real.log_pow]
      have := le_abs_self (Real.log A)
      norm_num
      linarith
    have harg_nn : 0 ≤ 10 * (P.Dmax : ℝ) * Real.log (20 * (P.Dmax : ℝ)) + 1 +
        5 * Real.log (A * (T : ℝ) ^ 2) := by
      have h1 : 0 ≤ Real.log (20 * (P.Dmax : ℝ)) := Real.log_nonneg (by linarith)
      have h2 : 1 ≤ A * (T : ℝ) ^ 2 := by
        rw [← harg_eq, one_le_div (sq_pos_of_pos hγ_pos)]
        have hsq : P.γ ^ 2 ≤ P.B_S ^ 2 := by nlinarith only [hγ_pos, hBS_pos, hγBS]
        have hDsq : (4 : ℝ) ≤ (P.Dmax : ℝ) ^ 2 := by nlinarith only [hD2]
        have hTsq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT1]
        have h16 : (16 : ℝ) ≤ (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) := by nlinarith only [hD2, hDsq]
        have hDT : (1 : ℝ) ≤ 32 * (P.Dmax : ℝ) ^ 2 * ((P.Dmax : ℝ) + 2) * (T : ℝ) ^ 2 := by
          nlinarith only [h16, hTsq]
        nlinarith only [hsq, hDT, sq_nonneg P.B_S]
      have h3 : 0 ≤ Real.log (A * (T : ℝ) ^ 2) := Real.log_nonneg h2
      nlinarith only [hD2, h1, h3]
    have hceil := le_of_lt (Nat.ceil_lt_add_one harg_nn)
    rw [harg_eq]
    have hbound0 : c_N0 ≤ (c_N0 / Real.log 2) * L := hL_ge_1_mul c_N0 hc_N0_nn
    dsimp only [c_N, c_N0] at *
    linarith
  have h2N1_le : 2 * (NParam P T : ℝ) + 1 ≤ c_N2 * L := by
    have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * L := hL_ge_1_mul 1 (by norm_num)
    dsimp only [c_N2]
    linarith
  have hMbs_le : (MbsParam P T : ℝ) ≤ c_bs * L := by
    unfold MbsParam
    set B := 16 * P.B_S ^ 2 / P.γ ^ 2
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    have harg_eq : 16 * P.B_S ^ 2 * (T : ℝ) / P.γ ^ 2 = B * (T : ℝ) := by dsimp only [B]; ring
    rw [harg_eq]
    have hB1 : 1 ≤ B * (T : ℝ) := by
      rw [← harg_eq, one_le_div (sq_pos_of_pos hγ_pos)]
      have hsq : P.γ ^ 2 ≤ P.B_S ^ 2 := by nlinarith only [hγ_pos, hBS_pos, hγBS]
      nlinarith only [hsq, hT1, sq_nonneg P.B_S]
    have hlogb1_nn : 0 ≤ Real.logb 2 (B * (T : ℝ)) :=
      div_nonneg (Real.log_nonneg hB1) (le_of_lt hlog2_pos)
    have hlogb2_nn : 0 ≤ Real.logb 2 (2 * (NParam P T : ℝ) + 1) :=
      div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (NParam P T)]))
        (le_of_lt hlog2_pos)
    have hceil := le_of_lt (Nat.ceil_lt_add_one (add_nonneg hlogb1_nn
      (mul_nonneg (Nat.cast_nonneg P.Dmax) hlogb2_nn)))
    have h1 : Real.logb 2 (B * (T : ℝ)) ≤ ((|Real.log B| / Real.log 2 + 2) / Real.log 2) * L := by
      unfold Real.logb
      rw [Real.log_mul (ne_of_gt hB_pos) (ne_of_gt hT_pos)]
      have habs := le_abs_self (Real.log B)
      have hnum : Real.log B + Real.log (T : ℝ) ≤ (|Real.log B| / Real.log 2 + 2) * L := by
        have := hL_ge_1_mul |Real.log B| (abs_nonneg _)
        linarith
      calc (Real.log B + Real.log (T : ℝ)) / Real.log 2
          ≤ ((|Real.log B| / Real.log 2 + 2) * L) / Real.log 2 :=
            div_le_div_of_nonneg_right hnum (le_of_lt hlog2_pos)
        _ = ((|Real.log B| / Real.log 2 + 2) / Real.log 2) * L := by ring
    have h2 : Real.logb 2 (2 * (NParam P T : ℝ) + 1) ≤ (c_N2 / Real.log 2) * L := by
      unfold Real.logb
      have hlog_le : Real.log (2 * (NParam P T : ℝ) + 1) ≤ 2 * (NParam P T : ℝ) + 1 :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      calc Real.log (2 * (NParam P T : ℝ) + 1) / Real.log 2
          ≤ (c_N2 * L) / Real.log 2 :=
            div_le_div_of_nonneg_right (le_trans hlog_le h2N1_le) (le_of_lt hlog2_pos)
        _ = (c_N2 / Real.log 2) * L := by ring
    have h2' : (P.Dmax : ℝ) * Real.logb 2 (2 * (NParam P T : ℝ) + 1) ≤
        ((P.Dmax : ℝ) * c_N2 / Real.log 2) * L := by
      calc (P.Dmax : ℝ) * Real.logb 2 (2 * (NParam P T : ℝ) + 1)
          ≤ (P.Dmax : ℝ) * ((c_N2 / Real.log 2) * L) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = ((P.Dmax : ℝ) * c_N2 / Real.log 2) * L := by ring
    have h3 : (1 : ℝ) ≤ (1 / Real.log 2) * L := hL_ge_1_mul 1 (by norm_num)
    dsimp only [c_bs, B] at *
    linarith
  have hMout_le : (MoutParam P T : ℝ) ≤ c_out * L := by
    unfold MoutParam
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le
    · have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * L := hL_ge_1_mul 1 (by norm_num)
      have h2 : (1 / Real.log 2) ≤ c_out := by
        dsimp only [c_out]
        have hnn : 0 ≤ (|Real.log P.B_S| / Real.log 2 + 2) / Real.log 2 := by positivity
        linarith
      calc (1 : ℝ) ≤ (1 / Real.log 2) * L := h1
        _ ≤ c_out * L := mul_le_mul_of_nonneg_right h2 (le_of_lt hL_pos)
    · by_cases hpos_arg : 0 ≤ Real.logb 2 (P.B_S * (T : ℝ))
      · have hceil := le_of_lt (Nat.ceil_lt_add_one hpos_arg)
        have h1 : Real.logb 2 (P.B_S * (T : ℝ)) ≤
            ((|Real.log P.B_S| / Real.log 2 + 2) / Real.log 2) * L := by
          unfold Real.logb
          rw [Real.log_mul (ne_of_gt hBS_pos) (ne_of_gt hT_pos)]
          have habs := le_abs_self (Real.log P.B_S)
          have hnum : Real.log P.B_S + Real.log (T : ℝ) ≤ (|Real.log P.B_S| / Real.log 2 + 2) * L := by
            have := hL_ge_1_mul |Real.log P.B_S| (abs_nonneg _)
            linarith
          calc (Real.log P.B_S + Real.log (T : ℝ)) / Real.log 2
              ≤ ((|Real.log P.B_S| / Real.log 2 + 2) * L) / Real.log 2 :=
                div_le_div_of_nonneg_right hnum (le_of_lt hlog2_pos)
            _ = ((|Real.log P.B_S| / Real.log 2 + 2) / Real.log 2) * L := by ring
        have h3 : (1 : ℝ) ≤ (1 / Real.log 2) * L := hL_ge_1_mul 1 (by norm_num)
        dsimp only [c_out]
        linarith
      · push_neg at hpos_arg
        have h0 : Nat.ceil (Real.logb 2 (P.B_S * (T : ℝ))) = 0 :=
          Nat.ceil_eq_zero.mpr (le_of_lt hpos_arg)
        rw [h0, Nat.cast_zero]
        exact mul_nonneg (le_of_lt hc_out_pos) (le_of_lt hL_pos)
  refine ⟨h2N1_le, ?_⟩
  unfold QEpoch
  push_cast
  have h1m : 1 + (MbsParam P T : ℝ) ≤ (1 / Real.log 2 + c_bs) * L := by
    have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * L := hL_ge_1_mul 1 (by norm_num)
    linarith
  have hpow_le : (2 * (NParam P T : ℝ) + 1) ^ P.Dmax ≤ (c_N2 * L) ^ P.Dmax :=
    pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) (NParam P T)]) h2N1_le P.Dmax
  have h1m_nn : 0 ≤ 1 + (MbsParam P T : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (MbsParam P T)]
  have hpow_nn : 0 ≤ (2 * (NParam P T : ℝ) + 1) ^ P.Dmax :=
    pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (NParam P T)]) _
  calc 2 * (MoutParam P T : ℝ) * (1 + (MbsParam P T : ℝ)) * (2 * (NParam P T : ℝ) + 1) ^ P.Dmax
      ≤ 2 * (c_out * L) * ((1 / Real.log 2 + c_bs) * L) * (c_N2 * L) ^ P.Dmax := by
        refine mul_le_mul ?_ hpow_le hpow_nn (mul_nonneg (mul_nonneg (by norm_num)
          (mul_nonneg (le_of_lt hc_out_pos) (le_of_lt hL_pos)))
          (mul_nonneg (add_nonneg (div_nonneg (by norm_num) (le_of_lt hlog2_pos)) (le_of_lt hc_bs_pos)) (le_of_lt hL_pos)))
        refine mul_le_mul ?_ h1m h1m_nn (mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hc_out_pos) (le_of_lt hL_pos)))
        exact mul_le_mul_of_nonneg_left hMout_le (by norm_num)
    _ = c_Q * L ^ (P.Dmax + 2) := by
        rw [mul_pow, pow_add, pow_two]; dsimp only [c_Q]; ring

-- Theorem 1 (Uniform asymptotic bound (5.3)): sup_I Reg_I(T) <= C * sqrt(T * log(2T)).
theorem theorem1_uniform (P : Params) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ), 1 ≤ T → ∀ (I : AdmissibleInstance P),
      detRegret I (doublingGaugeUCB P T) ≤ C * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) := by
  by_cases hK2 : 2 ≤ P.K
  · by_cases hγBS : P.γ < P.B_S
    · rcases param_bounds_polylog P hγBS with ⟨c_N2, c_Q, hc_N2_pos, hc_Q_nn, hparam⟩
      have hBS_pos := P.hBS
      have hγ_pos := P.hγ
      have hBu_nn := P.hBu
      have hK1 : (1 : ℝ) ≤ (P.K : ℝ) := Nat.one_le_cast.mpr P.hK
      have hO1 : (1 : ℝ) ≤ (P.C_O : ℝ) := Nat.one_le_cast.mpr P.hO
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      let c_logA : ℝ := |Real.log ((P.K : ℝ) * (P.C_O : ℝ))| / Real.log 2 + 2
      have hc_logA_pos : 0 < c_logA := by
        have : 0 ≤ |Real.log ((P.K : ℝ) * (P.C_O : ℝ))| / Real.log 2 :=
          div_nonneg (abs_nonneg _) (le_of_lt hlog2_pos)
        linarith
      let c_poly : ℝ := (P.K : ℝ) * (1 / Real.log 2 + 1 / Real.log 2) *
        ((2 * P.B_u + P.B_S) * c_Q +
          c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * (c_logA / Real.log 2) / P.γ ^ 2))
      have hc_poly_nn : 0 ≤ c_poly := by
        have h1 : 0 ≤ (P.K : ℝ) * (1 / Real.log 2 + 1 / Real.log 2) :=
          mul_nonneg (Nat.cast_nonneg _) (by positivity)
        have h2 : 0 ≤ (2 * P.B_u + P.B_S) * c_Q := mul_nonneg (by linarith) hc_Q_nn
        have h3 : 0 ≤ c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * (c_logA / Real.log 2) / P.γ ^ 2) :=
          mul_nonneg (pow_nonneg (le_of_lt hc_N2_pos) _)
            (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hBS_pos) 3))
              (Nat.cast_nonneg _)) (div_nonneg (le_of_lt hc_logA_pos) (le_of_lt hlog2_pos))) (sq_nonneg _))
        exact mul_nonneg h1 (add_nonneg h2 h3)
      let p_exp : ℕ := P.Dmax + 3
      let c_stat : ℝ := 4 * (2 * P.B_u + P.B_S) *
        Real.sqrt (2 * (P.K : ℝ) * ((P.C_O : ℝ) + |Real.log (P.K : ℝ)| / Real.log 2 + 2))
      let c_const : ℝ := ((P.K : ℝ) + 1) * (2 * P.B_u + P.B_S) + 3 * P.B_S + 1
      let C : ℝ := c_stat +
        c_poly * ((2 * (p_exp : ℝ)) ^ p_exp) * (Real.sqrt 2 / Real.sqrt (Real.log 2)) +
        c_const / Real.sqrt (Real.log 2)
      have hC_nn : 0 ≤ C := by
        have h1 : 0 ≤ c_stat := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
        have h2 : 0 ≤ c_poly * ((2 * (p_exp : ℝ)) ^ p_exp) * (Real.sqrt 2 / Real.sqrt (Real.log 2)) :=
          mul_nonneg (mul_nonneg hc_poly_nn (pow_nonneg (by positivity) _))
            (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have h3 : 0 ≤ c_const / Real.sqrt (Real.log 2) :=
          div_nonneg (by
            have : 0 ≤ ((P.K : ℝ) + 1) * (2 * P.B_u + P.B_S) := mul_nonneg (by linarith) (by linarith)
            linarith) (Real.sqrt_nonneg _)
        linarith
      refine ⟨C, hC_nn, ?_⟩
      intro T hT I
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
      set L : ℝ := Real.log (2 * (T : ℝ))
      have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
      have hL_pos : 0 < L := lt_of_lt_of_le hlog2_pos hL_ge
      have hlogT_le_L : Real.log (T : ℝ) ≤ L := Real.log_le_log hT_pos (by linarith)
      have hL_ge_1_mul : ∀ a : ℝ, 0 ≤ a → a ≤ (a / Real.log 2) * L := by
        intro a ha
        have h1 : a = (a / Real.log 2) * Real.log 2 := by field_simp [ne_of_gt hlog2_pos]
        calc a = (a / Real.log 2) * Real.log 2 := h1
          _ ≤ (a / Real.log 2) * L := mul_le_mul_of_nonneg_left hL_ge (div_nonneg ha (le_of_lt hlog2_pos))
      rcases hparam T hT with ⟨h2N1_le, hQ_le⟩
      have hnatlog_le : (Nat.log 2 T : ℝ) + 1 ≤ (1 / Real.log 2 + 1 / Real.log 2) * L := by
        have h2pow : ((2 ^ Nat.log 2 T : ℕ) : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog_nat : (Nat.log 2 T : ℝ) * Real.log 2 ≤ Real.log (T : ℝ) := by
          rw [← Real.log_pow]
          have h1 : (2 : ℝ) ^ Nat.log 2 T ≤ (T : ℝ) := by simpa using h2pow
          exact Real.log_le_log (by positivity) h1
        have hnat1 : (Nat.log 2 T : ℝ) ≤ (1 / Real.log 2) * L := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2_pos]
          linarith
        have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * L := hL_ge_1_mul 1 (by norm_num)
        linarith
      have hlogA_le : Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) ≤ c_logA * L := by
        have heq : 2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2 = ((P.K : ℝ) * (P.C_O : ℝ)) * (2 * (T : ℝ) ^ 2) := by ring
        rw [heq, Real.log_mul (by positivity) (by positivity)]
        have h2T2 : Real.log (2 * (T : ℝ) ^ 2) ≤ 2 * L := by
          have hle : 2 * (T : ℝ) ^ 2 ≤ (2 * (T : ℝ)) ^ 2 := by nlinarith only [hT1]
          calc Real.log (2 * (T : ℝ) ^ 2)
              ≤ Real.log ((2 * (T : ℝ)) ^ 2) := Real.log_le_log (by positivity) hle
            _ = 2 * L := by rw [Real.log_pow]; norm_num; rfl
        have h1 := hL_ge_1_mul |Real.log ((P.K : ℝ) * (P.C_O : ℝ))| (abs_nonneg _)
        have habs := le_abs_self (Real.log ((P.K : ℝ) * (P.C_O : ℝ)))
        dsimp only [c_logA]
        linarith only [h2T2, h1, habs]
      have hlog_KOT_nn : 0 ≤ Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) := by
        apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ (P.K : ℝ) * (P.C_O : ℝ) := by nlinarith only [hK1, hO1]
        have h2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT1]
        nlinarith only [h1, h2]
      have hpoly_le :
          (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) *
            ((2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
              (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
                (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2)) ≤
          c_poly * L ^ p_exp := by
        have h2N1_nn : 0 ≤ 2 * (NParam P T : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (NParam P T)]
        have hpow_le : (2 * (NParam P T : ℝ) + 1) ^ P.Dmax ≤ (c_N2 * L) ^ P.Dmax :=
          pow_le_pow_left₀ h2N1_nn h2N1_le P.Dmax
        have hcoeff_nn : 0 ≤ 7 * P.B_S ^ 3 * (P.C_O : ℝ) :=
          mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hBS_pos) 3)) (Nat.cast_nonneg _)
        have hterm2 : (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
            (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2) ≤
            (c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * (c_logA / Real.log 2) / P.γ ^ 2)) * L ^ (P.Dmax + 2) := by
          have hL1 : L ^ (P.Dmax + 1) ≤ (1 / Real.log 2) * L ^ (P.Dmax + 2) := by
            have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * L := hL_ge_1_mul 1 (by norm_num)
            have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hL_pos) (P.Dmax + 1))
            calc L ^ (P.Dmax + 1) = L ^ (P.Dmax + 1) * 1 := by ring
              _ ≤ L ^ (P.Dmax + 1) * ((1 / Real.log 2) * L) := hmul
              _ = (1 / Real.log 2) * L ^ (P.Dmax + 2) := by rw [pow_succ]; ring
          have h2a : (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
              (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2) ≤
              (c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * c_logA / P.γ ^ 2)) * L ^ (P.Dmax + 1) := by
            have hmul := mul_le_mul hpow_le
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogA_le hcoeff_nn) (sq_nonneg P.γ))
              (div_nonneg (mul_nonneg hcoeff_nn hlog_KOT_nn) (sq_nonneg P.γ))
              (pow_nonneg (mul_nonneg (le_of_lt hc_N2_pos) (le_of_lt hL_pos)) P.Dmax)
            calc _ ≤ (c_N2 * L) ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * (c_logA * L) / P.γ ^ 2) := hmul
              _ = (c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * c_logA / P.γ ^ 2)) * L ^ (P.Dmax + 1) := by
                  rw [mul_pow, pow_succ]; ring
          have hc2_nn : 0 ≤ c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * c_logA / P.γ ^ 2) :=
            mul_nonneg (pow_nonneg (le_of_lt hc_N2_pos) _)
              (div_nonneg (mul_nonneg hcoeff_nn (le_of_lt hc_logA_pos)) (sq_nonneg _))
          calc _ ≤ (c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * c_logA / P.γ ^ 2)) * L ^ (P.Dmax + 1) := h2a
            _ ≤ (c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * c_logA / P.γ ^ 2)) *
                  ((1 / Real.log 2) * L ^ (P.Dmax + 2)) :=
                mul_le_mul_of_nonneg_left hL1 hc2_nn
            _ = (c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * (c_logA / Real.log 2) / P.γ ^ 2)) *
                  L ^ (P.Dmax + 2) := by ring
        have hterm1 : (2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) ≤
            ((2 * P.B_u + P.B_S) * c_Q) * L ^ (P.Dmax + 2) := by
          calc _ ≤ (2 * P.B_u + P.B_S) * (c_Q * L ^ (P.Dmax + 2)) :=
                mul_le_mul_of_nonneg_left hQ_le (by linarith only [hBu_nn, hBS_pos])
            _ = _ := by ring
        have hbracket : (2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
            (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
              (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2) ≤
            ((2 * P.B_u + P.B_S) * c_Q +
              c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * (c_logA / Real.log 2) / P.γ ^ 2)) *
              L ^ (P.Dmax + 2) := by
          linarith only [hterm1, hterm2]
        have hbr_nn : 0 ≤ (2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
            (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
              (7 * P.B_S ^ 3 * (P.C_O : ℝ) * Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2) :=
          add_nonneg (mul_nonneg (by linarith only [hBu_nn, hBS_pos]) (Nat.cast_nonneg _))
            (mul_nonneg (pow_nonneg h2N1_nn _) (div_nonneg (mul_nonneg hcoeff_nn hlog_KOT_nn) (sq_nonneg _)))
        have hleft_nn : 0 ≤ (P.K : ℝ) * ((1 / Real.log 2 + 1 / Real.log 2) * L) :=
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (le_of_lt hL_pos))
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hnatlog_le (Nat.cast_nonneg _)) hbracket hbr_nn hleft_nn
        calc _ ≤ ((P.K : ℝ) * ((1 / Real.log 2 + 1 / Real.log 2) * L)) *
              (((2 * P.B_u + P.B_S) * c_Q +
                c_N2 ^ P.Dmax * (7 * P.B_S ^ 3 * (P.C_O : ℝ) * (c_logA / Real.log 2) / P.γ ^ 2)) *
                L ^ (P.Dmax + 2)) := hmul
          _ = c_poly * L ^ p_exp := by
              dsimp only [c_poly, p_exp]
              rw [show P.Dmax + 3 = (P.Dmax + 2) + 1 by omega, pow_succ]
              ring
      -- Convert L^p_exp, stat term, and constant term into multiples of sqrt(T * L).
      have hsqrt_rel : Real.sqrt (2 * (T : ℝ)) ≤
          (Real.sqrt 2 / Real.sqrt (Real.log 2)) * Real.sqrt ((T : ℝ) * L) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (le_of_lt hT_pos)]
        have hsqrt_le : Real.sqrt (Real.log 2) ≤ Real.sqrt L := Real.sqrt_le_sqrt hL_ge
        have hsqrt_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
        calc Real.sqrt 2 * Real.sqrt (T : ℝ)
            = (Real.sqrt 2 / Real.sqrt (Real.log 2)) * (Real.sqrt (T : ℝ) * Real.sqrt (Real.log 2)) := by
              field_simp [ne_of_gt hsqrt_pos]
          _ ≤ (Real.sqrt 2 / Real.sqrt (Real.log 2)) * (Real.sqrt (T : ℝ) * Real.sqrt L) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
                (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hpoly_sqrt : c_poly * L ^ p_exp ≤
          (c_poly * ((2 * (p_exp : ℝ)) ^ p_exp) * (Real.sqrt 2 / Real.sqrt (Real.log 2))) *
            Real.sqrt ((T : ℝ) * L) := by
        have hlp := log_pow_le_const_mul_sqrt p_exp (x := 2 * (T : ℝ)) (by linarith only [hT1])
        calc c_poly * L ^ p_exp
            ≤ c_poly * (((2 * (p_exp : ℝ)) ^ p_exp) * Real.sqrt (2 * (T : ℝ))) :=
              mul_le_mul_of_nonneg_left hlp hc_poly_nn
          _ ≤ c_poly * (((2 * (p_exp : ℝ)) ^ p_exp) *
                ((Real.sqrt 2 / Real.sqrt (Real.log 2)) * Real.sqrt ((T : ℝ) * L))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_rel (pow_nonneg (by positivity) _)) hc_poly_nn
          _ = _ := by ring
      have hstat_le :
          4 * (2 * P.B_u + P.B_S) *
            Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) *
              ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) ≤
          c_stat * Real.sqrt ((T : ℝ) * L) := by
        have hlogKT : Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2) ≤ (|Real.log (P.K : ℝ)| / Real.log 2 + 2) * L := by
          have heq : 2 * (P.K : ℝ) * (T : ℝ) ^ 2 = (P.K : ℝ) * (2 * (T : ℝ) ^ 2) := by ring
          rw [heq, Real.log_mul (by positivity) (by positivity)]
          have h2T2 : Real.log (2 * (T : ℝ) ^ 2) ≤ 2 * L := by
            have hle : 2 * (T : ℝ) ^ 2 ≤ (2 * (T : ℝ)) ^ 2 := by nlinarith only [hT1]
            calc Real.log (2 * (T : ℝ) ^ 2)
                ≤ Real.log ((2 * (T : ℝ)) ^ 2) := Real.log_le_log (by positivity) hle
              _ = 2 * L := by rw [Real.log_pow]; norm_num; rfl
          have h1 := hL_ge_1_mul |Real.log (P.K : ℝ)| (abs_nonneg _)
          have habs := le_abs_self (Real.log (P.K : ℝ))
          linarith only [h2T2, h1, habs]
        have hinner : (P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2) ≤
            ((P.C_O : ℝ) + |Real.log (P.K : ℝ)| / Real.log 2 + 2) * L := by
          have hO_mul : (P.C_O : ℝ) * Real.log 2 ≤ (P.C_O : ℝ) * L :=
            mul_le_mul_of_nonneg_left hL_ge (Nat.cast_nonneg _)
          linarith only [hO_mul, hlogKT]
        have hrad : 2 * (P.K : ℝ) * (T : ℝ) *
            ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2)) ≤
            (2 * (P.K : ℝ) * ((P.C_O : ℝ) + |Real.log (P.K : ℝ)| / Real.log 2 + 2)) * ((T : ℝ) * L) := by
          calc 2 * (P.K : ℝ) * (T : ℝ) *
                ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))
              ≤ 2 * (P.K : ℝ) * (T : ℝ) * (((P.C_O : ℝ) + |Real.log (P.K : ℝ)| / Real.log 2 + 2) * L) :=
                mul_le_mul_of_nonneg_left hinner (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_of_lt hT_pos))
            _ = _ := by ring
        calc 4 * (2 * P.B_u + P.B_S) *
              Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) *
                ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2)))
            ≤ 4 * (2 * P.B_u + P.B_S) *
                Real.sqrt ((2 * (P.K : ℝ) * ((P.C_O : ℝ) + |Real.log (P.K : ℝ)| / Real.log 2 + 2)) * ((T : ℝ) * L)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by linarith only [hBu_nn, hBS_pos])
          _ = c_stat * Real.sqrt ((T : ℝ) * L) := by
              rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
                (add_nonneg (add_nonneg (Nat.cast_nonneg _) (div_nonneg (abs_nonneg _) (le_of_lt hlog2_pos))) (by norm_num)))]
              dsimp only [c_stat]; ring
      have hconst_le : c_const ≤ (c_const / Real.sqrt (Real.log 2)) * Real.sqrt ((T : ℝ) * L) := by
        have hsqrt_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
        have hTL_ge : Real.log 2 ≤ (T : ℝ) * L := by
          calc Real.log 2 = 1 * Real.log 2 := by ring
            _ ≤ (T : ℝ) * L := mul_le_mul hT1 hL_ge (le_of_lt hlog2_pos) (by positivity)
        have h1 : Real.sqrt (Real.log 2) ≤ Real.sqrt ((T : ℝ) * L) := Real.sqrt_le_sqrt hTL_ge
        calc c_const = (c_const / Real.sqrt (Real.log 2)) * Real.sqrt (Real.log 2) := by
              field_simp [ne_of_gt hsqrt_pos]
          _ ≤ (c_const / Real.sqrt (Real.log 2)) * Real.sqrt ((T : ℝ) * L) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (by
                have h1' : 0 ≤ ((P.K : ℝ) + 1) * (2 * P.B_u + P.B_S) :=
                  mul_nonneg (by linarith only [hK1]) (by linarith only [hBu_nn, hBS_pos])
                dsimp only [c_const]; linarith only [h1', hBS_pos]) (Real.sqrt_nonneg _))
      have hexp := theorem1_explicit hK2 hT I
      calc detRegret I (doublingGaugeUCB P T)
          ≤ c_stat * Real.sqrt ((T : ℝ) * L) +
            (c_poly * ((2 * (p_exp : ℝ)) ^ p_exp) * (Real.sqrt 2 / Real.sqrt (Real.log 2))) *
              Real.sqrt ((T : ℝ) * L) +
            (c_const / Real.sqrt (Real.log 2)) * Real.sqrt ((T : ℝ) * L) := by
              dsimp only [c_const] at hconst_le
              linarith only [hexp, hstat_le, hpoly_le, hpoly_sqrt, hconst_le]
        _ = C * Real.sqrt ((T : ℝ) * L) := by dsimp only [C]; ring
    · -- Uninhabited regime: K >= 2 and B_S <= gamma.
      refine ⟨0, le_rfl, fun T _ I => ?_⟩
      exfalso
      exact hγBS (gamma_lt_BS_of_two_le hK2 I)
  · -- Trivial regime: K = 1.
    have hK1 : P.K = 1 := by have := P.hK; omega
    refine ⟨0, le_rfl, fun T _ I => ?_⟩
    have hdgu : doublingGaugeUCB P T = constZeroPolicy P T := by
      unfold doublingGaugeUCB
      rw [if_neg (fun h => hK2 h.1)]
    rw [hdgu, detRegret_constZero_of_K_eq_one hK1 I T, zero_mul]

end Stage5B_UpperBound

section Stage6_LowerBound
open scoped BigOperators Classical

-- Section 6: Matching Omega(sqrt T) Minimax Lower Bound (Theorem 2).

-- Part 1: Information-theoretic primitives (Bernoulli chi-squared, binary Pinsker, log-sum, finite Pinsker).

lemma bernoulli_kl_le_chi2 {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤
      (p - q) ^ 2 / (q * (1 - q)) := by
  have h1 : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  have h2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  have hm1 : p * Real.log (p / q) ≤ p * (p / q - 1) := mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)
  have hm2 : (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ (1 - p) * ((1 - p) / (1 - q) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have halg : p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) = (p - q) ^ 2 / (q * (1 - q)) := by
    have hqne : q ≠ 0 := ne_of_gt hq0
    have h1qne : 1 - q ≠ 0 := ne_of_gt (by linarith)
    field_simp [hqne, h1qne]
    ring
  linarith

lemma binary_pinsker {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  let φ : ℝ → ℝ := fun x =>
    p * Real.log (p / x) + (1 - p) * Real.log ((1 - p) / (1 - x)) - 2 * (p - x) ^ 2
  let φ' : ℝ → ℝ := fun x => (x - p) * (1 / (x * (1 - x)) - 4)
  have hderiv : ∀ x : ℝ, 0 < x → x < 1 → HasDerivAt φ (φ' x) x := by
    intro x hx0 hx1
    have hxne : x ≠ 0 := ne_of_gt hx0
    have h1xne : 1 - x ≠ 0 := ne_of_gt (by linarith)
    have hlog1 : HasDerivAt (fun y => p * (Real.log p - Real.log y)) (-p / x) x := by
      have h1 := ((hasDerivAt_const x (Real.log p)).sub (Real.hasDerivAt_log hxne)).const_mul p
      convert h1 using 1
      ring
    have hlog2 : HasDerivAt (fun y => (1 - p) * (Real.log (1 - p) - Real.log (1 - y)))
        ((1 - p) / (1 - x)) x := by
      have hsub : HasDerivAt (fun y => 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hlg : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x := by
        simpa [div_eq_mul_inv] using hsub.log h1xne
      have h2 := ((hasDerivAt_const x (Real.log (1 - p))).sub hlg).const_mul (1 - p)
      convert h2 using 1
      ring
    have hquad : HasDerivAt (fun y => 2 * (p - y) ^ 2) (-4 * (p - x)) x := by
      have hsub : HasDerivAt (fun y => p - y) (-1) x := by
        simpa using (hasDerivAt_const x p).sub (hasDerivAt_id x)
      have hsq : HasDerivAt (fun y => (p - y) ^ 2) (2 * (p - x) ^ 1 * (-1)) x :=
        hsub.pow 2
      have h2 := hsq.const_mul 2
      convert h2 using 1
      ring
    have htot := (hlog1.add hlog2).sub hquad
    have hval : -p / x + (1 - p) / (1 - x) - -4 * (p - x) = φ' x := by
      dsimp only [φ']
      field_simp [hxne, h1xne]
      ring
    rw [hval] at htot
    refine htot.congr_of_eventuallyEq ?_
    have hopen : IsOpen (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨hx0, hx1⟩] with y hy
    dsimp only [φ]
    rw [Real.log_div (ne_of_gt hp0) (ne_of_gt hy.1),
      Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith [hy.2]))]
    rfl
  have hfactor_nn : ∀ x : ℝ, 0 < x → x < 1 → 0 ≤ 1 / (x * (1 - x)) - 4 := by
    intro x hx0 hx1
    have hprod_pos : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
    have hprod_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [sub_nonneg, le_div_iff₀ hprod_pos]
    linarith
  have hφp : φ p = 0 := by
    dsimp only [φ]
    rw [div_self (ne_of_gt hp0), div_self (ne_of_gt (by linarith)), Real.log_one]
    ring
  have hge0 : 0 ≤ φ q := by
    by_cases hqp : q ≤ p
    · -- On [q, p], φ' <= 0, so φ p <= φ q.
      have hle := le_of_hasDerivAt_nonpos hqp
        (fun x hx => hderiv x (lt_of_lt_of_le hq0 hx.1) (lt_of_le_of_lt hx.2 hp1))
        (fun x hx => by
          dsimp only [φ']
          have h1 := hfactor_nn x (lt_of_lt_of_le hq0 hx.1) (lt_of_le_of_lt (le_of_lt hx.2) hp1)
          have h2 : x - p ≤ 0 := by linarith [hx.2]
          exact mul_nonpos_of_nonpos_of_nonneg h2 h1)
      linarith
    · -- On [p, q], (-φ)' = -φ' <= 0, so -φ q <= -φ p.
      have hpq : p ≤ q := le_of_not_ge hqp
      have hle := le_of_hasDerivAt_nonpos (f := fun x => -φ x) (f' := fun x => -φ' x) hpq
        (fun x hx => (hderiv x (lt_of_lt_of_le hp0 hx.1) (lt_of_le_of_lt hx.2 hq1)).neg)
        (fun x hx => by
          dsimp only [φ']
          have h1 := hfactor_nn x (lt_of_lt_of_le hp0 hx.1) (lt_of_le_of_lt (le_of_lt hx.2) hq1)
          have h2 : 0 ≤ x - p := by linarith [hx.1]
          linarith [mul_nonneg h2 h1])
      linarith
  dsimp only [φ] at hge0
  linarith

lemma finite_log_sum {α : Type*} (S : Finset α) (P Q : α → ℝ) (hSne : S.Nonempty)
    (hP : ∀ a ∈ S, 0 < P a) (hQ : ∀ a ∈ S, 0 < Q a) :
    (∑ a ∈ S, P a) * Real.log ((∑ a ∈ S, P a) / (∑ a ∈ S, Q a)) ≤
      ∑ a ∈ S, P a * Real.log (P a / Q a) := by
  set PS := ∑ a ∈ S, P a
  set QS := ∑ a ∈ S, Q a
  have hPS_pos : 0 < PS := Finset.sum_pos hP hSne
  have hQS_pos : 0 < QS := Finset.sum_pos hQ hSne
  have hbound : ∑ a ∈ S, P a * Real.log ((Q a / P a) * (PS / QS)) ≤ 0 := by
    calc ∑ a ∈ S, P a * Real.log ((Q a / P a) * (PS / QS))
        ≤ ∑ a ∈ S, P a * ((Q a / P a) * (PS / QS) - 1) := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          have hPa := hP a ha
          have hQa := hQ a ha
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (mul_pos (div_pos hQa hPa) (div_pos hPS_pos hQS_pos)))
            (le_of_lt hPa)
      _ = ∑ a ∈ S, (Q a * (PS / QS) - P a) := by
          refine Finset.sum_congr rfl (fun a ha => ?_)
          have hPa : P a ≠ 0 := ne_of_gt (hP a ha)
          field_simp [hPa]
      _ = QS * (PS / QS) - PS := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by
          rw [mul_div_cancel₀ _ (ne_of_gt hQS_pos), sub_self]
  have hsplit : ∑ a ∈ S, P a * Real.log ((Q a / P a) * (PS / QS)) =
      PS * Real.log (PS / QS) - ∑ a ∈ S, P a * Real.log (P a / Q a) := by
    have hterm : ∀ a ∈ S,
        P a * Real.log ((Q a / P a) * (PS / QS)) =
        P a * Real.log (PS / QS) - P a * Real.log (P a / Q a) := by
      intro a ha
      have hPa := hP a ha
      have hQa := hQ a ha
      rw [Real.log_mul (ne_of_gt (div_pos hQa hPa)) (ne_of_gt (div_pos hPS_pos hQS_pos)),
        Real.log_div (ne_of_gt hQa) (ne_of_gt hPa), Real.log_div (ne_of_gt hPa) (ne_of_gt hQa)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

lemma finite_kl_nonneg {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP : ∀ a, 0 < P a) (hQ : ∀ a, 0 < Q a)
    (hsumP : ∑ a : α, P a = 1) (hsumQ : ∑ a : α, Q a = 1) :
    0 ≤ ∑ a : α, P a * Real.log (P a / Q a) := by
  have hle : ∑ a : α, P a * Real.log (Q a / P a) ≤ 0 := by
    calc ∑ a : α, P a * Real.log (Q a / P a)
        ≤ ∑ a : α, P a * (Q a / P a - 1) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (hQ a) (hP a))) (le_of_lt (hP a)))
      _ = ∑ a : α, (Q a - P a) :=
          Finset.sum_congr rfl (fun a _ => by field_simp [ne_of_gt (hP a)])
      _ = 0 := by rw [Finset.sum_sub_distrib, hsumQ, hsumP, sub_self]
  have hneg : ∑ a : α, P a * Real.log (Q a / P a) = - ∑ a : α, P a * Real.log (P a / Q a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.log_div (ne_of_gt (hQ a)) (ne_of_gt (hP a)),
      Real.log_div (ne_of_gt (hP a)) (ne_of_gt (hQ a))]
    ring
  linarith

lemma finite_pinsker {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hP : ∀ a, 0 < P a) (hQ : ∀ a, 0 < Q a)
    (hsumP : ∑ a : α, P a = 1) (hsumQ : ∑ a : α, Q a = 1) :
    ((1 / 2 : ℝ) * ∑ a : α, |P a - Q a|) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ a : α, P a * Real.log (P a / Q a) := by
  set A : Finset α := Finset.univ.filter (fun a => Q a ≤ P a)
  set B : Finset α := Finset.univ.filter (fun a => ¬ Q a ≤ P a)
  have hsch := scheffe_l1_eq Finset.univ P Q (hsumP.trans hsumQ.symm)
  set p := ∑ a ∈ A, P a
  set q := ∑ a ∈ A, Q a
  have htv : (1 / 2 : ℝ) * ∑ a : α, |P a - Q a| = p - q := by
    rw [hsch, Finset.sum_sub_distrib]
    ring
  rw [htv]
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · have hp_pos : 0 < p := Finset.sum_pos (fun a _ => hP a) hAne
      have hq_pos : 0 < q := Finset.sum_pos (fun a _ => hQ a) hAne
      have hPB : ∑ a ∈ B, P a = 1 - p := by
        have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (fun a => Q a ≤ P a) P
        linarith
      have hQB : ∑ a ∈ B, Q a = 1 - q := by
        have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (fun a => Q a ≤ P a) Q
        linarith
      have hp1 : p < 1 := by
        have hposB : 0 < ∑ a ∈ B, P a := Finset.sum_pos (fun a _ => hP a) hBne
        linarith
      have hq1 : q < 1 := by
        have hposB : 0 < ∑ a ∈ B, Q a := Finset.sum_pos (fun a _ => hQ a) hBne
        linarith
      have hsplit : ∑ a : α, P a * Real.log (P a / Q a) =
          (∑ a ∈ A, P a * Real.log (P a / Q a)) + ∑ a ∈ B, P a * Real.log (P a / Q a) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => Q a ≤ P a)
          (fun a => P a * Real.log (P a / Q a))).symm
      have hlsA := finite_log_sum A P Q hAne (fun a _ => hP a) (fun a _ => hQ a)
      have hlsB := finite_log_sum B P Q hBne (fun a _ => hP a) (fun a _ => hQ a)
      rw [hPB, hQB] at hlsB
      have hbp := binary_pinsker hp_pos hp1 hq_pos hq1
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      have hAuniv : A = Finset.univ := by
        ext a
        simp only [Finset.mem_univ, iff_true, A, Finset.mem_filter, true_and]
        by_contra hnot
        have hmem : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnot⟩
        rw [hBne] at hmem
        exact Finset.notMem_empty a hmem
      have hp1 : p = 1 := by dsimp only [p]; rw [hAuniv]; exact hsumP
      have hq1 : q = 1 := by dsimp only [q]; rw [hAuniv]; exact hsumQ
      rw [hp1, hq1, sub_self, sq, mul_zero]
      exact mul_nonneg (by norm_num) (finite_kl_nonneg P Q hP hQ hsumP hsumQ)
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    have hp0 : p = 0 := by dsimp only [p]; rw [hAne, Finset.sum_empty]
    have hq0 : q = 0 := by dsimp only [q]; rw [hAne, Finset.sum_empty]
    rw [hp0, hq0, sub_self, sq, mul_zero]
    exact mul_nonneg (by norm_num) (finite_kl_nonneg P Q hP hQ hsumP hsumQ)

-- Part 2: Concrete Lower-Bound Family (K = 2, C_O = 2, N_Omega = 2, N_A = 2, B_S = 1, B_u = 1, gamma = 1/8).

noncomputable abbrev paramsLB : Params where
  K := 2
  C_O := 2
  N_Ω := 2
  N_A := 2
  B_S := 1
  B_u := 1
  γ := 1 / 8
  hK := by norm_num
  hO := by norm_num
  hΩ := by norm_num
  hA := by norm_num
  hBS := by norm_num
  hBu := by norm_num
  hγ := by norm_num

noncomputable def e0LB : Simplex 2 := Simplex.pointMass (0 : Fin 2)
noncomputable def e1LB : Simplex 2 := Simplex.pointMass (1 : Fin 2)

lemma dot_e0LB (v : Fin 2 → ℝ) : dot v e0LB = v 0 := by
  unfold dot e0LB Simplex.pointMass
  simp

lemma dot_e1LB (v : Fin 2 → ℝ) : dot v e1LB = v 1 := by
  unfold dot e1LB Simplex.pointMass
  simp

def scoreConstOne : ProperScore 2 1 where
  score := fun _ ω => if ω = 1 then (1 : ℝ) else 0
  nonneg := fun _ ω => by split_ifs <;> norm_num
  le_bound := fun _ ω => by split_ifs <;> norm_num
  proper := fun _ _ => le_rfl

noncomputable def scoreTwoThirds : ProperScore 2 1 where
  score := fun _ ω => if ω = 1 then (2 / 3 : ℝ) else 0
  nonneg := fun _ ω => by split_ifs <;> norm_num
  le_bound := fun _ ω => by split_ifs <;> norm_num
  proper := fun _ _ => le_rfl

noncomputable def pubLB : PublicInput paramsLB where
  u := fun a ω => if a.1 = 1 ∧ ω.1 = 1 then (1 : ℝ) else 0
  u_abs_le := fun a ω => by
    change |if a.1 = 1 ∧ ω.1 = 1 then (1 : ℝ) else 0| ≤ 1
    split_ifs <;> norm_num
  witness := fun e => if e.1 = 0 then ProperScore.zero 2 (le_of_lt paramsLB.hBS) else scoreConstOne

lemma optUtil_pubLB_e0 : optUtil paramsLB.hA pubLB.u e0LB = 0 := by
  unfold optUtil expUtil pubLB
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun a _ => ?_)
    rw [dot_e0LB]
    simp
  · calc (0 : ℝ) = dot (fun ω : Fin 2 => if (0 : Fin 2).1 = 1 ∧ ω.1 = 1 then (1 : ℝ) else 0) e0LB := by
          rw [dot_e0LB]; simp
      _ ≤ _ := Finset.le_sup' (fun a : Fin 2 => dot (fun ω : Fin 2 => if a.1 = 1 ∧ ω.1 = 1 then (1 : ℝ) else 0) e0LB)
          (Finset.mem_univ (0 : Fin 2))

lemma optUtil_pubLB_e1 : optUtil paramsLB.hA pubLB.u e1LB = 1 := by
  unfold optUtil expUtil pubLB
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun a _ => ?_)
    rw [dot_e1LB]
    dsimp only
    split_ifs <;> norm_num
  · calc (1 : ℝ) = dot (fun ω : Fin 2 => if (1 : Fin 2).1 = 1 ∧ ω.1 = 1 then (1 : ℝ) else 0) e1LB := by
          rw [dot_e1LB]; simp
      _ ≤ _ := Finset.le_sup' (fun a : Fin 2 => dot (fun ω : Fin 2 => if a.1 = 1 ∧ ω.1 = 1 then (1 : ℝ) else 0) e1LB)
          (Finset.mem_univ (1 : Fin 2))

noncomputable def deltaLB (T : ℕ) : ℝ := 1 / (10 * Real.sqrt (T : ℝ))

lemma deltaLB_pos {T : ℕ} (hT : 1 ≤ T) : 0 < deltaLB T := by
  unfold deltaLB
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  positivity

lemma deltaLB_le {T : ℕ} (hT : 1 ≤ T) : deltaLB T ≤ 1 / 10 := by
  unfold deltaLB
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hsq : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt hT1
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

noncomputable def pArm (T : ℕ) (plus : Bool) (e : Fin 2) : ℝ :=
  (if e = 0 then (1 / 4 : ℝ) else 3 / 4) + (if plus then deltaLB T else -deltaLB T)

lemma pArm_bounds {T : ℕ} (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) :
    3 / 20 ≤ pArm T plus e ∧ pArm T plus e ≤ 17 / 20 := by
  have hpos := deltaLB_pos hT
  have hle := deltaLB_le hT
  unfold pArm
  fin_cases e <;> cases plus <;> simp <;> constructor <;> linarith

lemma pArm_pos {T : ℕ} (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) : 0 < pArm T plus e := by
  linarith [(pArm_bounds hT plus e).1]

lemma pArm_lt_one {T : ℕ} (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) : pArm T plus e < 1 := by
  linarith [(pArm_bounds hT plus e).2]

noncomputable def distLB (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) : JointDist 2 2 where
  prob := fun o ω => if o = ω then (if ω = 0 then 1 - pArm T plus e else pArm T plus e) else 0
  nonneg := fun o ω => by
    have hb := pArm_bounds hT plus e
    split_ifs <;> linarith
  sum_eq_one := by
    simp [Fin.sum_univ_two]

lemma margO_distLB_0 (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) :
    (distLB T hT plus e).margO 0 = 1 - pArm T plus e := by
  unfold JointDist.margO distLB
  simp

lemma margO_distLB_1 (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) :
    (distLB T hT plus e).margO 1 = pArm T plus e := by
  unfold JointDist.margO distLB
  simp

lemma postMap_distLB_0 (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) :
    (distLB T hT plus e).postMap paramsLB.hΩ 0 = e0LB := by
  have hpos : 0 < (distLB T hT plus e).margO 0 := by
    rw [margO_distLB_0]; linarith [pArm_lt_one hT plus e]
  apply Simplex.ext
  funext ω
  unfold JointDist.postMap
  rw [dif_pos hpos]
  dsimp only
  rw [margO_distLB_0]
  have hne : 1 - pArm T plus e ≠ 0 := ne_of_gt (by linarith [pArm_lt_one hT plus e])
  fin_cases ω
  · simp [distLB, e0LB, Simplex.pointMass, div_self hne]
  · simp [distLB, e0LB, Simplex.pointMass]

lemma postMap_distLB_1 (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) :
    (distLB T hT plus e).postMap paramsLB.hΩ 1 = e1LB := by
  have hpos : 0 < (distLB T hT plus e).margO 1 := by
    rw [margO_distLB_1]; exact pArm_pos hT plus e
  apply Simplex.ext
  funext ω
  unfold JointDist.postMap
  rw [dif_pos hpos]
  dsimp only
  rw [margO_distLB_1]
  have hne : pArm T plus e ≠ 0 := ne_of_gt (pArm_pos hT plus e)
  fin_cases ω
  · simp [distLB, e1LB, Simplex.pointMass]
  · simp [distLB, e1LB, Simplex.pointMass, div_self hne]

lemma expQ_distLB (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (e : Fin 2) (f : Simplex 2 → ℝ) :
    (distLB T hT plus e).expQ paramsLB.hΩ f =
      (1 - pArm T plus e) * f e0LB + pArm T plus e * f e1LB := by
  unfold JointDist.expQ
  rw [Fin.sum_univ_two, margO_distLB_0, margO_distLB_1, postMap_distLB_0, postMap_distLB_1]

noncomputable def costLB : Fin 2 → ℝ := fun e => if e = 0 then 0 else 1 / 3

noncomputable def instLB (T : ℕ) (hT : 1 ≤ T) (plus : Bool) : AdmissibleInstance paramsLB where
  pub := pubLB
  cost := costLB
  dist := distLB T hT plus
  margin := by
    intro e e' hne
    unfold agentUtilOf
    rw [expQ_distLB, expQ_distLB]
    change _ > (1 / 8 : ℝ)
    fin_cases e <;> fin_cases e' <;> dsimp only
    · exact absurd rfl hne
    · have hw0 : pubLB.witness 0 = ProperScore.zero 2 (le_of_lt paramsLB.hBS) := rfl
      change (1 - pArm T plus 0) * (pubLB.witness 0).expected e0LB +
        pArm T plus 0 * (pubLB.witness 0).expected e1LB - costLB 0 -
        ((1 - pArm T plus 1) * (pubLB.witness 0).expected e0LB +
          pArm T plus 1 * (pubLB.witness 0).expected e1LB - costLB 1) > 1 / 8
      rw [hw0, ProperScore.zero_expected, ProperScore.zero_expected]
      simp only [costLB, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      norm_num
    · have hp_diff : pArm T plus 1 - pArm T plus 0 = 1 / 2 := by
        unfold pArm; cases plus <;> simp <;> ring
      have hw1 : pubLB.witness 1 = scoreConstOne := rfl
      have he0 : scoreConstOne.expected e0LB = 0 := by
        unfold ProperScore.expected scoreConstOne; rw [dot_e0LB]; simp
      have he1 : scoreConstOne.expected e1LB = 1 := by
        unfold ProperScore.expected scoreConstOne; rw [dot_e1LB]; simp
      change (1 - pArm T plus 1) * (pubLB.witness 1).expected e0LB +
        pArm T plus 1 * (pubLB.witness 1).expected e1LB - costLB 1 -
        ((1 - pArm T plus 0) * (pubLB.witness 1).expected e0LB +
          pArm T plus 0 * (pubLB.witness 1).expected e1LB - costLB 0) > 1 / 8
      rw [hw1, he0, he1]
      simp only [costLB, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      linarith
    · exact absurd rfl hne

-- Properties (2) and (3): Identical bestEffort map (6.2), exact hStarEffort, hStar, and gap (2/3) * Delta.
lemma instLB_agentUtil_diff (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (S : ProperScore 2 1) :
    agentUtil (instLB T hT plus) 1 S - agentUtil (instLB T hT plus) 0 S =
      (1 / 2 : ℝ) * (S.expected e1LB - S.expected e0LB) - 1 / 3 := by
  unfold agentUtil agentUtilOf instLB
  dsimp only
  rw [expQ_distLB, expQ_distLB]
  have hp_diff : pArm T plus 1 - pArm T plus 0 = 1 / 2 := by
    unfold pArm; cases plus <;> simp <;> ring
  simp only [costLB, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
  have halg : (1 - pArm T plus 1) * S.expected e0LB + pArm T plus 1 * S.expected e1LB - 1 / 3 -
      ((1 - pArm T plus 0) * S.expected e0LB + pArm T plus 0 * S.expected e1LB - 0) =
      (pArm T plus 1 - pArm T plus 0) * (S.expected e1LB - S.expected e0LB) - 1 / 3 := by ring
  rw [halg, hp_diff]

lemma instLB_effortProfit_0 (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (S : ProperScore 2 1) :
    effortProfit (instLB T hT plus) 0 S =
      pArm T plus 0 - ((1 - pArm T plus 0) * S.expected e0LB + pArm T plus 0 * S.expected e1LB) := by
  unfold effortProfit instLB
  dsimp only
  rw [expQ_distLB, optUtil_pubLB_e0, optUtil_pubLB_e1]
  ring

lemma instLB_effortProfit_1 (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (S : ProperScore 2 1) :
    effortProfit (instLB T hT plus) 1 S =
      pArm T plus 1 - ((1 - pArm T plus 1) * S.expected e0LB + pArm T plus 1 * S.expected e1LB) := by
  unfold effortProfit instLB
  dsimp only
  rw [expQ_distLB, optUtil_pubLB_e0, optUtil_pubLB_e1]
  ring

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

noncomputable def bestEffortLB (S : ProperScore 2 1) : Fin 2 :=
  if 2 / 3 ≤ S.expected e1LB - S.expected e0LB then 1 else 0

lemma instLB_bestEffort (T : ℕ) (hT : 1 ≤ T) (plus : Bool) (S : ProperScore 2 1) :
    bestEffort (instLB T hT plus) S = bestEffortLB S := by
  have hdiff := instLB_agentUtil_diff T hT plus S
  unfold bestEffortLB
  by_cases hgt : 2 / 3 < S.expected e1LB - S.expected e0LB
  · rw [if_pos (le_of_lt hgt)]
    have hmem : bestEffort (instLB T hT plus) S ∈ bestEffortSet (instLB T hT plus) S :=
      bestEffort_mem_bestEffortSet (instLB T hT plus) S
    have hmax := (Finset.mem_filter.mp hmem).2
    have hle := Finset.le_sup' (fun e : Fin 2 => agentUtil (instLB T hT plus) e S) (Finset.mem_univ (1 : Fin 2))
    by_contra hne
    have h0 : bestEffort (instLB T hT plus) S = 0 := by
      rcases fin2_eq_zero_or_one (bestEffort (instLB T hT plus) S) with h | h
      · exact h
      · exact absurd h hne
    rw [h0] at hmax
    change agentUtil (instLB T hT plus) 0 S = maxAgentUtil (instLB T hT plus) S at hmax
    unfold maxAgentUtil at hmax
    linarith
  · push_neg at hgt
    by_cases heq : S.expected e1LB - S.expected e0LB = 2 / 3
    · rw [if_pos (le_of_eq heq.symm)]
      have hutil_eq : agentUtil (instLB T hT plus) 1 S = agentUtil (instLB T hT plus) 0 S := by linarith
      have h1_mem : (1 : Fin 2) ∈ bestEffortSet (instLB T hT plus) S := by
        rw [bestEffortSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, le_antisymm
          (Finset.le_sup' (fun e => agentUtil (instLB T hT plus) e S) (Finset.mem_univ _))
          (Finset.sup'_le _ _ (fun e _ => by
            rcases fin2_eq_zero_or_one e with rfl | rfl <;> linarith))⟩
      have hprof_diff : effortProfit (instLB T hT plus) 1 S - effortProfit (instLB T hT plus) 0 S = 1 / 6 := by
        rw [instLB_effortProfit_1, instLB_effortProfit_0]
        have hp_diff : pArm T plus 1 - pArm T plus 0 = 1 / 2 := by
          unfold pArm; cases plus <;> simp <;> ring
        have halg : pArm T plus 1 - ((1 - pArm T plus 1) * S.expected e0LB + pArm T plus 1 * S.expected e1LB) -
            (pArm T plus 0 - ((1 - pArm T plus 0) * S.expected e0LB + pArm T plus 0 * S.expected e1LB)) =
            (pArm T plus 1 - pArm T plus 0) * (1 - (S.expected e1LB - S.expected e0LB)) := by ring
        rw [halg, hp_diff, heq]; norm_num
      have hbest_ge : effortProfit (instLB T hT plus) 1 S ≤
          effortProfit (instLB T hT plus) (bestEffort (instLB T hT plus) S) S := by
        rw [effortProfit_bestEffort]
        exact Finset.le_sup' (fun e => effortProfit (instLB T hT plus) e S) h1_mem
      by_contra hne
      have h0 : bestEffort (instLB T hT plus) S = 0 := by
        rcases fin2_eq_zero_or_one (bestEffort (instLB T hT plus) S) with h | h
        · exact h
        · exact absurd h hne
      rw [h0] at hbest_ge
      linarith
    · have hlt : S.expected e1LB - S.expected e0LB < 2 / 3 := lt_of_le_of_ne hgt heq
      rw [if_neg (not_le.mpr hlt)]
      have hmem : bestEffort (instLB T hT plus) S ∈ bestEffortSet (instLB T hT plus) S :=
        bestEffort_mem_bestEffortSet (instLB T hT plus) S
      have hmax := (Finset.mem_filter.mp hmem).2
      have hle := Finset.le_sup' (fun e : Fin 2 => agentUtil (instLB T hT plus) e S) (Finset.mem_univ (0 : Fin 2))
      by_contra hne
      have h1 : bestEffort (instLB T hT plus) S = 1 := by
        rcases fin2_eq_zero_or_one (bestEffort (instLB T hT plus) S) with h | h
        · exact absurd h hne
        · exact h
      rw [h1] at hmax
      change agentUtil (instLB T hT plus) 1 S = maxAgentUtil (instLB T hT plus) S at hmax
      unfold maxAgentUtil at hmax
      linarith

lemma instLB_hStarEffort_0 (T : ℕ) (hT : 1 ≤ T) (plus : Bool) :
    hStarEffort (instLB T hT plus) 0 = pArm T plus 0 := by
  apply le_antisymm
  · have hmem := optRuleForEffort_mem_icRegion (instLB T hT plus) 0
    have hval : hStarEffort (instLB T hT plus) 0 =
        effortProfit (instLB T hT plus) 0 (optRuleForEffort (instLB T hT plus) 0) := rfl
    rw [hval, instLB_effortProfit_0]
    have h0 := (optRuleForEffort (instLB T hT plus) 0).expected_nonneg e0LB
    have h1 := (optRuleForEffort (instLB T hT plus) 0).expected_nonneg e1LB
    have hp0 := pArm_pos hT plus 0
    have hp1 := pArm_lt_one hT plus 0
    nlinarith
  · have hzero_ic : ProperScore.zero 2 (le_of_lt paramsLB.hBS) ∈ icRegion (instLB T hT plus) 0 := by
      intro e'
      have hdiff := instLB_agentUtil_diff T hT plus (ProperScore.zero 2 (le_of_lt paramsLB.hBS))
      rw [ProperScore.zero_expected, ProperScore.zero_expected] at hdiff
      rcases fin2_eq_zero_or_one e' with rfl | rfl <;> linarith
    have hle := effortProfit_le_hStarEffort (instLB T hT plus) 0 hzero_ic
    rw [instLB_effortProfit_0, ProperScore.zero_expected, ProperScore.zero_expected] at hle
    linarith

lemma instLB_hStarEffort_1 (T : ℕ) (hT : 1 ≤ T) (plus : Bool) :
    hStarEffort (instLB T hT plus) 1 = (1 / 3 : ℝ) * pArm T plus 1 := by
  apply le_antisymm
  · have hmem := optRuleForEffort_mem_icRegion (instLB T hT plus) 1
    have hval : hStarEffort (instLB T hT plus) 1 =
        effortProfit (instLB T hT plus) 1 (optRuleForEffort (instLB T hT plus) 1) := rfl
    set S := optRuleForEffort (instLB T hT plus) 1
    have hic0 : agentUtil (instLB T hT plus) 0 S ≤ agentUtil (instLB T hT plus) 1 S := hmem 0
    have hdiff := instLB_agentUtil_diff T hT plus S
    have hs0 : 0 ≤ S.expected e0LB := S.expected_nonneg e0LB
    have hs1 : 2 / 3 ≤ S.expected e1LB := by linarith
    have hp0 := pArm_pos hT plus 1
    have hp1 := pArm_lt_one hT plus 1
    rw [hval, instLB_effortProfit_1]
    nlinarith
  · have h23_e0 : scoreTwoThirds.expected e0LB = 0 := by
      unfold ProperScore.expected scoreTwoThirds; rw [dot_e0LB]; simp
    have h23_e1 : scoreTwoThirds.expected e1LB = 2 / 3 := by
      unfold ProperScore.expected scoreTwoThirds; rw [dot_e1LB]; simp
    have h23_ic : scoreTwoThirds ∈ icRegion (instLB T hT plus) 1 := by
      intro e'
      have hdiff := instLB_agentUtil_diff T hT plus scoreTwoThirds
      rw [h23_e0, h23_e1] at hdiff
      rcases fin2_eq_zero_or_one e' with rfl | rfl <;> linarith
    have hle := effortProfit_le_hStarEffort (instLB T hT plus) 1 h23_ic
    rw [instLB_effortProfit_1, h23_e0, h23_e1] at hle
    linarith

lemma instLB_gap_true {T : ℕ} (hT : 1 ≤ T) (S : ProperScore 2 1)
    (he : bestEffortLB S = 1) :
    (2 / 3 : ℝ) * deltaLB T ≤ hStar (instLB T hT true) - hProfit (instLB T hT true) S := by
  have hbe : bestEffort (instLB T hT true) S = 1 := by rw [instLB_bestEffort, he]
  have hmem_ic : S ∈ icRegion (instLB T hT true) 1 := by
    have hmem := bestEffort_mem_bestEffortSet (instLB T hT true) S
    rw [hbe, mem_bestEffortSet_iff] at hmem
    exact hmem
  have hprof_le : hProfit (instLB T hT true) S ≤ hStarEffort (instLB T hT true) 1 := by
    rw [← effortProfit_bestEffort, hbe]
    exact effortProfit_le_hStarEffort (instLB T hT true) 1 hmem_ic
  have hstar_ge : hStarEffort (instLB T hT true) 0 ≤ hStar (instLB T hT true) :=
    hStarEffort_le_hStar (instLB T hT true) 0
  rw [instLB_hStarEffort_0] at hstar_ge
  rw [instLB_hStarEffort_1] at hprof_le
  unfold pArm at hstar_ge hprof_le
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hstar_ge hprof_le
  linarith

lemma instLB_gap_false {T : ℕ} (hT : 1 ≤ T) (S : ProperScore 2 1)
    (he : bestEffortLB S = 0) :
    (2 / 3 : ℝ) * deltaLB T ≤ hStar (instLB T hT false) - hProfit (instLB T hT false) S := by
  have hbe : bestEffort (instLB T hT false) S = 0 := by rw [instLB_bestEffort, he]
  have hmem_ic : S ∈ icRegion (instLB T hT false) 0 := by
    have hmem := bestEffort_mem_bestEffortSet (instLB T hT false) S
    rw [hbe, mem_bestEffortSet_iff] at hmem
    exact hmem
  have hprof_le : hProfit (instLB T hT false) S ≤ hStarEffort (instLB T hT false) 0 := by
    rw [← effortProfit_bestEffort, hbe]
    exact effortProfit_le_hStarEffort (instLB T hT false) 0 hmem_ic
  have hstar_ge : hStarEffort (instLB T hT false) 1 ≤ hStar (instLB T hT false) :=
    hStarEffort_le_hStar (instLB T hT false) 1
  rw [instLB_hStarEffort_1] at hstar_ge
  rw [instLB_hStarEffort_0] at hprof_le
  unfold pArm at hstar_ge hprof_le
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Bool.false_eq_true] at hstar_ge hprof_le
  linarith

-- Part 3: Diagonal collapse onto {0, 1}^T, finite KL chain rule, and Theorem 2.

def diagSeq {t : ℕ} (ωs : Fin t → Fin 2) : Fin t → Fin 2 × Fin 2 :=
  fun i => (ωs i, ωs i)

noncomputable def diagHist {T : ℕ} (π : DetPolicy paramsLB T) :
    ∀ (t : ℕ), t ≤ T → (Fin t → Fin 2) → (Fin t → RoundRecord paramsLB)
  | 0, _, _ => Fin.elim0
  | m + 1, hm, ωs =>
      let pref := diagHist π m (Nat.le_of_succ_le hm) (Fin.init ωs)
      let S := π.choose pubLB ⟨m, hm⟩ pref
      let e := bestEffortLB S
      let ω := ωs (Fin.last m)
      let σ := if ω = 0 then e0LB else e1LB
      Fin.snoc pref ⟨S, e, σ, ω⟩

lemma execHistPrefix_diagSeq {T : ℕ} (hT : 1 ≤ T) (plus : Bool) (π : DetPolicy paramsLB T) :
    ∀ (t : ℕ) (ht : t ≤ T) (ωs : Fin t → Fin 2),
      execHistPrefix (instLB T hT plus) π t ht (diagSeq ωs) = diagHist π t ht ωs := by
  intro t
  induction t with
  | zero =>
      intro ht ωs; funext i; exact Fin.elim0 i
  | succ m ih =>
      intro hm ωs
      have hinit : Fin.init (diagSeq ωs) = diagSeq (Fin.init ωs) := by
        funext i; rfl
      unfold execHistPrefix diagHist
      rw [hinit, ih (Nat.le_of_succ_le hm) (Fin.init ωs)]
      have hpub : (instLB T hT plus).pub = pubLB := rfl
      have hdist : (instLB T hT plus).dist = distLB T hT plus := rfl
      have hbe : bestEffort (instLB T hT plus) (π.choose pubLB ⟨m, hm⟩
          (diagHist π m (Nat.le_of_succ_le hm) (Fin.init ωs))) =
          bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m (Nat.le_of_succ_le hm) (Fin.init ωs))) :=
        instLB_bestEffort T hT plus _
      have hpost : ∀ e : Fin 2, (distLB T hT plus e).postMap paramsLB.hΩ (ωs (Fin.last m)) =
          if ωs (Fin.last m) = 0 then e0LB else e1LB := by
        intro e
        generalize hω : ωs (Fin.last m) = ω
        fin_cases ω
        · simp [postMap_distLB_0]
        · simp [postMap_distLB_1]
      dsimp only [diagSeq]
      rw [hpub, hbe, hdist, hpost]

noncomputable def diagProbPrefix (T : ℕ) (plus : Bool) (π : DetPolicy paramsLB T) :
    ∀ (t : ℕ), t ≤ T → (Fin t → Fin 2) → ℝ
  | 0, _, _ => 1
  | m + 1, hm, ωs =>
      let e := bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m (Nat.le_of_succ_le hm) (Fin.init ωs)))
      diagProbPrefix T plus π m (Nat.le_of_succ_le hm) (Fin.init ωs) *
        (if ωs (Fin.last m) = 0 then 1 - pArm T plus e else pArm T plus e)

lemma diagProbPrefix_pos {T : ℕ} (hT : 1 ≤ T) (plus : Bool) (π : DetPolicy paramsLB T) :
    ∀ (t : ℕ) (ht : t ≤ T) (ωs : Fin t → Fin 2), 0 < diagProbPrefix T plus π t ht ωs := by
  intro t
  induction t with
  | zero => intro _ _; simp [diagProbPrefix]
  | succ m ih =>
      intro hm ωs
      unfold diagProbPrefix
      refine mul_pos (ih (Nat.le_of_succ_le hm) (Fin.init ωs)) ?_
      split_ifs
      · exact sub_pos.mpr (pArm_lt_one hT plus _)
      · exact pArm_pos hT plus _

lemma sum_diagProbPrefix_eq_one {T : ℕ} (plus : Bool) (π : DetPolicy paramsLB T) :
    ∀ (t : ℕ) (ht : t ≤ T), ∑ ωs : Fin t → Fin 2, diagProbPrefix T plus π t ht ωs = 1 := by
  intro t
  induction t with
  | zero => intro _; rw [Fintype.sum_unique]; simp [diagProbPrefix]
  | succ m ih =>
      intro hm
      rw [← Fintype.sum_equiv (finSnocEquiv m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp only [finSnocEquiv, Equiv.coe_fn_mk, diagProbPrefix, fin_init_snoc, Fin.snoc_last]
      calc ∑ pref : Fin m → Fin 2, ∑ ω : Fin 2,
            diagProbPrefix T plus π m (Nat.le_of_succ_le hm) pref *
              (if ω = 0 then 1 - pArm T plus _ else pArm T plus _)
          = ∑ pref : Fin m → Fin 2, diagProbPrefix T plus π m (Nat.le_of_succ_le hm) pref *
              ∑ ω : Fin 2, (if ω = 0 then 1 - pArm T plus _ else pArm T plus _) := by
            refine Finset.sum_congr rfl (fun pref _ => (Finset.mul_sum _ _ _).symm)
        _ = ∑ pref : Fin m → Fin 2, diagProbPrefix T plus π m (Nat.le_of_succ_le hm) pref * 1 := by
            refine Finset.sum_congr rfl (fun pref _ => by simp [Fin.sum_univ_two])
        _ = 1 := by simp only [mul_one]; exact ih (Nat.le_of_succ_le hm)

lemma trajProbPrefix_eq_diagProbPrefix {T : ℕ} (hT : 1 ≤ T) (plus : Bool)
    (π : DetPolicy paramsLB T) :
    ∀ (t : ℕ) (ht : t ≤ T) (ωs : Fin t → Fin 2),
      trajProbPrefix (instLB T hT plus) π t ht (diagSeq ωs) =
        diagProbPrefix T plus π t ht ωs := by
  intro t
  induction t with
  | zero => intro _ _; simp [trajProbPrefix, diagProbPrefix]
  | succ m ih =>
      intro hm ωs
      have hsnoc : diagSeq ωs = Fin.snoc (diagSeq (Fin.init ωs)) (ωs (Fin.last m), ωs (Fin.last m)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [diagSeq, Fin.snoc_last]
        · intro j; simp [diagSeq, Fin.snoc_castSucc, Fin.init]
      rw [hsnoc, trajProbPrefix_succ, ih (Nat.le_of_succ_le hm) (Fin.init ωs),
        execHistPrefix_diagSeq hT plus π m (Nat.le_of_succ_le hm) (Fin.init ωs)]
      conv_rhs => unfold diagProbPrefix
      congr 1
      have hpub : (instLB T hT plus).pub = pubLB := rfl
      have hdist : (instLB T hT plus).dist = distLB T hT plus := rfl
      rw [hpub, instLB_bestEffort T hT plus, hdist]
      dsimp only [distLB]
      simp

lemma trajProb_eq_zero_of_off_diag {T : ℕ} (hT : 1 ≤ T) (plus : Bool)
    (π : DetPolicy paramsLB T) (seq : Fin T → Fin 2 × Fin 2)
    (hoff : ∃ t : Fin T, (seq t).1 ≠ (seq t).2) :
    trajProb (instLB T hT plus) π seq = 0 := by
  rcases hoff with ⟨t, ht⟩
  unfold trajProb
  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
  dsimp only [instLB, distLB]
  rw [if_neg ht]

lemma sum_trajProb_eq_sum_diagProb {T : ℕ} (hT : 1 ≤ T) (plus : Bool)
    (π : DetPolicy paramsLB T) (F : (Fin T → Fin 2 × Fin 2) → ℝ) :
    ∑ seq : Fin T → Fin 2 × Fin 2, trajProb (instLB T hT plus) π seq * F seq =
      ∑ ωs : Fin T → Fin 2, diagProbPrefix T plus π T le_rfl ωs * F (diagSeq ωs) := by
  have hinj : Function.Injective (diagSeq (t := T)) := by
    intro ω₁ ω₂ h
    funext t
    exact congrArg (fun f => (f t).1) h
  have hsub : ∑ seq : Fin T → Fin 2 × Fin 2, trajProb (instLB T hT plus) π seq * F seq =
      ∑ seq ∈ Finset.univ.image (diagSeq (t := T)), trajProb (instLB T hT plus) π seq * F seq := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun seq _ hnot => ?_)
    have hoff : ∃ t : Fin T, (seq t).1 ≠ (seq t).2 := by
      by_contra hall
      push_neg at hall
      apply hnot
      refine Finset.mem_image.mpr ⟨fun t => (seq t).1, Finset.mem_univ _, ?_⟩
      funext t
      exact Prod.ext rfl (hall t)
    rw [trajProb_eq_zero_of_off_diag hT plus π seq hoff, zero_mul]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  refine Finset.sum_congr rfl (fun ωs _ => ?_)
  rw [← trajProbPrefix_T, trajProbPrefix_eq_diagProbPrefix]

-- Finite-space KL chain rule bound on {0, 1}^t: KL(P_+ || P_-) <= (128 / 3) * t * Delta^2.
lemma diagKL_le {T : ℕ} (hT : 1 ≤ T) (π : DetPolicy paramsLB T) :
    ∀ (t : ℕ) (ht : t ≤ T),
      ∑ ωs : Fin t → Fin 2,
        diagProbPrefix T true π t ht ωs *
          Real.log (diagProbPrefix T true π t ht ωs / diagProbPrefix T false π t ht ωs) ≤
      (128 / 3 : ℝ) * (t : ℝ) * (deltaLB T) ^ 2 := by
  have hstep_kl : ∀ e : Fin 2,
      pArm T true e * Real.log (pArm T true e / pArm T false e) +
      (1 - pArm T true e) * Real.log ((1 - pArm T true e) / (1 - pArm T false e)) ≤
      (128 / 3 : ℝ) * (deltaLB T) ^ 2 := by
    intro e
    have hchi := bernoulli_kl_le_chi2 (pArm_pos hT true e) (pArm_lt_one hT true e)
      (pArm_pos hT false e) (pArm_lt_one hT false e)
    have hdiff : pArm T true e - pArm T false e = 2 * deltaLB T := by
      unfold pArm; fin_cases e <;> simp <;> ring
    have hden_ge : 3 / 32 ≤ pArm T false e * (1 - pArm T false e) := by
      have hpos := deltaLB_pos hT
      have hle := deltaLB_le hT
      unfold pArm
      fin_cases e <;> simp <;> nlinarith
    have hden_pos : 0 < pArm T false e * (1 - pArm T false e) := by linarith
    have hquot : (pArm T true e - pArm T false e) ^ 2 / (pArm T false e * (1 - pArm T false e)) ≤
        (128 / 3 : ℝ) * (deltaLB T) ^ 2 := by
      rw [hdiff, div_le_iff₀ hden_pos]
      nlinarith [sq_nonneg (deltaLB T)]
    linarith
  intro t
  induction t with
  | zero =>
      intro ht
      rw [Fintype.sum_unique]
      simp [diagProbPrefix]
  | succ m ih =>
      intro hm
      rw [← Fintype.sum_equiv (finSnocEquiv m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp only [finSnocEquiv, Equiv.coe_fn_mk, diagProbPrefix, fin_init_snoc, Fin.snoc_last]
      set hm' := Nat.le_of_succ_le hm
      have hdecomp :
          ∑ pref : Fin m → Fin 2, ∑ ω : Fin 2,
            (diagProbPrefix T true π m hm' pref *
              (if ω = 0 then 1 - pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))
               else pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref))))) *
            Real.log ((diagProbPrefix T true π m hm' pref *
              (if ω = 0 then 1 - pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))
               else pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref))))) /
              (diagProbPrefix T false π m hm' pref *
              (if ω = 0 then 1 - pArm T false (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))
               else pArm T false (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))))) =
          (∑ pref : Fin m → Fin 2,
            diagProbPrefix T true π m hm' pref *
              Real.log (diagProbPrefix T true π m hm' pref / diagProbPrefix T false π m hm' pref)) +
          ∑ pref : Fin m → Fin 2,
            diagProbPrefix T true π m hm' pref *
              (pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref))) *
                Real.log (pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref))) /
                  pArm T false (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))) +
               (1 - pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))) *
                Real.log ((1 - pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))) /
                  (1 - pArm T false (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun pref _ => ?_)
        set e := bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref))
        have hPpos := diagProbPrefix_pos hT true π m hm' pref
        have hQpos := diagProbPrefix_pos hT false π m hm' pref
        have hp_pos := pArm_pos hT true e
        have hp_lt := pArm_lt_one hT true e
        have hq_pos := pArm_pos hT false e
        have hq_lt := pArm_lt_one hT false e
        rw [Fin.sum_univ_two]
        simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        rw [mul_div_mul_comm, Real.log_mul (ne_of_gt (div_pos hPpos hQpos))
          (ne_of_gt (div_pos (by linarith) (by linarith)))]
        rw [mul_div_mul_comm, Real.log_mul (ne_of_gt (div_pos hPpos hQpos))
          (ne_of_gt (div_pos hp_pos hq_pos))]
        ring
      rw [hdecomp]
      have hterm2 :
          ∑ pref : Fin m → Fin 2,
            diagProbPrefix T true π m hm' pref *
              (pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref))) *
                Real.log (pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref))) /
                  pArm T false (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))) +
               (1 - pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))) *
                Real.log ((1 - pArm T true (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))) /
                  (1 - pArm T false (bestEffortLB (π.choose pubLB ⟨m, hm⟩ (diagHist π m hm' pref)))))) ≤
          (128 / 3 : ℝ) * (deltaLB T) ^ 2 := by
        calc _ ≤ ∑ pref : Fin m → Fin 2,
                diagProbPrefix T true π m hm' pref * ((128 / 3 : ℝ) * (deltaLB T) ^ 2) :=
              Finset.sum_le_sum (fun pref _ => mul_le_mul_of_nonneg_left (hstep_kl _)
                (le_of_lt (diagProbPrefix_pos hT true π m hm' pref)))
          _ = (∑ pref : Fin m → Fin 2, diagProbPrefix T true π m hm' pref) * ((128 / 3 : ℝ) * (deltaLB T) ^ 2) :=
              (Finset.sum_mul _ _ _).symm
          _ = (128 / 3 : ℝ) * (deltaLB T) ^ 2 := by rw [sum_diagProbPrefix_eq_one true π m hm', one_mul]
      have hih := ih hm'
      push_cast
      linarith

-- Theorem 2 for deterministic policies: Reg_{I_+}(pi) + Reg_{I_-}(pi) >= (1/30) * sqrt T.
theorem theorem2_det_sum {T : ℕ} (hT : 1 ≤ T) (π : DetPolicy paramsLB T) :
    (1 / 30 : ℝ) * Real.sqrt (T : ℝ) ≤
      detRegret (instLB T hT true) π + detRegret (instLB T hT false) π := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hΔ_pos : 0 < deltaLB T := deltaLB_pos hT
  let N0 : (Fin T → Fin 2) → ℝ := fun ωs =>
    ∑ t : Fin T, if bestEffortLB (diagHist π T le_rfl ωs t).score = 0 then (1 : ℝ) else 0
  let N1 : (Fin T → Fin 2) → ℝ := fun ωs =>
    ∑ t : Fin T, if bestEffortLB (diagHist π T le_rfl ωs t).score = 1 then (1 : ℝ) else 0
  have hN0_bounds : ∀ ωs, 0 ≤ N0 ωs ∧ N0 ωs ≤ (T : ℝ) := by
    intro ωs
    refine ⟨Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num), ?_⟩
    calc N0 ωs ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = (T : ℝ) := by simp
  have hN_sum : ∀ ωs, N0 ωs + N1 ωs = (T : ℝ) := by
    intro ωs
    dsimp only [N0, N1]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ t : Fin T,
        (if bestEffortLB (diagHist π T le_rfl ωs t).score = 0 then (1 : ℝ) else 0) +
        (if bestEffortLB (diagHist π T le_rfl ωs t).score = 1 then (1 : ℝ) else 0) = 1 := by
      intro t
      generalize he : bestEffortLB (diagHist π T le_rfl ωs t).score = e
      fin_cases e <;> simp
    simp_rw [h1]
    simp
  have hhist_T : ∀ (plus : Bool) (ωs : Fin T → Fin 2),
      execHist (instLB T hT plus) π (diagSeq ωs) T le_rfl = diagHist π T le_rfl ωs := by
    intro plus ωs
    have h0 := execHistPrefix_eq_execHist (instLB T hT plus) π (diagSeq ωs) T le_rfl
    have heq : (fun i : Fin T => diagSeq ωs ⟨i.1, Nat.lt_of_lt_of_le i.2 le_rfl⟩) = diagSeq ωs := by
      funext i; rfl
    rw [heq] at h0
    rw [← h0, execHistPrefix_diagSeq]
  have hreg_plus : (2 / 3 : ℝ) * deltaLB T *
      (∑ ωs : Fin T → Fin 2, diagProbPrefix T true π T le_rfl ωs * N1 ωs) ≤
      detRegret (instLB T hT true) π := by
    rw [detRegret_eq_sum_gap, sum_trajProb_eq_sum_diagProb]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ωs _ => ?_)
    rw [hhist_T true ωs]
    have hpos := le_of_lt (diagProbPrefix_pos hT true π T le_rfl ωs)
    calc (2 / 3 : ℝ) * deltaLB T * (diagProbPrefix T true π T le_rfl ωs * N1 ωs)
        = diagProbPrefix T true π T le_rfl ωs * ((2 / 3 : ℝ) * deltaLB T * N1 ωs) := by ring
      _ ≤ diagProbPrefix T true π T le_rfl ωs *
            ∑ t : Fin T, (hStar (instLB T hT true) - hProfit (instLB T hT true) (diagHist π T le_rfl ωs t).score) := by
          refine mul_le_mul_of_nonneg_left ?_ hpos
          dsimp only [N1]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun t _ => ?_)
          split_ifs with h1
          · rw [mul_one]; exact instLB_gap_true hT _ h1
          · rw [mul_zero]; linarith [hProfit_le_hStar (instLB T hT true) (diagHist π T le_rfl ωs t).score]
  have hreg_minus : (2 / 3 : ℝ) * deltaLB T *
      (∑ ωs : Fin T → Fin 2, diagProbPrefix T false π T le_rfl ωs * N0 ωs) ≤
      detRegret (instLB T hT false) π := by
    rw [detRegret_eq_sum_gap, sum_trajProb_eq_sum_diagProb]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun ωs _ => ?_)
    rw [hhist_T false ωs]
    have hpos := le_of_lt (diagProbPrefix_pos hT false π T le_rfl ωs)
    calc (2 / 3 : ℝ) * deltaLB T * (diagProbPrefix T false π T le_rfl ωs * N0 ωs)
        = diagProbPrefix T false π T le_rfl ωs * ((2 / 3 : ℝ) * deltaLB T * N0 ωs) := by ring
      _ ≤ diagProbPrefix T false π T le_rfl ωs *
            ∑ t : Fin T, (hStar (instLB T hT false) - hProfit (instLB T hT false) (diagHist π T le_rfl ωs t).score) := by
          refine mul_le_mul_of_nonneg_left ?_ hpos
          dsimp only [N0]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun t _ => ?_)
          split_ifs with h0
          · rw [mul_one]; exact instLB_gap_false hT _ h0
          · rw [mul_zero]; linarith [hProfit_le_hStar (instLB T hT false) (diagHist π T le_rfl ωs t).score]
  -- Bound |E_+[N0] - E_-[N0]| <= T * TV(P_+, P_-) <= T * sqrt((1/2) KL) < T / 2.
  set P := diagProbPrefix T true π T le_rfl
  set Q := diagProbPrefix T false π T le_rfl
  have hdiff_tv :
      (∑ ωs : Fin T → Fin 2, P ωs * N0 ωs) - (∑ ωs : Fin T → Fin 2, Q ωs * N0 ωs) ≤
      (T : ℝ) * ((1 / 2 : ℝ) * ∑ ωs : Fin T → Fin 2, |P ωs - Q ωs|) := by
    have hshift :
        (∑ ωs : Fin T → Fin 2, P ωs * N0 ωs) - (∑ ωs : Fin T → Fin 2, Q ωs * N0 ωs) =
        ∑ ωs : Fin T → Fin 2, (P ωs - Q ωs) * (N0 ωs - (T : ℝ) / 2) := by
      have hzero : ∑ ωs : Fin T → Fin 2, (P ωs - Q ωs) * ((T : ℝ) / 2) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib,
          sum_diagProbPrefix_eq_one true π T le_rfl, sum_diagProbPrefix_eq_one false π T le_rfl,
          sub_self, zero_mul]
      have hdiff : (∑ ωs : Fin T → Fin 2, (P ωs - Q ωs) * (N0 ωs - (T : ℝ) / 2)) -
          ((∑ ωs : Fin T → Fin 2, P ωs * N0 ωs) - (∑ ωs : Fin T → Fin 2, Q ωs * N0 ωs)) =
          -(∑ ωs : Fin T → Fin 2, (P ωs - Q ωs) * ((T : ℝ) / 2)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun ωs _ => by ring)
      linarith
    rw [hshift]
    calc ∑ ωs : Fin T → Fin 2, (P ωs - Q ωs) * (N0 ωs - (T : ℝ) / 2)
        ≤ ∑ ωs : Fin T → Fin 2, |(P ωs - Q ωs) * (N0 ωs - (T : ℝ) / 2)| :=
          Finset.sum_le_sum (fun ωs _ => le_abs_self _)
      _ ≤ ∑ ωs : Fin T → Fin 2, |P ωs - Q ωs| * ((T : ℝ) / 2) := by
          refine Finset.sum_le_sum (fun ωs _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hb := hN0_bounds ωs
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = (T : ℝ) * ((1 / 2 : ℝ) * ∑ ωs : Fin T → Fin 2, |P ωs - Q ωs|) := by
          rw [← Finset.sum_mul]; ring
  have hpinsk := finite_pinsker P Q
    (diagProbPrefix_pos hT true π T le_rfl) (diagProbPrefix_pos hT false π T le_rfl)
    (sum_diagProbPrefix_eq_one true π T le_rfl) (sum_diagProbPrefix_eq_one false π T le_rfl)
  have hkl := diagKL_le hT π T le_rfl
  have htv_sq : ((1 / 2 : ℝ) * ∑ ωs : Fin T → Fin 2, |P ωs - Q ωs|) ^ 2 ≤ (1 / 4 : ℝ) := by
    have hTΔ2 : (T : ℝ) * (deltaLB T) ^ 2 = 1 / 100 := by
      unfold deltaLB
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hT_pos)]
      field_simp [ne_of_gt hT_pos]
      ring
    calc ((1 / 2 : ℝ) * ∑ ωs : Fin T → Fin 2, |P ωs - Q ωs|) ^ 2
        ≤ (1 / 2 : ℝ) * ((128 / 3 : ℝ) * (T : ℝ) * (deltaLB T) ^ 2) := by linarith
      _ = (64 / 3 : ℝ) * ((T : ℝ) * (deltaLB T) ^ 2) := by ring
      _ = (64 / 3 : ℝ) * (1 / 100) := by rw [hTΔ2]
      _ ≤ 1 / 4 := by norm_num
  have htv_le : (1 / 2 : ℝ) * ∑ ωs : Fin T → Fin 2, |P ωs - Q ωs| ≤ 1 / 2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ ωs : Fin T → Fin 2, |P ωs - Q ωs| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    nlinarith
  have hsum_N :
      (∑ ωs : Fin T → Fin 2, P ωs * N1 ωs) + (∑ ωs : Fin T → Fin 2, Q ωs * N0 ωs) ≥ (T : ℝ) / 2 := by
    have hEN1 : ∑ ωs : Fin T → Fin 2, P ωs * N1 ωs =
        (T : ℝ) - ∑ ωs : Fin T → Fin 2, P ωs * N0 ωs := by
      have h1 : (∑ ωs : Fin T → Fin 2, P ωs * N0 ωs) + (∑ ωs : Fin T → Fin 2, P ωs * N1 ωs) = (T : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ ωs, P ωs * N0 ωs + P ωs * N1 ωs = P ωs * (T : ℝ) := by
          intro ωs; rw [← mul_add, hN_sum ωs]
        simp_rw [hpt]
        rw [← Finset.sum_mul]
        dsimp only [P]
        rw [sum_diagProbPrefix_eq_one true π T le_rfl, one_mul]
      linarith
    have hdiff_le : (∑ ωs : Fin T → Fin 2, P ωs * N0 ωs) - (∑ ωs : Fin T → Fin 2, Q ωs * N0 ωs) ≤ (T : ℝ) / 2 :=
      le_trans hdiff_tv (by nlinarith)
    linarith
  have hfinal_alg : (2 / 3 : ℝ) * deltaLB T * ((T : ℝ) / 2) = (1 / 30 : ℝ) * Real.sqrt (T : ℝ) := by
    unfold deltaLB
    have hsq_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hsq_eq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt (le_of_lt hT_pos)
    field_simp [ne_of_gt hsq_pos]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsum_N (by positivity : 0 ≤ (2 / 3 : ℝ) * deltaLB T)
  linarith

-- Theorem 2 for arbitrary randomized (and deterministic) adaptive policies.
theorem theorem2_rand_sum {T : ℕ} (hT : 1 ≤ T) (π : RandPolicy paramsLB T) :
    (1 / 30 : ℝ) * Real.sqrt (T : ℝ) ≤
      randRegret (instLB T hT true) π + randRegret (instLB T hT false) π := by
  rw [randRegret_eq_integral_detRegret, randRegret_eq_integral_detRegret]
  have hint_plus : MeasureTheory.Integrable (fun ξ => detRegret (instLB T hT true) (π.policy ξ)) π.law := by
    unfold detRegret
    exact (MeasureTheory.integrable_const _).sub (π.integrable_reward (instLB T hT true))
  have hint_minus : MeasureTheory.Integrable (fun ξ => detRegret (instLB T hT false) (π.policy ξ)) π.law := by
    unfold detRegret
    exact (MeasureTheory.integrable_const _).sub (π.integrable_reward (instLB T hT false))
  rw [← MeasureTheory.integral_add hint_plus hint_minus]
  have hconst : (1 / 30 : ℝ) * Real.sqrt (T : ℝ) =
      ∫ _ξ, ((1 / 30 : ℝ) * Real.sqrt (T : ℝ)) ∂π.law := by
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_univ_eq_one, one_smul]
  rw [hconst]
  exact MeasureTheory.integral_mono (MeasureTheory.integrable_const _) (hint_plus.add hint_minus)
    (fun ξ => theorem2_det_sum hT (π.policy ξ))

theorem theorem2_lower_bound {T : ℕ} (hT : 1 ≤ T) (π : RandPolicy paramsLB T) :
    ∃ I : AdmissibleInstance paramsLB, (1 / 60 : ℝ) * Real.sqrt (T : ℝ) ≤ randRegret I π := by
  have hsum := theorem2_rand_sum hT π
  by_cases h1 : (1 / 60 : ℝ) * Real.sqrt (T : ℝ) ≤ randRegret (instLB T hT true) π
  · exact ⟨instLB T hT true, h1⟩
  · exact ⟨instLB T hT false, by linarith⟩

theorem theorem2_lower_bound_det {T : ℕ} (hT : 1 ≤ T) (π : DetPolicy paramsLB T) :
    ∃ I : AdmissibleInstance paramsLB, (1 / 60 : ℝ) * Real.sqrt (T : ℝ) ≤ detRegret I π := by
  rcases theorem2_lower_bound hT π.toRand with ⟨I, hI⟩
  rw [randRegret_toRand] at hI
  exact ⟨I, hI⟩

end Stage6_LowerBound

section Stage7_Main
open scoped BigOperators Classical

-- Section 7: Supremum formulations, refutation of T^(2/3) tightness, and Certificate targets.

lemma detRegret_le_horizon_bound {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : DetPolicy P T) :
    detRegret I π ≤ (T : ℝ) * (2 * P.B_u + P.B_S) := by
  rw [detRegret_eq_sum_gap]
  calc ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
        trajProb I π seq *
          ∑ t : Fin T, (hStar I - hProfit I (execHist I π seq T le_rfl t).score)
      ≤ ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω,
          trajProb I π seq * ((T : ℝ) * (2 * P.B_u + P.B_S)) := by
        refine Finset.sum_le_sum (fun seq _ => mul_le_mul_of_nonneg_left ?_ (trajProb_nonneg I π seq))
        calc ∑ t : Fin T, (hStar I - hProfit I (execHist I π seq T le_rfl t).score)
            ≤ ∑ _t : Fin T, (2 * P.B_u + P.B_S) := Finset.sum_le_sum (fun t _ => hStar_sub_hProfit_le I _)
          _ = (T : ℝ) * (2 * P.B_u + P.B_S) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω, trajProb I π seq) * ((T : ℝ) * (2 * P.B_u + P.B_S)) :=
        (Finset.sum_mul _ _ _).symm
    _ = (T : ℝ) * (2 * P.B_u + P.B_S) := by rw [sum_trajProb_eq_one, one_mul]

lemma randRegret_le_horizon_bound {P : Params} {T : ℕ} (I : AdmissibleInstance P)
    (π : RandPolicy P T) :
    randRegret I π ≤ (T : ℝ) * (2 * P.B_u + P.B_S) := by
  rw [randRegret_eq_integral_detRegret]
  have hint : MeasureTheory.Integrable (fun ξ => detRegret I (π.policy ξ)) π.law := by
    unfold detRegret
    exact (MeasureTheory.integrable_const _).sub (π.integrable_reward I)
  have hconst : (T : ℝ) * (2 * P.B_u + P.B_S) =
      ∫ _ξ, ((T : ℝ) * (2 * P.B_u + P.B_S)) ∂π.law := by
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_univ_eq_one, one_smul]
  rw [hconst]
  exact MeasureTheory.integral_mono hint (MeasureTheory.integrable_const _)
    (fun ξ => detRegret_le_horizon_bound I (π.policy ξ))

theorem theorem1_sSup (P : Params) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ), 1 ≤ T →
      sSup (Set.range (fun I : AdmissibleInstance P => detRegret I (doublingGaugeUCB P T))) ≤
        C * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) := by
  rcases theorem1_uniform P with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun T hT => ?_⟩
  by_cases hne : Nonempty (AdmissibleInstance P)
  · rcases hne with ⟨I0⟩
    refine csSup_le ⟨detRegret I0 (doublingGaugeUCB P T), ⟨I0, rfl⟩⟩ ?_
    rintro _ ⟨I, rfl⟩
    exact hbound T hT I
  · have hemp : Set.range (fun I : AdmissibleInstance P => detRegret I (doublingGaugeUCB P T)) = ∅ := by
      ext r; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨I, _⟩; exact hne ⟨I⟩
    rw [hemp, Real.sSup_empty]
    exact mul_nonneg hC (Real.sqrt_nonneg _)

theorem theorem2_sSup {T : ℕ} (hT : 1 ≤ T) (π : RandPolicy paramsLB T) :
    (1 / 60 : ℝ) * Real.sqrt (T : ℝ) ≤
      sSup (Set.range (fun I : AdmissibleInstance paramsLB => randRegret I π)) := by
  rcases theorem2_lower_bound hT π with ⟨I, hI⟩
  have hbdd : BddAbove (Set.range (fun I' : AdmissibleInstance paramsLB => randRegret I' π)) := by
    refine ⟨(T : ℝ) * (2 * paramsLB.B_u + paramsLB.B_S), ?_⟩
    rintro _ ⟨I', rfl⟩
    exact randRegret_le_horizon_bound I' π
  exact le_trans hI (le_csSup hbdd ⟨I, rfl⟩)

-- Explicit refutation of T^(2/3) tightness: for every c > 0, eventually sup_I Reg_I(T) < c * T^(2/3).
theorem t_two_thirds_not_tight (P : Params) :
    ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ), T₀ ≤ T →
      ∀ (I : AdmissibleInstance P),
        detRegret I (doublingGaugeUCB P T) < c * (T : ℝ) ^ ((2 : ℝ) / 3) := by
  rcases theorem1_uniform P with ⟨C, hC, hbound⟩
  intro c hc
  set M : ℕ := Nat.ceil (12 * C ^ 2 / c ^ 2) + 2
  have hM2 : 2 ≤ M := by omega
  have hM_gt : 12 * C ^ 2 / c ^ 2 < (M : ℝ) := by
    have hceil := Nat.le_ceil (12 * C ^ 2 / c ^ 2)
    have hcast : ((Nat.ceil (12 * C ^ 2 / c ^ 2) : ℕ) : ℝ) + 2 = (M : ℝ) := by
      dsimp only [M]; push_cast; ring
    linarith
  set T₀ : ℕ := M ^ 6
  have hT₀_pos : 1 ≤ T₀ := by
    dsimp only [T₀]
    exact Nat.one_le_pow 6 M (by omega)
  refine ⟨T₀, hT₀_pos, fun T hT I => ?_⟩
  have hT1 : 1 ≤ T := le_trans hT₀_pos hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := le_of_lt hT_pos
  have hreg := hbound T hT1 I
  -- Show log(2 T) <= 12 * T^(1/6).
  have h2T_pos : (0 : ℝ) < 2 * (T : ℝ) := by linarith
  have hlog_le : Real.log (2 * (T : ℝ)) ≤ 12 * (T : ℝ) ^ ((1 : ℝ) / 6) := by
    have h6 : Real.log (2 * (T : ℝ)) = 6 * Real.log ((2 * (T : ℝ)) ^ ((1 : ℝ) / 6)) := by
      rw [Real.log_rpow h2T_pos]; ring
    have hsub1 : Real.log ((2 * (T : ℝ)) ^ ((1 : ℝ) / 6)) ≤ (2 * (T : ℝ)) ^ ((1 : ℝ) / 6) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2T_pos _)) (by linarith)
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 := by
      have h1 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using h1
    have hmul_rpow : (2 * (T : ℝ)) ^ ((1 : ℝ) / 6) = (2 : ℝ) ^ ((1 : ℝ) / 6) * (T : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.mul_rpow (by norm_num) hT_nn
    have hle12 : 6 * (2 * (T : ℝ)) ^ ((1 : ℝ) / 6) ≤ 12 * (T : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [hmul_rpow]
      have hT16_nn : 0 ≤ (T : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hT_nn _
      nlinarith
    linarith
  -- Show M <= T^(1/6).
  have hM_le : (M : ℝ) ≤ (T : ℝ) ^ ((1 : ℝ) / 6) := by
    have hM6_le : ((M : ℝ) ^ 6) ≤ (T : ℝ) := by
      have : M ^ 6 ≤ T := hT
      exact_mod_cast this
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    calc (M : ℝ) = ((M : ℝ) ^ ((6 : ℕ) : ℝ)) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_mul hM_nn]; norm_num
      _ = ((M : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by rw [Real.rpow_natCast]
      _ ≤ (T : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (pow_nonneg hM_nn 6) hM6_le (by norm_num)
  -- Compare squares: (C * sqrt(T * log(2T)))^2 < (c * T^(2/3))^2.
  have hlog_nn : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT1; linarith)
  have hLHS_nn : 0 ≤ C * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) :=
    mul_nonneg hC (Real.sqrt_nonneg _)
  have hRHS_pos : 0 < c * (T : ℝ) ^ ((2 : ℝ) / 3) :=
    mul_pos hc (Real.rpow_pos_of_pos hT_pos _)
  have hsq_lt : (C * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ)))) ^ 2 <
      (c * (T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hT_nn hlog_nn), mul_pow]
    have h12C : 12 * C ^ 2 < c ^ 2 * (T : ℝ) ^ ((1 : ℝ) / 6) := by
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
      have h1 : 12 * C ^ 2 < c ^ 2 * (M : ℝ) := by
        rw [div_lt_iff₀ hc2_pos] at hM_gt
        linarith only [hM_gt]
      have h2 : c ^ 2 * (M : ℝ) ≤ c ^ 2 * (T : ℝ) ^ ((1 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_left hM_le (le_of_lt hc2_pos)
      linarith
    have hT76_pos : 0 < (T : ℝ) ^ ((7 : ℝ) / 6) := Real.rpow_pos_of_pos hT_pos _
    have hT_mul1 : (T : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 6) = (T : ℝ) ^ ((7 : ℝ) / 6) := by
      calc (T : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 6)
          = (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 6) := by rw [Real.rpow_one]
        _ = (T : ℝ) ^ ((1 : ℝ) + 1 / 6) := (Real.rpow_add hT_pos _ _).symm
        _ = (T : ℝ) ^ ((7 : ℝ) / 6) := by norm_num
    have hT_mul2 : (T : ℝ) ^ ((1 : ℝ) / 6) * (T : ℝ) ^ ((7 : ℝ) / 6) =
        ((T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_add hT_pos, ← Real.rpow_natCast, ← Real.rpow_mul hT_nn]
      norm_num
    calc C ^ 2 * ((T : ℝ) * Real.log (2 * (T : ℝ)))
        ≤ C ^ 2 * ((T : ℝ) * (12 * (T : ℝ) ^ ((1 : ℝ) / 6))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le hT_nn) (sq_nonneg C)
      _ = (12 * C ^ 2) * (T : ℝ) ^ ((7 : ℝ) / 6) := by rw [← hT_mul1]; ring
      _ < (c ^ 2 * (T : ℝ) ^ ((1 : ℝ) / 6)) * (T : ℝ) ^ ((7 : ℝ) / 6) :=
          mul_lt_mul_of_pos_right h12C hT76_pos
      _ = c ^ 2 * ((T : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by rw [mul_assoc, hT_mul2]
  have hstrict : C * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) < c * (T : ℝ) ^ ((2 : ℝ) / 3) := by
    nlinarith only [hsq_lt, hLHS_nn, hRHS_pos]
  exact lt_of_le_of_lt hreg hstrict

-- Public Certificate Namespace for FRL-575.
namespace Certificate

-- Target 1 (Lemma 2.1): Benchmark attainment and effort decomposition.
def BenchmarkAttainmentSpec : Prop :=
  ∀ (P : Params) (I : AdmissibleInstance P),
    (∃ Sstar : ProperScore P.N_Ω P.B_S,
      hProfit I Sstar = hStar I ∧ ∀ S : ProperScore P.N_Ω P.B_S, hProfit I S ≤ hStar I) ∧
    (∀ e : Fin P.K, optRuleForEffort I e ∈ icRegion I e ∧
      ∀ S ∈ icRegion I e, effortProfit I e S ≤ hStarEffort I e)

theorem checkedBenchmarkAttainment : BenchmarkAttainmentSpec := by
  intro P I
  exact ⟨exists_global_optRule I,
    fun e => ⟨optRuleForEffort_mem_icRegion I e, fun S hS => effortProfit_le_hStarEffort I e hS⟩⟩

-- Target 2 (Lemma 2.2): Cost difference, margin feasibility, and trivial K = 1 regime.
def CostMarginBoundsSpec : Prop :=
  (∀ (P : Params) (I : AdmissibleInstance P) (e e' : Fin P.K),
    e ≠ e' → I.cost e - I.cost e' < P.B_S - P.γ) ∧
  (∀ (P : Params), 2 ≤ P.K → ∀ (_I : AdmissibleInstance P), P.γ < P.B_S) ∧
  (∀ (P : Params), P.K = 1 → ∀ (I : AdmissibleInstance P) (T : ℕ),
    detRegret I (constZeroPolicy P T) = 0)

theorem checkedCostMarginBounds : CostMarginBoundsSpec :=
  ⟨fun _ I _ _ hne => cost_diff_lt_of_ne I hne,
   fun _ hK2 I => gamma_lt_BS_of_two_le hK2 I,
   fun _ hK1 I T => detRegret_constZero_of_K_eq_one hK1 I T⟩

-- Target 3 (Lemma 3.1): Finite-dimensional concave lower bound F(x), sandwich, and K_+ approximation.
def ConcaveSandwichSpec : Prop :=
  ∀ (P : Params) (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    (m : ℕ) (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (_hinj : Function.Injective σ) (_hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ),
    ConcaveOn ℝ (polyP P.hΩ σ P.B_S) (FFun hK2 I e hm σ) ∧
    (∀ x ∈ polyP P.hΩ σ P.B_S,
      FFun hK2 I e hm σ x ≤ GTrue hK2 I e hm σ x ∧
      GTrue hK2 I e hm σ x ≤ FFun hK2 I e hm σ x + etaTrue I e σ) ∧
    (∀ (η : ℝ), etaTrue I e σ ≤ η → ∀ S ∈ icRegion I e,
      ∀ (w : Fin m → ℝ), (∀ i, 0 ≤ w i) → (∑ i : Fin m, w i = 1) →
        ∃ xStar ∈ KPlus hK2 I e hm σ,
          ∑ i : Fin m, w i * (ruleT I.pub e hm σ xStar).expected (σ i) ≤
            (∑ i : Fin m, w i * S.expected (σ i)) + P.B_S * η / P.γ)

theorem checkedConcaveSandwich : ConcaveSandwichSpec := by
  intro P hK2 I e m hm σ hinj hsub
  refine ⟨FFun_concaveOn hK2 I e hm σ,
    fun x hx => FFun_sandwich hK2 I e hm σ hinj hsub hx,
    fun η hη S hS w hw_nn hw_sum =>
      exists_approx_in_KPlus hK2 I e hm σ hinj hsub hη hS w hw_nn hw_sum⟩

-- Target 4 (Lemma 3.2): Radial gauge convexity, boundedness, and binary-search oracle accuracy.
def RadialGaugeSpec : Prop :=
  ∀ (P : Params) (hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    (m : ℕ) (hm : 0 < m) (σ : Fin m → Simplex P.N_Ω)
    (_hinj : Function.Injective σ) (_hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ),
    ConvexOn ℝ (polyP P.hΩ σ P.B_S) (mu hK2 I e hm σ) ∧
    (∀ x ∈ polyP P.hΩ σ P.B_S, 1 ≤ mu hK2 I e hm σ x ∧ mu hK2 I e hm σ x ≤ 2 * P.B_S / P.γ) ∧
    (∀ (η : ℝ), etaTrue I e σ ≤ η → ∀ (M_bs : ℕ) (x : Fin (1 + m * P.N_Ω) → ℝ),
      x ∈ polyP P.hΩ σ P.B_S →
        (muHatProg I.pub e hm σ M_bs x).depth ≤ 1 + M_bs ∧
        |(muHatProg I.pub e hm σ M_bs x).eval (fun S => decide (bestEffort I S = e)) -
          mu hK2 I e hm σ x| ≤
          2 * P.B_S * η / P.γ ^ 2 + 4 * P.B_S ^ 2 / P.γ ^ 2 * (2 : ℝ)⁻¹ ^ M_bs)

theorem checkedRadialGauge : RadialGaugeSpec := by
  intro P hK2 I e m hm σ hinj hsub
  refine ⟨mu_convexOn hK2 I e hm σ,
    fun x hx => mu_bounds hK2 I e hm σ hx,
    fun η hη M_bs x hx =>
      ⟨muHatProg_depth I.pub e hm σ M_bs x,
       muHatProg_accuracy hK2 I e hm σ hinj hsub hη M_bs hx⟩⟩

-- Target 5 (Lemma 4.1): Max-volume simplex rounding of any compact convex body.
def SimplexRoundingSpec : Prop :=
  ∀ (D : ℕ) (Q : Set (Fin D → ℝ)),
    Q.Nonempty → IsCompact Q → Convex ℝ Q →
    ∃ (d : ℕ) (_hd : d ≤ D),
      (d = 0 ∧ ∃ x0 ∈ Q, ∀ x ∈ Q, x = x0) ∨
      (0 < d ∧ ∃ (fwd : (Fin d → ℝ) → (Fin D → ℝ)) (Qtilde : Set (Fin d → ℝ)),
        (∀ z₁ z₂ (a b : ℝ), a + b = 1 → fwd (a • z₁ + b • z₂) = a • fwd z₁ + b • fwd z₂) ∧
        Function.Injective fwd ∧
        Continuous fwd ∧
        Qtilde = fwd ⁻¹' Q ∧
        fwd '' Qtilde = Q ∧
        IsCompact Qtilde ∧
        Convex ℝ Qtilde ∧
        ball2 d 0 1 ⊆ Qtilde ∧
        Qtilde ⊆ ball2 d 0 ((d : ℝ) * ((d : ℝ) + 2)))

theorem checkedSimplexRounding : SimplexRoundingSpec :=
  fun _ _ hne hcomp hconv => exists_simplex_rounding hne hcomp hconv

-- Target 6 (Lemma 4.4): Recursive 1D trisection convex minimization (RecMin).
def RecursiveMinSpec : Prop :=
  ∀ (Score : Type) (O : Score → Bool)
    (D Dmax T N : ℕ) (_hD : D ≤ Dmax) (_hDmax : 1 ≤ Dmax) (_hT : 1 ≤ T) (_hN : 1 ≤ N)
    (M_mu eps_in : ℝ) (_hM : 2 < M_mu) (_heps : 0 ≤ eps_in)
    (Q : Set (Fin D → ℝ)) (hQne : Q.Nonempty) (hQcomp : IsCompact Q) (hQconv : Convex ℝ Q)
    (f : (Fin D → ℝ) → ℝ) (_hconvf : ConvexOn ℝ Q f)
    (_hbd : ∀ x ∈ Q, 1 ≤ f x ∧ f x ≤ M_mu)
    (evalOracle : (Fin D → ℝ) → QueryProg Score ℝ) (qPerEval : ℕ)
    (_hdepth : ∀ x, (evalOracle x).depth ≤ qPerEval)
    (_happrox : ∀ x ∈ Q, |(evalOracle x).eval O - f x| ≤ eps_in),
    let prog := recMinProg Q hQne hQcomp hQconv Dmax T N M_mu evalOracle
    let res := prog.eval O
    let eps0 := (2 * (N : ℝ) + 1) ^ Dmax * (eps_in + deltaParam Dmax M_mu T N)
    prog.depth ≤ 2 * (2 * N + 1) ^ Dmax * qPerEval ∧
    res.2 ∈ Q ∧
    sInf (f '' Q) - eps0 ≤ res.1 ∧
    res.1 ≤ sInf (f '' Q) + 1 / (2 * (T : ℝ)) + eps0 ∧
    f res.2 ≤ sInf (f '' Q) + 1 / (2 * (T : ℝ)) + eps0 ∧
    f res.2 ≤ res.1 + 2 * eps0

theorem checkedRecursiveMin : RecursiveMinSpec := by
  intro Score O D Dmax T N hD hDmax hT hN M_mu eps_in hM heps Q hQne hQcomp hQconv
    f hconvf hbd evalOracle qPerEval hdepth happrox
  exact ⟨recMinProg_depth (T := T) hD hN M_mu hQne hQcomp hQconv evalOracle qPerEval hdepth,
    recMinProg_correct O hD hDmax hT hN hM heps hQne hQcomp hQconv hconvf hbd evalOracle happrox⟩

-- Target 7 (Proposition 4.5): Certified linear minimization subroutine Opt.
def CertifiedOptSpec : Prop :=
  ∀ (P : Params) (_hK2 : 2 ≤ P.K) (I : AdmissibleInstance P) (e : Fin P.K)
    (m : ℕ) (hm : 0 < m) (_hm_le : m ≤ P.C_O) (σ : Fin m → Simplex P.N_Ω)
    (_hinj : Function.Injective σ) (_hsub : ∀ i, σ i ∈ (I.dist e).suppQ P.hΩ)
    (w : Fin m → ℝ) (_hw_nn : ∀ i, 0 ≤ w i) (_hw_sum : ∑ i : Fin m, w i = 1)
    (T : ℕ) (_hT : 1 ≤ T) (η : ℝ) (_hη : etaTrue I e σ ≤ η),
    let O : ProperScore P.N_Ω P.B_S → Bool := fun S => decide (bestEffort I S = e)
    let prog := optProg I.pub e hm σ w T η
    let Shat := prog.eval O
    prog.depth ≤ QEpoch P T ∧
    bestEffort I Shat = e ∧
    ∀ S ∈ icRegion I e,
      ∑ i : Fin m, w i * Shat.expected (σ i) ≤
        (∑ i : Fin m, w i * S.expected (σ i)) + errOpt P T η

theorem checkedCertifiedOpt : CertifiedOptSpec := by
  intro P hK2 I e m hm hm_le σ hinj hsub w hw_nn hw_sum T hT η hη
  have hγBS := gamma_lt_BS_of_two_le hK2 I
  exact ⟨optProg_depth I.pub e hm hm_le σ w hT hγBS η,
    optProg_correct hK2 I e hm hm_le σ hinj hsub hw_nn hw_sum hT hη⟩

-- Target 8 (Lemma 5.1): Random-tape coupling and uniform concentration on pre-drawn tapes.
def TapeConcentrationSpec : Prop :=
  ∀ (P : Params) (T : ℕ) (_hT : 1 ≤ T) (I : AdmissibleInstance P),
    (∀ (π : DetPolicy P T) (isAux : ∀ (t : Fin T), (Fin t.1 → RoundRecord P) → Bool)
      (F : (Fin T → Fin P.C_O × Fin P.N_Ω) → ℝ),
      ∑ seq : Fin T → Fin P.C_O × Fin P.N_Ω, trajProb I π seq * F seq =
        ∑ tape : TapeSpace P T, tapeProb I tape * F (tapeSeq I π isAux tape T le_rfl)) ∧
    (1 - 1 / (T : ℝ) ≤ ∑ tape : TapeSpace P T, if goodEvent I tape then tapeProb I tape else 0)

theorem checkedTapeConcentration : TapeConcentrationSpec :=
  fun _ _ hT I => ⟨fun π isAux F => tape_coupling_expect I π isAux F, goodEvent_prob_ge hT I⟩

-- Target 9 (Theorem 1): Uniform O_tilde(sqrt T) minimax upper bound via DOUBLING-GAUGE-UCB.
def Theorem1UpperBoundSpec : Prop :=
  (∀ (P : Params), P.K = 1 → ∀ (T : ℕ) (I : AdmissibleInstance P),
    detRegret I (doublingGaugeUCB P T) = 0) ∧
  (∀ (P : Params), 2 ≤ P.K → ∀ (T : ℕ), 1 ≤ T → ∀ (I : AdmissibleInstance P),
    detRegret I (doublingGaugeUCB P T) ≤
      4 * (2 * P.B_u + P.B_S) *
        Real.sqrt (2 * (P.K : ℝ) * (T : ℝ) *
          ((P.C_O : ℝ) * Real.log 2 + Real.log (2 * (P.K : ℝ) * (T : ℝ) ^ 2))) +
      (P.K : ℝ) * ((Nat.log 2 T : ℝ) + 1) *
        ((2 * P.B_u + P.B_S) * (QEpoch P T : ℝ) +
          (2 * (NParam P T : ℝ) + 1) ^ P.Dmax *
            (7 * P.B_S ^ 3 * (P.C_O : ℝ) *
              Real.log (2 * (P.K : ℝ) * (P.C_O : ℝ) * (T : ℝ) ^ 2) / P.γ ^ 2)) +
      ((P.K : ℝ) + 1) * (2 * P.B_u + P.B_S) + 3 * P.B_S + 1) ∧
  (∀ (P : Params), ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ), 1 ≤ T →
    (∀ (I : AdmissibleInstance P),
      detRegret I (doublingGaugeUCB P T) ≤ C * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ)))) ∧
    sSup (Set.range (fun I : AdmissibleInstance P => detRegret I (doublingGaugeUCB P T))) ≤
      C * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))))

theorem checkedTheorem1UpperBound : Theorem1UpperBoundSpec := by
  refine ⟨?_, fun _ hK2 _ hT I => theorem1_explicit hK2 hT I, ?_⟩
  · intro P hK1 T I
    have hnot : ¬ (2 ≤ P.K ∧ P.γ < P.B_S ∧ 1 ≤ T) := fun h => by omega
    unfold doublingGaugeUCB
    rw [if_neg hnot]
    exact detRegret_constZero_of_K_eq_one hK1 I T
  · intro P
    rcases theorem1_uniform P with ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun T hT => ⟨hbound T hT, ?_⟩⟩
    by_cases hne : Nonempty (AdmissibleInstance P)
    · rcases hne with ⟨I0⟩
      refine csSup_le ⟨detRegret I0 (doublingGaugeUCB P T), ⟨I0, rfl⟩⟩ ?_
      rintro _ ⟨I, rfl⟩
      exact hbound T hT I
    · have hemp : Set.range (fun I : AdmissibleInstance P => detRegret I (doublingGaugeUCB P T)) = ∅ := by
        ext r; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨I, _⟩; exact hne ⟨I⟩
      rw [hemp, Real.sSup_empty]
      exact mul_nonneg hC (Real.sqrt_nonneg _)

-- Target 10 (Theorem 2): Matching Omega(sqrt T) minimax lower bound for all adaptive policies.
def Theorem2LowerBoundSpec : Prop :=
  paramsLB.K = 2 ∧ paramsLB.C_O = 2 ∧ paramsLB.N_Ω = 2 ∧ paramsLB.N_A = 2 ∧
  paramsLB.B_S = 1 ∧ paramsLB.B_u = 1 ∧ paramsLB.γ = 1 / 8 ∧
  (∀ (T : ℕ), 1 ≤ T → ∀ (π : RandPolicy paramsLB T),
    (∃ I : AdmissibleInstance paramsLB, (1 / 60 : ℝ) * Real.sqrt (T : ℝ) ≤ randRegret I π) ∧
    (1 / 60 : ℝ) * Real.sqrt (T : ℝ) ≤
      sSup (Set.range (fun I : AdmissibleInstance paramsLB => randRegret I π))) ∧
  (∀ (T : ℕ), 1 ≤ T → ∀ (π : DetPolicy paramsLB T),
    ∃ I : AdmissibleInstance paramsLB, (1 / 60 : ℝ) * Real.sqrt (T : ℝ) ≤ detRegret I π)

theorem checkedTheorem2LowerBound : Theorem2LowerBoundSpec :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   fun _ hT π => ⟨theorem2_lower_bound hT π, theorem2_sSup hT π⟩,
   fun _ hT π => theorem2_lower_bound_det hT π⟩

-- Target 11 (Main Resolution Theorem): Sharp minimax characterization Theta_tilde(sqrt T)
-- and explicit proof that T^(2/3) is not tight.
def SharpMinimaxResolutionSpec : Prop :=
  (∀ (P : Params), ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ), 1 ≤ T →
    sSup (Set.range (fun I : AdmissibleInstance P => detRegret I (doublingGaugeUCB P T))) ≤
      C * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ)))) ∧
  (∀ (T : ℕ), 1 ≤ T → ∀ (π : RandPolicy paramsLB T),
    (1 / 60 : ℝ) * Real.sqrt (T : ℝ) ≤
      sSup (Set.range (fun I : AdmissibleInstance paramsLB => randRegret I π))) ∧
  (∀ (P : Params) (c : ℝ), 0 < c → ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ (T : ℕ), T₀ ≤ T →
    ∀ (I : AdmissibleInstance P),
      detRegret I (doublingGaugeUCB P T) < c * (T : ℝ) ^ ((2 : ℝ) / 3))

theorem checkedSharpMinimaxResolution : SharpMinimaxResolutionSpec :=
  ⟨fun P => theorem1_sSup P,
   fun _ hT π => theorem2_sSup hT π,
   fun P => t_two_thirds_not_tight P⟩

end Certificate

end Stage7_Main

end FrontierRL.ScoringRegret575

-- Public target comparisons and axiom reports.
example : FrontierRL.ScoringRegret575.Certificate.BenchmarkAttainmentSpec := FrontierRL.ScoringRegret575.Certificate.checkedBenchmarkAttainment
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedBenchmarkAttainment
example : FrontierRL.ScoringRegret575.Certificate.CostMarginBoundsSpec := FrontierRL.ScoringRegret575.Certificate.checkedCostMarginBounds
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedCostMarginBounds
example : FrontierRL.ScoringRegret575.Certificate.ConcaveSandwichSpec := FrontierRL.ScoringRegret575.Certificate.checkedConcaveSandwich
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedConcaveSandwich
example : FrontierRL.ScoringRegret575.Certificate.RadialGaugeSpec := FrontierRL.ScoringRegret575.Certificate.checkedRadialGauge
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedRadialGauge
example : FrontierRL.ScoringRegret575.Certificate.SimplexRoundingSpec := FrontierRL.ScoringRegret575.Certificate.checkedSimplexRounding
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedSimplexRounding
example : FrontierRL.ScoringRegret575.Certificate.RecursiveMinSpec := FrontierRL.ScoringRegret575.Certificate.checkedRecursiveMin
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedRecursiveMin
example : FrontierRL.ScoringRegret575.Certificate.CertifiedOptSpec := FrontierRL.ScoringRegret575.Certificate.checkedCertifiedOpt
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedCertifiedOpt
example : FrontierRL.ScoringRegret575.Certificate.TapeConcentrationSpec := FrontierRL.ScoringRegret575.Certificate.checkedTapeConcentration
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedTapeConcentration
example : FrontierRL.ScoringRegret575.Certificate.Theorem1UpperBoundSpec := FrontierRL.ScoringRegret575.Certificate.checkedTheorem1UpperBound
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedTheorem1UpperBound
example : FrontierRL.ScoringRegret575.Certificate.Theorem2LowerBoundSpec := FrontierRL.ScoringRegret575.Certificate.checkedTheorem2LowerBound
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedTheorem2LowerBound
example : FrontierRL.ScoringRegret575.Certificate.SharpMinimaxResolutionSpec := FrontierRL.ScoringRegret575.Certificate.checkedSharpMinimaxResolution
#print axioms FrontierRL.ScoringRegret575.Certificate.checkedSharpMinimaxResolution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite-memory POMDP control (FRL-787)

The propositions below concern a sufficient filter bound, positive-kernel
geometry, loss recursions, and explicit finite examples. The manuscript
gives their interpretations as controllers and channels. The general
rate-distortion law for arbitrary controlled POMDPs remains open.
-/

open scoped BigOperators

namespace H17_01
open Finset Real Function

lemma mll {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := mul_le_mul_of_nonneg_left h hc
lemma mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h hc
lemma sum_const_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) (h : ∀ i ∈ s, f i = c) :
    ∑ i ∈ s, f i = (s.card : ℝ) * c := by rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
lemma sum_compl_split {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    ∑ i, f i = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, f i := by rw [← sum_union disjoint_compl_right, union_compl]

/-! ## Section 1: Proposition 1 — Limits of the sufficient condition `γ * Λ_δ < 1` -/

section Prop1

noncomputable def pObs {S Y : Type*} [Fintype S] (O : S → Y → ℝ) (ν : S → ℝ) (y : Y) : ℝ :=
  ∑ s : S, O s y * ν s

noncomputable def tvDist {S : Type*} [Fintype S] (μ ν : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : S, |μ s - ν s|

noncomputable def gammaStar (M : ℝ) : ℝ :=
  (Real.sqrt (4 * M ^ 2 + 12 * M + 1) - (2 * M + 1)) / (4 * M)

lemma pObs_pos_iff {S Y : Type*} [Fintype S] (O : S → Y → ℝ) (ν : S → ℝ)
    (hO : ∀ s y, 0 ≤ O s y) (hν : ∀ s, 0 < ν s) (y : Y) :
    0 < pObs O ν y ↔ ∃ s : S, 0 < O s y := by
  constructor
  · intro hp; by_contra h; push_neg at h
    have hz : pObs O ν y = 0 := Finset.sum_eq_zero fun s _ => by
      rw [le_antisymm (h s) (hO s y), zero_mul]
    linarith
  · rintro ⟨s₀, hs₀⟩
    exact Finset.sum_pos' (fun s _ => mul_nonneg (hO s y) (le_of_lt (hν s)))
      ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀ (hν s₀)⟩

lemma sum_pObs_feasible {S Y : Type*} [Fintype S] [Fintype Y] [DecidableEq Y]
    (O : S → Y → ℝ) (ν : S → ℝ)
    (hO : ∀ s y, 0 ≤ O s y) (hOs : ∀ s, ∑ y : Y, O s y = 1)
    (hν : ∀ s, 0 < ν s) (hνs : ∑ s : S, ν s = 1)
    (F : Finset Y) (hFd : ∀ y, y ∈ F ↔ ∃ s : S, 0 < O s y) :
    ∑ y ∈ F, pObs O ν y = 1 := by
  have hz : ∀ y ∉ F, pObs O ν y = 0 := fun y hy =>
    le_antisymm (not_lt.1 fun h => hy ((hFd y).2 ((pObs_pos_iff O ν hO hν y).1 h)))
      (Finset.sum_nonneg fun s _ => mul_nonneg (hO s y) (le_of_lt (hν s)))
  rw [Finset.sum_subset (Finset.subset_univ F) (fun y _ hy => hz y hy)]
  unfold pObs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hOs, one_mul]; exact hνs

lemma exists_le_inv_card_of_sum_eq_one {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (p : ι → ℝ) (hsum : ∑ i ∈ F, p i = 1) : ∃ i ∈ F, p i ≤ 1 / (F.card : ℝ) := by
  by_contra h; push_neg at h
  have hc : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 hF.card_pos
  have hlt := Finset.sum_lt_sum_of_nonempty hF h
  rw [Finset.sum_const, nsmul_eq_mul, hsum, mul_one_div_cancel (ne_of_gt hc)] at hlt
  linarith

def prop1_regularized_threshold_stmt : Prop :=
  ∀ {S Y : Type*} [Fintype S] [Fintype Y] [DecidableEq Y]
    (O : S → Y → ℝ) (ν : S → ℝ) (F : Finset Y) (hF : F.Nonempty),
    (∀ s y, 0 ≤ O s y) → (∀ s, ∑ y : Y, O s y = 1) →
    (∀ s, 0 < ν s) → (∑ s : S, ν s = 1) →
    (∀ y, y ∈ F ↔ ∃ s : S, 0 < O s y) → 2 ≤ F.card →
    ∀ (δ γ : ℝ), 0 < δ → δ ≤ 1 → 0 < γ →
    let Λ_δ := F.sup' hF (fun y => 2 * (1 - δ) / (δ * pObs O ν y))
    (2 * (F.card : ℝ) * (1 - δ) / δ ≤ Λ_δ) ∧
    (γ * Λ_δ < 1 → 2 * γ * (F.card : ℝ) / (1 + 2 * γ * (F.card : ℝ)) < δ) ∧
    (δ = 1 / 50 → 98 * (F.card : ℝ) ≤ Λ_δ ∧ (1 / (98 * (F.card : ℝ)) ≤ γ → 1 ≤ γ * Λ_δ))

theorem prop1_regularized_threshold : prop1_regularized_threshold_stmt := by
  intro S Y _ _ _ O ν F hF hO hOs hν hνs hFd hcard δ γ hδ hδ1 hγ
  dsimp only
  obtain ⟨y₀, hy₀, hp_le⟩ := exists_le_inv_card_of_sum_eq_one F hF (pObs O ν)
    (sum_pObs_feasible O ν hO hOs hν hνs F hFd)
  have hp : 0 < pObs O ν y₀ := (pObs_pos_iff O ν hO hν y₀).2 ((hFd y₀).1 hy₀)
  have hM : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hcard)
  have hΛ : 2 * (F.card : ℝ) * (1 - δ) / δ ≤
      F.sup' hF (fun y => 2 * (1 - δ) / (δ * pObs O ν y)) := by
    have hstep : 2 * (F.card : ℝ) * (1 - δ) / δ ≤ 2 * (1 - δ) / (δ * pObs O ν y₀) := by
      have h3 := div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 * (1 - δ)) (mul_pos hδ hp)
        (mul_le_mul_of_nonneg_left hp_le (le_of_lt hδ))
      have heq : 2 * (1 - δ) / (δ * (1 / (F.card : ℝ))) = 2 * (F.card : ℝ) * (1 - δ) / δ := by
        field_simp
      linarith
    exact le_trans hstep (Finset.le_sup' (f := fun y => 2 * (1 - δ) / (δ * pObs O ν y)) hy₀)
  refine ⟨hΛ, ?_, ?_⟩
  · intro hlt
    have h1 : γ * (2 * (F.card : ℝ) * (1 - δ) / δ) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hΛ (le_of_lt hγ)) hlt
    have h2 : γ * (2 * (F.card : ℝ) * (1 - δ)) < δ := by
      have := mul_lt_mul_of_pos_right h1 hδ; field_simp at this; linarith
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  · rintro rfl
    have h98 : 98 * (F.card : ℝ) ≤
        F.sup' hF (fun y => 2 * (1 - (1 / 50 : ℝ)) / ((1 / 50 : ℝ) * pObs O ν y)) := by
      linarith [show 2 * (F.card : ℝ) * (1 - (1 / 50 : ℝ)) / (1 / 50 : ℝ) = 98 * (F.card : ℝ) by ring]
    refine ⟨h98, fun hγge => ?_⟩
    have h1 : 1 ≤ γ * (98 * (F.card : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hγge (by positivity : (0 : ℝ) ≤ 98 * (F.card : ℝ))
      rwa [one_div_mul_cancel (by positivity)] at this
    exact le_trans h1 (mul_le_mul_of_nonneg_left h98 (le_of_lt hγ))

def prop1_exact_impossibility_stmt : Prop :=
  ∀ {Y : Type*} (F_z : Finset Y) (p : Y → ℝ) (ρ Λ : ℝ),
    2 ≤ F_z.card → (∑ y ∈ F_z, p y = 1) → 0 ≤ ρ →
    (∀ y ∈ F_z, ρ < p y) → (∀ y ∈ F_z, 2 / (p y - ρ) ≤ Λ) →
    (2 * (F_z.card : ℝ) ≤ Λ ∧ (4 : ℝ) ≤ Λ) ∧
    (∀ γ : ℝ, 1 / (2 * (F_z.card : ℝ)) ≤ γ → 1 ≤ γ * Λ) ∧
    (∀ γ : ℝ, (1 / 4 : ℝ) ≤ γ → 1 ≤ γ * Λ)

theorem prop1_exact_impossibility : prop1_exact_impossibility_stmt := by
  intro Y F_z p ρ Λ hcard hsum hρ hρlt hΛ
  have hF : F_z.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨y₀, hy₀, hp_le⟩ := exists_le_inv_card_of_sum_eq_one F_z hF p hsum
  have hM_ge : (2 : ℝ) ≤ (F_z.card : ℝ) := by exact_mod_cast hcard
  have hM_pos : (0 : ℝ) < (F_z.card : ℝ) := by linarith
  have h2M : 2 * (F_z.card : ℝ) ≤ Λ := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (sub_pos.2 (hρlt y₀ hy₀)) (by linarith : p y₀ - ρ ≤ 1 / (F_z.card : ℝ))
    have h2 : 2 / (1 / (F_z.card : ℝ)) = 2 * (F_z.card : ℝ) := by field_simp
    linarith [hΛ y₀ hy₀]
  refine ⟨⟨h2M, by linarith⟩, fun γ hγ => ?_, fun γ hγ => by nlinarith⟩
  have h1 : 1 ≤ γ * (2 * (F_z.card : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hγ (by positivity : (0 : ℝ) ≤ 2 * (F_z.card : ℝ))
    rwa [one_div_mul_cancel (by positivity)] at this
  exact le_trans h1 (mul_le_mul_of_nonneg_left h2M (le_of_lt (lt_of_lt_of_le (by positivity) hγ)))

lemma gammaStar_quad_root (M : ℝ) (hM : 0 < M) :
    2 * M * (gammaStar M) ^ 2 + (2 * M + 1) * gammaStar M - 1 = 0 := by
  unfold gammaStar
  set r := Real.sqrt (4 * M ^ 2 + 12 * M + 1)
  have hsq : r ^ 2 = 4 * M ^ 2 + 12 * M + 1 := Real.sq_sqrt (by nlinarith)
  have hMne : 4 * M ≠ 0 := by positivity
  field_simp [hMne]
  nlinarith [hsq]

lemma gammaStar_pos (M : ℝ) (hM : 0 < M) : 0 < gammaStar M := by
  unfold gammaStar
  apply div_pos _ (by positivity)
  have hsqrt : 2 * M + 1 < Real.sqrt (4 * M ^ 2 + 12 * M + 1) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * M + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

lemma quad_pos_of_gt_gammaStar (M γ : ℝ) (hM : 0 < M) (hγ : gammaStar M < γ) :
    0 < 2 * M * γ ^ 2 + (2 * M + 1) * γ - 1 := by
  have hroot := gammaStar_quad_root M hM
  have hpos := gammaStar_pos M hM
  have hfac : 2 * M * γ ^ 2 + (2 * M + 1) * γ - 1 =
      (γ - gammaStar M) * (2 * M * (γ + gammaStar M) + (2 * M + 1)) := by
    linarith [hroot, show (γ - gammaStar M) * (2 * M * (γ + gammaStar M) + (2 * M + 1)) =
      (2 * M * γ ^ 2 + (2 * M + 1) * γ - 1) -
      (2 * M * (gammaStar M) ^ 2 + (2 * M + 1) * gammaStar M - 1) by ring]
  rw [hfac]; exact mul_pos (sub_pos.2 hγ) (by nlinarith)

lemma gammaStar_le_gammaStar_two (M : ℝ) (hM : 2 ≤ M) : gammaStar M ≤ gammaStar 2 := by
  by_contra h; push_neg at h
  have hrootM := gammaStar_quad_root M (by linarith)
  have hlt := quad_pos_of_gt_gammaStar 2 (gammaStar M) (by norm_num) h
  nlinarith [sq_nonneg (gammaStar M), gammaStar_pos M (by linarith)]

def prop1_vacuity_threshold_stmt : Prop :=
  (gammaStar 2 = (Real.sqrt 41 - 5) / 8) ∧
  ((1753 / 10000 : ℝ) < gammaStar 2 ∧ gammaStar 2 < 1754 / 10000) ∧
  (∀ {S Y : Type*} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
    (O : S → Y → ℝ) (ν : S → ℝ) (F : Finset Y) (hF : F.Nonempty)
    (y₀ : Y) (c R_max δ γ β_δ : ℝ),
    2 ≤ Fintype.card S → 2 ≤ F.card →
    (∀ s y, 0 ≤ O s y) → (∀ s, ∑ y : Y, O s y = 1) →
    (∀ s, 0 < ν s) → (∑ s : S, ν s = 1) →
    (∀ y, y ∈ F ↔ ∃ s : S, 0 < O s y) →
    0 < c → (∀ s, O s y₀ = c) →
    0 < R_max → 0 < δ → δ ≤ 1 → 0 < γ → γ < 1 →
    (∀ s₁ : S, tvDist (fun s => if s = s₁ then 1 else 0)
        (fun s => (1 - δ) * (if s = s₁ then 1 else 0) + δ * ν s) ≤ β_δ) →
    let Λ_δ := F.sup' hF (fun y => 2 * (1 - δ) / (δ * pObs O ν y))
    (δ * (1 - 1 / (Fintype.card S : ℝ)) ≤ β_δ ∧ δ / 2 ≤ β_δ) ∧
    (gammaStar (F.card : ℝ) < γ →
      (γ * Λ_δ < 1 → R_max / (1 - γ) < 4 * R_max * β_δ / (1 - γ) ^ 2) ∧
      (4 * R_max * β_δ / (1 - γ) ^ 2 ≤ R_max / (1 - γ) → 1 ≤ γ * Λ_δ)) ∧
    ((1754 / 10000 : ℝ) ≤ γ →
      (γ * Λ_δ < 1 → R_max / (1 - γ) < 4 * R_max * β_δ / (1 - γ) ^ 2) ∧
      (4 * R_max * β_δ / (1 - γ) ^ 2 ≤ R_max / (1 - γ) → 1 ≤ γ * Λ_δ)))

theorem prop1_vacuity_threshold : prop1_vacuity_threshold_stmt := by
  have hg2_eq : gammaStar 2 = (Real.sqrt 41 - 5) / 8 := by unfold gammaStar; norm_num
  have hg2_bounds : (1753 / 10000 : ℝ) < gammaStar 2 ∧ gammaStar 2 < 1754 / 10000 := by
    rw [hg2_eq]
    constructor
    · have : (64024 / 10000 : ℝ) < Real.sqrt 41 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64024 / 10000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · have : Real.sqrt 41 < (64032 / 10000 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64032 / 10000)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
  refine ⟨hg2_eq, hg2_bounds, ?_⟩
  intro S Y _ _ _ _ O ν F hF y₀ c R_max δ γ β_δ hS_card hF_card hO hOs hν hνs hFd
    _hc _hy₀ hR hδ hδ1 hγ hγ1 hβ
  dsimp only
  have hS_ne : (Finset.univ : Finset S).Nonempty := Finset.card_pos.1 (by rw [Finset.card_univ]; omega)
  obtain ⟨s₁, _, hν_le⟩ := exists_le_inv_card_of_sum_eq_one Finset.univ hS_ne ν hνs
  have hν_le1 : ν s₁ ≤ 1 := by
    have hcard_ge : (1 : ℝ) ≤ ((Finset.univ : Finset S).card : ℝ) := by
      have : 1 ≤ Fintype.card S := by omega
      simpa using (Nat.cast_le (α := ℝ).2 this)
    linarith [div_le_one_of_le₀ hcard_ge (by positivity : (0 : ℝ) ≤ ((Finset.univ : Finset S).card : ℝ))]
  have htv_eq : tvDist (fun s => if s = s₁ then 1 else 0)
      (fun s => (1 - δ) * (if s = s₁ then 1 else 0) + δ * ν s) = δ * (1 - ν s₁) := by
    unfold tvDist
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₁)]
    have hdiag : |(if s₁ = s₁ then (1 : ℝ) else 0) -
        ((1 - δ) * (if s₁ = s₁ then 1 else 0) + δ * ν s₁)| = δ * (1 - ν s₁) := by
      simp only [↓reduceIte]
      rw [show (1 : ℝ) - ((1 - δ) * 1 + δ * ν s₁) = δ * (1 - ν s₁) by ring]
      exact abs_of_nonneg (mul_nonneg (le_of_lt hδ) (by linarith))
    have hoff : ∑ s ∈ Finset.univ.erase s₁, |(if s = s₁ then (1 : ℝ) else 0) -
        ((1 - δ) * (if s = s₁ then 1 else 0) + δ * ν s)| = δ * (1 - ν s₁) := by
      have h1 : ∑ s ∈ Finset.univ.erase s₁, |(if s = s₁ then (1 : ℝ) else 0) -
          ((1 - δ) * (if s = s₁ then 1 else 0) + δ * ν s)| =
          ∑ s ∈ Finset.univ.erase s₁, δ * ν s := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hne : s ≠ s₁ := (Finset.mem_erase.1 hs).1
        simp only [hne, ↓reduceIte, mul_zero, zero_add, zero_sub, abs_neg]
        exact abs_of_pos (mul_pos hδ (hν s))
      rw [h1, ← Finset.mul_sum]
      have h4 : ∑ s ∈ Finset.univ.erase s₁, ν s = 1 - ν s₁ := by
        linarith [Finset.add_sum_erase Finset.univ ν (Finset.mem_univ s₁)]
      rw [h4]
    rw [hdiag, hoff]; ring
  have hβ1 : δ * (1 - 1 / (Fintype.card S : ℝ)) ≤ β_δ := by
    have := hβ s₁; rw [htv_eq] at this
    rw [Finset.card_univ] at hν_le; nlinarith
  have hβ2 : δ / 2 ≤ β_δ := by
    have hSc : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS_card
    nlinarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hSc]
  have hcore : gammaStar (F.card : ℝ) < γ →
      γ * F.sup' hF (fun y => 2 * (1 - δ) / (δ * pObs O ν y)) < 1 →
        R_max / (1 - γ) < 4 * R_max * β_δ / (1 - γ) ^ 2 := by
    intro hγ_gt hlt
    have hδ_gt := (prop1_regularized_threshold O ν F hF hO hOs hν hνs hFd hF_card
      δ γ hδ hδ1 hγ).2.1 hlt
    have hM_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hF_card)
    have hquad := quad_pos_of_gt_gammaStar (F.card : ℝ) γ hM_pos hγ_gt
    have h1g : 0 < 1 - γ := sub_pos.2 hγ1
    have hden : 0 < 1 + 2 * γ * (F.card : ℝ) := by positivity
    have hmul_gt : 1 < 4 * γ * (F.card : ℝ) / ((1 - γ) * (1 + 2 * γ * (F.card : ℝ))) := by
      rw [one_lt_div (mul_pos h1g hden)]; nlinarith
    have h4β : 4 * γ * (F.card : ℝ) / (1 + 2 * γ * (F.card : ℝ)) < 4 * β_δ := by
      have : 2 * (2 * γ * (F.card : ℝ) / (1 + 2 * γ * (F.card : ℝ))) < 2 * δ := by linarith
      linarith [show 2 * (2 * γ * (F.card : ℝ) / (1 + 2 * γ * (F.card : ℝ))) =
        4 * γ * (F.card : ℝ) / (1 + 2 * γ * (F.card : ℝ)) by ring]
    have hdiv_lt : 1 < 4 * β_δ / (1 - γ) := by
      have hstep : 4 * γ * (F.card : ℝ) / ((1 - γ) * (1 + 2 * γ * (F.card : ℝ))) =
          (4 * γ * (F.card : ℝ) / (1 + 2 * γ * (F.card : ℝ))) / (1 - γ) := by
        rw [div_div, mul_comm (1 + 2 * γ * (F.card : ℝ)) (1 - γ)]
      rw [hstep] at hmul_gt
      exact lt_trans hmul_gt (div_lt_div_of_pos_right h4β h1g)
    have hfinal := mul_lt_mul_of_pos_left hdiv_lt (div_pos hR h1g)
    have hrhs : R_max / (1 - γ) * (4 * β_δ / (1 - γ)) = 4 * R_max * β_δ / (1 - γ) ^ 2 := by
      rw [div_mul_div_comm, ← sq]; ring
    linarith
  refine ⟨⟨hβ1, hβ2⟩, fun hγ_gt => ⟨hcore hγ_gt, fun hle => not_lt.1 fun hlt => not_lt.2 hle (hcore hγ_gt hlt)⟩, ?_⟩
  intro hγ_ge
  have hγ_gt : gammaStar (F.card : ℝ) < γ :=
    lt_of_le_of_lt (gammaStar_le_gammaStar_two (F.card : ℝ) (by exact_mod_cast hF_card))
      (lt_of_lt_of_le hg2_bounds.2 hγ_ge)
  exact ⟨hcore hγ_gt, fun hle => not_lt.1 fun hlt => not_lt.2 hle (hcore hγ_gt hlt)⟩

end Prop1

/-! ## Section 2: Lemma 1, Theorem 1(a–b), and Corollary 1.1 -/

section HilbertBirkhoff

noncomputable def hilbertMetricOn {S : Type*} (U : Finset S) (hU : U.Nonempty)
    (b b' : S → ℝ) : ℝ :=
  Real.log (U.sup' hU (fun s => b s / b' s) / U.inf' hU (fun s => b s / b' s))

noncomputable def hilbertMetric {S : Type*} [Fintype S] [Nonempty S] (b b' : S → ℝ) : ℝ :=
  hilbertMetricOn Finset.univ Finset.univ_nonempty b b'

noncomputable def bayesUpdate {S : Type*} [Fintype S] (lik b : S → ℝ) (s : S) : ℝ :=
  (lik s * b s) / (∑ u : S, lik u * b u)

noncomputable def pushforward {S : Type*} [Fintype S] (P : S → S → ℝ) (b : S → ℝ) (s' : S) : ℝ :=
  ∑ s : S, b s * P s s'

noncomputable def projDiam {S : Type*} [Fintype S] [Nonempty S] (P : S → S → ℝ) : ℝ :=
  (Finset.univ : Finset (S × S × S × S)).sup' Finset.univ_nonempty
    (fun q => Real.log ((P q.1 q.2.2.1 * P q.2.1 q.2.2.2) / (P q.1 q.2.2.2 * P q.2.1 q.2.2.1)))

noncomputable def jointProjDiam {A S : Type*} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    (P : A → S → S → ℝ) : ℝ :=
  (Finset.univ : Finset (A × A × S × S × S × S)).sup' Finset.univ_nonempty
    (fun q => Real.log ((P q.1 q.2.2.1 q.2.2.2.2.1 * P q.2.1 q.2.2.2.1 q.2.2.2.2.2) /
      (P q.1 q.2.2.1 q.2.2.2.2.2 * P q.2.1 q.2.2.2.1 q.2.2.2.2.1)))

lemma hilbertMetricOn_nonneg {S : Type*} (U : Finset S) (hU : U.Nonempty)
    (b b' : S → ℝ) (hb : ∀ s ∈ U, 0 < b s) (hb' : ∀ s ∈ U, 0 < b' s) :
    0 ≤ hilbertMetricOn U hU b b' := by
  unfold hilbertMetricOn
  obtain ⟨s₀, hs₀⟩ := hU
  have hinf : 0 < U.inf' ⟨s₀, hs₀⟩ (fun s => b s / b' s) :=
    (Finset.lt_inf'_iff _).2 fun s hs => div_pos (hb s hs) (hb' s hs)
  have hle : U.inf' ⟨s₀, hs₀⟩ (fun s => b s / b' s) ≤ U.sup' ⟨s₀, hs₀⟩ (fun s => b s / b' s) :=
    le_trans (Finset.inf'_le (f := fun s => b s / b' s) hs₀) (Finset.le_sup' (f := fun s => b s / b' s) hs₀)
  exact Real.log_nonneg ((one_le_div hinf).2 hle)

lemma hilbertMetricOn_le_of_ratio_bound {S : Type*} (U : Finset S) (hU : U.Nonempty)
    (b b' : S → ℝ) (hb : ∀ s ∈ U, 0 < b s) (hb' : ∀ s ∈ U, 0 < b' s) (C : ℝ)
    (hC : ∀ s ∈ U, ∀ s' ∈ U, (b s / b' s) / (b s' / b' s') ≤ Real.exp C) :
    hilbertMetricOn U hU b b' ≤ C := by
  unfold hilbertMetricOn
  have hinf : 0 < U.inf' hU (fun s => b s / b' s) :=
    (Finset.lt_inf'_iff _).2 fun s hs => div_pos (hb s hs) (hb' s hs)
  obtain ⟨s₀, hs₀⟩ := hU
  have hsup : 0 < U.sup' ⟨s₀, hs₀⟩ (fun s => b s / b' s) :=
    lt_of_lt_of_le (div_pos (hb s₀ hs₀) (hb' s₀ hs₀)) (Finset.le_sup' (f := fun s => b s / b' s) hs₀)
  obtain ⟨s₁, hs₁, h1⟩ := Finset.exists_mem_eq_sup' ⟨s₀, hs₀⟩ (fun s => b s / b' s)
  obtain ⟨s₂, hs₂, h2⟩ := Finset.exists_mem_eq_inf' ⟨s₀, hs₀⟩ (fun s => b s / b' s)
  rw [Real.log_le_iff_le_exp (div_pos hsup hinf), h1, h2]
  exact hC s₁ hs₁ s₂ hs₂

lemma hasDerivAt_sinh_local (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h : Real.sinh = fun u => (Real.exp u - Real.exp (-u)) / 2 := funext Real.sinh_eq
  rw [h, Real.cosh_eq]
  have hneg : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-x)) x := by
    simpa using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  convert ((Real.hasDerivAt_exp x).sub hneg).div_const (2 : ℝ) using 1; ring

lemma hasDerivAt_cosh_local (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h : Real.cosh = fun u => (Real.exp u + Real.exp (-u)) / 2 := funext Real.cosh_eq
  rw [h, Real.sinh_eq]
  have hneg : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-x)) x := by
    simpa using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  simpa [sub_eq_add_neg] using ((Real.hasDerivAt_exp x).add hneg).div_const (2 : ℝ)

lemma hasDerivAt_tanh_local (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have h : Real.tanh = fun u => Real.sinh u / Real.cosh u := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  have hne : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  convert (hasDerivAt_sinh_local x).div (hasDerivAt_cosh_local x) hne using 1
  have hp := Real.cosh_sq_sub_sinh_sq x
  field_simp; linarith

lemma tanh_eq_exp_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp := Real.exp_pos x
  rw [show Real.exp (2 * x) = Real.exp x * Real.exp x by rw [two_mul, Real.exp_add], Real.exp_neg]
  field_simp

lemma tanh_le_self_of_nonneg (x : ℝ) (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hd : ∀ t, HasDerivAt f (t * Real.sinh t) t := fun t => by
    convert ((hasDerivAt_id t).mul (hasDerivAt_cosh_local t)).sub (hasDerivAt_sinh_local t) using 1
    simp [id]
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt).continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [interior_Ici] at ht; rw [(hd t).deriv]
        have hs : 0 ≤ Real.sinh t := by
          rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (by linarith [Set.mem_Ioi.1 ht] : -t ≤ t)]
        exact mul_nonneg (le_of_lt (Set.mem_Ioi.1 ht)) hs
  have := hmono Set.left_mem_Ici hx hx
  simp only [f, zero_mul, Real.sinh_zero, sub_self] at this; linarith

def lemma1_exact_bayes_nonexpansive_stmt : Prop :=
  ∀ {S : Type*} [Fintype S] [DecidableEq S] (U : Finset S) (hU : U.Nonempty)
    (b b' lik : S → ℝ),
    (∀ s ∈ U, 0 < b s ∧ 0 < b' s) →
    (∀ s ∉ U, b s = 0 ∧ b' s = 0) →
    (∀ s, 0 ≤ lik s) →
    ((0 < ∑ s : S, lik s * b s ↔ 0 < ∑ s : S, lik s * b' s) ∧
    (0 < ∑ s : S, lik s * b s →
      ∃ hUy : (U.filter (fun s => 0 < lik s)).Nonempty,
        (∀ s ∈ U.filter (fun s => 0 < lik s),
          0 < bayesUpdate lik b s ∧ 0 < bayesUpdate lik b' s) ∧
        (∀ s ∉ U.filter (fun s => 0 < lik s),
          bayesUpdate lik b s = 0 ∧ bayesUpdate lik b' s = 0) ∧
        hilbertMetricOn (U.filter (fun s => 0 < lik s)) hUy
          (bayesUpdate lik b) (bayesUpdate lik b') ≤ hilbertMetricOn U hU b b'))

theorem lemma1_exact_bayes_nonexpansive : lemma1_exact_bayes_nonexpansive_stmt := by
  intro S _ _ U hU b b' lik hpos hzero hlik
  have haux : ∀ f : S → ℝ, (∀ s ∈ U, 0 < f s) → (∀ s ∉ U, f s = 0) →
      (0 < ∑ s : S, lik s * f s ↔ ∃ s ∈ U, 0 < lik s) := by
    intro f hfp hfz
    constructor
    · intro hs; by_contra h; push_neg at h
      have : ∑ s : S, lik s * f s = 0 := Finset.sum_eq_zero fun s _ => by
        by_cases hU' : s ∈ U
        · rw [le_antisymm (h s hU') (hlik s), zero_mul]
        · rw [hfz s hU', mul_zero]
      linarith
    · rintro ⟨s₀, hs₀, hl⟩
      refine Finset.sum_pos' (fun s _ => ?_) ⟨s₀, Finset.mem_univ s₀, mul_pos hl (hfp s₀ hs₀)⟩
      by_cases hU' : s ∈ U
      · exact mul_nonneg (hlik s) (le_of_lt (hfp s hU'))
      · simp [hfz s hU']
  have hiff : 0 < ∑ s : S, lik s * b s ↔ 0 < ∑ s : S, lik s * b' s := by
    rw [haux b (fun s hs => (hpos s hs).1) (fun s hs => (hzero s hs).1),
        haux b' (fun s hs => (hpos s hs).2) (fun s hs => (hzero s hs).2)]
  refine ⟨hiff, fun hZ1 => ?_⟩
  have hZ2 : 0 < ∑ s : S, lik s * b' s := hiff.1 hZ1
  obtain ⟨s₀, hs₀U, hls₀⟩ := (haux b (fun s hs => (hpos s hs).1) (fun s hs => (hzero s hs).1)).1 hZ1
  have hUy : (U.filter (fun s => 0 < lik s)).Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨hs₀U, hls₀⟩⟩
  refine ⟨hUy,
    fun s hs => ⟨div_pos (mul_pos (Finset.mem_filter.1 hs).2 (hpos s (Finset.mem_filter.1 hs).1).1) hZ1,
      div_pos (mul_pos (Finset.mem_filter.1 hs).2 (hpos s (Finset.mem_filter.1 hs).1).2) hZ2⟩,
    fun s hs => ?_, ?_⟩
  · unfold bayesUpdate
    by_cases hsU : s ∈ U
    · have hl0 : lik s = 0 := le_antisymm (not_lt.1 fun h => hs (Finset.mem_filter.2 ⟨hsU, h⟩)) (hlik s)
      simp [hl0]
    · simp [(hzero s hsU).1, (hzero s hsU).2]
  · apply hilbertMetricOn_le_of_ratio_bound _ hUy (bayesUpdate lik b) (bayesUpdate lik b')
      (fun s hs => div_pos (mul_pos (Finset.mem_filter.1 hs).2 (hpos s (Finset.mem_filter.1 hs).1).1) hZ1)
      (fun s hs => div_pos (mul_pos (Finset.mem_filter.1 hs).2 (hpos s (Finset.mem_filter.1 hs).1).2) hZ2)
    intro s hs s' hs'
    have hsU := (Finset.mem_filter.1 hs).1; have hs'U := (Finset.mem_filter.1 hs').1
    have hls : lik s ≠ 0 := ne_of_gt (Finset.mem_filter.1 hs).2
    have hls' : lik s' ≠ 0 := ne_of_gt (Finset.mem_filter.1 hs').2
    have hZ1' : ∑ u : S, lik u * b u ≠ 0 := ne_of_gt hZ1
    have hZ2' : ∑ u : S, lik u * b' u ≠ 0 := ne_of_gt hZ2
    have hcancel : (bayesUpdate lik b s / bayesUpdate lik b' s) /
        (bayesUpdate lik b s' / bayesUpdate lik b' s') = (b s / b' s) / (b s' / b' s') := by
      unfold bayesUpdate; field_simp
    rw [hcancel]
    have hinf : 0 < U.inf' hU (fun u => b u / b' u) :=
      (Finset.lt_inf'_iff _).2 fun u hu => div_pos (hpos u hu).1 (hpos u hu).2
    have hsup : 0 < U.sup' hU (fun u => b u / b' u) :=
      lt_of_lt_of_le (div_pos (hpos s hsU).1 (hpos s hsU).2) (Finset.le_sup' (f := fun u => b u / b' u) hsU)
    unfold hilbertMetricOn; rw [Real.exp_log (div_pos hsup hinf)]
    exact div_le_div₀ (le_of_lt hsup) (Finset.le_sup' (f := fun u => b u / b' u) hsU)
      hinf (Finset.inf'_le (f := fun u => b u / b' u) hs'U)

def lemma1_tv_le_tanh_hilbert_stmt : Prop :=
  ∀ {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S] (μ ν : S → ℝ),
    (∀ s, 0 < μ s) → (∀ s, 0 < ν s) → (∑ s : S, μ s = 1) → (∑ s : S, ν s = 1) →
    tvDist μ ν ≤ Real.tanh (hilbertMetric μ ν / 4) ∧
    Real.tanh (hilbertMetric μ ν / 4) ≤ hilbertMetric μ ν / 4

theorem lemma1_tv_le_tanh_hilbert : lemma1_tv_le_tanh_hilbert_stmt := by
  intro S _ _ _ μ ν hμ hν hμs hνs
  have hh_nn : 0 ≤ hilbertMetric μ ν :=
    hilbertMetricOn_nonneg Finset.univ Finset.univ_nonempty μ ν (fun s _ => hμ s) (fun s _ => hν s)
  refine ⟨?_, tanh_le_self_of_nonneg _ (by linarith)⟩
  let f : S → ℝ := fun s => μ s / ν s
  set M := (Finset.univ : Finset S).sup' Finset.univ_nonempty f
  set m := (Finset.univ : Finset S).inf' Finset.univ_nonempty f
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).2 fun s _ => div_pos (hμ s) (hν s)
  have hm_le_M : m ≤ M := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact le_trans (Finset.inf'_le (f := f) (Finset.mem_univ s₀)) (Finset.le_sup' (f := f) (Finset.mem_univ s₀))
  have hm_le1 : m ≤ 1 := by
    by_contra h; push_neg at h
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ =>
      (one_lt_div (hν s)).1 (lt_of_lt_of_le h (Finset.inf'_le (f := f) (Finset.mem_univ s)))
    linarith
  have h1_le_M : 1 ≤ M := by
    by_contra h; push_neg at h
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ =>
      (div_lt_one (hν s)).1 (lt_of_le_of_lt (Finset.le_sup' (f := f) (Finset.mem_univ s)) h)
    linarith
  by_cases hEq : M = m
  · have hμν : μ = ν := funext fun s => by
      have h1 : m ≤ μ s / ν s := Finset.inf'_le (f := f) (Finset.mem_univ s)
      have h2 : μ s / ν s ≤ M := Finset.le_sup' (f := f) (Finset.mem_univ s)
      have hm1 : m = 1 := le_antisymm hm_le1 (hEq ▸ h1_le_M)
      exact (div_eq_one_iff_eq (ne_of_gt (hν s))).1 (le_antisymm (by linarith) (by linarith))
    subst hμν; simp only [tvDist, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
    rw [tanh_eq_exp_ratio]
    exact div_nonneg (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * (hilbertMetric μ μ / 4))]) (by positivity)
  · have hm_lt_M : m < M := lt_of_le_of_ne hm_le_M (Ne.symm hEq)
    set Vp := (Finset.univ : Finset S).filter (fun s => ν s ≤ μ s)
    set Vm := (Finset.univ : Finset S).filter (fun s => ¬ (ν s ≤ μ s))
    have hdisj : Disjoint Vp Vm := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
    have hunion : Vp ∪ Vm = Finset.univ := Finset.filter_union_filter_neg_eq _ _
    have hpn : ∑ s ∈ Vp, (μ s - ν s) = ∑ s ∈ Vm, (ν s - μ s) := by
      have h0 : ∑ s ∈ Vp ∪ Vm, (μ s - ν s) = 0 := by
        rw [hunion, Finset.sum_sub_distrib, hμs, hνs, sub_self]
      rw [Finset.sum_union hdisj] at h0
      have hneg : ∑ s ∈ Vm, (μ s - ν s) = - ∑ s ∈ Vm, (ν s - μ s) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      linarith
    have htv_eq : tvDist μ ν = ∑ s ∈ Vp, (μ s - ν s) := by
      unfold tvDist
      rw [← hunion, Finset.sum_union hdisj]
      have hp : ∑ s ∈ Vp, |μ s - ν s| = ∑ s ∈ Vp, (μ s - ν s) :=
        Finset.sum_congr rfl fun s hs => abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 hs).2)
      have hm_s : ∑ s ∈ Vm, |μ s - ν s| = ∑ s ∈ Vm, (ν s - μ s) :=
        Finset.sum_congr rfl fun s hs => by
          rw [abs_of_neg (sub_neg.2 (not_le.1 (Finset.mem_filter.1 hs).2))]; ring
      rw [hp, hm_s, hpn]; ring
    set p := ∑ s ∈ Vp, ν s
    have hpc : ∑ s ∈ Vm, ν s = 1 - p := by
      have : ∑ s ∈ Vp ∪ Vm, ν s = 1 := by rw [hunion]; exact hνs
      rw [Finset.sum_union hdisj] at this; linarith
    have hbd1 : tvDist μ ν ≤ (M - 1) * p := by
      rw [htv_eq, mul_comm (M - 1) p, Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => by
        linarith [(div_le_iff₀ (hν s)).1 (Finset.le_sup' (f := f) (Finset.mem_univ s))]
    have hbd2 : tvDist μ ν ≤ (1 - m) * (1 - p) := by
      rw [htv_eq, hpn, ← hpc, mul_comm (1 - m), Finset.sum_mul]
      exact Finset.sum_le_sum fun s _ => by
        linarith [(le_div_iff₀ (hν s)).1 (Finset.inf'_le (f := f) (Finset.mem_univ s))]
    have hconv : tvDist μ ν ≤ (M - 1) * (1 - m) / (M - m) := by
      rw [le_div_iff₀ (sub_pos.2 hm_lt_M)]
      nlinarith [mul_le_mul_of_nonneg_left hbd1 (sub_nonneg.2 hm_le1),
                 mul_le_mul_of_nonneg_left hbd2 (sub_nonneg.2 h1_le_M)]
    set R := M / m
    have hR_pos : 0 < R := lt_trans zero_lt_one ((one_lt_div hm_pos).2 hm_lt_M)
    have hM_eq : M = R * m := (div_mul_cancel₀ M (ne_of_gt hm_pos)).symm
    set sr := Real.sqrt R
    have hsr_pos : 0 < sr := Real.sqrt_pos.2 hR_pos
    have hsqR : sr ^ 2 = R := Real.sq_sqrt (le_of_lt hR_pos)
    have hrat_le : (M - 1) * (1 - m) / (M - m) ≤ (sr - 1) / (sr + 1) := by
      rw [hM_eq, div_le_div_iff₀ (by nlinarith) (by linarith), ← hsqR]
      have hid : (sr - 1) * (sr ^ 2 * m - m) - (sr ^ 2 * m - 1) * (1 - m) * (sr + 1) =
          (sr + 1) * (sr * m - 1) ^ 2 := by ring
      have hnn : 0 ≤ (sr + 1) * (sr * m - 1) ^ 2 := by positivity
      linarith
    have htanh_eq : Real.tanh (hilbertMetric μ ν / 4) = (sr - 1) / (sr + 1) := by
      rw [tanh_eq_exp_ratio, show 2 * (hilbertMetric μ ν / 4) = Real.log R / 2 by
        unfold hilbertMetric hilbertMetricOn; ring]
      rw [show Real.exp (Real.log R / 2) = sr by
        dsimp [sr]; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hR_pos]; congr 1; ring]
    rw [htanh_eq]; exact le_trans hconv hrat_le

lemma birkhoff_scalar_ineq (D h : ℝ) (hD : 0 ≤ D) (hh : 0 ≤ h) :
    2 * Real.log ((Real.exp (h / 2 + D / 2) + 1) / (Real.exp (h / 2) + Real.exp (D / 2))) ≤
      Real.tanh (D / 4) * h := by
  let f : ℝ → ℝ := fun u =>
    Real.tanh (D / 4) * u -
      2 * (Real.log (Real.exp (u / 2 + D / 2) + 1) - Real.log (Real.exp (u / 2) + Real.exp (D / 2)))
  have hd : ∀ u, HasDerivAt f (Real.tanh (D / 4) -
      (Real.exp (u / 2 + D / 2) / (Real.exp (u / 2 + D / 2) + 1) -
       Real.exp (u / 2) / (Real.exp (u / 2) + Real.exp (D / 2)))) u := fun u => by
    have hl1 : HasDerivAt (fun t => t / 2 + D / 2) (1 / 2) u := by
      simpa using ((hasDerivAt_id u).div_const (2 : ℝ)).add_const (D / 2)
    have h1 : HasDerivAt (fun t => Real.log (Real.exp (t / 2 + D / 2) + 1))
        (Real.exp (u / 2 + D / 2) * (1 / 2) / (Real.exp (u / 2 + D / 2) + 1)) u := by
      have he : HasDerivAt (fun t => Real.exp (t / 2 + D / 2) + 1) (Real.exp (u / 2 + D / 2) * (1 / 2)) u :=
        (hl1.exp).add_const (1 : ℝ)
      exact he.log (by positivity)
    have hl2 : HasDerivAt (fun t => t / 2) (1 / 2) u := by
      simpa using (hasDerivAt_id u).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t => Real.log (Real.exp (t / 2) + Real.exp (D / 2)))
        (Real.exp (u / 2) * (1 / 2) / (Real.exp (u / 2) + Real.exp (D / 2))) u := by
      have he : HasDerivAt (fun t => Real.exp (t / 2) + Real.exp (D / 2)) (Real.exp (u / 2) * (1 / 2)) u :=
        (hl2.exp).add_const (Real.exp (D / 2))
      exact he.log (by positivity)
    convert ((hasDerivAt_id u).const_mul (Real.tanh (D / 4))).sub ((h1.sub h2).const_mul 2) using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun u => (hd u).continuousAt).continuousOn
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u _ => by
        rw [(hd u).deriv, tanh_eq_exp_ratio, show 2 * (D / 4) = D / 2 by ring, Real.exp_add]
        set a := Real.exp (u / 2); set b := Real.exp (D / 2)
        have ha : 0 < a := Real.exp_pos _; have hb : 1 ≤ b := Real.one_le_exp (by linarith)
        have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
        suffices a * b / (a * b + 1) - a / (a + b) ≤ (b - 1) / (b + 1) by linarith
        rw [show a * b / (a * b + 1) - a / (a + b) = a * (b ^ 2 - 1) / ((a * b + 1) * (a + b)) by
          field_simp; ring]
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have hid : (b - 1) * ((a * b + 1) * (a + b)) - a * (b ^ 2 - 1) * (b + 1) =
            (b - 1) * b * (a - 1) ^ 2 := by ring
        have hnn : 0 ≤ (b - 1) * b * (a - 1) ^ 2 := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hb0)) (sq_nonneg _)
        linarith
  have hge := hmono Set.left_mem_Ici hh hh
  simp only [f, mul_zero, zero_div, zero_add, Real.exp_zero, add_comm (1 : ℝ), sub_self] at hge
  rw [Real.log_div (by positivity) (by positivity)]; linarith

lemma projDiam_nonneg {S : Type*} [Fintype S] [Nonempty S] (P : S → S → ℝ) (hP : ∀ s s', 0 < P s s') :
    0 ≤ projDiam P := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have h := Finset.le_sup' (f := fun q : S × S × S × S =>
    Real.log ((P q.1 q.2.2.1 * P q.2.1 q.2.2.2) / (P q.1 q.2.2.2 * P q.2.1 q.2.2.1)))
    (Finset.mem_univ (s₀, s₀, s₀, s₀))
  rw [div_self (ne_of_gt (mul_pos (hP s₀ s₀) (hP s₀ s₀))), Real.log_one] at h
  exact h

lemma projDiam_cross_ratio {S : Type*} [Fintype S] [Nonempty S] (P : S → S → ℝ)
    (hP : ∀ s s', 0 < P s s') (s₁ s₂ s₁' s₂' : S) :
    P s₁ s₁' * P s₂ s₂' ≤ Real.exp (projDiam P) * (P s₁ s₂' * P s₂ s₁') := by
  have hle : Real.log ((P s₁ s₁' * P s₂ s₂') / (P s₁ s₂' * P s₂ s₁')) ≤ projDiam P :=
    Finset.le_sup' (f := fun q : S × S × S × S =>
      Real.log ((P q.1 q.2.2.1 * P q.2.1 q.2.2.2) / (P q.1 q.2.2.2 * P q.2.1 q.2.2.1)))
      (Finset.mem_univ (s₁, s₂, s₁', s₂'))
  exact (div_le_iff₀ (mul_pos (hP s₁ s₂') (hP s₂ s₁'))).1
    ((Real.log_le_iff_le_exp (div_pos (mul_pos (hP s₁ s₁') (hP s₂ s₂')) (mul_pos (hP s₁ s₂') (hP s₂ s₁')))).1 hle)

lemma birkhoff_quad_ineq (A0 A1 B0 B1 sR eDh : ℝ)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hsR : 1 ≤ sR) (heDh : 1 ≤ eDh) (hcr : A1 * B0 ≤ eDh ^ 2 * (A0 * B1)) :
    (A0 + sR ^ 2 * A1) * (B0 + B1) * (sR + eDh) ^ 2 ≤
      (A0 + A1) * (B0 + sR ^ 2 * B1) * (sR * eDh + 1) ^ 2 := by
  have heDh_pos : 0 < eDh := by linarith
  have hsR_pos : 0 < sR := by linarith
  have hamgm : 2 * sR * (A1 * B0) ≤ eDh * (A0 * B0 + sR ^ 2 * A1 * B1) := by
    have h1 : 4 * (A0 * B0) * (sR ^ 2 * A1 * B1) ≤ (A0 * B0 + sR ^ 2 * A1 * B1) ^ 2 := by
      nlinarith [sq_nonneg (A0 * B0 - sR ^ 2 * A1 * B1)]
    have h2 : (A1 * B0) ^ 2 ≤ eDh ^ 2 * ((A0 * B1) * (A1 * B0)) := by nlinarith [mul_nonneg hA1 hB0]
    have hsq : (2 * sR * (A1 * B0)) ^ 2 ≤ (eDh * (A0 * B0 + sR ^ 2 * A1 * B1)) ^ 2 := by
      have h3 : (2 * sR * (A1 * B0)) ^ 2 = 4 * sR ^ 2 * (A1 * B0) ^ 2 := by ring
      have h4 : (eDh * (A0 * B0 + sR ^ 2 * A1 * B1)) ^ 2 = eDh ^ 2 * (A0 * B0 + sR ^ 2 * A1 * B1) ^ 2 := by ring
      have h5 : 4 * sR ^ 2 * (A1 * B0) ^ 2 ≤ 4 * sR ^ 2 * (eDh ^ 2 * ((A0 * B1) * (A1 * B0))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h6 : 4 * sR ^ 2 * (eDh ^ 2 * ((A0 * B1) * (A1 * B0))) = eDh ^ 2 * (4 * (A0 * B0) * (sR ^ 2 * A1 * B1)) := by ring
      have h7 : eDh ^ 2 * (4 * (A0 * B0) * (sR ^ 2 * A1 * B1)) ≤ eDh ^ 2 * (A0 * B0 + sR ^ 2 * A1 * B1) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg eDh)
      linarith
    have hlhs : 0 ≤ 2 * sR * (A1 * B0) := mul_nonneg (by positivity) (mul_nonneg hA1 hB0)
    have hrhs : 0 ≤ eDh * (A0 * B0 + sR ^ 2 * A1 * B1) :=
      mul_nonneg (le_of_lt heDh_pos) (add_nonneg (mul_nonneg hA0 hB0) (mul_nonneg (mul_nonneg (sq_nonneg sR) hA1) hB1))
    nlinarith
  have hid : eDh * ((A0 + A1) * (B0 + sR ^ 2 * B1) * (sR * eDh + 1) ^ 2 -
      (A0 + sR ^ 2 * A1) * (B0 + B1) * (sR + eDh) ^ 2) =
      (sR ^ 2 - 1) * ((eDh ^ 2 - 1) * (eDh * (A0 * B0 + sR ^ 2 * A1 * B1) - 2 * sR * (A1 * B0)) +
        (eDh * (sR ^ 2 + 1) + 2 * sR) * (eDh ^ 2 * (A0 * B1) - A1 * B0)) := by ring
  have hnn : 0 ≤ eDh * ((A0 + A1) * (B0 + sR ^ 2 * B1) * (sR * eDh + 1) ^ 2 -
      (A0 + sR ^ 2 * A1) * (B0 + B1) * (sR + eDh) ^ 2) := by
    rw [hid]
    exact mul_nonneg (by nlinarith) (add_nonneg (mul_nonneg (by nlinarith) (sub_nonneg.2 hamgm))
      (mul_nonneg (by positivity) (sub_nonneg.2 hcr)))
  have := nonneg_of_mul_nonneg_right hnn heDh_pos
  linarith

def lemma1_birkhoff_contraction_stmt : Prop :=
  (∀ {S : Type*} [Fintype S] [DecidableEq S] (U : Finset S) (hU : U.Nonempty)
    (μ ν : S → ℝ) (P : S → S → ℝ),
    (∀ s ∈ U, 0 < μ s ∧ 0 < ν s) → (∀ s ∉ U, μ s = 0 ∧ ν s = 0) →
    (∀ s s', 0 ≤ P s s') → (∀ s, ∑ s' : S, P s s' = 1) →
    ∃ hV : (Finset.univ.filter (fun s' => 0 < pushforward P μ s')).Nonempty,
      (∀ s' ∈ Finset.univ.filter (fun s' => 0 < pushforward P μ s'),
        0 < pushforward P μ s' ∧ 0 < pushforward P ν s') ∧
      (∀ s' ∉ Finset.univ.filter (fun s' => 0 < pushforward P μ s'),
        pushforward P μ s' = 0 ∧ pushforward P ν s' = 0) ∧
      hilbertMetricOn (Finset.univ.filter (fun s' => 0 < pushforward P μ s')) hV
        (pushforward P μ) (pushforward P ν) ≤ hilbertMetricOn U hU μ ν) ∧
  (∀ {S : Type*} [Fintype S] [Nonempty S] (μ ν : S → ℝ) (P : S → S → ℝ),
    (∀ s, 0 < μ s) → (∀ s, 0 < ν s) → (∀ s s', 0 < P s s') →
    hilbertMetric (pushforward P μ) (pushforward P ν) ≤
      Real.tanh (projDiam P / 4) * hilbertMetric μ ν)

theorem lemma1_birkhoff_contraction : lemma1_birkhoff_contraction_stmt := by
  constructor
  · intro S _ _ U hU μ ν P hpos hzero hPnn hPs
    let f : S → ℝ := fun s => μ s / ν s
    set m := U.inf' hU f; set M := U.sup' hU f
    have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun s hs => div_pos (hpos s hs).1 (hpos s hs).2
    obtain ⟨s₀, hs₀⟩ := hU
    have hM : 0 < M := lt_of_lt_of_le (div_pos (hpos s₀ hs₀).1 (hpos s₀ hs₀).2) (Finset.le_sup' (f := f) hs₀)
    have hbd : ∀ s, m * ν s ≤ μ s ∧ μ s ≤ M * ν s := fun s => by
      by_cases hs : s ∈ U
      · exact ⟨(le_div_iff₀ (hpos s hs).2).1 (Finset.inf'_le (f := f) hs),
               (div_le_iff₀ (hpos s hs).2).1 (Finset.le_sup' (f := f) hs)⟩
      · simp [(hzero s hs).1, (hzero s hs).2]
    have hpbd : ∀ s', m * pushforward P ν s' ≤ pushforward P μ s' ∧
        pushforward P μ s' ≤ M * pushforward P ν s' := fun s' => by
      unfold pushforward; rw [Finset.mul_sum, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun s _ => by linarith [mul_le_mul_of_nonneg_right (hbd s).1 (hPnn s s')],
             Finset.sum_le_sum fun s _ => by linarith [mul_le_mul_of_nonneg_right (hbd s).2 (hPnn s s')]⟩
    have hpnn : ∀ s', 0 ≤ pushforward P μ s' ∧ 0 ≤ pushforward P ν s' := fun s' => by
      unfold pushforward
      refine ⟨Finset.sum_nonneg fun s _ => ?_, Finset.sum_nonneg fun s _ => ?_⟩
      · by_cases hs : s ∈ U
        · exact mul_nonneg (le_of_lt (hpos s hs).1) (hPnn s s')
        · simp [(hzero s hs).1]
      · by_cases hs : s ∈ U
        · exact mul_nonneg (le_of_lt (hpos s hs).2) (hPnn s s')
        · simp [(hzero s hs).2]
    have hV : (Finset.univ.filter (fun s' => 0 < pushforward P μ s')).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have htot : ∑ s' : S, pushforward P μ s' = ∑ s ∈ U, μ s := by
        unfold pushforward; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hPs, mul_one]
        exact (Finset.sum_subset (Finset.subset_univ U) fun s _ hs => (hzero s hs).1).symm
      have h0 : ∑ s' : S, pushforward P μ s' = 0 := Finset.sum_eq_zero fun s' _ =>
        le_antisymm (not_lt.1 fun h => by
          have : s' ∈ Finset.univ.filter (fun u => 0 < pushforward P μ u) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ s', h⟩
          simp [hemp] at this) (hpnn s').1
      linarith [Finset.sum_pos (fun s hs => (hpos s hs).1) ⟨s₀, hs₀⟩]
    refine ⟨hV, fun s' hs' => ⟨(Finset.mem_filter.1 hs').2, by nlinarith [(hpbd s').2, (Finset.mem_filter.1 hs').2]⟩,
      fun s' hs' => ?_, ?_⟩
    · have hμ0 : pushforward P μ s' = 0 :=
        le_antisymm (not_lt.1 fun h => hs' (Finset.mem_filter.2 ⟨Finset.mem_univ s', h⟩)) (hpnn s').1
      exact ⟨hμ0, by nlinarith [(hpbd s').1, (hpnn s').2]⟩
    · apply hilbertMetricOn_le_of_ratio_bound _ hV (pushforward P μ) (pushforward P ν)
        (fun s' hs' => (Finset.mem_filter.1 hs').2)
        (fun s' hs' => by nlinarith [(hpbd s').2, (Finset.mem_filter.1 hs').2])
      intro s₁' hs₁' s₂' hs₂'
      have hν₁ : 0 < pushforward P ν s₁' := by nlinarith [(hpbd s₁').2, (Finset.mem_filter.1 hs₁').2]
      have hν₂ : 0 < pushforward P ν s₂' := by nlinarith [(hpbd s₂').2, (Finset.mem_filter.1 hs₂').2]
      unfold hilbertMetricOn; rw [Real.exp_log (div_pos hM hm)]
      exact div_le_div₀ (le_of_lt hM) ((div_le_iff₀ hν₁).2 (hpbd s₁').2) hm ((le_div_iff₀ hν₂).2 (hpbd s₂').1)
  · intro S _ _ μ ν P hμ hν hP
    let f : S → ℝ := fun s => μ s / ν s
    set m := (Finset.univ : Finset S).inf' Finset.univ_nonempty f
    set M := (Finset.univ : Finset S).sup' Finset.univ_nonempty f
    set D := projDiam P; set h := hilbertMetric μ ν
    have hD : 0 ≤ D := projDiam_nonneg P hP
    have hh : 0 ≤ h := hilbertMetricOn_nonneg Finset.univ Finset.univ_nonempty μ ν (fun s _ => hμ s) (fun s _ => hν s)
    have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun s _ => div_pos (hμ s) (hν s)
    have hmM : m ≤ M := by
      obtain ⟨s₀⟩ := ‹Nonempty S›
      exact le_trans (Finset.inf'_le (f := f) (Finset.mem_univ s₀)) (Finset.le_sup' (f := f) (Finset.mem_univ s₀))
    have hpμ : ∀ s', 0 < pushforward P μ s' := fun s' => Finset.sum_pos (fun s _ => mul_pos (hμ s) (hP s s')) Finset.univ_nonempty
    have hpν : ∀ s', 0 < pushforward P ν s' := fun s' => Finset.sum_pos (fun s _ => mul_pos (hν s) (hP s s')) Finset.univ_nonempty
    apply hilbertMetricOn_le_of_ratio_bound Finset.univ Finset.univ_nonempty
      (pushforward P μ) (pushforward P ν) (fun s _ => hpμ s) (fun s _ => hpν s)
    intro s₁' _ s₂' _
    by_cases hEq : M = m
    · have hμ_eq : ∀ s, μ s = m * ν s := fun s =>
        (div_eq_iff (ne_of_gt (hν s))).1 (le_antisymm (hEq ▸ Finset.le_sup' (f := f) (Finset.mem_univ s))
          (Finset.inf'_le (f := f) (Finset.mem_univ s)))
      have hp_eq : ∀ s', pushforward P μ s' = m * pushforward P ν s' := fun s' => by
        unfold pushforward; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hμ_eq s]; ring
      rw [hp_eq s₁', hp_eq s₂']
      have h1 : (m * pushforward P ν s₁' / pushforward P ν s₁') /
          (m * pushforward P ν s₂' / pushforward P ν s₂') = 1 := by
        have := ne_of_gt (hpν s₁'); have := ne_of_gt (hpν s₂'); have := ne_of_gt hm; field_simp
      rw [h1]
      have ht : 0 ≤ Real.tanh (D / 4) := by
        rw [tanh_eq_exp_ratio]
        exact div_nonneg (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * (D / 4))]) (by positivity)
      exact Real.one_le_exp (mul_nonneg ht hh)
    · have hm_lt_M : m < M := lt_of_le_of_ne hmM (Ne.symm hEq)
      set R := M / m
      have hR_pos : 0 < R := lt_trans zero_lt_one ((one_lt_div hm).2 hm_lt_M)
      set θ : S → ℝ := fun s => (μ s / ν s - m) / (M - m)
      have hθ : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1 := fun s =>
        ⟨div_nonneg (sub_nonneg.2 (Finset.inf'_le (f := f) (Finset.mem_univ s))) (le_of_lt (sub_pos.2 hm_lt_M)),
         (div_le_one (sub_pos.2 hm_lt_M)).2 (by linarith [Finset.le_sup' (f := f) (Finset.mem_univ s)])⟩
      have hμ_dec : ∀ s, μ s = m * ν s * ((1 - θ s) + R * θ s) := fun s => by
        have := ne_of_gt (hν s); have := ne_of_gt hm; have := ne_of_gt (sub_pos.2 hm_lt_M)
        dsimp [θ, R]; field_simp; ring
      set A0 := ∑ s : S, (1 - θ s) * (ν s * P s s₁')
      set A1 := ∑ s : S, θ s * (ν s * P s s₁')
      set B0 := ∑ s : S, (1 - θ s) * (ν s * P s s₂')
      set B1 := ∑ s : S, θ s * (ν s * P s s₂')
      have hA0 : 0 ≤ A0 := Finset.sum_nonneg fun s _ => mul_nonneg (by linarith [(hθ s).2]) (mul_nonneg (le_of_lt (hν s)) (le_of_lt (hP s s₁')))
      have hA1 : 0 ≤ A1 := Finset.sum_nonneg fun s _ => mul_nonneg (hθ s).1 (mul_nonneg (le_of_lt (hν s)) (le_of_lt (hP s s₁')))
      have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun s _ => mul_nonneg (by linarith [(hθ s).2]) (mul_nonneg (le_of_lt (hν s)) (le_of_lt (hP s s₂')))
      have hB1 : 0 ≤ B1 := Finset.sum_nonneg fun s _ => mul_nonneg (hθ s).1 (mul_nonneg (le_of_lt (hν s)) (le_of_lt (hP s s₂')))
      have hpν1 : pushforward P ν s₁' = A0 + A1 := by
        unfold pushforward; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      have hpν2 : pushforward P ν s₂' = B0 + B1 := by
        unfold pushforward; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      have hpμ1 : pushforward P μ s₁' = m * (A0 + R * A1) := by
        unfold pushforward; dsimp only [A0, A1]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [hμ_dec s]; ring
      have hpμ2 : pushforward P μ s₂' = m * (B0 + R * B1) := by
        unfold pushforward; dsimp only [B0, B1]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [hμ_dec s]; ring
      have hcr : A1 * B0 ≤ Real.exp D * (A0 * B1) := by
        dsimp only [A1, B0, A0, B1]
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun x y => (1 - θ x) * (ν x * P x s₁') * (θ y * (ν y * P y s₂'))), Finset.mul_sum]
        refine Finset.sum_le_sum fun s₁ _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s₂ _ => ?_
        have hwt : 0 ≤ θ s₁ * (1 - θ s₂) * (ν s₁ * ν s₂) :=
          mul_nonneg (mul_nonneg (hθ s₁).1 (by linarith [(hθ s₂).2])) (mul_nonneg (le_of_lt (hν s₁)) (le_of_lt (hν s₂)))
        linarith [mul_le_mul_of_nonneg_left (projDiam_cross_ratio P hP s₁ s₂ s₁' s₂') hwt]
      set eDh := Real.exp (D / 2); set sR := Real.exp (h / 2)
      have heDh_ge : 1 ≤ eDh := Real.one_le_exp (by linarith)
      have hsR_ge : 1 ≤ sR := Real.one_le_exp (by linarith)
      have heD : Real.exp D = eDh ^ 2 := by dsimp [eDh]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hR_sq : R = sR ^ 2 := by
        rw [show R = Real.exp h by unfold h hilbertMetric hilbertMetricOn; exact (Real.exp_log hR_pos).symm]
        dsimp [sR]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hratio_eq : (pushforward P μ s₁' / pushforward P ν s₁') /
          (pushforward P μ s₂' / pushforward P ν s₂') =
          ((A0 + R * A1) * (B0 + B1)) / ((A0 + A1) * (B0 + R * B1)) := by
        rw [hpμ1, hpμ2, hpν1, hpν2]
        have h1 : A0 + A1 ≠ 0 := by rw [← hpν1]; exact ne_of_gt (hpν s₁')
        have h2 : B0 + B1 ≠ 0 := by rw [← hpν2]; exact ne_of_gt (hpν s₂')
        have h3 : B0 + R * B1 ≠ 0 := right_ne_zero_of_mul (by rw [← hpμ2]; exact ne_of_gt (hpμ s₂'))
        have hm0 : m ≠ 0 := ne_of_gt hm; field_simp
      rw [hratio_eq]
      have hQ_le : ((A0 + R * A1) * (B0 + B1)) / ((A0 + A1) * (B0 + R * B1)) ≤
          ((sR * eDh + 1) / (sR + eDh)) ^ 2 := by
        have hden : 0 < (A0 + A1) * (B0 + R * B1) :=
          mul_pos (by rw [← hpν1]; exact hpν s₁') ((pos_iff_pos_of_mul_pos (by rw [← hpμ2]; exact hpμ s₂')).1 hm)
        rw [div_pow, div_le_div_iff₀ hden (sq_pos_of_pos (by positivity)), hR_sq]
        have hq := birkhoff_quad_ineq A0 A1 B0 B1 sR eDh hA0 hA1 hB0 hB1 hsR_ge heDh_ge (by rwa [← heD])
        linarith
      have hexp_le : ((sR * eDh + 1) / (sR + eDh)) ^ 2 ≤ Real.exp (Real.tanh (D / 4) * h) := by
        rw [show sR * eDh = Real.exp (h / 2 + D / 2) from (Real.exp_add _ _).symm]
        rw [← Real.exp_log (sq_pos_of_pos (by positivity)), Real.log_pow]
        exact Real.exp_le_exp.2 (by simpa using birkhoff_scalar_ineq D h hD hh)
      exact le_trans hQ_le hexp_le

def lemma1_qstar_span_bound_stmt : Prop :=
  (∀ {S : Type*} [Fintype S] (μ ν q : S → ℝ) (U : ℝ),
    (∑ s : S, μ s = 1) → (∑ s : S, ν s = 1) → 0 ≤ U → (∀ s, 0 ≤ q s ∧ q s ≤ U) →
    |(∑ s : S, μ s * q s) - (∑ s : S, ν s * q s)| ≤ U * tvDist μ ν) ∧
  (∀ {B A : Type*} (Q : B → A → ℝ) (d : B → B → ℝ) (L_Q : ℝ) (b bhat a_star a_hat : _),
    (∀ a, |Q b a - Q bhat a| ≤ L_Q * d b bhat) → Q bhat a_star ≤ Q bhat a_hat →
    Q b a_star - Q b a_hat ≤ 2 * L_Q * d b bhat)

theorem lemma1_qstar_span_bound : lemma1_qstar_span_bound_stmt := by
  constructor
  · intro S _ μ ν q U hμ hν _ hq
    have hc : (∑ s : S, μ s * q s) - (∑ s : S, ν s * q s) = ∑ s : S, (μ s - ν s) * (q s - U / 2) := by
      have h0 : ∑ s : S, (μ s - ν s) * (U / 2) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hμ, hν, sub_self, zero_mul]
      have h1 : (∑ s : S, μ s * q s) - (∑ s : S, ν s * q s) = ∑ s : S, (μ s - ν s) * q s := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [h1, ← sub_zero (∑ s : S, (μ s - ν s) * q s), ← h0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hc]
    calc |∑ s : S, (μ s - ν s) * (q s - U / 2)|
        ≤ ∑ s : S, |(μ s - ν s) * (q s - U / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : S, |μ s - ν s| * (U / 2) := Finset.sum_le_sum fun s _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (abs_le.2 ⟨by linarith [(hq s).1], by linarith [(hq s).2]⟩) (abs_nonneg _)
      _ = U * tvDist μ ν := by unfold tvDist; rw [← Finset.sum_mul]; ring
  · intro _ _ Q d L_Q b bhat a_star a_hat hLip hg
    linarith [(abs_le.1 (hLip a_star)).2, (abs_le.1 (hLip a_hat)).1]

lemma concaveOn_tanh_Ici : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun u => Real.tanh (u / 4)) := by
  have hd1 : ∀ u, HasDerivAt (fun t => Real.tanh (t / 4)) ((Real.cosh (u / 4))⁻¹ ^ 2 * (1 / 4)) u := fun u => by
    have hl : HasDerivAt (fun t => t / 4) (1 / 4) u := by simpa using (hasDerivAt_id u).div_const (4 : ℝ)
    simpa [Function.comp_def] using (hasDerivAt_tanh_local (u / 4)).comp u hl
  have hd2 : ∀ u, HasDerivAt (fun t => (Real.cosh (t / 4))⁻¹ ^ 2 * (1 / 4))
      (-(1 / 8) * Real.sinh (u / 4) * (Real.cosh (u / 4))⁻¹ ^ 3) u := fun u => by
    have hl : HasDerivAt (fun t => t / 4) (1 / 4) u := by simpa using (hasDerivAt_id u).div_const (4 : ℝ)
    have hc : HasDerivAt (fun t => Real.cosh (t / 4)) (Real.sinh (u / 4) * (1 / 4)) u := by
      simpa [Function.comp_def] using (hasDerivAt_cosh_local (u / 4)).comp u hl
    have hinv : HasDerivAt (fun t => (Real.cosh (t / 4))⁻¹)
        (-(Real.sinh (u / 4) * (1 / 4)) / (Real.cosh (u / 4)) ^ 2) u :=
      hc.inv (ne_of_gt (Real.cosh_pos (u / 4)))
    convert (hinv.pow 2).mul_const (1 / 4 : ℝ) using 1
    have hne : Real.cosh (u / 4) ≠ 0 := ne_of_gt (Real.cosh_pos (u / 4))
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hne]; ring
  have heq : deriv (fun t => Real.tanh (t / 4)) = fun u => (Real.cosh (u / 4))⁻¹ ^ 2 * (1 / 4) :=
    funext fun u => (hd1 u).deriv
  apply concaveOn_of_deriv2_nonpos (convex_Ici 0)
    (continuous_iff_continuousAt.2 fun u => (hd1 u).continuousAt).continuousOn
    (fun u _ => (hd1 u).differentiableAt.differentiableWithinAt)
    (by rw [heq]; exact fun u _ => (hd2 u).differentiableAt.differentiableWithinAt)
  intro u hu; rw [interior_Ici] at hu
  change deriv (deriv (fun t => Real.tanh (t / 4))) u ≤ 0
  rw [heq, (hd2 u).deriv]
  have hs : 0 ≤ Real.sinh (u / 4) := by
    rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (by linarith [Set.mem_Ioi.1 hu] : -(u / 4) ≤ u / 4)]
  have hc := Real.cosh_pos (u / 4)
  linarith [show 0 ≤ (1 / 8 : ℝ) * Real.sinh (u / 4) * (Real.cosh (u / 4))⁻¹ ^ 3 by positivity]

lemma tanh_mono {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y :=
  monotone_of_deriv_nonneg (fun u => (hasDerivAt_tanh_local u).differentiableAt)
    (fun u => by rw [(hasDerivAt_tanh_local u).deriv]; positivity) hxy

def theorem1a_hilbert_recap_stmt : Prop :=
  ∀ (γ τ_max e₀ η ε_H L_Q : ℝ) (h d : ℕ → ℝ),
    0 < γ → γ < 1 → 0 ≤ τ_max → τ_max ≤ 1 →
    0 ≤ e₀ → 0 ≤ η → 0 ≤ ε_H → 0 ≤ L_Q →
    (∀ t, 0 ≤ d t ∧ d t ≤ h t) → h 0 ≤ e₀ → (∀ t, h (t + 1) ≤ τ_max * h t + η) →
    let H_C := e₀ / (1 - γ * τ_max) + γ * η / ((1 - γ) * (1 - γ * τ_max))
    (γ * τ_max < 1) ∧ Summable (fun t => γ ^ t * h t) ∧ Summable (fun t => γ ^ t * d t) ∧
    (∑' t, γ ^ t * d t ≤ ∑' t, γ ^ t * h t) ∧ (∑' t, γ ^ t * h t ≤ H_C) ∧
    Summable (fun t => γ ^ t * (2 * ε_H + 2 * L_Q * Real.tanh (d t / 4))) ∧
    (∑' t, γ ^ t * (2 * ε_H + 2 * L_Q * Real.tanh (d t / 4)) ≤
      2 * ε_H / (1 - γ) + 2 * L_Q / (1 - γ) * Real.tanh ((1 - γ) / 4 * H_C)) ∧
    (2 * ε_H / (1 - γ) + 2 * L_Q / (1 - γ) * Real.tanh ((1 - γ) / 4 * H_C) ≤
      2 * ε_H / (1 - γ) + (L_Q / 2) * H_C)

theorem theorem1a_hilbert_recap : theorem1a_hilbert_recap_stmt := by
  intro γ τ_max e₀ η ε_H L_Q h d hγ hγ1 hτ hτ1 he₀ hη hε hLQ hd hh0 hrec
  dsimp only
  have hγτ : γ * τ_max < 1 := by nlinarith
  have h1g : 0 < 1 - γ := sub_pos.2 hγ1
  have h1gt : 0 < 1 - γ * τ_max := sub_pos.2 hγτ
  set H_C := e₀ / (1 - γ * τ_max) + γ * η / ((1 - γ) * (1 - γ * τ_max))
  have hHC : 0 ≤ H_C := by positivity
  have hh_nn : ∀ t, 0 ≤ h t := fun t => le_trans (hd t).1 (hd t).2
  have hgs : Summable (fun t : ℕ => γ ^ t) := summable_geometric_of_lt_one (le_of_lt hγ) hγ1
  have hgv : ∑' t : ℕ, γ ^ t = (1 - γ)⁻¹ := tsum_geometric_of_lt_one (le_of_lt hγ) hγ1
  have hrange : ∀ N : ℕ, ∑ t ∈ Finset.range N, γ ^ t * h t ≤ H_C := by
    intro N; cases N with
    | zero => simp [hHC]
    | succ n =>
      have hsp : ∑ t ∈ Finset.range (n + 1), γ ^ t * h t = h 0 + ∑ t ∈ Finset.range n, γ ^ (t + 1) * h (t + 1) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      have hst : ∑ t ∈ Finset.range n, γ ^ (t + 1) * h (t + 1) ≤
          γ * τ_max * (∑ t ∈ Finset.range (n + 1), γ ^ t * h t) + γ * η / (1 - γ) := by
        calc ∑ t ∈ Finset.range n, γ ^ (t + 1) * h (t + 1)
            ≤ ∑ t ∈ Finset.range n, γ ^ (t + 1) * (τ_max * h t + η) :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hrec t) (pow_nonneg (le_of_lt hγ) _)
          _ = γ * τ_max * (∑ t ∈ Finset.range n, γ ^ t * h t) + γ * η * (∑ t ∈ Finset.range n, γ ^ t) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun t _ => by rw [pow_succ]; ring
          _ ≤ γ * τ_max * (∑ t ∈ Finset.range (n + 1), γ ^ t * h t) + γ * η / (1 - γ) := by
              have h1 : ∑ t ∈ Finset.range n, γ ^ t * h t ≤ ∑ t ∈ Finset.range (n + 1), γ ^ t * h t := by
                rw [Finset.sum_range_succ]; linarith [mul_nonneg (pow_nonneg (le_of_lt hγ) n) (hh_nn n)]
              have h2 : ∑ t ∈ Finset.range n, γ ^ t ≤ (1 - γ)⁻¹ := by
                rw [← hgv]; exact hgs.sum_le_tsum (Finset.range n) fun t _ => pow_nonneg (le_of_lt hγ) t
              have h3 : γ * η * (∑ t ∈ Finset.range n, γ ^ t) ≤ γ * η / (1 - γ) := by
                rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt hγ) hη)
              linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt hγ) hτ)]
      have hdiv := (le_div_iff₀ h1gt).2 (by linarith : (∑ t ∈ Finset.range (n + 1), γ ^ t * h t) * (1 - γ * τ_max) ≤ e₀ + γ * η / (1 - γ))
      have hHCe : (e₀ + γ * η / (1 - γ)) / (1 - γ * τ_max) = H_C := by dsimp [H_C]; field_simp
      linarith
  have hsh : Summable (fun t => γ ^ t * h t) :=
    summable_of_sum_range_le (fun t => mul_nonneg (pow_nonneg (le_of_lt hγ) t) (hh_nn t)) hrange
  have hsd : Summable (fun t => γ ^ t * d t) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg (le_of_lt hγ) t) (hd t).1)
      (fun t => mul_le_mul_of_nonneg_left (hd t).2 (pow_nonneg (le_of_lt hγ) t)) hsh
  have hstanh : Summable (fun t => γ ^ t * Real.tanh (d t / 4)) :=
    Summable.of_nonneg_of_le
      (fun t => mul_nonneg (pow_nonneg (le_of_lt hγ) t) (by
        rw [tanh_eq_exp_ratio]
        exact div_nonneg (by linarith [Real.one_le_exp (by linarith [(hd t).1] : (0 : ℝ) ≤ 2 * (d t / 4))]) (by positivity)))
      (fun t => by linarith [mul_le_mul_of_nonneg_left (tanh_le_self_of_nonneg (d t / 4) (by linarith [(hd t).1])) (pow_nonneg (le_of_lt hγ) t)])
      (hsd.mul_left (1 / 4 : ℝ))
  have hstot : Summable (fun t => γ ^ t * (2 * ε_H + 2 * L_Q * Real.tanh (d t / 4))) := by
    convert (hgs.mul_right (2 * ε_H)).add (hstanh.mul_left (2 * L_Q)) using 1; ext t; ring
  have hjensen : ∑' t, γ ^ t * Real.tanh (d t / 4) ≤ (1 / (1 - γ)) * Real.tanh ((1 - γ) / 4 * H_C) := by
    have hfin : ∀ n : ℕ, ∑ t ∈ Finset.range (n + 1), γ ^ t * Real.tanh (d t / 4) ≤
        (∑ t ∈ Finset.range (n + 1), γ ^ t) * Real.tanh (H_C / (4 * ∑ t ∈ Finset.range (n + 1), γ ^ t)) := by
      intro n; set W := ∑ t ∈ Finset.range (n + 1), γ ^ t
      have hW : 0 < W := Finset.sum_pos (fun t _ => pow_pos hγ t) Finset.nonempty_range_add_one
      have hc := concaveOn_tanh_Ici.le_map_sum (t := Finset.range (n + 1)) (w := fun t => γ ^ t / W) (p := d)
        (fun t _ => div_nonneg (pow_nonneg (le_of_lt hγ) t) (le_of_lt hW))
        (by rw [← Finset.sum_div, div_self (ne_of_gt hW)]) (fun t _ => (hd t).1)
      simp only [smul_eq_mul] at hc
      have hl : ∑ t ∈ Finset.range (n + 1), γ ^ t / W * Real.tanh (d t / 4) =
          (∑ t ∈ Finset.range (n + 1), γ ^ t * Real.tanh (d t / 4)) / W := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ => by ring
      have harg : (∑ t ∈ Finset.range (n + 1), γ ^ t / W * d t) / 4 ≤ H_C / (4 * W) := by
        have h1 : ∑ t ∈ Finset.range (n + 1), γ ^ t * d t ≤ H_C :=
          le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hd t).2 (pow_nonneg (le_of_lt hγ) t)) (hrange (n + 1))
        rw [show (∑ t ∈ Finset.range (n + 1), γ ^ t / W * d t) / 4 = (∑ t ∈ Finset.range (n + 1), γ ^ t * d t) / (4 * W) by
          rw [show ∑ t ∈ Finset.range (n + 1), γ ^ t / W * d t = (∑ t ∈ Finset.range (n + 1), γ ^ t * d t) / W by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ => by ring]; rw [div_div, mul_comm W 4]]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      rw [hl, div_le_iff₀ hW] at hc
      linarith [mul_le_mul_of_nonneg_left (tanh_mono harg) (le_of_lt hW)]
    have htW : Filter.Tendsto (fun n : ℕ => ∑ t ∈ Finset.range (n + 1), γ ^ t) Filter.atTop (nhds ((1 - γ)⁻¹)) := by
      rw [← hgv]; exact (hgs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have htr : Filter.Tendsto (fun n : ℕ => (∑ t ∈ Finset.range (n + 1), γ ^ t) *
        Real.tanh (H_C / (4 * ∑ t ∈ Finset.range (n + 1), γ ^ t)))
        Filter.atTop (nhds ((1 / (1 - γ)) * Real.tanh ((1 - γ) / 4 * H_C))) := by
      rw [show (1 / (1 - γ)) * Real.tanh ((1 - γ) / 4 * H_C) = (1 - γ)⁻¹ * Real.tanh (H_C / (4 * (1 - γ)⁻¹)) by
        congr 1; ring; congr 1; field_simp]
      exact htW.mul ((hasDerivAt_tanh_local _).continuousAt.tendsto.comp
        (Filter.Tendsto.div tendsto_const_nhds (htW.const_mul 4) (by positivity)))
    exact le_of_tendsto_of_tendsto ((hstanh.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1))
      htr (Filter.Eventually.of_forall hfin)
  have hmain : ∑' t, γ ^ t * (2 * ε_H + 2 * L_Q * Real.tanh (d t / 4)) ≤
      2 * ε_H / (1 - γ) + 2 * L_Q / (1 - γ) * Real.tanh ((1 - γ) / 4 * H_C) := by
    have hsp : ∑' t, γ ^ t * (2 * ε_H + 2 * L_Q * Real.tanh (d t / 4)) =
        (2 * ε_H) * (∑' t, γ ^ t) + (2 * L_Q) * (∑' t, γ ^ t * Real.tanh (d t / 4)) := by
      rw [show (fun t => γ ^ t * (2 * ε_H + 2 * L_Q * Real.tanh (d t / 4))) =
          (fun t => (2 * ε_H) * γ ^ t + (2 * L_Q) * (γ ^ t * Real.tanh (d t / 4))) by ext t; ring]
      rw [(hgs.mul_left _).tsum_add (hstanh.mul_left _), tsum_mul_left, tsum_mul_left]
    rw [hsp, hgv]
    have := mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ 2 * L_Q)
    linarith [show 2 * ε_H * (1 - γ)⁻¹ = 2 * ε_H / (1 - γ) by ring,
              show 2 * L_Q * (1 / (1 - γ) * Real.tanh ((1 - γ) / 4 * H_C)) =
                2 * L_Q / (1 - γ) * Real.tanh ((1 - γ) / 4 * H_C) by ring]
  have hlin : 2 * ε_H / (1 - γ) + 2 * L_Q / (1 - γ) * Real.tanh ((1 - γ) / 4 * H_C) ≤
      2 * ε_H / (1 - γ) + (L_Q / 2) * H_C := by
    have h1 := mul_le_mul_of_nonneg_left (tanh_le_self_of_nonneg ((1 - γ) / 4 * H_C) (by positivity)) (by positivity : 0 ≤ 2 * L_Q / (1 - γ))
    linarith [show 2 * L_Q / (1 - γ) * ((1 - γ) / 4 * H_C) = (L_Q / 2) * H_C by field_simp; ring]
  exact ⟨hγτ, hsh, hsd,
    hsd.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hd t).2 (pow_nonneg (le_of_lt hγ) t)) hsh,
    hsh.tsum_le_of_sum_range_le hrange, hstot, hmain, hlin⟩

def theorem1b_ais_bellman_residual_stmt : Prop :=
  (∀ {Y : Type*} [Fintype Y] [Nonempty Y] (p phat v : Y → ℝ),
    (∑ y : Y, p y = 1) → (∑ y : Y, phat y = 1) →
    |∑ y : Y, (p y - phat y) * v y| ≤
      (Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v) * tvDist p phat) ∧
  (∀ (γ B_bd : ℝ) (V_star V_hat_pi V_hat_k V_k Δ_pi Δ_k : ℕ → ℝ),
    0 < γ → γ < 1 → 0 ≤ B_bd →
    (∀ t, |V_star t - V_hat_pi t| ≤ B_bd) → (∀ t, |V_hat_k t - V_k t| ≤ B_bd) →
    V_hat_pi 0 = V_hat_k 0 →
    (∀ t, V_star t - V_hat_pi t ≤ Δ_pi t + γ * (V_star (t + 1) - V_hat_pi (t + 1))) →
    (∀ t, V_hat_k t - V_k t ≤ Δ_k t + γ * (V_hat_k (t + 1) - V_k (t + 1))) →
    Summable (fun t => γ ^ t * Δ_pi t) → Summable (fun t => γ ^ t * Δ_k t) →
    (V_star 0 - V_k 0 ≤ (∑' t, γ ^ t * Δ_pi t) + (∑' t, γ ^ t * Δ_k t)) ∧
    (∀ M_Δ : ℝ, (∀ t, Δ_pi t ≤ M_Δ) → (∀ t, Δ_k t ≤ M_Δ) → V_star 0 - V_k 0 ≤ 2 * M_Δ / (1 - γ)))

theorem theorem1b_ais_bellman_residual : theorem1b_ais_bellman_residual_stmt := by
  constructor
  · intro Y _ _ p phat v hp hph
    set M := Finset.univ.sup' Finset.univ_nonempty v
    set m := Finset.univ.inf' Finset.univ_nonempty v
    set mid := (M + m) / 2
    have hsh : ∑ y : Y, (p y - phat y) * v y = ∑ y : Y, (p y - phat y) * (v y - mid) := by
      have h0 : ∑ y : Y, (p y - phat y) * mid = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp, hph, sub_self, zero_mul]
      rw [← sub_zero (∑ y : Y, (p y - phat y) * v y), ← h0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hsh]
    calc |∑ y : Y, (p y - phat y) * (v y - mid)|
        ≤ ∑ y : Y, |(p y - phat y) * (v y - mid)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Y, |p y - phat y| * ((M - m) / 2) := Finset.sum_le_sum fun y _ => by
          rw [abs_mul]
          have h1 : m ≤ v y := Finset.inf'_le (f := v) (Finset.mem_univ y)
          have h2 : v y ≤ M := Finset.le_sup' (f := v) (Finset.mem_univ y)
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩) (abs_nonneg _)
      _ = (M - m) * tvDist p phat := by unfold tvDist; rw [← Finset.sum_mul]; ring
  · intro γ B_bd V_star V_hat_pi V_hat_k V_k Δ_pi Δ_k hγ hγ1 _ hbd1 hbd2 h0 hrec1 hrec2 hs1 hs2
    have htele : ∀ (X Δ : ℕ → ℝ), (∀ t, |X t| ≤ B_bd) → (∀ t, X t ≤ Δ t + γ * X (t + 1)) →
        Summable (fun t => γ ^ t * Δ t) → X 0 ≤ ∑' t, γ ^ t * Δ t := by
      intro X Δ hXb hXr hXs
      have hfin : ∀ N : ℕ, X 0 ≤ (∑ t ∈ Finset.range N, γ ^ t * Δ t) + γ ^ N * B_bd := fun N => by
        have hstep : ∀ n, X 0 ≤ (∑ t ∈ Finset.range n, γ ^ t * Δ t) + γ ^ n * X n := by
          intro n; induction n with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, pow_succ]
            linarith [mul_le_mul_of_nonneg_left (hXr k) (pow_nonneg (le_of_lt hγ) k)]
        linarith [hstep N, mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hXb N)) (pow_nonneg (le_of_lt hγ) N)]
      have htr : Filter.Tendsto (fun N : ℕ => (∑ t ∈ Finset.range N, γ ^ t * Δ t) + γ ^ N * B_bd)
          Filter.atTop (nhds ((∑' t, γ ^ t * Δ t) + 0)) :=
        (hXs.hasSum.tendsto_sum_nat).add (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ) hγ1).mul_const B_bd)
      rw [add_zero] at htr; exact ge_of_tendsto htr (Filter.Eventually.of_forall hfin)
    have hcomb : V_star 0 - V_k 0 ≤ (∑' t, γ ^ t * Δ_pi t) + (∑' t, γ ^ t * Δ_k t) := by
      linarith [htele _ _ hbd1 hrec1 hs1, htele _ _ hbd2 hrec2 hs2]
    refine ⟨hcomb, fun M_Δ hM1 hM2 => ?_⟩
    have hg := (summable_geometric_of_lt_one (le_of_lt hγ) hγ1).mul_right M_Δ
    have hgv : ∑' t : ℕ, γ ^ t * M_Δ = M_Δ / (1 - γ) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (le_of_lt hγ) hγ1, div_eq_mul_inv, mul_comm]
    have hb1 : ∑' t, γ ^ t * Δ_pi t ≤ M_Δ / (1 - γ) := by
      rw [← hgv]; exact hs1.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hM1 t) (pow_nonneg (le_of_lt hγ) t)) hg
    have hb2 : ∑' t, γ ^ t * Δ_k t ≤ M_Δ / (1 - γ) := by
      rw [← hgv]; exact hs2.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hM2 t) (pow_nonneg (le_of_lt hγ) t)) hg
    have hadd : M_Δ / (1 - γ) + M_Δ / (1 - γ) = 2 * M_Δ / (1 - γ) := by ring
    linarith

def corollary1_1_joint_projective_diameter_stmt : Prop :=
  (∀ {A S : Type*} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    (P : A → S → S → ℝ) (a a' : A) (μ μ' : S → ℝ),
    (∀ act s s', 0 < P act s s') →
    (∀ s, 0 ≤ μ s) → (∑ s : S, μ s = 1) → (∀ s, 0 ≤ μ' s) → (∑ s : S, μ' s = 1) →
    hilbertMetric (pushforward (P a) μ) (pushforward (P a') μ') ≤ jointProjDiam P) ∧
  (∀ {S : Type*} [Fintype S] [Nonempty S] (u c : S → ℝ) (Δ m : ℝ),
    0 ≤ Δ → 0 < m → (∀ s, |u s - c s| ≤ Δ / (2 * m)) →
    Finset.univ.sup' Finset.univ_nonempty (fun s => u s - c s) -
      Finset.univ.inf' Finset.univ_nonempty (fun s => u s - c s) ≤ Δ / m) ∧
  (let P_ma : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a _ s' =>
      if a = 0 then (if s' = 0 then 9 / 10 else 1 / 10) else (if s' = 0 then 1 / 10 else 9 / 10);
    projDiam (P_ma 0) = 0 ∧ projDiam (P_ma 1) = 0 ∧
      jointProjDiam P_ma = 2 * Real.log 9 ∧ 0 < jointProjDiam P_ma)

theorem corollary1_1_joint_projective_diameter : corollary1_1_joint_projective_diameter_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro A S _ _ _ _ P a a' μ μ' hP hμ hμs hμ' hμ's
    have hp : ∀ (act : A) (ν : S → ℝ), (∀ s, 0 ≤ ν s) → (∑ s : S, ν s = 1) → ∀ s', 0 < pushforward (P act) ν s' := by
      intro act ν hν hνs s'
      have hex : ∃ s₀ : S, 0 < ν s₀ := by
        by_contra h; push_neg at h
        linarith [Finset.sum_eq_zero (s := Finset.univ) fun s _ => le_antisymm (h s) (hν s)]
      obtain ⟨s₀, hs₀⟩ := hex
      exact Finset.sum_pos' (fun s _ => mul_nonneg (hν s) (le_of_lt (hP act s s')))
        ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀ (hP act s₀ s')⟩
    have hp1 := hp a μ hμ hμs; have hp2 := hp a' μ' hμ' hμ's
    apply hilbertMetricOn_le_of_ratio_bound Finset.univ Finset.univ_nonempty
      (pushforward (P a) μ) (pushforward (P a') μ') (fun s _ => hp1 s) (fun s _ => hp2 s)
    intro s₁' _ s₂' _
    have hmul : pushforward (P a) μ s₁' * pushforward (P a') μ' s₂' ≤
        Real.exp (jointProjDiam P) * (pushforward (P a) μ s₂' * pushforward (P a') μ' s₁') := by
      unfold pushforward; rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s₁ _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s₂ _ => ?_
      have hle : Real.log ((P a s₁ s₁' * P a' s₂ s₂') / (P a s₁ s₂' * P a' s₂ s₁')) ≤ jointProjDiam P :=
        Finset.le_sup' (f := fun q : A × A × S × S × S × S =>
          Real.log ((P q.1 q.2.2.1 q.2.2.2.2.1 * P q.2.1 q.2.2.2.1 q.2.2.2.2.2) /
            (P q.1 q.2.2.1 q.2.2.2.2.2 * P q.2.1 q.2.2.2.1 q.2.2.2.2.1)))
          (Finset.mem_univ (a, a', s₁, s₂, s₁', s₂'))
      have hcr : P a s₁ s₁' * P a' s₂ s₂' ≤ Real.exp (jointProjDiam P) * (P a s₁ s₂' * P a' s₂ s₁') :=
        (div_le_iff₀ (mul_pos (hP a s₁ s₂') (hP a' s₂ s₁'))).1
          ((Real.log_le_iff_le_exp (div_pos (mul_pos (hP a s₁ s₁') (hP a' s₂ s₂'))
            (mul_pos (hP a s₁ s₂') (hP a' s₂ s₁')))).1 hle)
      linarith [mul_le_mul_of_nonneg_left hcr (mul_nonneg (hμ s₁) (hμ' s₂))]
    have hdiv : (pushforward (P a) μ s₁' / pushforward (P a') μ' s₁') /
        (pushforward (P a) μ s₂' / pushforward (P a') μ' s₂') =
        (pushforward (P a) μ s₁' * pushforward (P a') μ' s₂') /
        (pushforward (P a) μ s₂' * pushforward (P a') μ' s₁') := by
      have := ne_of_gt (hp1 s₂'); have := ne_of_gt (hp2 s₁'); have := ne_of_gt (hp2 s₂'); field_simp
    rw [hdiv]; exact (div_le_iff₀ (mul_pos (hp1 s₂') (hp2 s₁'))).2 hmul
  · intro S _ _ u c Δ m _ _ hbd
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun s => u s - c s) ≤ Δ / (2 * m) :=
      Finset.sup'_le _ _ fun s _ => (abs_le.1 (hbd s)).2
    have hinf : -(Δ / (2 * m)) ≤ Finset.univ.inf' Finset.univ_nonempty (fun s => u s - c s) :=
      Finset.le_inf' _ _ fun s _ => (abs_le.1 (hbd s)).1
    have hadd : Δ / (2 * m) + Δ / (2 * m) = Δ / m := by ring
    linarith
  · dsimp only
    set P_ma : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a _ s' =>
      if a = 0 then (if s' = 0 then 9 / 10 else 1 / 10) else (if s' = 0 then 1 / 10 else 9 / 10)
    have hPp : ∀ a s s', 0 < P_ma a s s' := fun a _ s' => by fin_cases a <;> fin_cases s' <;> norm_num [P_ma]
    have hpd0 : projDiam (P_ma 0) = 0 := le_antisymm
      (Finset.sup'_le _ _ fun ⟨_, _, s₁', s₂'⟩ _ => by fin_cases s₁' <;> fin_cases s₂' <;> norm_num [P_ma])
      (projDiam_nonneg _ fun s s' => hPp 0 s s')
    have hpd1 : projDiam (P_ma 1) = 0 := le_antisymm
      (Finset.sup'_le _ _ fun ⟨_, _, s₁', s₂'⟩ _ => by fin_cases s₁' <;> fin_cases s₂' <;> norm_num [P_ma])
      (projDiam_nonneg _ fun s s' => hPp 1 s s')
    have hlog81 : Real.log 81 = 2 * Real.log 9 := by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hjd : jointProjDiam P_ma = 2 * Real.log 9 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun ⟨a, a', _, _, s₁', s₂'⟩ _ => ?_
        rw [← hlog81]
        exact Real.log_le_log
          (by fin_cases a <;> fin_cases a' <;> fin_cases s₁' <;> fin_cases s₂' <;> norm_num [P_ma])
          (by fin_cases a <;> fin_cases a' <;> fin_cases s₁' <;> fin_cases s₂' <;> norm_num [P_ma])
      · have hle := Finset.le_sup' (f := fun q : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 =>
          Real.log ((P_ma q.1 q.2.2.1 q.2.2.2.2.1 * P_ma q.2.1 q.2.2.2.1 q.2.2.2.2.2) /
            (P_ma q.1 q.2.2.1 q.2.2.2.2.2 * P_ma q.2.1 q.2.2.2.1 q.2.2.2.2.1)))
          (Finset.mem_univ ((0 : Fin 2), 1, 0, 0, 0, 1))
        dsimp only at hle
        change _ ≤ jointProjDiam P_ma at hle
        have hv : Real.log ((P_ma 0 0 0 * P_ma 1 0 1) / (P_ma 0 0 1 * P_ma 1 0 0)) = 2 * Real.log 9 := by
          simp only [P_ma, Fin.isValue, ↓reduceIte, one_ne_zero]
          rw [show ((9 / 10 : ℝ) * (9 / 10)) / ((1 / 10) * (1 / 10)) = 81 by norm_num, hlog81]
        linarith
    exact ⟨hpd0, hpd1, hjd, by rw [hjd]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩

end HilbertBirkhoff

/-! ## Section 3: Theorem 2A — Active-probe regimes and bounds for `e_AP` -/

section Theorem2A

noncomputable def topWeight {M : ℕ} (w : Fin M → ℝ) (K : ℕ) : ℝ :=
  ∑ i : Fin M, if i.val < K then w i else 0

def theorem2a_renewal_and_stopping_time_stmt : Prop :=
  ∀ (γ p c R_max w₁ : ℝ), 0 < γ → γ < 1 → 0 ≤ p → p < 1 →
    let β := γ * (1 - p)
    (0 < β ∧ β ≤ γ ∧ 0 ≤ γ * p / (1 - β) ∧ γ * p / (1 - β) < 1) ∧
    (∑' j : ℕ, (γ * p / (1 - β)) ^ j = (1 - β) / (1 - γ)) ∧
    (∀ (T : ℕ) (J_no J_pr : ℝ), (1 - β ^ T) * J_no + β ^ T * J_pr ≤ max J_no J_pr) ∧
    (((1 - β) / (1 - γ)) * max ((R_max - 1 + w₁) / (1 - β)) ((R_max - c) + β / (1 - β) * R_max) =
      ((1 - β) / (1 - γ)) * (R_max / (1 - β) - min c ((1 - w₁) / (1 - β))))

theorem theorem2a_renewal_and_stopping_time : theorem2a_renewal_and_stopping_time_stmt := by
  intro γ p c R_max w₁ hγ hγ1 hp hp1; dsimp only
  set β := γ * (1 - p)
  have hβ : 0 < β := mul_pos hγ (sub_pos.2 hp1)
  have hβle : β ≤ γ := by nlinarith
  have h1β : 0 < 1 - β := by linarith
  have hrat_nn : 0 ≤ γ * p / (1 - β) := by positivity
  have hrat_lt : γ * p / (1 - β) < 1 := by rw [div_lt_one h1β]; dsimp [β]; nlinarith
  refine ⟨⟨hβ, hβle, hrat_nn, hrat_lt⟩, ?_, ?_, ?_⟩
  · rw [tsum_geometric_of_lt_one hrat_nn hrat_lt,
        show 1 - γ * p / (1 - β) = (1 - γ) / (1 - β) by
          have hne : 1 - β ≠ 0 := ne_of_gt h1β
          field_simp [hne]; dsimp [β]; ring, inv_div]
  · intro T J_no J_pr
    have hp0 := pow_nonneg (le_of_lt hβ) T
    have hp1' : β ^ T ≤ 1 := pow_le_one₀ (le_of_lt hβ) (by linarith)
    linarith [mul_le_mul_of_nonneg_left (le_max_left J_no J_pr) (by linarith : 0 ≤ 1 - β ^ T),
              mul_le_mul_of_nonneg_left (le_max_right J_no J_pr) hp0]
  · congr 1
    rw [show (R_max - 1 + w₁) / (1 - β) = R_max / (1 - β) - (1 - w₁) / (1 - β) by ring,
        show (R_max - c) + β / (1 - β) * R_max = R_max / (1 - β) - c by field_simp; ring]
    rcases le_total c ((1 - w₁) / (1 - β)) with hle | hle
    · rw [min_eq_left hle, max_eq_right (by linarith)]
    · rw [min_eq_right hle, max_eq_left (by linarith)]

lemma rearrangement_top_k {M : ℕ} (w m : Fin M → ℝ) (K : ℕ)
    (hwa : Antitone w) (hwn : ∀ i, 0 ≤ w i) (hmb : ∀ i, 0 ≤ m i ∧ m i ≤ 1)
    (hms : ∑ i : Fin M, m i ≤ (K : ℝ)) : ∑ i : Fin M, w i * m i ≤ topWeight w K := by
  by_cases hKM : K < M
  · set lam := w ⟨K, hKM⟩
    have hlam : 0 ≤ lam := hwn ⟨K, hKM⟩
    have hstep : ∑ i : Fin M, (w i - lam) * m i ≤ ∑ i : Fin M, if i.val < K then w i - lam else 0 :=
      Finset.sum_le_sum fun i _ => by
        by_cases hi : i.val < K
        · simp only [hi, ↓reduceIte]
          have hwi : lam ≤ w i := hwa (Fin.mk_le_mk.2 (le_of_lt hi))
          nlinarith [(hmb i).2]
        · simp only [hi, ↓reduceIte]
          have hwi : w i ≤ lam := hwa (Fin.mk_le_mk.2 (not_lt.1 hi))
          nlinarith [(hmb i).1]
    have hcnt : ∑ i : Fin M, (if i.val < K then (1 : ℝ) else 0) = (K : ℝ) := by
      have hbij : Finset.univ.filter (fun i : Fin M => i.val < K) =
          (Finset.range K).attach.image (fun j => ⟨j.1, lt_trans (Finset.mem_range.1 j.2) hKM⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi => ⟨i.val, hi, rfl⟩, fun ⟨_, ha, h⟩ => h ▸ ha⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hbij,
          Finset.card_image_of_injective _ fun _ _ h => Subtype.ext (congrArg Fin.val h)]
      simp
    have hl : ∑ i : Fin M, (w i - lam) * m i = (∑ i : Fin M, w i * m i) - lam * ∑ i : Fin M, m i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have hr : ∑ i : Fin M, (if i.val < K then w i - lam else 0) = topWeight w K - lam * (K : ℝ) := by
      unfold topWeight; rw [← hcnt, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : i.val < K <;> simp [hi]
    rw [hl, hr] at hstep; nlinarith
  · rw [show topWeight w K = ∑ i : Fin M, w i from
      Finset.sum_congr rfl fun i _ => if_pos (lt_of_lt_of_le i.isLt (not_lt.1 hKM))]
    exact Finset.sum_le_sum fun i _ => by nlinarith [hwn i, (hmb i).2]

def theorem2a_dual_certificate_and_regime1_stmt : Prop :=
  ∀ {M : ℕ} (w : Fin M → ℝ) (K : ℕ) (γ p c : ℝ) (q s m : ℕ → Fin M → ℝ),
    Antitone w → (∀ θ, 0 ≤ w θ) → (∑ θ : Fin M, w θ = 1) →
    0 < γ → γ < 1 → 0 ≤ p → p < 1 → 0 < c →
    (∀ k θ, 0 ≤ q k θ ∧ 0 ≤ s k θ ∧ q k θ + s k θ ≤ 1) →
    (∀ k θ, 2 ≤ k → s k θ ≤ q (k - 1) θ + m k θ) →
    (∀ k θ, 0 ≤ m k θ ∧ m k θ ≤ 1) → (∀ k, ∑ θ : Fin M, m k θ ≤ (K : ℝ)) →
    let β := γ * (1 - p)
    let lamStar := min 1 (c / (1 + β))
    let ℓ := fun k θ => (1 - q k θ - s k θ) + c * q k θ
    (∀ θ, Summable (fun k : ℕ => β ^ (k + 1) * ℓ (k + 1) θ)) ∧
    ((β ^ 2 / (1 - β)) * lamStar * (1 - topWeight w K) ≤
      ∑ θ : Fin M, w θ * (∑' k : ℕ, β ^ (k + 1) * ℓ (k + 1) θ)) ∧
    (1 + β ≤ c → lamStar = 1 ∧
      (β ^ 2 / (1 - β)) * (1 - topWeight w K) ≤ ∑ θ : Fin M, w θ * (∑' k : ℕ, β ^ (k + 1) * ℓ (k + 1) θ))

theorem theorem2a_dual_certificate_and_regime1 : theorem2a_dual_certificate_and_regime1_stmt := by
  intro M w K γ p c q s m hwa hwn hws hγ hγ1 hp hp1 hc hqs hrec hmb hms
  dsimp only
  set β := γ * (1 - p); set lam := min 1 (c / (1 + β))
  set ℓ : ℕ → Fin M → ℝ := fun k θ => (1 - q k θ - s k θ) + c * q k θ
  have hβ : 0 < β := mul_pos hγ (sub_pos.2 hp1)
  have hβ1 : β < 1 := by dsimp [β]; nlinarith
  have hlam0 : 0 ≤ lam := le_min zero_le_one (by positivity)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have hclam : (1 + β) * lam ≤ c := by
    have h1 : lam ≤ c / (1 + β) := min_le_right 1 (c / (1 + β))
    have h2 := (le_div_iff₀ (by linarith : 0 < 1 + β)).1 h1
    linarith
  have hgs : Summable (fun k : ℕ => β ^ k) := summable_geometric_of_lt_one (le_of_lt hβ) hβ1
  have hgv : ∑' k : ℕ, β ^ k = (1 - β)⁻¹ := tsum_geometric_of_lt_one (le_of_lt hβ) hβ1
  have hsℓ : ∀ θ, Summable (fun k : ℕ => β ^ (k + 1) * ℓ (k + 1) θ) := fun θ =>
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (pow_nonneg (le_of_lt hβ) _) (by dsimp [ℓ]; nlinarith [(hqs (k + 1) θ).1, (hqs (k + 1) θ).2.2]))
      (fun k => by
        rw [pow_succ']
        have h1 : ℓ (k + 1) θ ≤ 1 + c := by dsimp [ℓ]; nlinarith [(hqs (k + 1) θ).1, (hqs (k + 1) θ).2.1, (hqs (k + 1) θ).2.2]
        linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt hβ) (pow_nonneg (le_of_lt hβ) k))])
      ((hgs.mul_left β).mul_right (1 + c))
  have hsm : ∀ θ, Summable (fun k : ℕ => β ^ (k + 2) * (lam * (1 - m (k + 2) θ))) := fun θ =>
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (pow_nonneg (le_of_lt hβ) _) (mul_nonneg hlam0 (by linarith [(hmb (k + 2) θ).2])))
      (fun k => by
        rw [pow_add, mul_comm (β ^ k)]
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [(hmb (k + 2) θ).1] : 1 - m (k + 2) θ ≤ 1) hlam0)
          (mul_nonneg (pow_nonneg (le_of_lt hβ) 2) (pow_nonneg (le_of_lt hβ) k))])
      ((hgs.mul_left (β ^ 2)).mul_right lam)
  have hdual : ∀ θ, ∑' k : ℕ, β ^ (k + 2) * (lam * (1 - m (k + 2) θ)) ≤
      ∑' k : ℕ, β ^ (k + 1) * ℓ (k + 1) θ := fun θ => by
    have hfin : ∀ N : ℕ, ∑ k ∈ Finset.range N, β ^ (k + 2) * (lam * (1 - m (k + 2) θ)) - β ^ (N + 2) * lam ≤
        ∑ k ∈ Finset.range (N + 1), β ^ (k + 1) * ℓ (k + 1) θ := fun N => by
      have hst : ∀ k, 2 ≤ k → lam * (1 - m k θ) + (c - lam) * q k θ - lam * q (k - 1) θ ≤ ℓ k θ := fun k hk => by
        dsimp [ℓ]
        linarith [mul_nonneg (by linarith : 0 ≤ 1 - lam) (by linarith [(hqs k θ).2.2] : 0 ≤ 1 - q k θ - s k θ),
                  mul_nonneg hlam0 (by linarith [hrec k θ hk] : 0 ≤ q (k - 1) θ + m k θ - s k θ)]
      have hqt : β * (c * q 1 θ) + ∑ k ∈ Finset.range N, β ^ (k + 2) * ((c - lam) * q (k + 2) θ - lam * q (k + 1) θ) =
          β * (c - β * lam) * q 1 θ + (∑ k ∈ Finset.range N, β ^ (k + 2) * (c - (1 + β) * lam) * q (k + 2) θ) +
          β ^ (N + 2) * lam * q (N + 1) θ := by
        induction N with
        | zero => simp; ring
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hp2 : β ^ (n + 1 + 2) = β * β ^ (n + 2) := by rw [pow_succ']
          have hqeq : q (n + 1 + 1) θ = q (n + 2) θ := rfl
          rw [hqeq, hp2]; linarith [ih]
      have hqnn : 0 ≤ β * (c * q 1 θ) + ∑ k ∈ Finset.range N, β ^ (k + 2) * ((c - lam) * q (k + 2) θ - lam * q (k + 1) θ) := by
        rw [hqt]
        have t1 : 0 ≤ β * (c - β * lam) * q 1 θ := mul_nonneg (mul_nonneg (le_of_lt hβ) (by nlinarith)) (hqs 1 θ).1
        have t2 : 0 ≤ ∑ k ∈ Finset.range N, β ^ (k + 2) * (c - (1 + β) * lam) * q (k + 2) θ :=
          Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hβ) _) (sub_nonneg.2 hclam)) (hqs (k + 2) θ).1
        have t3 : 0 ≤ β ^ (N + 2) * lam * q (N + 1) θ := mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hβ) _) hlam0) (hqs (N + 1) θ).1
        linarith
      rw [Finset.sum_range_succ']
      have h1 : β * (c * q 1 θ) ≤ β ^ (0 + 1) * ℓ (0 + 1) θ := by
        simpa using mul_le_mul_of_nonneg_left (by dsimp [ℓ]; linarith [(hqs 1 θ).2.2]) (le_of_lt hβ)
      have hst' : ∀ k, lam * (1 - m (k + 2) θ) + (c - lam) * q (k + 2) θ - lam * q (k + 1) θ ≤ ℓ (k + 2) θ :=
        fun k => by simpa [show k + 2 - 1 = k + 1 by omega] using hst (k + 2) (by omega)
      have h2 := Finset.sum_le_sum (s := Finset.range N) fun k _ =>
        mul_le_mul_of_nonneg_left (hst' k) (pow_nonneg (le_of_lt hβ) (k + 2))
      have hsp : ∑ k ∈ Finset.range N, β ^ (k + 2) * (lam * (1 - m (k + 2) θ) + (c - lam) * q (k + 2) θ - lam * q (k + 1) θ) =
          (∑ k ∈ Finset.range N, β ^ (k + 2) * (lam * (1 - m (k + 2) θ))) +
          ∑ k ∈ Finset.range N, β ^ (k + 2) * ((c - lam) * q (k + 2) θ - lam * q (k + 1) θ) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsp] at h2
      have htail : 0 ≤ β ^ (N + 2) * lam := mul_nonneg (pow_nonneg (le_of_lt hβ) _) hlam0
      linarith
    have htl : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, β ^ (k + 2) * (lam * (1 - m (k + 2) θ)) - β ^ (N + 2) * lam)
        Filter.atTop (nhds ((∑' k, β ^ (k + 2) * (lam * (1 - m (k + 2) θ))) - 0)) :=
      ((hsm θ).hasSum.tendsto_sum_nat).sub (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hβ) hβ1).comp (Filter.tendsto_add_atTop_nat 2)).mul_const lam)
    rw [sub_zero] at htl
    exact le_of_tendsto_of_tendsto htl (((hsℓ θ).hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)) (Filter.Eventually.of_forall hfin)
  have hlb : (β ^ 2 / (1 - β)) * lam * (1 - topWeight w K) ≤
      ∑ θ : Fin M, w θ * (∑' k : ℕ, β ^ (k + 1) * ℓ (k + 1) θ) := by
    have hfun : (fun k : ℕ => β ^ (k + 2) * lam * (1 - topWeight w K)) =
        fun k => (β ^ 2 * lam * (1 - topWeight w K)) * β ^ k := funext fun k => by rw [pow_add]; ring
    have hslb : Summable (fun k : ℕ => β ^ (k + 2) * lam * (1 - topWeight w K)) := by
      rw [hfun]; exact hgs.mul_left _
    have hval : ∑' k : ℕ, β ^ (k + 2) * lam * (1 - topWeight w K) = (β ^ 2 / (1 - β)) * lam * (1 - topWeight w K) := by
      rw [hfun, tsum_mul_left, hgv]; ring
    rw [← hval]
    calc ∑' k : ℕ, β ^ (k + 2) * lam * (1 - topWeight w K)
        ≤ ∑' k : ℕ, ∑ θ : Fin M, w θ * (β ^ (k + 2) * (lam * (1 - m (k + 2) θ))) :=
          hslb.tsum_le_tsum (fun k => by
            have hre := rearrangement_top_k w (m (k + 2)) K hwa hwn (hmb (k + 2)) (hms (k + 2))
            have heq : ∑ θ : Fin M, w θ * (β ^ (k + 2) * (lam * (1 - m (k + 2) θ))) =
                β ^ (k + 2) * lam * (1 - ∑ θ : Fin M, w θ * m (k + 2) θ) := by
              conv_rhs => rw [← hws, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun θ _ => by ring
            rw [heq]; exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (pow_nonneg (le_of_lt hβ) _) hlam0))
            (summable_sum fun θ _ => (hsm θ).mul_left (w θ))
      _ = ∑ θ : Fin M, w θ * (∑' k : ℕ, β ^ (k + 2) * (lam * (1 - m (k + 2) θ))) := by
          rw [Summable.tsum_finsetSum fun θ _ => (hsm θ).mul_left (w θ)]
          exact Finset.sum_congr rfl fun θ _ => tsum_mul_left
      _ ≤ ∑ θ : Fin M, w θ * (∑' k : ℕ, β ^ (k + 1) * ℓ (k + 1) θ) :=
          Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hdual θ) (hwn θ)
  refine ⟨hsℓ, hlb, fun hcreg => ?_⟩
  have h1 : lam = 1 := min_eq_left ((one_le_div (by linarith : 0 < 1 + β)).2 hcreg)
  exact ⟨h1, by rwa [h1, mul_one] at hlb⟩

def theorem2a_four_regimes_and_sandwich_stmt : Prop :=
  ∀ (β c tailK tailKm1 : ℝ), 0 < β → β < 1 → 0 < c → c < 1 + β → 0 < tailK → tailK ≤ tailKm1 →
    let Δ_A := (β ^ 2 / (1 - β)) * tailK
    let Δ_B := (β ^ 2 * c / (1 - β ^ 2)) * tailKm1
    let Δ_C := (β * c / (1 - β)) * tailK
    let Δ_LB := (β ^ 2 * c / (1 - β ^ 2)) * tailK
    (∑' j : ℕ, β ^ (2 * (j + 1)) * c = β ^ 2 * c / (1 - β ^ 2)) ∧
    (∑' k : ℕ, β ^ (k + 1) * c = β * c / (1 - β)) ∧
    (Δ_C < Δ_A ↔ c < β) ∧ (Δ_C < Δ_B ↔ tailK / tailKm1 < β / (1 + β)) ∧
    (Δ_LB ≤ min Δ_A (min Δ_B Δ_C)) ∧
    (min Δ_A (min Δ_B Δ_C) ≤ min ((1 + β) / c) (min (tailKm1 / tailK) ((1 + β) / β)) * Δ_LB) ∧
    (min ((1 + β) / c) (min (tailKm1 / tailK) ((1 + β) / β)) * Δ_LB ≤ ((1 + β) / β) * Δ_LB)

theorem theorem2a_four_regimes_and_sandwich : theorem2a_four_regimes_and_sandwich_stmt := by
  intro β c tailK tailKm1 hβ hβ1 hc hc1 hK hKle; dsimp only
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
  have hKm1 : 0 < tailKm1 := lt_of_lt_of_le hK hKle
  have hfac : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  have hserB : ∑' j : ℕ, β ^ (2 * (j + 1)) * c = β ^ 2 * c / (1 - β ^ 2) := by
    rw [show (fun j : ℕ => β ^ (2 * (j + 1)) * c) = fun j => (β ^ 2 * c) * (β ^ 2) ^ j by
      ext j; rw [mul_add, mul_one, pow_add, pow_mul]; ring]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg β) (by nlinarith), div_eq_mul_inv]
  have hserC : ∑' k : ℕ, β ^ (k + 1) * c = β * c / (1 - β) := by
    rw [show (fun k : ℕ => β ^ (k + 1) * c) = fun k => (β * c) * β ^ k by ext k; rw [pow_succ']; ring]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hβ) hβ1, div_eq_mul_inv]
  have hCA : (β * c / (1 - β)) * tailK < (β ^ 2 / (1 - β)) * tailK ↔ c < β := by
    rw [show (β * c / (1 - β)) * tailK = c * (β / (1 - β) * tailK) by ring,
        show (β ^ 2 / (1 - β)) * tailK = β * (β / (1 - β) * tailK) by ring,
        mul_lt_mul_iff_left₀ (by positivity)]
  have hCB : (β * c / (1 - β)) * tailK < (β ^ 2 * c / (1 - β ^ 2)) * tailKm1 ↔
      tailK / tailKm1 < β / (1 + β) := by
    rw [hfac, div_lt_div_iff₀ hKm1 (by linarith : 0 < 1 + β),
        show (β * c / (1 - β)) * tailK = (tailK * (1 + β)) * (β * c / ((1 - β) * (1 + β))) by field_simp,
        show (β ^ 2 * c / ((1 - β) * (1 + β))) * tailKm1 = (β * tailKm1) * (β * c / ((1 - β) * (1 + β))) by field_simp,
        mul_lt_mul_iff_left₀ (by positivity)]
  set Δ_A := (β ^ 2 / (1 - β)) * tailK; set Δ_B := (β ^ 2 * c / (1 - β ^ 2)) * tailKm1
  set Δ_C := (β * c / (1 - β)) * tailK; set Δ_LB := (β ^ 2 * c / (1 - β ^ 2)) * tailK
  have hLB : 0 < Δ_LB := by positivity
  have hA : Δ_A = ((1 + β) / c) * Δ_LB := by dsimp [Δ_A, Δ_LB]; rw [hfac]; field_simp
  have hB : Δ_B = (tailKm1 / tailK) * Δ_LB := by dsimp [Δ_B, Δ_LB]; field_simp
  have hC : Δ_C = ((1 + β) / β) * Δ_LB := by dsimp [Δ_C, Δ_LB]; rw [hfac]; field_simp
  have hLBA : Δ_LB ≤ Δ_A := by rw [hA]; nlinarith [(one_le_div hc).2 (le_of_lt hc1)]
  have hLBB : Δ_LB ≤ Δ_B := mul_le_mul_of_nonneg_left hKle (by positivity)
  have hLBC : Δ_LB ≤ Δ_C := by rw [hC]; nlinarith [(one_le_div hβ).2 (by linarith : β ≤ 1 + β)]
  have hmin : min Δ_A (min Δ_B Δ_C) = min ((1 + β) / c) (min (tailKm1 / tailK) ((1 + β) / β)) * Δ_LB := by
    rw [hA, hB, hC, ← min_mul_of_nonneg _ _ (le_of_lt hLB), ← min_mul_of_nonneg _ _ (le_of_lt hLB)]
  exact ⟨hserB, hserC, hCA, hCB, le_min hLBA (le_min hLBB hLBC), le_of_eq hmin,
    mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (le_of_lt hLB)⟩

end Theorem2A

/-! ## Section 4: Theorem 2B and Proposition 2 — Erasure-shifting controller
and `ℤ_5` Non-Divisibility Obstruction -/

section Theorem2B_Prop2

def theorem2b_multi_erasure_converse_stmt : Prop :=
  ∀ {K Z B : ℕ} [NeZero K]
    (u : ZMod K → ℝ) (P_Z : ZMod K → Fin Z → ℝ) (pi_m : Fin Z → ZMod K → ℝ),
    Z ≤ 2 ^ B → (∀ x, 0 ≤ u x) → (∑ x : ZMod K, u x = 1) →
    (∀ x z, 0 ≤ P_Z x z) → (∀ x, ∑ z : Fin Z, P_Z x z = 1) →
    (∀ z a, 0 ≤ pi_m z a) → (∀ z, ∑ a : ZMod K, pi_m z a = 1) →
    (1 / (K : ℝ)) * ∑ x : ZMod K, ∑ z : Fin Z, P_Z x z * ∑ a : ZMod K, pi_m z a * u (a - x) ≤
      (2 ^ B : ℝ) / (K : ℝ)

lemma sum_sub_left {M : ℕ} [NeZero M] (a : ZMod M) (f : ZMod M → ℝ) :
    ∑ x : ZMod M, f (a - x) = ∑ x : ZMod M, f x :=
  Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ => rfl

lemma sum_sub_right {M : ℕ} [NeZero M] (a : ZMod M) (f : ZMod M → ℝ) :
    ∑ x : ZMod M, f (x - a) = ∑ x : ZMod M, f x :=
  Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl

theorem theorem2b_multi_erasure_converse : theorem2b_multi_erasure_converse_stmt := by
  intro K Z B _ u P_Z pi_m hZB hun hus hPZn hPZs hπn hπs
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (NeZero.pos K)
  have hstep : ∑ x : ZMod K, ∑ z : Fin Z, P_Z x z * ∑ a : ZMod K, pi_m z a * u (a - x) ≤ (Z : ℝ) := by
    calc ∑ x : ZMod K, ∑ z : Fin Z, P_Z x z * ∑ a : ZMod K, pi_m z a * u (a - x)
        ≤ ∑ x : ZMod K, ∑ z : Fin Z, ∑ a : ZMod K, pi_m z a * u (a - x) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => by
            have h1 : P_Z x z ≤ 1 := by
              linarith [Finset.single_le_sum (f := fun z' => P_Z x z') (fun z' _ => hPZn x z') (Finset.mem_univ z), hPZs x]
            have h2 : 0 ≤ ∑ a : ZMod K, pi_m z a * u (a - x) := Finset.sum_nonneg fun a _ => mul_nonneg (hπn z a) (hun _)
            nlinarith
      _ = ∑ z : Fin Z, ∑ a : ZMod K, pi_m z a * ∑ x : ZMod K, u (a - x) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      _ = ∑ z : Fin Z, ∑ a : ZMod K, pi_m z a :=
          Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => by
            rw [sum_sub_left a u, hus, mul_one]
      _ = (Z : ℝ) := by simp [hπs]
  have hZB' : (Z : ℝ) ≤ (2 ^ B : ℝ) := by exact_mod_cast hZB
  calc (1 / (K : ℝ)) * ∑ x : ZMod K, ∑ z : Fin Z, P_Z x z * ∑ a : ZMod K, pi_m z a * u (a - x)
      ≤ (1 / (K : ℝ)) * (Z : ℝ) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ ≤ (1 / (K : ℝ)) * (2 ^ B : ℝ) := mul_le_mul_of_nonneg_left hZB' (by positivity)
    _ = (2 ^ B : ℝ) / (K : ℝ) := by ring

noncomputable def circConv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  ∑ y : ZMod M, f y * g (x - y)

noncomputable def diracZMod {M : ℕ} [NeZero M] (c : ZMod M) (x : ZMod M) : ℝ :=
  if x = c then 1 else 0

noncomputable def unifZMod (M : ℕ) [NeZero M] (_ : ZMod M) : ℝ := 1 / (M : ℝ)

noncomputable def convPow {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : ℕ → (ZMod M → ℝ)
  | 0 => diracZMod 0
  | r + 1 => circConv (convPow f r) f

def circDist {M : ℕ} [NeZero M] (x : ZMod M) : ℕ := min x.val (-x).val

noncomputable def indInterval {M : ℕ} [NeZero M] (a : ℕ) (x : ZMod M) : ℝ :=
  if circDist x ≤ a then 1 else 0

def SymUnimodal {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : Prop :=
  ∀ x y : ZMod M, circDist x ≤ circDist y → f y ≤ f x

noncomputable def uBar (B m : ℕ) (x : ZMod (2 ^ B)) : ℝ :=
  (1 / (2 * (m : ℝ) + 1)) *
    ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), if ((k : ZMod (2 ^ B)) = x) then (1 : ℝ) else 0

def erasureShift (B m : ℕ) : ZMod (2 ^ B) :=
  if B = 0 ∨ m % 2 ^ B < 2 ^ (B - 1) then 0 else ((2 ^ (B - 1) : ℕ) : ZMod (2 ^ B))

lemma zmod_val_neg {M : ℕ} [NeZero M] (x : ZMod M) :
    (-x).val = if x.val = 0 then 0 else M - x.val := by
  by_cases hx : x.val = 0
  · simp [(ZMod.val_eq_zero x).1 hx]
  · simp only [hx, ↓reduceIte]
    have hlt := ZMod.val_lt x; have hlt' := ZMod.val_lt (-x)
    have hneg_ne : (-x).val ≠ 0 := fun h0 => hx (by simp [neg_eq_zero.1 ((ZMod.val_eq_zero (-x)).1 h0)])
    have hadd : (x.val + (-x).val) % M = 0 := by rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hadd
    have hk1 : k = 1 := by
      have hk0 : 0 < k := by by_contra h; rw [show k = 0 by omega, mul_zero] at hk; omega
      have hk2 : k < 2 := by by_contra h; nlinarith
      omega
    rw [hk1, mul_one] at hk; omega

lemma circDist_neg {M : ℕ} [NeZero M] (x : ZMod M) : circDist (-x) = circDist x := by
  unfold circDist; rw [neg_neg, min_comm]

lemma circDist_le_half {M : ℕ} [NeZero M] (x : ZMod M) : circDist x ≤ M / 2 := by
  unfold circDist; rw [zmod_val_neg]; have := ZMod.val_lt x
  by_cases hx : x.val = 0
  · simp [hx]
  · simp [hx]; omega

lemma circDist_natCast_of_le_half {M : ℕ} [NeZero M] (k : ℕ) (hk : k ≤ M / 2) :
    circDist (k : ZMod M) = k := by
  unfold circDist; rw [zmod_val_neg]
  have hM := NeZero.pos M
  rw [ZMod.val_natCast_of_lt (by omega : k < M)]
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp [hk0]; omega

lemma circConv_comm {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) : circConv f g = circConv g f := by
  ext x; unfold circConv
  rw [← Equiv.sum_comp (Equiv.subLeft x) (fun y => f y * g (x - y))]
  exact Finset.sum_congr rfl fun y _ => by dsimp; rw [show x - (x - y) = y by abel, mul_comm]

lemma circConv_assoc {M : ℕ} [NeZero M] (f g h : ZMod M → ℝ) :
    circConv (circConv f g) h = circConv f (circConv g h) := by
  ext x; unfold circConv; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft y) (fun z => f y * g (z - y) * h (x - z))]
  exact Finset.sum_congr rfl fun z _ => by dsimp; rw [show y + z - y = z by abel, show x - (y + z) = x - y - z by abel, mul_assoc]

lemma circConv_dirac_left {M : ℕ} [NeZero M] (c : ZMod M) (f : ZMod M → ℝ) (x : ZMod M) :
    circConv (diracZMod c) f x = f (x - c) := by unfold circConv diracZMod; simp

lemma circConv_dirac_dirac {M : ℕ} [NeZero M] (a b : ZMod M) :
    circConv (diracZMod a) (diracZMod b) = diracZMod (a + b) := by
  ext x; rw [circConv_dirac_left]; unfold diracZMod
  simp [show x - a = b ↔ x = a + b from ⟨eq_add_of_sub_eq', sub_eq_of_eq_add'⟩]

lemma circConv_unif_left {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : ∑ x : ZMod M, f x = 1) :
    circConv (unifZMod M) f = unifZMod M := by
  ext x; unfold circConv unifZMod; rw [← Finset.mul_sum, sum_sub_left x f, hf, mul_one]

lemma circConv_add_left {M : ℕ} [NeZero M] (f₁ f₂ g : ZMod M → ℝ) :
    circConv (fun x => f₁ x + f₂ x) g = fun x => circConv f₁ g x + circConv f₂ g x := by
  ext x; unfold circConv; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun y _ => by ring

lemma circConv_smul_left {M : ℕ} [NeZero M] (α : ℝ) (f g : ZMod M → ℝ) :
    circConv (fun x => α * f x) g = fun x => α * circConv f g x := by
  ext x; unfold circConv; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring

lemma sum_circConv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    ∑ x : ZMod M, circConv f g x = (∑ y : ZMod M, f y) * (∑ z : ZMod M, g z) := by
  unfold circConv; rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, sum_sub_right y g]

lemma sum_convPow {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (hf : ∑ x : ZMod M, f x = 1) (r : ℕ) :
    ∑ x : ZMod M, convPow f r x = 1 := by
  induction r with
  | zero => simp [convPow, diracZMod]
  | succ n ih => rw [convPow, sum_circConv, ih, hf, mul_one]

lemma convPow_uniform_absorb {M : ℕ} [NeZero M] (α : ℝ) (g : ZMod M → ℝ)
    (hg : ∑ x : ZMod M, g x = 1) (r : ℕ) :
    convPow (fun x => (1 - α) * unifZMod M x + α * g x) r =
      fun x => (1 - α ^ r) * unifZMod M x + α ^ r * convPow g r x := by
  induction r with
  | zero => ext x; simp [convPow]
  | succ n ih =>
    rw [convPow, ih]; set f := fun x => (1 - α) * unifZMod M x + α * g x
    have hf : ∑ x : ZMod M, f x = 1 := by
      dsimp [f]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hg]
      have hu : ∑ x : ZMod M, unifZMod M x = 1 := by unfold unifZMod; simp [ZMod.card, NeZero.ne M]
      rw [hu]; ring
    rw [circConv_add_left, circConv_smul_left, circConv_smul_left, circConv_unif_left f hf]
    have h2 : circConv (convPow g n) f = fun x => (1 - α) * unifZMod M x + α * circConv (convPow g n) g x := by
      rw [circConv_comm]; dsimp [f]
      rw [circConv_add_left, circConv_smul_left, circConv_smul_left,
          circConv_unif_left _ (sum_convPow g hg n), circConv_comm g _]
    rw [h2]; ext x; rw [convPow, pow_succ]; ring

lemma convPow_dirac_shift {M : ℕ} [NeZero M] (c : ZMod M) (h : ZMod M → ℝ) (r : ℕ) :
    convPow (circConv (diracZMod c) h) r = circConv (diracZMod ((r : ZMod M) * c)) (convPow h r) := by
  induction r with
  | zero => ext x; simp [convPow, circConv_dirac_left, diracZMod]
  | succ n ih =>
    rw [convPow, ih, circConv_assoc, ← circConv_assoc (convPow h n),
        circConv_comm (convPow h n) (diracZMod c), circConv_assoc (diracZMod c),
        ← circConv_assoc, circConv_dirac_dirac, convPow]
    congr 2; push_cast; ring

lemma int_zmod_injOn_width {M : ℕ} [NeZero M] (S : Finset ℤ)
    (hS : ∀ k₁ ∈ S, ∀ k₂ ∈ S, |k₁ - k₂| < (M : ℤ)) :
    Set.InjOn (fun k : ℤ => (k : ZMod M)) (S : Set ℤ) := by
  intro k₁ hk₁ k₂ hk₂ heq
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k₁ - k₂) M).1 (by push_cast; exact sub_eq_zero.2 heq)
  have hq0 : q = 0 := by
    by_contra hne
    have h1 := Int.one_le_abs hne
    have h2 : (M : ℤ) ≤ |k₁ - k₂| := by
      rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ M)]; nlinarith
    linarith [hS k₁ hk₁ k₂ hk₂]
  rw [hq0, mul_zero] at hq; omega

lemma indInterval_conv_eq_sum_Icc {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (b : ℕ) (hb : 2 * b < M) (u : ZMod M) :
    circConv f (indInterval b) u = ∑ k ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), f (u - (k : ZMod M)) := by
  rw [circConv_comm]; unfold circConv
  have hmem : ∀ y : ZMod M, circDist y ≤ b ↔
      y ∈ (Finset.Icc (-(b : ℤ)) (b : ℤ)).image (fun k : ℤ => (k : ZMod M)) := by
    intro y; simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hle; unfold circDist at hle; rw [zmod_val_neg] at hle
      by_cases hy0 : y.val = 0
      · exact ⟨0, ⟨by omega, by omega⟩, by simp [(ZMod.val_eq_zero y).1 hy0]⟩
      · simp only [hy0, ↓reduceIte] at hle
        rcases le_total y.val (M - y.val) with h1 | h1
        · rw [min_eq_left h1] at hle; exact ⟨(y.val : ℤ), ⟨by omega, by omega⟩, by simp⟩
        · rw [min_eq_right h1] at hle
          refine ⟨-((M - y.val : ℕ) : ℤ), ⟨by omega, by omega⟩, ?_⟩
          have hcast : ((M - y.val : ℕ) : ZMod M) = -y := by
            rw [Nat.cast_sub (le_of_lt (ZMod.val_lt y)), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          simp [hcast]
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      by_cases hkn : 0 ≤ k
      · lift k to ℕ using hkn
        rw [show ((k : ℤ) : ZMod M) = (k : ZMod M) by simp, circDist_natCast_of_le_half k (by omega)]; omega
      · set j : ℕ := (-k).toNat
        rw [show k = -(j : ℤ) by omega, Int.cast_neg, Int.cast_natCast,
            circDist_neg, circDist_natCast_of_le_half j (by omega)]; omega
  have hinj := int_zmod_injOn_width (M := M) (Finset.Icc (-(b : ℤ)) (b : ℤ)) fun k₁ hk₁ k₂ hk₂ => by
    simp only [Finset.mem_Icc] at hk₁ hk₂; exact abs_lt.2 ⟨by omega, by omega⟩
  calc ∑ y : ZMod M, indInterval b y * f (u - y)
      = ∑ y ∈ (Finset.Icc (-(b : ℤ)) (b : ℤ)).image (fun k : ℤ => (k : ZMod M)), f (u - y) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · exact Finset.sum_congr rfl fun y hy => by simp [indInterval, (hmem y).2 hy]
        · exact fun y _ hy => by simp [indInterval, show ¬ (circDist y ≤ b) from fun h => hy ((hmem y).1 h)]
    _ = ∑ k ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), f (u - (k : ZMod M)) :=
        Finset.sum_image fun k₁ hk₁ k₂ hk₂ h => hinj hk₁ hk₂ h

lemma sum_Icc_shift (a b c : ℤ) (f : ℤ → ℝ) :
    ∑ k ∈ Icc (a + c) (b + c), f k = ∑ k ∈ Icc a b, f (k + c) := by
  have hb : Icc (a + c) (b + c) = (Icc a b).image (· + c) := by
    ext j; simp only [mem_Icc, mem_image]
    exact ⟨fun ⟨h1, h2⟩ => ⟨j - c, ⟨by omega, by omega⟩, by omega⟩, fun ⟨_, ⟨h1, h2⟩, h⟩ => by omega⟩
  rw [hb, sum_image fun _ _ _ _ h => by omega]

lemma sum_Ico_shift (a b c : ℤ) (f : ℤ → ℝ) :
    ∑ k ∈ Ico (a + c) (b + c), f k = ∑ k ∈ Ico a b, f (k + c) := by
  have hb : Ico (a + c) (b + c) = (Ico a b).image (· + c) := by
    ext j; simp only [mem_Ico, mem_image]
    exact ⟨fun ⟨h1, h2⟩ => ⟨j - c, ⟨by omega, by omega⟩, by omega⟩, fun ⟨_, ⟨h1, h2⟩, h⟩ => by omega⟩
  rw [hb, sum_image fun _ _ _ _ h => by omega]

lemma symUnimodal_indInterval_conv {M H a b : ℕ} [NeZero M] (hM : M = 2 * H) (hb : b < H) :
    SymUnimodal (circConv (indInterval (M := M) a) (indInterval (M := M) b)) := by
  let F := circConv (indInterval (M := M) a) (indInterval (M := M) b)
  have hsym : ∀ z : ZMod M, F (-z) = F z := fun z => by
    dsimp [F, circConv]
    exact Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun y => by
      dsimp
      have hd : circDist (-z - y) = circDist (z - -y) := by
        rw [show -z - y = -(z - -y) by abel, circDist_neg]
      simp [indInterval, circDist_neg, hd]
  have hstep : ∀ x : ℕ, x < H → F ((x + 1 : ℕ) : ZMod M) ≤ F (x : ZMod M) := fun x hx => by
    have h1 : F (x : ZMod M) = ∑ k ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), indInterval a ((x : ZMod M) - (k : ZMod M)) :=
      indInterval_conv_eq_sum_Icc (indInterval (M := M) a) b (by omega) (x : ZMod M)
    have h2 : F ((x + 1 : ℕ) : ZMod M) =
        ∑ k ∈ Finset.Icc (-(b : ℤ) - 1) ((b : ℤ) - 1), indInterval a ((x : ZMod M) - (k : ZMod M)) := by
      dsimp [F]; rw [indInterval_conv_eq_sum_Icc (indInterval a) b (by omega) ((x + 1 : ℕ) : ZMod M)]
      rw [show (-(b : ℤ) - 1) = -(b : ℤ) + (-1) by ring, show ((b : ℤ) - 1) = (b : ℤ) + (-1) by ring, sum_Icc_shift]
      exact sum_congr rfl fun k _ => by congr 1; push_cast; ring
    have hdiff : F (x : ZMod M) - F ((x + 1 : ℕ) : ZMod M) =
        indInterval a ((x : ZMod M) - (b : ZMod M)) - indInterval a ((x : ZMod M) + (b : ZMod M) + 1) := by
      rw [h1, h2]
      have ht : Finset.Icc (-(b : ℤ)) (b : ℤ) = insert (b : ℤ) (Finset.Icc (-(b : ℤ)) ((b : ℤ) - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hbot : Finset.Icc (-(b : ℤ) - 1) ((b : ℤ) - 1) = insert (-(b : ℤ) - 1) (Finset.Icc (-(b : ℤ)) ((b : ℤ) - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [ht, hbot, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      rw [show ((b : ℤ) : ZMod M) = (b : ZMod M) by simp,
          show (x : ZMod M) - ((-(b : ℤ) - 1 : ℤ) : ZMod M) = (x : ZMod M) + (b : ZMod M) + 1 by push_cast; ring]
      ring
    have hdist : circDist ((x : ZMod M) - (b : ZMod M)) ≤ circDist ((x : ZMod M) + (b : ZMod M) + 1) := by
      rw [show (x : ZMod M) + (b : ZMod M) + 1 = ((x + b + 1 : ℕ) : ZMod M) by push_cast; ring]
      have hrv : circDist ((x + b + 1 : ℕ) : ZMod M) = min (x + b + 1) (M - (x + b + 1)) := by
        unfold circDist; rw [zmod_val_neg, ZMod.val_natCast_of_lt (by omega : x + b + 1 < M)]; simp
      rw [hrv]
      by_cases hbx : b ≤ x
      · rw [← Nat.cast_sub hbx, circDist_natCast_of_le_half (x - b) (by omega)]; omega
      · rw [show (x : ZMod M) - (b : ZMod M) = -((b - x : ℕ) : ZMod M) by rw [Nat.cast_sub (by omega)]; abel,
            circDist_neg, circDist_natCast_of_le_half (b - x) (by omega)]; omega
    have hind : indInterval a ((x : ZMod M) + (b : ZMod M) + 1) ≤ indInterval a ((x : ZMod M) - (b : ZMod M)) := by
      unfold indInterval
      by_cases h1 : circDist ((x : ZMod M) + (b : ZMod M) + 1) ≤ a
      · simp [h1, le_trans hdist h1]
      · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
    linarith
  have hanti : ∀ d₁ d₂ : ℕ, d₁ ≤ d₂ → d₂ ≤ H → F (d₂ : ZMod M) ≤ F (d₁ : ZMod M) := by
    intro d₁ d₂ h12 h2H; induction d₂ with
    | zero => rw [show d₁ = 0 by omega]
    | succ k ih =>
      by_cases hlt : d₁ ≤ k
      · exact le_trans (hstep k (by omega)) (ih hlt (by omega))
      · rw [show d₁ = k + 1 by omega]
  have hve : ∀ z : ZMod M, F z = F ((circDist z : ℕ) : ZMod M) := fun z => by
    unfold circDist; rw [zmod_val_neg]
    by_cases hz : z.val = 0
    · simp [(ZMod.val_eq_zero z).1 hz]
    · simp only [hz, ↓reduceIte]
      rcases le_total z.val (M - z.val) with h1 | h1
      · rw [min_eq_left h1, ZMod.natCast_zmod_val]
      · rw [min_eq_right h1, show ((M - z.val : ℕ) : ZMod M) = -z by
          rw [Nat.cast_sub (le_of_lt (ZMod.val_lt z)), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val], hsym]
  intro u v huv; change F v ≤ F u; rw [hve u, hve v]
  exact hanti (circDist u) (circDist v) huv (by have := circDist_le_half v; omega)

lemma symUnimodal_decomp {M H : ℕ} [NeZero M] (hM : M = 2 * H) (f : ZMod M → ℝ) (hf : SymUnimodal f) :
    ∀ x : ZMod M, f x = f (H : ZMod M) +
      ∑ a ∈ Finset.range H, (f (a : ZMod M) - f ((a + 1 : ℕ) : ZMod M)) * indInterval (M := M) a x := by
  intro x; set d := circDist x
  have hd_le : d ≤ H := by have := circDist_le_half x; omega
  have hfx : f x = f (d : ZMod M) := by
    have hd_eq := circDist_natCast_of_le_half (M := M) d (by omega)
    exact le_antisymm (hf _ x (by omega)) (hf x _ (by omega))
  rw [hfx]
  have hsp : ∑ a ∈ Finset.range H, (f (a : ZMod M) - f ((a + 1 : ℕ) : ZMod M)) * indInterval a x =
      ∑ a ∈ Finset.Ico d H, (f (a : ZMod M) - f ((a + 1 : ℕ) : ZMod M)) := by
    rw [← Finset.sum_subset (fun a ha => Finset.mem_range.2 (Finset.mem_Ico.1 ha).2)]
    · exact Finset.sum_congr rfl fun a ha => by simp [indInterval, d, (Finset.mem_Ico.1 ha).1]
    · exact fun a ha hnot => by simp [indInterval, d, show ¬ (d ≤ a) from fun h => hnot (Finset.mem_Ico.2 ⟨h, Finset.mem_range.1 ha⟩)]
  rw [hsp]
  have htele : ∀ n, d ≤ n → ∑ a ∈ Finset.Ico d n, (f (a : ZMod M) - f ((a + 1 : ℕ) : ZMod M)) =
      f (d : ZMod M) - f (n : ZMod M) := by
    intro n hdn; induction n with
    | zero => rw [show d = 0 by omega]; simp
    | succ k ih =>
      by_cases hdk : d ≤ k
      · rw [Finset.sum_Ico_succ_top hdk, ih hdk]; ring
      · rw [show d = k + 1 by omega]; simp
  rw [htele H hd_le]; ring

lemma circConv_sum_left {M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι)
    (F : ι → ZMod M → ℝ) (g : ZMod M → ℝ) (x : ZMod M) :
    circConv (fun y => ∑ i ∈ s, F i y) g x = ∑ i ∈ s, circConv (F i) g x := by
  unfold circConv; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]

lemma symUnimodal_conv_of_symUnimodal {M H : ℕ} [NeZero M] (hM : M = 2 * H) (f g : ZMod M → ℝ)
    (hf : SymUnimodal f) (hg : SymUnimodal g) :
    SymUnimodal (circConv f g) := by
  have hcc : ∀ (c : ℝ) (h : ZMod M → ℝ), circConv (fun _ => c) h = fun _ => c * ∑ y : ZMod M, h y := fun c h => by
    ext x; unfold circConv; rw [← Finset.mul_sum, sum_sub_left x h]
  have hdiff : ∀ (u : ZMod M → ℝ), SymUnimodal u → ∀ a ∈ Finset.range H,
      0 ≤ u (a : ZMod M) - u ((a + 1 : ℕ) : ZMod M) := fun u hu a ha => by
    have haH := Finset.mem_range.1 ha
    have h1 := circDist_natCast_of_le_half (M := M) a (by omega)
    have h2 := circDist_natCast_of_le_half (M := M) (a + 1) (by omega)
    exact sub_nonneg.2 (hu _ _ (by omega))
  have hexp : ∀ x : ZMod M, circConv f g x = f (H : ZMod M) * (∑ y : ZMod M, g y) +
      ∑ a ∈ Finset.range H, (f (a : ZMod M) - f ((a + 1 : ℕ) : ZMod M)) *
        (g (H : ZMod M) * (∑ y : ZMod M, indInterval a y) +
          ∑ b ∈ Finset.range H, (g (b : ZMod M) - g ((b + 1 : ℕ) : ZMod M)) *
            circConv (indInterval a) (indInterval b) x) := fun x => by
    conv_lhs => rw [funext (symUnimodal_decomp hM f hf)]
    rw [circConv_add_left, hcc]; dsimp only; rw [circConv_sum_left]; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [circConv_smul_left]
    refine congrArg ((f (a : ZMod M) - f ((a + 1 : ℕ) : ZMod M)) * ·) ?_
    conv_lhs => rw [circConv_comm, funext (symUnimodal_decomp hM g hg)]
    rw [circConv_add_left, hcc]; dsimp only; rw [circConv_sum_left]
    refine congrArg (g (H : ZMod M) * ∑ y, indInterval (M := M) a y + ·) (Finset.sum_congr rfl fun b _ => ?_)
    rw [circConv_smul_left, circConv_comm]
  intro x y hxy; rw [hexp x, hexp y]
  refine add_le_add le_rfl (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
      (symUnimodal_indInterval_conv hM (Finset.mem_range.1 hb) x y hxy)
      (hdiff g hg b hb))) (hdiff f hf a ha))

lemma sum_Icc_block_eq_one {M : ℕ} [NeZero M] (a : ℤ) (x : ZMod M) :
    ∑ k ∈ Finset.Ico a (a + M), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) = 1 := by
  have hinj := int_zmod_injOn_width (M := M) (Finset.Ico a (a + M)) fun k₁ hk₁ k₂ hk₂ => by
    simp only [Finset.mem_Ico] at hk₁ hk₂; exact abs_lt.2 ⟨by omega, by omega⟩
  have hbij : (Finset.Ico a (a + M)).image (fun k : ℤ => (k : ZMod M)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj]; simp [ZMod.card])
  rw [← Finset.sum_image (f := fun z : ZMod M => if z = x then (1 : ℝ) else 0) (fun k₁ hk₁ k₂ hk₂ h => hinj hk₁ hk₂ h), hbij]
  simp

lemma sum_Icc_mod_decomp {M : ℕ} [NeZero M] (m : ℕ) (x : ZMod M) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) =
      2 * ((m / M : ℕ) : ℝ) +
      ∑ k ∈ Finset.Icc (-((m % M : ℕ) : ℤ)) ((m % M : ℕ) : ℤ), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) := by
  have haux : ∀ q r : ℕ, ∑ k ∈ Finset.Icc (-((q * M + r : ℕ) : ℤ)) ((q * M + r : ℕ) : ℤ),
      (if ((k : ZMod M) = x) then (1 : ℝ) else 0) = 2 * (q : ℝ) +
      ∑ k ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) := fun q r => by
    induction q with
    | zero => simp
    | succ q' ih =>
      set m' := q' * M + r; rw [show (q' + 1) * M + r = m' + M by ring]
      have hsp : Finset.Icc (-((m' + M : ℕ) : ℤ)) ((m' + M : ℕ) : ℤ) =
          Finset.Ico (-((m' + M : ℕ) : ℤ)) (-(m' : ℤ)) ∪
            (Finset.Icc (-(m' : ℤ)) (m' : ℤ) ∪ Finset.Ico ((m' : ℤ) + 1) ((m' : ℤ) + 1 + M)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
      have hd1 : Disjoint (Finset.Ico (-((m' + M : ℕ) : ℤ)) (-(m' : ℤ)))
          (Finset.Icc (-(m' : ℤ)) (m' : ℤ) ∪ Finset.Ico ((m' : ℤ) + 1) ((m' : ℤ) + 1 + M)) :=
        Finset.disjoint_left.2 fun k h1 h2 => by simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
      have hd2 : Disjoint (Finset.Icc (-(m' : ℤ)) (m' : ℤ)) (Finset.Ico ((m' : ℤ) + 1) ((m' : ℤ) + 1 + M)) :=
        Finset.disjoint_left.2 fun k h1 h2 => by simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
      have hleft : ∑ k ∈ Finset.Ico (-((m' + M : ℕ) : ℤ)) (-(m' : ℤ)), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) = 1 := by
        rw [show (-(m' : ℤ)) = -((m' + M : ℕ) : ℤ) + M by push_cast; ring]; exact sum_Icc_block_eq_one _ x
      rw [hsp, Finset.sum_union hd1, Finset.sum_union hd2, hleft, sum_Icc_block_eq_one, ih]; push_cast; ring
  conv_lhs => rw [← Nat.div_add_mod m M, mul_comm M (m / M)]
  exact haux (m / M) (m % M)

lemma sum_Icc_half_shift {M H s : ℕ} [NeZero M] (hM : M = 2 * H) (hs : s < H) (x : ZMod M) :
    ∑ k ∈ Finset.Icc (-((H + s : ℕ) : ℤ)) ((H + s : ℕ) : ℤ), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) =
      1 + indInterval s (x - (H : ZMod M)) := by
  have hset : Finset.Icc (-((H + s : ℕ) : ℤ)) ((H + s : ℕ) : ℤ) = Finset.Ico (-(H : ℤ)) (H : ℤ) ∪
      (Finset.Ico (-(H : ℤ) - (s : ℤ)) (-(H : ℤ)) ∪ Finset.Icc (H : ℤ) ((H : ℤ) + (s : ℤ))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Ico (-(H : ℤ)) (H : ℤ))
      (Finset.Ico (-(H : ℤ) - (s : ℤ)) (-(H : ℤ)) ∪ Finset.Icc (H : ℤ) ((H : ℤ) + (s : ℤ))) :=
    Finset.disjoint_left.2 fun k h1 h2 => by simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc] at h1 h2; omega
  have hd2 : Disjoint (Finset.Ico (-(H : ℤ) - (s : ℤ)) (-(H : ℤ))) (Finset.Icc (H : ℤ) ((H : ℤ) + (s : ℤ))) :=
    Finset.disjoint_left.2 fun k h1 h2 => by simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  have hmid : ∑ k ∈ Finset.Ico (-(H : ℤ)) (H : ℤ), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) = 1 := by
    have hI : Finset.Ico (-(H : ℤ)) (H : ℤ) = Finset.Ico (-(H : ℤ)) (-(H : ℤ) + (M : ℤ)) := by
      congr 1; omega
    rw [hI]; exact sum_Icc_block_eq_one _ x
  rw [hset, Finset.sum_union hd1, Finset.sum_union hd2, hmid]; congr 1
  have hsh1 : ∑ k ∈ Ico (-(H : ℤ) - (s : ℤ)) (-(H : ℤ)), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) =
      ∑ k ∈ Ico ((H : ℤ) - (s : ℤ)) (H : ℤ), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) := by
    have hI : Ico ((H : ℤ) - (s : ℤ)) (H : ℤ) =
        Ico ((-(H : ℤ) - (s : ℤ)) + (M : ℤ)) ((-(H : ℤ)) + (M : ℤ)) := by congr 1 <;> omega
    rw [hI, sum_Ico_shift]
    exact sum_congr rfl fun k _ => by rw [show (((k + (M : ℤ)) : ℤ) : ZMod M) = (k : ZMod M) by push_cast; simp]
  rw [hsh1, ← sum_union (disjoint_left.2 fun k h1 h2 => by simp only [mem_Ico, mem_Icc] at h1 h2; omega)]
  rw [show Ico ((H : ℤ) - (s : ℤ)) (H : ℤ) ∪ Icc (H : ℤ) ((H : ℤ) + (s : ℤ)) =
      Icc (-(s : ℤ) + (H : ℤ)) ((s : ℤ) + (H : ℤ)) by ext k; simp only [mem_union, mem_Ico, mem_Icc]; omega,
      sum_Icc_shift]
  have h1 := indInterval_conv_eq_sum_Icc (diracZMod (M := M) 0) s (by omega) (x - (H : ZMod M))
  rw [circConv_dirac_left, sub_zero] at h1; rw [h1]
  exact sum_congr rfl fun k _ => by
    unfold diracZMod; simp [show x - (H : ZMod M) - (k : ZMod M) = 0 ↔ (((k + (H : ℤ)) : ℤ) : ZMod M) = x by
      push_cast; exact ⟨fun h => by rw [← sub_eq_zero.1 h]; abel, fun h => by rw [← h]; abel⟩]

def theorem2b_symmetric_circular_unimodality_stmt : Prop :=
  ∀ (B m r : ℕ) (y : ZMod (2 ^ B)),
    convPow (uBar B m) r y ≤ convPow (uBar B m) r ((r : ZMod (2 ^ B)) * erasureShift B m)

theorem theorem2b_symmetric_circular_unimodality : theorem2b_symmetric_circular_unimodality_stmt := by
  intro B m r y
  by_cases hB0 : B = 0
  · subst hB0
    have hy : y = (r : ZMod (2 ^ 0)) * erasureShift 0 m := by
      have h1 : ∀ a b : ZMod 1, a = b := fun a b => Subsingleton.elim a b
      simpa only [pow_zero] using h1 (by simpa only [pow_zero] using y) (by simpa only [pow_zero] using (r : ZMod (2 ^ 0)) * erasureShift 0 m)
    rw [hy]
  · set H := 2 ^ (B - 1); have hH : 0 < H := by positivity
    let M := 2 ^ B; haveI : NeZero M := ⟨by positivity⟩
    have h2H : M = 2 * H := by dsimp [M, H]; conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
    set r₀ := m % M; set q₀ := m / M
    have hr₀_lt : r₀ < M := Nat.mod_lt m (NeZero.pos M)
    have hm_eq : m = q₀ * M + r₀ := by dsimp [q₀, r₀]; rw [mul_comm]; exact (Nat.div_add_mod m M).symm
    have hcard_ind : ∀ s, s < H → ∑ x : ZMod M, indInterval (M := M) s x = 2 * (s : ℝ) + 1 := fun s hs => by
      have h1 := indInterval_conv_eq_sum_Icc (fun _ : ZMod M => (1 : ℝ)) s (by omega) 0
      rw [circConv_comm] at h1; unfold circConv at h1; simp only [mul_one] at h1
      rw [h1, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one, show ((s : ℤ) + 1 - -(s : ℤ)).toNat = 2 * s + 1 by omega]
      push_cast; ring
    have hdecomp : ∃ (α : ℝ) (s : ℕ), s < H ∧ 0 < α ∧
        let U_s : ZMod M → ℝ := fun x => (1 / (2 * (s : ℝ) + 1)) * indInterval s x
        (∑ x : ZMod M, U_s x = 1) ∧
        uBar B m = fun x => (1 - α) * unifZMod M x + α * circConv (diracZMod (erasureShift B m)) U_s x := by
      by_cases hrH : r₀ < H
      · refine ⟨(2 * (r₀ : ℝ) + 1) / (2 * (m : ℝ) + 1), r₀, hrH, by positivity, ?_, ?_⟩
        · dsimp only; rw [← Finset.mul_sum, hcard_ind r₀ hrH, one_div_mul_cancel (by positivity)]
        · ext x; dsimp only
          rw [show erasureShift B m = 0 by unfold erasureShift; exact if_pos (Or.inr hrH),
              circConv_dirac_left, sub_zero]; unfold uBar unifZMod; rw [sum_Icc_mod_decomp m x]
          have hind : ∑ k ∈ Finset.Icc (-(r₀ : ℤ)) (r₀ : ℤ), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) = indInterval r₀ x := by
            have h1 := indInterval_conv_eq_sum_Icc (diracZMod (M := M) 0) r₀ (by omega) x
            rw [circConv_dirac_left, sub_zero] at h1; rw [h1]
            exact Finset.sum_congr rfl fun k _ => by
              unfold diracZMod; simp [show x - (k : ZMod M) = 0 ↔ (k : ZMod M) = x from
                ⟨fun h => (sub_eq_zero.1 h).symm, fun h => sub_eq_zero.2 h.symm⟩]
          rw [hind]
          have hmR : (m : ℝ) = (q₀ : ℝ) * (M : ℝ) + (r₀ : ℝ) := by exact_mod_cast hm_eq
          have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
          field_simp; rw [hmR]; ring
      · have hr_ge : H ≤ r₀ := not_lt.1 hrH; set s := r₀ - H
        refine ⟨(2 * (s : ℝ) + 1) / (2 * (m : ℝ) + 1), s, by omega, by positivity, ?_, ?_⟩
        · dsimp only; rw [← Finset.mul_sum, hcard_ind s (by omega), one_div_mul_cancel (by positivity)]
        · ext x; dsimp only
          have hcH : erasureShift B m = (H : ZMod M) := by
            unfold erasureShift; exact if_neg (by push_neg; exact ⟨hB0, hr_ge⟩)
          rw [hcH, circConv_dirac_left]; unfold uBar unifZMod; rw [sum_Icc_mod_decomp m x]
          have hpart : ∑ k ∈ Finset.Icc (-(r₀ : ℤ)) (r₀ : ℤ), (if ((k : ZMod M) = x) then (1 : ℝ) else 0) =
              1 + indInterval s (x - (H : ZMod M)) := by
            rw [show r₀ = H + s by omega]; exact sum_Icc_half_shift h2H (by omega) x
          rw [hpart]
          have hmR : (m : ℝ) = (q₀ : ℝ) * (M : ℝ) + (H : ℝ) + (s : ℝ) := by exact_mod_cast (show m = q₀ * M + H + s by omega)
          have hMR : (M : ℝ) = 2 * (H : ℝ) := by exact_mod_cast h2H
          have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
          field_simp; rw [hmR, hMR]; ring
    obtain ⟨α, s, hsH, hα, hUs_sum, huBar_eq⟩ := hdecomp
    set U_s : ZMod M → ℝ := fun x => (1 / (2 * (s : ℝ) + 1)) * indInterval s x
    set c := erasureShift B m
    have hss : ∑ x : ZMod M, circConv (diracZMod c) U_s x = 1 := by
      rw [sum_circConv, hUs_sum, mul_one]; simp [diracZMod]
    rw [huBar_eq, convPow_uniform_absorb α _ hss r, convPow_dirac_shift c U_s r]
    dsimp only; rw [circConv_dirac_left, circConv_dirac_left, sub_self]
    have hUs_sym : SymUnimodal U_s := fun x₁ x₂ h12 =>
      mul_le_mul_of_nonneg_left (by
        unfold indInterval; by_cases h2 : circDist x₂ ≤ s
        · simp [h2, le_trans h12 h2]
        · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num) (by positivity)
    have hpow_sym : ∀ k : ℕ, SymUnimodal (convPow U_s k) := fun k => by
      induction k with
      | zero =>
        intro x₁ x₂ h12; unfold convPow diracZMod
        by_cases h2 : x₂ = 0
        · subst h2
          have hd0 : circDist (0 : ZMod M) = 0 := by simp [circDist]
          have hd1 : circDist x₁ = 0 := by omega
          have hx1 : x₁ = 0 := by
            unfold circDist at hd1; rw [zmod_val_neg] at hd1
            by_cases hz : x₁.val = 0
            · exact (ZMod.val_eq_zero x₁).1 hz
            · simp only [hz, ↓reduceIte] at hd1; have := ZMod.val_lt x₁; omega
          simp [hx1]
        · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
      | succ n ih =>
        rw [convPow]
        exact symUnimodal_conv_of_symUnimodal h2H (convPow U_s n) U_s ih hUs_sym
    have hmax0 : convPow U_s r (y - (r : ZMod M) * c) ≤ convPow U_s r 0 :=
      hpow_sym r 0 _ (by simp [circDist])
    unfold unifZMod
    linarith [mul_le_mul_of_nonneg_left hmax0 (pow_nonneg (le_of_lt hα) r)]

/-! ### Proposition 2: Exact `ℤ_5` Non-Divisibility Obstruction (`1/45 * γ^3 * (1 - q)^3`) -/

lemma coordwise_convex_le_boolean_corner :
    ∀ {N : ℕ} (F : (Fin N → ℝ) → ℝ),
      (∀ (x : Fin N → ℝ) (i : Fin N), (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
        F x ≤ (1 - x i) * F (Function.update x i 0) + x i * F (Function.update x i 1)) →
      ∀ (x : Fin N → ℝ), (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
        ∃ b : Fin N → Bool, F x ≤ F (fun j => if b j then 1 else 0) := by
  intro N; induction N with
  | zero =>
    intro F _ x _
    exact ⟨fun i => i.elim0, by rw [show x = fun i => if (i.elim0 : Bool) then (1 : ℝ) else 0 from funext fun i => i.elim0]⟩
  | succ n ih =>
    intro F hconv x hx
    set x' : Fin n → ℝ := fun j => x j.succ
    have h0 : F x ≤ max (F (Function.update x 0 0)) (F (Function.update x 0 1)) := by
      have hc := hconv x 0 hx
      have hm1 : F (Function.update x 0 0) ≤ max (F (Function.update x 0 0)) (F (Function.update x 0 1)) := le_max_left _ _
      have hm2 : F (Function.update x 0 1) ≤ max (F (Function.update x 0 0)) (F (Function.update x 0 1)) := le_max_right _ _
      nlinarith [(hx 0).1, (hx 0).2]
    let consR (v : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cases v y
    let consB (b0 : Bool) (br : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cases b0 br
    have hrec : ∀ b0 : Bool, ∃ b_rest : Fin n → Bool,
        F (Function.update x 0 (if b0 then 1 else 0)) ≤
          F (consR (if b0 then 1 else 0) (fun j => if b_rest j then 1 else 0)) := fun b0 => by
      let G : (Fin n → ℝ) → ℝ := fun y => F (consR (if b0 then 1 else 0) y)
      obtain ⟨b_rest, hb_rest⟩ := ih G (fun y i hy => by
        have hbd : ∀ j : Fin (n + 1), 0 ≤ consR (if b0 then 1 else 0) y j ∧ consR (if b0 then 1 else 0) y j ≤ 1 :=
          Fin.cases (by cases b0 <;> simp [consR]) hy
        have hupd : ∀ v : ℝ, Function.update (consR (if b0 then 1 else 0) y) i.succ v =
            consR (if b0 then 1 else 0) (Function.update y i v) := fun v => funext <|
          Fin.cases (by simp [consR, Function.update, (Fin.succ_ne_zero i).symm])
            (fun k => by by_cases h : k = i <;> simp [consR, Function.update, h])
        simpa [G, hupd, consR] using hconv (consR (if b0 then 1 else 0) y) i.succ hbd) x' (fun j => hx j.succ)
      refine ⟨b_rest, ?_⟩
      rw [show Function.update x 0 (if b0 then 1 else 0) = consR (if b0 then 1 else 0) x' from
        funext (Fin.cases (by simp [consR, Function.update]) (fun k => by simp [consR, Function.update, Fin.succ_ne_zero, x']))]
      exact hb_rest
    rcases le_total (F (Function.update x 0 0)) (F (Function.update x 0 1)) with hle | hle
    · rw [max_eq_right hle] at h0; obtain ⟨br, hbr⟩ := hrec true
      have heq : (fun j : Fin (n + 1) => if consB true br j then (1 : ℝ) else 0) =
          consR 1 (fun j => if br j then 1 else 0) :=
        funext (Fin.cases (by simp [consB, consR]) (fun _ => by simp [consB, consR]))
      exact ⟨consB true br, by rw [heq]; simpa using le_trans h0 hbr⟩
    · rw [max_eq_left hle] at h0; obtain ⟨br, hbr⟩ := hrec false
      have heq : (fun j : Fin (n + 1) => if consB false br j then (1 : ℝ) else 0) =
          consR 0 (fun j => if br j then 1 else 0) :=
        funext (Fin.cases (by simp [consB, consR]) (fun _ => by simp [consB, consR]))
      exact ⟨consB false br, by rw [heq]; simpa using le_trans h0 hbr⟩

def z5Step (d : Fin 3) : ZMod 5 := match d.val with | 0 => 4 | 1 => 0 | _ => 1
noncomputable def z5Prob (p : ℝ) (z : Bool) : ℝ := if z then p else 1 - p
noncomputable def z5P1 (ν₀ : ZMod 5 → ℝ) (z : Bool) (x : ZMod 5) : ℝ := (1 / 5 : ℝ) * z5Prob (ν₀ x) z
noncomputable def z5P2 (ν₀ : ZMod 5 → ℝ) (φ₁ : Bool → Fin 3 → ℝ) (z : Bool) (x : ZMod 5) : ℝ :=
  ∑ x₀ : ZMod 5, ∑ z₁ : Bool, ∑ d₁ : Fin 3,
    if x₀ + z5Step d₁ = x then z5P1 ν₀ z₁ x₀ * (1 / 3 : ℝ) * z5Prob (φ₁ z₁ d₁) z else 0
noncomputable def z5P3 (ν₀ : ZMod 5 → ℝ) (φ₁ φ₂ : Bool → Fin 3 → ℝ) (z : Bool) (x : ZMod 5) : ℝ :=
  ∑ x₁ : ZMod 5, ∑ z₂ : Bool, ∑ d₂ : Fin 3,
    if x₁ + z5Step d₂ = x then z5P2 ν₀ φ₁ z₂ x₁ * (1 / 3 : ℝ) * z5Prob (φ₂ z₂ d₂) z else 0
noncomputable def sup5 (f : ZMod 5 → ℝ) : ℝ := (univ : Finset (ZMod 5)).sup' univ_nonempty f
def max5 (g : ZMod 5 → ℕ) : ℕ := max (max (max (max (g 0) (g 1)) (g 2)) (g 3)) (g 4)
noncomputable def z5Acc (P : Bool → ZMod 5 → ℝ) : ℝ := sup5 (P false) + sup5 (P true)

-- Zero-mod fast Bool-based integer evaluator for deterministic `ℤ_5` triples (kernel `decide` in ~6s)
def z5b2n (b : Bool) : Nat := if b then 1 else 0
def z5Eval6 (a0 a1 a2 b0 b1 b2 z : Bool) (d : Nat) : Bool :=
  if z then (if d == 0 then b0 else if d == 1 then b1 else b2)
       else (if d == 0 then a0 else if d == 1 then a1 else a2)
def z5Step2 (s0 s1 s2 s3 s4 a0 a1 a2 b0 b1 b2 : Bool) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let e := z5Eval6 a0 a1 a2 b0 b1 b2
  let k (sa sb sc z : Bool) : Nat := z5b2n (e sa 0 == z) + z5b2n (e sb 1 == z) + z5b2n (e sc 2 == z)
  (k s1 s0 s4 false, k s2 s1 s0 false, k s3 s2 s1 false, k s4 s3 s2 false, k s0 s4 s3 false,
   k s1 s0 s4 true,  k s2 s1 s0 true,  k s3 s2 s1 true,  k s4 s3 s2 true,  k s0 s4 s3 true)
def z5Step3Max (f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 : Nat) (a0 a1 a2 b0 b1 b2 : Bool) : Nat :=
  let k (fa fb fc ta tb tc : Nat) (z : Bool) : Nat :=
    (if a0 == z then fa else 0) + (if a1 == z then fb else 0) + (if a2 == z then fc else 0) +
    (if b0 == z then ta else 0) + (if b1 == z then tb else 0) + (if b2 == z then tc else 0)
  max (max (max (max (k f1 f0 f4 t1 t0 t4 false) (k f2 f1 f0 t2 t1 t0 false))
                     (k f3 f2 f1 t3 t2 t1 false)) (k f4 f3 f2 t4 t3 t2 false)) (k f0 f4 f3 t0 t4 t3 false) +
  max (max (max (max (k f1 f0 f4 t1 t0 t4 true)  (k f2 f1 f0 t2 t1 t0 true))
                     (k f3 f2 f1 t3 t2 t1 true))  (k f4 f3 f2 t4 t3 t2 true))  (k f0 f4 f3 t0 t4 t3 true)
def boolAll (g : Bool → Bool) : Bool := g false && g true

lemma boolAll_spec {g : Bool → Bool} (h : boolAll g = true) (b : Bool) : g b = true := by
  unfold boolAll at h; cases b <;> simp_all

def z5Forall6 (P : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  boolAll fun a0 => boolAll fun a1 => boolAll fun a2 => boolAll fun b0 => boolAll fun b1 => boolAll fun b2 => P a0 a1 a2 b0 b1 b2
def z5CheckCanon (s0 s1 s2 s3 s4 : Bool) : Bool :=
  z5Forall6 fun a0 a1 a2 b0 b1 b2 =>
    let (f0, f1, f2, f3, f4, t0, t1, t2, t3, t4) := z5Step2 s0 s1 s2 s3 s4 a0 a1 a2 b0 b1 b2
    (max (max (max (max f0 f1) f2) f3) f4 + max (max (max (max t0 t1) t2) t3) t4 <= 5) ||
    z5Forall6 fun c0 c1 c2 d0 d1 d2 => (z5Step3Max f0 f1 f2 f3 f4 t0 t1 t2 t3 t4 c0 c1 c2 d0 d1 d2 <= 17)

lemma z5Forall6_spec (P : Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    (h : z5Forall6 P = true) (a0 a1 a2 b0 b1 b2 : Bool) : P a0 a1 a2 b0 b1 b2 = true :=
  boolAll_spec (boolAll_spec (boolAll_spec (boolAll_spec (boolAll_spec (boolAll_spec h a0) a1) a2) b0) b1) b2

lemma z5CheckCanon_all :
    z5CheckCanon true false false false false = true ∧
    z5CheckCanon true true false false false = true ∧
    z5CheckCanon true false true false false = true :=
  ⟨by decide, by decide, by decide⟩

def z5Rot (s0 s1 s2 s3 s4 : Bool) (r : Nat) (fl : Bool) : Bool × Bool × Bool × Bool × Bool :=
  let get (i : Nat) : Bool :=
    match i % 5 with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4
  (xor (get r) fl, xor (get (r + 1)) fl, xor (get (r + 2)) fl, xor (get (r + 3)) fl, xor (get (r + 4)) fl)

def z5IsCanon (t : Bool × Bool × Bool × Bool × Bool) : Bool :=
  t == (true, false, false, false, false) ||
  t == (true, true, false, false, false) ||
  t == (true, false, true, false, false)

def z5FindOrbit (s0 s1 s2 s3 s4 : Bool) : Nat × Bool :=
  if z5IsCanon (z5Rot s0 s1 s2 s3 s4 0 false) then (0, false)
  else if z5IsCanon (z5Rot s0 s1 s2 s3 s4 1 false) then (1, false)
  else if z5IsCanon (z5Rot s0 s1 s2 s3 s4 2 false) then (2, false)
  else if z5IsCanon (z5Rot s0 s1 s2 s3 s4 3 false) then (3, false)
  else if z5IsCanon (z5Rot s0 s1 s2 s3 s4 4 false) then (4, false)
  else if z5IsCanon (z5Rot s0 s1 s2 s3 s4 0 true) then (0, true)
  else if z5IsCanon (z5Rot s0 s1 s2 s3 s4 1 true) then (1, true)
  else if z5IsCanon (z5Rot s0 s1 s2 s3 s4 2 true) then (2, true)
  else if z5IsCanon (z5Rot s0 s1 s2 s3 s4 3 true) then (3, true)
  else (4, true)

lemma z5_findOrbit_ok (s0 s1 s2 s3 s4 : Bool)
    (hnc : ¬ (s0 = s1 ∧ s1 = s2 ∧ s2 = s3 ∧ s3 = s4)) :
    let p := z5FindOrbit s0 s1 s2 s3 s4
    z5IsCanon (z5Rot s0 s1 s2 s3 s4 p.1 p.2) = true ∧ p.1 < 5 := by
  have hall : (boolAll fun s0 => boolAll fun s1 => boolAll fun s2 => boolAll fun s3 => boolAll fun s4 =>
      (s0 == s1 && s1 == s2 && s2 == s3 && s3 == s4) ||
      (let p := z5FindOrbit s0 s1 s2 s3 s4; z5IsCanon (z5Rot s0 s1 s2 s3 s4 p.1 p.2) && decide (p.1 < 5))) = true := by
    decide
  have hs := boolAll_spec (boolAll_spec (boolAll_spec (boolAll_spec (boolAll_spec hall s0) s1) s2) s3) s4
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨h01, h12⟩, h23⟩, h34⟩ | hok
  · exact absurd ⟨h01, h12, h23, h34⟩ hnc
  · exact hok

lemma z5_orbit5 (s0 s1 s2 s3 s4 : Bool)
    (hnc : ¬ (s0 = s1 ∧ s1 = s2 ∧ s2 = s3 ∧ s3 = s4)) :
    ∃ (r : ZMod 5) (fl : Bool),
      let S : ZMod 5 → Bool := fun x => match x.val with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4
      let T : ZMod 5 → Bool := fun x => xor (S (x + r)) fl
      (T 0 = true ∧ T 1 = false ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false) ∨
      (T 0 = true ∧ T 1 = true ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false) ∨
      (T 0 = true ∧ T 1 = false ∧ T 2 = true ∧ T 3 = false ∧ T 4 = false) := by
  obtain ⟨hok, hlt⟩ := z5_findOrbit_ok s0 s1 s2 s3 s4 hnc
  set p := z5FindOrbit s0 s1 s2 s3 s4
  refine ⟨(p.1 : ZMod 5), p.2, ?_⟩
  have hval : ∀ (k : Nat), k < 5 → (((k : ZMod 5) + (p.1 : ZMod 5)).val) = (p.1 + k) % 5 := fun k hk => by
    rw [show ((k : ZMod 5) + (p.1 : ZMod 5)) = (((p.1 + k : Nat) : ZMod 5)) by push_cast; ring, ZMod.val_natCast]
  dsimp only
  simp only [z5IsCanon, z5Rot, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hok
  have hm : ∀ (k : Nat) (hk : k < 5),
      (match ((k : ZMod 5) + (p.1 : ZMod 5)).val with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4) =
      (match (p.1 + k) % 5 with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4) := fun k hk => by rw [hval k hk]
  have h0 := hm 0 (by omega); have h1 := hm 1 (by omega); have h2 := hm 2 (by omega)
  have h3 := hm 3 (by omega); have h4 := hm 4 (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.add_zero] at h0 h1 h2 h3 h4
  rw [h0, h1, h2, h3, h4]
  rcases hok with (⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩) | ⟨a, b, c, d, e⟩
  · left; exact ⟨a, b, c, d, e⟩
  · right; left; exact ⟨a, b, c, d, e⟩
  · right; right; exact ⟨a, b, c, d, e⟩

lemma z5_acc_le_two_fifths (ν₀ : ZMod 5 → ℝ) (φ₁ φ₂ : Bool → Fin 3 → ℝ)
    (hν : ∀ x, 0 ≤ ν₀ x ∧ ν₀ x ≤ 1) (hφ₁ : ∀ z d, 0 ≤ φ₁ z d ∧ φ₁ z d ≤ 1)
    (hφ₂ : ∀ z d, 0 ≤ φ₂ z d ∧ φ₂ z d ≤ 1) :
    z5Acc (z5P1 ν₀) ≤ 2 / 5 ∧ z5Acc (z5P2 ν₀ φ₁) ≤ 2 / 5 ∧ z5Acc (z5P3 ν₀ φ₁ φ₂) ≤ 2 / 5 := by
  have hpb : ∀ (p : ℝ) (z : Bool), 0 ≤ p ∧ p ≤ 1 → 0 ≤ z5Prob p z ∧ z5Prob p z ≤ 1 := fun p z ⟨h1, h2⟩ => by
    unfold z5Prob; cases z <;> simp <;> constructor <;> linarith
  have h1 : z5Acc (z5P1 ν₀) ≤ 2 / 5 := by
    have hz : ∀ z, sup5 (z5P1 ν₀ z) ≤ 1 / 5 := fun z =>
      sup'_le _ _ fun x _ => by unfold z5P1; linarith [(hpb _ z (hν x)).2]
    unfold z5Acc; linarith [hz false, hz true]
  have hz1 : ∀ x₀, ∑ z₁ : Bool, z5P1 ν₀ z₁ x₀ = 1 / 5 := fun x₀ => by simp [z5P1, z5Prob]; ring
  have hP1nn : ∀ z₁ x₀, 0 ≤ z5P1 ν₀ z₁ x₀ := fun z₁ x₀ => mul_nonneg (by norm_num) (hpb _ z₁ (hν x₀)).1
  have hstep_sum : ∀ (P : Bool → ZMod 5 → ℝ) (φ : Bool → Fin 3 → ℝ),
      (∀ z x, 0 ≤ P z x) → (∀ x, ∑ z : Bool, P z x = 1 / 5) → (∀ z d, 0 ≤ φ z d ∧ φ z d ≤ 1) →
      (∀ z x, ∑ x' : ZMod 5, ∑ z' : Bool, ∑ d : Fin 3,
        (if x' + z5Step d = x then P z' x' * (1 / 3 : ℝ) * z5Prob (φ z' d) z else 0) ≤ 1 / 5) ∧
      (∀ x, ∑ z : Bool, ∑ x' : ZMod 5, ∑ z' : Bool, ∑ d : Fin 3,
        (if x' + z5Step d = x then P z' x' * (1 / 3 : ℝ) * z5Prob (φ z' d) z else 0) = 1 / 5) := by
    intro P φ hPnn hPs hφ
    have hbase : ∀ x, ∑ x' : ZMod 5, ∑ z' : Bool, ∑ d : Fin 3,
        (if x' + z5Step d = x then P z' x' * (1 / 3 : ℝ) else 0) = 1 / 5 := fun x => by
      have h1 : ∀ x' : ZMod 5, ∑ z' : Bool, ∑ d : Fin 3, (if x' + z5Step d = x then P z' x' * (1 / 3 : ℝ) else 0) =
          ∑ d : Fin 3, if x' + z5Step d = x then (∑ z' : Bool, P z' x') * (1 / 3 : ℝ) else 0 := fun x' => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs
        · rw [Finset.sum_mul]
        · simp
      simp_rw [h1, hPs]
      rw [Finset.sum_comm]
      have h2 : ∀ d : Fin 3, ∑ x' : ZMod 5, (if x' + z5Step d = x then (1 / 5 : ℝ) * (1 / 3 : ℝ) else 0) =
          (1 / 5 : ℝ) * (1 / 3 : ℝ) := fun d => by
        simp_rw [show ∀ x' : ZMod 5, x' + z5Step d = x ↔ x' = x - z5Step d from fun _ => eq_sub_iff_add_eq.symm]
        simp
      simp_rw [h2]; norm_num
    refine ⟨fun z x => ?_, fun x => ?_⟩
    · rw [← hbase x]
      refine Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun z' _ => Finset.sum_le_sum fun d _ => ?_
      split_ifs
      · nlinarith [hPnn z' x', (hpb _ z (hφ z' d)).2]
      · exact le_rfl
    · rw [← hbase x, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · rw [← Finset.mul_sum]; simp [z5Prob]
      · simp
  have hs2 := hstep_sum (z5P1 ν₀) φ₁ hP1nn hz1 hφ₁
  have hP2nn : ∀ z x, 0 ≤ z5P2 ν₀ φ₁ z x := fun z x =>
    Finset.sum_nonneg fun x₀ _ => Finset.sum_nonneg fun z₁ _ => Finset.sum_nonneg fun d₁ _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hP1nn z₁ x₀) (by norm_num)) (hpb _ z (hφ₁ z₁ d₁)).1
      · exact le_rfl
  have hs3 := hstep_sum (z5P2 ν₀ φ₁) φ₂ hP2nn hs2.2 hφ₂
  refine ⟨h1, ?_, ?_⟩
  · unfold z5Acc
    have h2 : ∀ z, sup5 (z5P2 ν₀ φ₁ z) ≤ 1 / 5 := fun z => sup'_le _ _ fun x _ => hs2.1 z x
    linarith [h2 false, h2 true]
  · unfold z5Acc
    have h3 : ∀ z, sup5 (z5P3 ν₀ φ₁ φ₂ z) ≤ 1 / 5 := fun z => sup'_le _ _ fun x _ => hs3.1 z x
    linarith [h3 false, h3 true]

lemma zmod5_le_max5 (g : ZMod 5 → ℕ) (x : ZMod 5) : g x ≤ max5 g := by
  unfold max5
  have hx : ∀ y : ZMod 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  rcases hx x with rfl | rfl | rfl | rfl | rfl <;> omega

lemma z5_step3_max_bound (c2 : Bool → ZMod 5 → ℕ) (f₂ : Bool → Fin 3 → Bool)
    (h3 : z5Step3Max (c2 false 0) (c2 false 1) (c2 false 2) (c2 false 3) (c2 false 4)
        (c2 true 0) (c2 true 1) (c2 true 2) (c2 true 3) (c2 true 4)
        (f₂ false 0) (f₂ false 1) (f₂ false 2) (f₂ true 0) (f₂ true 1) (f₂ true 2) ≤ 17) :
    let c3 : Bool → ZMod 5 → ℕ := fun z x =>
      (if f₂ false 0 == z then c2 false (x + 1) else 0) + (if f₂ false 1 == z then c2 false x else 0) +
      (if f₂ false 2 == z then c2 false (x + 4) else 0) + (if f₂ true 0 == z then c2 true (x + 1) else 0) +
      (if f₂ true 1 == z then c2 true x else 0) + (if f₂ true 2 == z then c2 true (x + 4) else 0)
    max5 (c3 false) + max5 (c3 true) ≤ 17 := h3

lemma z5_step_sum (F : ZMod 5 → Bool → Fin 3 → ℝ) (x : ZMod 5) :
    (∑ y : ZMod 5, ∑ z : Bool, ∑ d : Fin 3, if y + z5Step d = x then F y z d else 0) =
    (∑ z : Bool, F (x + 1) z 0) + (∑ z : Bool, F x z 1) + (∑ z : Bool, F (x + 4) z 2) := by
  have h1 : ∀ d : Fin 3, ∑ y : ZMod 5, ∑ z : Bool, (if y + z5Step d = x then F y z d else 0) =
      ∑ z : Bool, F (x - z5Step d) z d := fun d => by
    simp_rw [show ∀ y : ZMod 5, y + z5Step d = x ↔ y = x - z5Step d from fun _ => eq_sub_iff_add_eq.symm]
    rw [← add_sum_erase _ _ (mem_univ (x - z5Step d)),
        sum_eq_zero fun y hy => sum_eq_zero fun _ _ => if_neg (mem_erase.1 hy).1, add_zero]
    simp
  trans ∑ d : Fin 3, ∑ y : ZMod 5, ∑ z : Bool, if y + z5Step d = x then F y z d else 0
  · calc ∑ y : ZMod 5, ∑ z : Bool, ∑ d : Fin 3, (if y + z5Step d = x then F y z d else 0)
        = ∑ y : ZMod 5, ∑ d : Fin 3, ∑ z : Bool, (if y + z5Step d = x then F y z d else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d : Fin 3, ∑ y : ZMod 5, ∑ z : Bool, (if y + z5Step d = x then F y z d else 0) :=
          Finset.sum_comm
  · simp_rw [h1, Fin.sum_univ_three]
    rw [show x - z5Step 0 = x + 1 by rw [show z5Step 0 = 4 from rfl, sub_eq_add_neg, show -(4 : ZMod 5) = 1 by decide],
        show x - z5Step 1 = x by rw [show z5Step 1 = 0 from rfl, sub_zero],
        show x - z5Step 2 = x + 4 by rw [show z5Step 2 = 1 from rfl, sub_eq_add_neg, show -(1 : ZMod 5) = 4 by decide]]

lemma z5_lin3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (t : ℝ) (f f0 f1 : α → β → γ → ℝ)
    (h : ∀ a b c, f a b c = (1 - t) * f0 a b c + t * f1 a b c) :
    ∑ a, ∑ b, ∑ c, f a b c = (1 - t) * (∑ a, ∑ b, ∑ c, f0 a b c) + t * (∑ a, ∑ b, ∑ c, f1 a b c) := by
  simp_rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => h a b c

lemma z5_det_obstruction (S₀ : ZMod 5 → Bool) (f₁ f₂ : Bool → Fin 3 → Bool) :
    let ν₀ : ZMod 5 → ℝ := fun x => if S₀ x then 1 else 0
    let φ₁ : Bool → Fin 3 → ℝ := fun z d => if f₁ z d then 1 else 0
    let φ₂ : Bool → Fin 3 → ℝ := fun z d => if f₂ z d then 1 else 0
    z5Acc (z5P1 ν₀) ≤ 17 / 45 ∨ z5Acc (z5P2 ν₀ φ₁) ≤ 17 / 45 ∨ z5Acc (z5P3 ν₀ φ₁ φ₂) ≤ 17 / 45 := by
  dsimp only
  have hP2_eval : ∀ (T : ZMod 5 → Bool) (g₁ : Bool → Fin 3 → Bool) (z : Bool) (x : ZMod 5),
      z5P2 (fun y => if T y then 1 else 0) (fun z' d => if g₁ z' d then 1 else 0) z x =
      ((z5b2n (g₁ (T (x + 1)) 0 == z) + z5b2n (g₁ (T x) 1 == z) + z5b2n (g₁ (T (x + 4)) 2 == z) : ℕ) : ℝ) / 15 := by
    intro T g₁ z x; unfold z5P2
    rw [z5_step_sum (fun y z₁ d => z5P1 (fun w => if T w then 1 else 0) z₁ y * (1 / 3 : ℝ) * z5Prob (if g₁ z₁ d then 1 else 0) z) x]
    have h1 : ∀ y d, ∑ z₁ : Bool, z5P1 (fun w => if T w then 1 else 0) z₁ y * (1 / 3 : ℝ) * z5Prob (if g₁ z₁ d then 1 else 0) z =
        ((z5b2n (g₁ (T y) d == z) : ℕ) : ℝ) / 15 := fun y d => by
      simp only [Fintype.sum_bool, z5P1, z5Prob, z5b2n]
      cases T y <;> cases g₁ false d <;> cases g₁ true d <;> cases z <;> norm_num
    rw [h1, h1, h1]; push_cast; ring
  have hP3_eval : ∀ (T : ZMod 5 → Bool) (g₁ g₂ : Bool → Fin 3 → Bool) (z : Bool) (x : ZMod 5),
      let c2 (zb : Bool) (y : ZMod 5) : ℕ :=
        z5b2n (g₁ (T (y + 1)) 0 == zb) + z5b2n (g₁ (T y) 1 == zb) + z5b2n (g₁ (T (y + 4)) 2 == zb)
      z5P3 (fun y => if T y then 1 else 0) (fun z' d => if g₁ z' d then 1 else 0)
           (fun z' d => if g₂ z' d then 1 else 0) z x =
      (((if g₂ false 0 == z then c2 false (x + 1) else 0) + (if g₂ false 1 == z then c2 false x else 0) +
        (if g₂ false 2 == z then c2 false (x + 4) else 0) + (if g₂ true 0 == z then c2 true (x + 1) else 0) +
        (if g₂ true 1 == z then c2 true x else 0) + (if g₂ true 2 == z then c2 true (x + 4) else 0) : ℕ) : ℝ) / 45 := by
    intro T g₁ g₂ z x; dsimp only; unfold z5P3
    let c2 : Bool → ZMod 5 → ℕ := fun zb y =>
      z5b2n (g₁ (T (y + 1)) 0 == zb) + z5b2n (g₁ (T y) 1 == zb) + z5b2n (g₁ (T (y + 4)) 2 == zb)
    rw [z5_step_sum (fun y z₂ d => z5P2 (fun w => if T w then 1 else 0) (fun z' d' => if g₁ z' d' then 1 else 0) z₂ y * (1 / 3 : ℝ) * z5Prob (if g₂ z₂ d then 1 else 0) z) x]
    have h1 : ∀ y d, ∑ z₂ : Bool, z5P2 (fun w => if T w then 1 else 0) (fun z' d' => if g₁ z' d' then 1 else 0) z₂ y * (1 / 3 : ℝ) *
        z5Prob (if g₂ z₂ d then 1 else 0) z =
        (((if g₂ false d == z then c2 false y else 0) + (if g₂ true d == z then c2 true y else 0) : ℕ) : ℝ) / 45 := fun y d => by
      simp only [Fintype.sum_bool, hP2_eval, z5Prob, c2]
      cases g₂ false d <;> cases g₂ true d <;> cases z <;> (simp; try ring)
    rw [h1, h1, h1]; dsimp only [c2]; push_cast; ring
  by_cases hconst : S₀ 0 = S₀ 1 ∧ S₀ 1 = S₀ 2 ∧ S₀ 2 = S₀ 3 ∧ S₀ 3 = S₀ 4
  · left; unfold z5Acc
    have hall : ∀ x : ZMod 5, S₀ x = S₀ 0 := fun x => by fin_cases x <;> simp [hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2]
    cases h0 : S₀ 0
    · have hF : sup5 (z5P1 (fun x => if S₀ x then 1 else 0) false) ≤ 1 / 5 :=
        sup'_le _ _ fun x _ => by simp [z5P1, z5Prob, hall x, h0]
      have hT : sup5 (z5P1 (fun x => if S₀ x then 1 else 0) true) ≤ 0 :=
        sup'_le _ _ fun x _ => by simp [z5P1, z5Prob, hall x, h0]
      linarith
    · have hF : sup5 (z5P1 (fun x => if S₀ x then 1 else 0) false) ≤ 0 :=
        sup'_le _ _ fun x _ => by simp [z5P1, z5Prob, hall x, h0]
      have hT : sup5 (z5P1 (fun x => if S₀ x then 1 else 0) true) ≤ 1 / 5 :=
        sup'_le _ _ fun x _ => by simp [z5P1, z5Prob, hall x, h0]
      linarith
  · obtain ⟨r, fl, horb⟩ := z5_orbit5 (S₀ 0) (S₀ 1) (S₀ 2) (S₀ 3) (S₀ 4) hconst
    let T : ZMod 5 → Bool := fun x => xor (S₀ (x + r)) fl
    let g₁ : Bool → Fin 3 → Bool := fun z d => f₁ (xor z fl) d
    have hSeq : ∀ x : ZMod 5, S₀ x = match x.val with | 0 => S₀ 0 | 1 => S₀ 1 | 2 => S₀ 2 | 3 => S₀ 3 | _ => S₀ 4 :=
      fun x => by fin_cases x <;> rfl
    have hT_canon : (T 0 = true ∧ T 1 = false ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false) ∨
        (T 0 = true ∧ T 1 = true ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false) ∨
        (T 0 = true ∧ T 1 = false ∧ T 2 = true ∧ T 3 = false ∧ T 4 = false) := by simpa [T, ← hSeq] using horb
    have h1g : ∀ y : ZMod 5, g₁ (T y) = f₁ (S₀ (y + r)) := fun y => funext fun d => by
      dsimp [g₁, T]; cases fl <;> cases S₀ (y + r) <;> rfl
    have hP2_sh : ∀ z x, z5P2 (fun y => if S₀ y then 1 else 0) (fun z' d => if f₁ z' d then 1 else 0) z (x + r) =
        z5P2 (fun y => if T y then 1 else 0) (fun z' d => if g₁ z' d then 1 else 0) z x := fun z x => by
      rw [hP2_eval, hP2_eval, h1g (x + 1), h1g x, h1g (x + 4), show x + 1 + r = x + r + 1 by abel, show x + 4 + r = x + r + 4 by abel]
    have hP3_sh : ∀ z x, z5P3 (fun y => if S₀ y then 1 else 0) (fun z' d => if f₁ z' d then 1 else 0)
        (fun z' d => if f₂ z' d then 1 else 0) z (x + r) =
        z5P3 (fun y => if T y then 1 else 0) (fun z' d => if g₁ z' d then 1 else 0) (fun z' d => if f₂ z' d then 1 else 0) z x := fun z x => by
      rw [hP3_eval, hP3_eval]
      have h2 : ∀ zb y, (z5b2n (g₁ (T (y + 1)) 0 == zb) + z5b2n (g₁ (T y) 1 == zb) + z5b2n (g₁ (T (y + 4)) 2 == zb)) =
          (z5b2n (f₁ (S₀ (y + r + 1)) 0 == zb) + z5b2n (f₁ (S₀ (y + r)) 1 == zb) + z5b2n (f₁ (S₀ (y + r + 4)) 2 == zb)) :=
        fun zb y => by rw [h1g, h1g, h1g, show y + 1 + r = y + r + 1 by abel, show y + 4 + r = y + r + 4 by abel]
      simp only [h2, show x + 1 + r = x + r + 1 by abel, show x + 4 + r = x + r + 4 by abel]
    have hacc_sh : ∀ (P Q : Bool → ZMod 5 → ℝ), (∀ z x, P z (x + r) = Q z x) → z5Acc P = z5Acc Q := fun P Q hPQ => by
      have hs : ∀ z, sup5 (P z) = sup5 (Q z) := fun z => le_antisymm
        (sup'_le _ _ fun x _ => by rw [show P z x = Q z (x - r) by simpa using hPQ z (x - r)]; exact le_sup' (f := Q z) (mem_univ _))
        (sup'_le _ _ fun x _ => by rw [← hPQ z x]; exact le_sup' (f := P z) (mem_univ _))
      unfold z5Acc; rw [hs false, hs true]
    have hchk : z5CheckCanon (T 0) (T 1) (T 2) (T 3) (T 4) = true := by
      rcases hT_canon with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
      · rw [h0, h1, h2, h3, h4]; exact z5CheckCanon_all.1
      · rw [h0, h1, h2, h3, h4]; exact z5CheckCanon_all.2.1
      · rw [h0, h1, h2, h3, h4]; exact z5CheckCanon_all.2.2
    have hspec := z5Forall6_spec _ hchk (g₁ false 0) (g₁ false 1) (g₁ false 2) (g₁ true 0) (g₁ true 1) (g₁ true 2)
    dsimp only at hspec
    set tup := z5Step2 (T 0) (T 1) (T 2) (T 3) (T 4) (g₁ false 0) (g₁ false 1) (g₁ false 2) (g₁ true 0) (g₁ true 1) (g₁ true 2)
    let c2 : Bool → ZMod 5 → ℕ := fun zb y =>
      z5b2n (g₁ (T (y + 1)) 0 == zb) + z5b2n (g₁ (T y) 1 == zb) + z5b2n (g₁ (T (y + 4)) 2 == zb)
    have htup_eq : tup = (c2 false 0, c2 false 1, c2 false 2, c2 false 3, c2 false 4,
        c2 true 0, c2 true 1, c2 true 2, c2 true 3, c2 true 4) := by
      dsimp only [tup, z5Step2, c2]
      have h0 : z5Eval6 (g₁ false 0) (g₁ false 1) (g₁ false 2) (g₁ true 0) (g₁ true 1) (g₁ true 2) = fun z d =>
          if d = 0 then g₁ z 0 else if d = 1 then g₁ z 1 else g₁ z 2 := by
        funext z d; cases z <;> rcases d with _ | _ | _ <;> simp [z5Eval6]
      simp only [h0, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]; rfl
    rw [htup_eq, Bool.or_eq_true] at hspec
    rcases hspec with h2le | h3all
    · right; left; rw [hacc_sh _ _ hP2_sh]; unfold z5Acc
      have h2nat : max5 (c2 false) + max5 (c2 true) ≤ 5 := by simpa [max5] using h2le
      have hb : ∀ z, sup5 (z5P2 (fun y => if T y then 1 else 0) (fun z' d => if g₁ z' d then 1 else 0) z) ≤ (max5 (c2 z) : ℝ) / 15 := fun z =>
        sup'_le _ _ fun x _ => by rw [hP2_eval]; exact div_le_div_of_nonneg_right (by exact_mod_cast zmod5_le_max5 (c2 z) x) (by norm_num)
      have h2R : (max5 (c2 false) : ℝ) + (max5 (c2 true) : ℝ) ≤ 5 := by exact_mod_cast h2nat
      linarith [hb false, hb true]
    · right; right; rw [hacc_sh _ _ hP3_sh]; unfold z5Acc
      have h3sp := z5Forall6_spec _ h3all (f₂ false 0) (f₂ false 1) (f₂ false 2) (f₂ true 0) (f₂ true 1) (f₂ true 2)
      have h3nat : z5Step3Max (c2 false 0) (c2 false 1) (c2 false 2) (c2 false 3) (c2 false 4)
          (c2 true 0) (c2 true 1) (c2 true 2) (c2 true 3) (c2 true 4)
          (f₂ false 0) (f₂ false 1) (f₂ false 2) (f₂ true 0) (f₂ true 1) (f₂ true 2) ≤ 17 := by simpa using h3sp
      let c3 : Bool → ZMod 5 → ℕ := fun z x =>
        (if f₂ false 0 == z then c2 false (x + 1) else 0) + (if f₂ false 1 == z then c2 false x else 0) +
        (if f₂ false 2 == z then c2 false (x + 4) else 0) + (if f₂ true 0 == z then c2 true (x + 1) else 0) +
        (if f₂ true 1 == z then c2 true x else 0) + (if f₂ true 2 == z then c2 true (x + 4) else 0)
      have h3eq := z5_step3_max_bound c2 f₂ h3nat
      have hb : ∀ z, sup5 (z5P3 (fun y => if T y then 1 else 0) (fun z' d => if g₁ z' d then 1 else 0)
            (fun z' d => if f₂ z' d then 1 else 0) z) ≤ (max5 (c3 z) : ℝ) / 45 := fun z =>
        sup'_le _ _ fun x _ => by rw [hP3_eval]; exact div_le_div_of_nonneg_right (by exact_mod_cast zmod5_le_max5 (c3 z) x) (by norm_num)
      have h3R : (max5 (c3 false) : ℝ) + (max5 (c3 true) : ℝ) ≤ 17 := by exact_mod_cast h3eq
      linarith [hb false, hb true]

def z5Idx0 (x : ZMod 5) : Fin 17 := ⟨x.val, by have := ZMod.val_lt x; omega⟩
def z5Idx1 (z : Bool) (d : Fin 3) : Fin 17 :=
  ⟨5 + (if z then 3 else 0) + d.val, by cases z <;> (simp; omega)⟩
def z5Idx2 (z : Bool) (d : Fin 3) : Fin 17 :=
  ⟨11 + (if z then 3 else 0) + d.val, by cases z <;> (simp; omega)⟩

def prop2_z5_nondivisibility_obstruction_stmt : Prop :=
  ∀ (γ q : ℝ) (ν₀ : ZMod 5 → ℝ) (φ₁ φ₂ : Bool → Fin 3 → ℝ),
    0 < γ → γ < 1 → 0 ≤ q → q < 1 →
    (∀ x, 0 ≤ ν₀ x ∧ ν₀ x ≤ 1) → (∀ z d, 0 ≤ φ₁ z d ∧ φ₁ z d ≤ 1) → (∀ z d, 0 ≤ φ₂ z d ∧ φ₂ z d ≤ 1) →
    z5Acc (z5P1 ν₀) ≤ 2 / 5 ∧ z5Acc (z5P2 ν₀ φ₁) ≤ 2 / 5 ∧ z5Acc (z5P3 ν₀ φ₁ φ₂) ≤ 2 / 5 ∧
    (1 / 45 : ℝ) * γ ^ 3 * (1 - q) ^ 3 ≤
      γ * (1 - q) * (2 / 5 - z5Acc (z5P1 ν₀)) +
      γ ^ 2 * (1 - q) ^ 2 * (2 / 5 - z5Acc (z5P2 ν₀ φ₁)) +
      γ ^ 3 * (1 - q) ^ 3 * (2 / 5 - z5Acc (z5P3 ν₀ φ₁ φ₂))

theorem prop2_z5_nondivisibility_obstruction : prop2_z5_nondivisibility_obstruction_stmt := by
  intro γ q ν₀ φ₁ φ₂ hγ hγ1 hq hq1 hν hφ₁ hφ₂
  have hle := z5_acc_le_two_fifths ν₀ φ₁ φ₂ hν hφ₁ hφ₂
  refine ⟨hle.1, hle.2.1, hle.2.2, ?_⟩
  set w₁ := γ * (1 - q); set w₂ := γ ^ 2 * (1 - q) ^ 2; set w₃ := γ ^ 3 * (1 - q) ^ 3
  have hw₁ : 0 < w₁ := mul_pos hγ (sub_pos.2 hq1)
  have hw₁_lt : w₁ < 1 := by dsimp [w₁]; nlinarith
  have hw₂_eq : w₂ = w₁ ^ 2 := by dsimp [w₁, w₂]; ring
  have hw₃_eq : w₃ = w₂ * w₁ := by dsimp [w₁, w₂, w₃]; ring
  have hw₂_ge : w₃ ≤ w₂ := by rw [hw₃_eq, hw₂_eq]; nlinarith [sq_nonneg w₁]
  have hw₁_ge : w₃ ≤ w₁ := by rw [hw₃_eq, hw₂_eq]; nlinarith [sq_nonneg w₁]
  have hi0 : ∀ x, (z5Idx0 x).val < 5 := fun x => ZMod.val_lt x
  have hi1 : ∀ z d, 5 ≤ (z5Idx1 z d).val ∧ (z5Idx1 z d).val < 11 := fun z d => by
    unfold z5Idx1; cases z <;> (simp; omega)
  have hi2 : ∀ z d, 11 ≤ (z5Idx2 z d).val := fun z d => by
    unfold z5Idx2; cases z <;> (simp; try omega)
  let unν : (Fin 17 → ℝ) → ZMod 5 → ℝ := fun v x => v (z5Idx0 x)
  let unφ₁ : (Fin 17 → ℝ) → Bool → Fin 3 → ℝ := fun v z d => v (z5Idx1 z d)
  let unφ₂ : (Fin 17 → ℝ) → Bool → Fin 3 → ℝ := fun v z d => v (z5Idx2 z d)
  let Obj : (Fin 17 → ℝ) → ℝ := fun v =>
    w₁ * z5Acc (z5P1 (unν v)) + w₂ * z5Acc (z5P2 (unν v) (unφ₁ v)) + w₃ * z5Acc (z5P3 (unν v) (unφ₁ v) (unφ₂ v))
  have hpa : ∀ p z, z5Prob p z = (1 - p) * z5Prob 0 z + p * z5Prob 1 z := fun p z => by
    unfold z5Prob; cases z <;> simp
  have hsup_aff : ∀ (P : (Fin 17 → ℝ) → ZMod 5 → ℝ) (v : Fin 17 → ℝ) (i : Fin 17),
      (∀ x, P v x = (1 - v i) * P (update v i 0) x + v i * P (update v i 1) x) → 0 ≤ v i → v i ≤ 1 →
      sup5 (P v) ≤ (1 - v i) * sup5 (P (update v i 0)) + v i * sup5 (P (update v i 1)) :=
    fun P v i haff h0 h1 => sup'_le _ _ fun x _ => by
      rw [haff x]; exact add_le_add (mll (le_sup' _ (mem_univ x)) (by linarith)) (mll (le_sup' _ (mem_univ x)) h0)
  have haff : ∀ (v : Fin 17 → ℝ) (i : Fin 17) (z : Bool) (x : ZMod 5),
      (z5P1 (unν v) z x = (1 - v i) * z5P1 (unν (update v i 0)) z x + v i * z5P1 (unν (update v i 1)) z x) ∧
      (z5P2 (unν v) (unφ₁ v) z x = (1 - v i) * z5P2 (unν (update v i 0)) (unφ₁ (update v i 0)) z x +
        v i * z5P2 (unν (update v i 1)) (unφ₁ (update v i 1)) z x) ∧
      (z5P3 (unν v) (unφ₁ v) (unφ₂ v) z x =
        (1 - v i) * z5P3 (unν (update v i 0)) (unφ₁ (update v i 0)) (unφ₂ (update v i 0)) z x +
        v i * z5P3 (unν (update v i 1)) (unφ₁ (update v i 1)) (unφ₂ (update v i 1)) z x) := by
    intro v i z x
    have hP1 : ∀ z' x', z5P1 (unν v) z' x' = (1 - v i) * z5P1 (unν (update v i 0)) z' x' + v i * z5P1 (unν (update v i 1)) z' x' := fun z' x' => by
      unfold z5P1 unν; by_cases hi : z5Idx0 x' = i
      · rw [hi]; simp only [update_self]; rw [hpa (v i) z']; ring
      · simp only [update_of_ne hi]; ring
    have hP2 : ∀ z' x', z5P2 (unν v) (unφ₁ v) z' x' =
        (1 - v i) * z5P2 (unν (update v i 0)) (unφ₁ (update v i 0)) z' x' + v i * z5P2 (unν (update v i 1)) (unφ₁ (update v i 1)) z' x' := fun z' x' => by
      unfold z5P2; refine z5_lin3 (v i) _ _ _ fun x₀ z₁ d₁ => ?_; split_ifs
      · by_cases hi5 : i.val < 5
        · have hne : z5Idx1 z₁ d₁ ≠ i := fun h => by have := (hi1 z₁ d₁).1; rw [h] at this; omega
          dsimp [unφ₁]; simp only [update_of_ne hne]; rw [hP1 z₁ x₀]; ring
        · have hν' : ∀ u, unν (update v i u) = unν v := fun u => funext fun y => by
            dsimp [unν]; exact update_of_ne (fun h => by have := hi0 y; rw [h] at this; omega) _ _
          rw [hν' 0, hν' 1]; dsimp [unφ₁]; by_cases he : z5Idx1 z₁ d₁ = i
          · rw [he]; simp only [update_self]; rw [hpa (v i) z']; ring
          · simp only [update_of_ne he]; ring
      · ring
    have hP3 : z5P3 (unν v) (unφ₁ v) (unφ₂ v) z x =
        (1 - v i) * z5P3 (unν (update v i 0)) (unφ₁ (update v i 0)) (unφ₂ (update v i 0)) z x +
        v i * z5P3 (unν (update v i 1)) (unφ₁ (update v i 1)) (unφ₂ (update v i 1)) z x := by
      unfold z5P3; refine z5_lin3 (v i) _ _ _ fun x₁ z₂ d₂ => ?_; split_ifs
      · by_cases hi11 : i.val < 11
        · have hne : z5Idx2 z₂ d₂ ≠ i := fun h => by have := hi2 z₂ d₂; rw [h] at this; omega
          dsimp [unφ₂]; simp only [update_of_ne hne]; rw [hP2 z₂ x₁]; ring
        · have hν' : ∀ u, unν (update v i u) = unν v := fun u => funext fun y => by
            dsimp [unν]; exact update_of_ne (fun h => by have := hi0 y; rw [h] at this; omega) _ _
          have hφ1' : ∀ u, unφ₁ (update v i u) = unφ₁ v := fun u => funext fun z₁ => funext fun d₁ => by
            dsimp [unφ₁]; exact update_of_ne (fun h => by have := (hi1 z₁ d₁).2; rw [h] at this; omega) _ _
          rw [hν' 0, hν' 1, hφ1' 0, hφ1' 1]; dsimp [unφ₂]; by_cases he : z5Idx2 z₂ d₂ = i
          · rw [he]; simp only [update_self]; rw [hpa (v i) z]; ring
          · simp only [update_of_ne he]; ring
      · ring
    exact ⟨hP1 z x, hP2 z x, hP3⟩
  have hObj_conv : ∀ (v : Fin 17 → ℝ) (i : Fin 17), (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
      Obj v ≤ (1 - v i) * Obj (Function.update v i 0) + v i * Obj (Function.update v i 1) := fun v i hv => by
    dsimp only [Obj, z5Acc]
    have hw₂ : 0 ≤ w₂ := by rw [hw₂_eq]; exact sq_nonneg w₁
    have hw₃ : 0 ≤ w₃ := by rw [hw₃_eq]; exact mul_nonneg hw₂ (le_of_lt hw₁)
    nlinarith [hsup_aff (fun u => z5P1 (unν u) false) v i (fun x => (haff v i false x).1) (hv i).1 (hv i).2,
               hsup_aff (fun u => z5P1 (unν u) true) v i (fun x => (haff v i true x).1) (hv i).1 (hv i).2,
               hsup_aff (fun u => z5P2 (unν u) (unφ₁ u) false) v i (fun x => (haff v i false x).2.1) (hv i).1 (hv i).2,
               hsup_aff (fun u => z5P2 (unν u) (unφ₁ u) true) v i (fun x => (haff v i true x).2.1) (hv i).1 (hv i).2,
               hsup_aff (fun u => z5P3 (unν u) (unφ₁ u) (unφ₂ u) false) v i (fun x => (haff v i false x).2.2) (hv i).1 (hv i).2,
               hsup_aff (fun u => z5P3 (unν u) (unφ₁ u) (unφ₂ u) true) v i (fun x => (haff v i true x).2.2) (hv i).1 (hv i).2]
  let v₀ : Fin 17 → ℝ := fun i =>
    if _ : i.val < 5 then ν₀ (i.val : ZMod 5)
    else if _ : i.val < 8 then φ₁ false ⟨i.val - 5, by omega⟩
    else if _ : i.val < 11 then φ₁ true ⟨i.val - 8, by omega⟩
    else if _ : i.val < 14 then φ₂ false ⟨i.val - 11, by omega⟩
    else φ₂ true ⟨i.val - 14, by omega⟩
  have hv₀ : ∀ j, 0 ≤ v₀ j ∧ v₀ j ≤ 1 := fun j => by
    dsimp [v₀]; split_ifs <;> [exact hν _; exact hφ₁ _ _; exact hφ₁ _ _; exact hφ₂ _ _; exact hφ₂ _ _]
  have hunp : unν v₀ = ν₀ ∧ unφ₁ v₀ = φ₁ ∧ unφ₂ v₀ = φ₂ :=
    ⟨funext fun x => by dsimp [unν, z5Idx0, v₀]; simp [ZMod.val_lt x],
     funext fun z => funext fun d => by dsimp [unφ₁, z5Idx1, v₀]; cases z <;> fin_cases d <;> simp,
     funext fun z => funext fun d => by dsimp [unφ₂, z5Idx2, v₀]; cases z <;> fin_cases d <;> simp⟩
  obtain ⟨b, hb⟩ := coordwise_convex_le_boolean_corner Obj hObj_conv v₀ hv₀
  let S₀ : ZMod 5 → Bool := fun x => b (z5Idx0 x)
  let f₁ : Bool → Fin 3 → Bool := fun z d => b (z5Idx1 z d)
  let f₂ : Bool → Fin 3 → Bool := fun z d => b (z5Idx2 z d)
  have hdet_le := z5_acc_le_two_fifths (fun x => if S₀ x then 1 else 0)
    (fun z d => if f₁ z d then 1 else 0) (fun z d => if f₂ z d then 1 else 0)
    (fun x => by cases h : S₀ x <;> simp [h]) (fun z d => by cases h : f₁ z d <;> simp [h]) (fun z d => by cases h : f₂ z d <;> simp [h])
  have hobs := z5_det_obstruction S₀ f₁ f₂
  dsimp only [Obj] at hb
  rw [hunp.1, hunp.2.1, hunp.2.2] at hb
  have hw₂ : 0 ≤ w₂ := by rw [hw₂_eq]; exact sq_nonneg w₁
  have hw₃ : 0 ≤ w₃ := by rw [hw₃_eq]; exact mul_nonneg hw₂ (le_of_lt hw₁)
  rcases hobs with h1 | h2 | h3 <;> nlinarith [hdet_le.1, hdet_le.2.1, hdet_le.2.2]

end Theorem2B_Prop2

/-! ## Section 5: Theorem 3(a, b, c) — `k`-Medians LP-Duality Converse, Fano / Blahut–Arimoto
Chains, Incomparability Witnesses, and Exogenous-Reveal `e_ER` -/

section Theorem3

lemma exists_top_k_subset {N : ℕ} (p : Fin N → ℝ) :
    ∀ K : ℕ, ∃ S : Finset (Fin N), S.card = min K N ∧ ∀ i ∈ S, ∀ j ∉ S, p j ≤ p i := by
  intro K; induction K with
  | zero => exact ⟨∅, by simp, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | succ k ih =>
    obtain ⟨S, hcard, hdom⟩ := ih
    by_cases hk : k < N
    · have hSc : Sᶜ.Nonempty := Finset.card_pos.1 (by rw [Finset.card_compl, Fintype.card_fin, hcard, Nat.min_eq_left (le_of_lt hk)]; omega)
      obtain ⟨x₀, hx₀, hx₀m⟩ := Finset.exists_max_image Sᶜ p hSc
      have hx₀n : x₀ ∉ S := Finset.mem_compl.1 hx₀
      refine ⟨insert x₀ S, by rw [Finset.card_insert_of_notMem hx₀n, hcard, Nat.min_eq_left (le_of_lt hk), Nat.min_eq_left (Nat.succ_le_of_lt hk)], fun i hi j hj => ?_⟩
      have hjn : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.1 hi with rfl | hiS
      · exact hx₀m j (Finset.mem_compl.2 hjn)
      · exact hdom i hiS j hjn
    · exact ⟨S, by rw [hcard, Nat.min_eq_right (not_lt.1 hk), Nat.min_eq_right (by omega)], hdom⟩

noncomputable def optPartitionErr {N : ℕ} (p : Fin N → ℝ) (K : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ S : Finset (Fin N), S.card ≤ K ∧ e = ∑ i ∈ Sᶜ, p i }

lemma optPartitionErr_eq_of_opt {N : ℕ} (p : Fin N → ℝ) (K : ℕ)
    (Sstar : Finset (Fin N)) (hcard : Sstar.card ≤ K)
    (hmin : ∀ S : Finset (Fin N), S.card ≤ K → ∑ i ∈ Sstarᶜ, p i ≤ ∑ i ∈ Sᶜ, p i) :
    optPartitionErr p K = ∑ i ∈ Sstarᶜ, p i :=
  le_antisymm (csInf_le ⟨∑ i ∈ Sstarᶜ, p i, fun _ ⟨S, hS, h⟩ => h ▸ hmin S hS⟩ ⟨Sstar, hcard, rfl⟩)
    (le_csInf ⟨∑ i ∈ Sstarᶜ, p i, Sstar, hcard, rfl⟩ fun _ ⟨S, hS, h⟩ => h ▸ hmin S hS)

lemma lp_weak_dual_min {N : ℕ} (w : Fin N → ℝ) (K : ℕ) (S : Finset (Fin N)) (hS : S.card ≤ K)
    (lam : ℝ) (hlam : 0 ≤ lam) : (∑ i : Fin N, min (w i) lam) - (K : ℝ) * lam ≤ ∑ i ∈ Sᶜ, w i := by
  have hsp : ∑ i : Fin N, min (w i) lam = (∑ i ∈ S, min (w i) lam) + ∑ i ∈ Sᶜ, min (w i) lam := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsp]
  have h1 : ∑ i ∈ S, min (w i) lam ≤ (S.card : ℝ) * lam := by
    calc ∑ i ∈ S, min (w i) lam ≤ ∑ _i ∈ S, lam := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = (S.card : ℝ) * lam := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ Sᶜ, min (w i) lam ≤ ∑ i ∈ Sᶜ, w i := Finset.sum_le_sum fun i _ => min_le_left _ _
  have hK : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hS
  nlinarith

lemma lp_strong_dual_attain {N : ℕ} (w : Fin N → ℝ) (K : ℕ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (Sstar : Finset (Fin N)) (lamStar : ℝ), Sstar.card ≤ K ∧ 0 ≤ lamStar ∧
      (∑ i ∈ Sstarᶜ, w i = (∑ i : Fin N, min (w i) lamStar) - (K : ℝ) * lamStar) ∧
      (∀ S : Finset (Fin N), S.card ≤ K → ∑ i ∈ Sstarᶜ, w i ≤ ∑ i ∈ Sᶜ, w i) := by
  obtain ⟨Sstar, hcard_eq, hdom⟩ := exists_top_k_subset w K
  have hSc : Sstar.card ≤ K := by omega
  set lamStar : ℝ := if hne : Sstarᶜ.Nonempty then Sstarᶜ.sup' hne w else 0
  have hlam : 0 ≤ lamStar := by
    dsimp [lamStar]; split_ifs with hne
    · obtain ⟨j₀, hj₀⟩ := hne; exact le_trans (hw j₀) (Finset.le_sup' w hj₀)
    · exact le_rfl
  have heq : ∑ i ∈ Sstarᶜ, w i = (∑ i : Fin N, min (w i) lamStar) - (K : ℝ) * lamStar := by
    have hsp : ∑ i : Fin N, min (w i) lamStar = (∑ i ∈ Sstar, min (w i) lamStar) + ∑ i ∈ Sstarᶜ, min (w i) lamStar := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    rw [hsp]
    by_cases hne : Sstarᶜ.Nonempty
    · have hcardK : Sstar.card = K := by
        by_contra h; have hc : Sstar.card = N := by omega
        exact hne.ne_empty (Finset.card_eq_zero.1 (by rw [Finset.card_compl, Fintype.card_fin, hc]; omega))
      have hlam_eq : lamStar = Sstarᶜ.sup' hne w := dif_pos hne
      have h1 : ∑ i ∈ Sstar, min (w i) lamStar = (K : ℝ) * lamStar := by
        rw [Finset.sum_congr rfl fun i hi => min_eq_right (by rw [hlam_eq, Finset.sup'_le_iff]; exact fun j hj => hdom i hi j (Finset.mem_compl.1 hj)),
            Finset.sum_const, nsmul_eq_mul, hcardK]
      have h2 : ∑ i ∈ Sstarᶜ, min (w i) lamStar = ∑ i ∈ Sstarᶜ, w i :=
        Finset.sum_congr rfl fun j hj => min_eq_left (by rw [hlam_eq]; exact Finset.le_sup' w hj)
      rw [h1, h2]; ring
    · have hlam0 : lamStar = 0 := dif_neg hne
      rw [hlam0, Finset.not_nonempty_iff_eq_empty.1 hne]
      simp [Finset.sum_eq_zero fun i _ => min_eq_right (hw i)]
  exact ⟨Sstar, lamStar, hSc, hlam, heq, fun S hS => by rw [heq]; exact lp_weak_dual_min w K S hS lamStar hlam⟩

def theorem3a_opt_partition_lp_duality_stmt : Prop :=
  ∀ {N : ℕ} (p : Fin N → ℝ) (K : ℕ), (∀ i, 0 ≤ p i) → (∑ i : Fin N, p i = 1) →
    (∀ (S : Finset (Fin N)), S.card ≤ K → ∀ lam : ℝ, 0 ≤ lam →
      (∑ i : Fin N, min (p i) lam) - (K : ℝ) * lam ≤ ∑ i ∈ Sᶜ, p i) ∧
    (∃ (Sstar : Finset (Fin N)) (lamStar : ℝ), Sstar.card ≤ K ∧ 0 ≤ lamStar ∧
      optPartitionErr p K = ∑ i ∈ Sstarᶜ, p i ∧
      optPartitionErr p K = (∑ i : Fin N, min (p i) lamStar) - (K : ℝ) * lamStar ∧
      (∀ lam : ℝ, 0 ≤ lam → (∑ i : Fin N, min (p i) lam) - (K : ℝ) * lam ≤ optPartitionErr p K)) ∧
    (∀ {Z : ℕ} (P_Z : Fin N → Fin Z → ℝ) (pi_m : Fin Z → Fin N → ℝ), Z ≤ K →
      (∀ i z, 0 ≤ P_Z i z) → (∀ i, ∑ z : Fin Z, P_Z i z = 1) →
      (∀ z i, 0 ≤ pi_m z i) → (∀ z, ∑ i : Fin N, pi_m z i ≤ 1) →
      optPartitionErr p K ≤ 1 - ∑ i : Fin N, p i * ∑ z : Fin Z, P_Z i z * pi_m z i)

theorem theorem3a_opt_partition_lp_duality : theorem3a_opt_partition_lp_duality_stmt := by
  intro N p K hp hps
  obtain ⟨Sstar, lamStar, hSc, hlam, hst, hmin⟩ := lp_strong_dual_attain p K hp
  have herr := optPartitionErr_eq_of_opt p K Sstar hSc hmin
  refine ⟨fun S hS lam hl => lp_weak_dual_min p K S hS lam hl,
    ⟨Sstar, lamStar, hSc, hlam, herr, by rw [herr, hst], fun lam hl => by rw [herr]; exact lp_weak_dual_min p K Sstar hSc lam hl⟩, ?_⟩
  intro Z P_Z pi_m hZK hPZn hPZs hπn hπs
  let α : Fin N → ℝ := fun i => min 1 (∑ z : Fin Z, pi_m z i)
  have hαs : ∑ i : Fin N, α i ≤ (K : ℝ) :=
    calc ∑ i : Fin N, α i ≤ ∑ i : Fin N, ∑ z : Fin Z, pi_m z i := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = ∑ z : Fin Z, ∑ i : Fin N, pi_m z i := Finset.sum_comm
      _ ≤ ∑ _z : Fin Z, (1 : ℝ) := Finset.sum_le_sum fun z _ => hπs z
      _ = (Z : ℝ) := by simp
      _ ≤ (K : ℝ) := by exact_mod_cast hZK
  have hacc : ∑ i : Fin N, p i * ∑ z : Fin Z, P_Z i z * pi_m z i ≤ ∑ i : Fin N, p i * α i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_min
      (calc ∑ z : Fin Z, P_Z i z * pi_m z i ≤ ∑ z : Fin Z, P_Z i z * 1 := Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (by linarith [Finset.single_le_sum (f := fun j => pi_m z j) (fun j _ => hπn z j) (Finset.mem_univ i), hπs z]) (hPZn i z)
        _ = 1 := by simp [hPZs i])
      (Finset.sum_le_sum fun z _ => by
        have hP1 : P_Z i z ≤ 1 := by linarith [Finset.single_le_sum (f := fun z' => P_Z i z') (fun z' _ => hPZn i z') (Finset.mem_univ z), hPZs i]
        nlinarith [hπn z i])) (hp i)
  have hdual : ∑ i : Fin N, p i * α i ≤ (K : ℝ) * lamStar + ∑ i : Fin N, max 0 (p i - lamStar) := by
    calc ∑ i : Fin N, p i * α i ≤ ∑ i : Fin N, (lamStar * α i + max 0 (p i - lamStar)) :=
          Finset.sum_le_sum fun i _ => by
            have hα0 : 0 ≤ α i := le_min zero_le_one (Finset.sum_nonneg fun z _ => hπn z i)
            have hα1 : α i ≤ 1 := min_le_left _ _
            rcases le_total (p i) lamStar with hle | hle
            · rw [max_eq_left (by linarith)]; nlinarith
            · rw [max_eq_right (by linarith)]; nlinarith
      _ = lamStar * (∑ i : Fin N, α i) + ∑ i : Fin N, max 0 (p i - lamStar) := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (K : ℝ) * lamStar + ∑ i : Fin N, max 0 (p i - lamStar) := by nlinarith
  have hmm : (∑ i : Fin N, min (p i) lamStar) + ∑ i : Fin N, max 0 (p i - lamStar) = 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun i _ => by
      rcases le_total (p i) lamStar with hle | hle
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hle, max_eq_right (by linarith)]; ring).trans hps
  rw [herr, hst]; linarith

def theorem3b_kmedians_lp_dual_stmt : Prop :=
  (∀ {m A : ℕ} (q : Fin m → ℝ) (L : Fin m → Fin A → ℝ) (K : ℕ)
    (α : Fin m → ℝ) (lam : ℝ) (μ : Fin A → ℝ),
    (∀ i, 0 ≤ q i) → (∀ i j, 0 ≤ L i j) → 0 ≤ lam → (∀ j, 0 ≤ μ j) →
    (∀ j : Fin A, ∑ i : Fin m, max 0 (α i - q i * L i j) ≤ lam + μ j) →
    ∀ (S : Finset (Fin A)) (hS : S.Nonempty), S.card ≤ K →
      (∑ i : Fin m, α i) - (K : ℝ) * lam - (∑ j : Fin A, μ j) ≤ ∑ i : Fin m, q i * S.inf' hS (fun j => L i j)) ∧
  (∀ {N : ℕ} (q η : Fin N → ℝ) (K : ℕ), (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ η i) →
    ∃ (Sstar : Finset (Fin N)) (lamStar : ℝ), Sstar.card ≤ K ∧ 0 ≤ lamStar ∧
      (∑ i ∈ Sstarᶜ, q i * η i = (∑ i : Fin N, min (q i * η i) lamStar) - (K : ℝ) * lamStar) ∧
      (∀ S : Finset (Fin N), S.card ≤ K → ∑ i ∈ Sstarᶜ, q i * η i ≤ ∑ i ∈ Sᶜ, q i * η i))

theorem theorem3b_kmedians_lp_dual : theorem3b_kmedians_lp_dual_stmt := by
  constructor
  · intro m A q L K α lam μ _ _ hlam hμ hdual S hS hSc
    have hsum : ∑ i : Fin m, (α i - q i * S.inf' hS (fun j => L i j)) ≤
        ∑ i : Fin m, ∑ j ∈ S, max 0 (α i - q i * L i j) :=
      Finset.sum_le_sum fun i _ => by
        obtain ⟨ji, hjiS, hji⟩ := Finset.exists_mem_eq_inf' hS (fun j => L i j)
        rw [hji]
        exact le_trans (le_max_right 0 _) (Finset.single_le_sum (f := fun j => max 0 (α i - q i * L i j)) (fun _ _ => le_max_left 0 _) hjiS)
    have hsw : ∑ i : Fin m, ∑ j ∈ S, max 0 (α i - q i * L i j) ≤ (K : ℝ) * lam + ∑ j : Fin A, μ j := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ S, ∑ i : Fin m, max 0 (α i - q i * L i j)
          ≤ ∑ j ∈ S, (lam + μ j) := Finset.sum_le_sum fun j _ => hdual j
        _ = (S.card : ℝ) * lam + ∑ j ∈ S, μ j := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * lam + ∑ j : Fin A, μ j := by
            have hK : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hSc
            nlinarith [Finset.sum_le_univ_sum_of_nonneg (s := S) hμ]
    rw [Finset.sum_sub_distrib] at hsum; linarith
  · intro N q η K hq hη
    exact lp_strong_dual_attain (fun i => q i * η i) K (fun i => mul_nonneg (hq i) (hη i))

noncomputable def shannonH {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ := - ∑ i : ι, p i * Real.logb 2 (p i)
noncomputable def binH (u : ℝ) : ℝ := -(u * Real.logb 2 u + (1 - u) * Real.logb 2 (1 - u))
noncomputable def chanOut {N M : ℕ} (p : Fin N → ℝ) (P : Fin N → Fin M → ℝ) (z : Fin M) : ℝ := ∑ i : Fin N, p i * P i z
noncomputable def mutInfo {N M : ℕ} (p : Fin N → ℝ) (P : Fin N → Fin M → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ z : Fin M, p i * P i z * Real.logb 2 (P i z / chanOut p P z)
noncomputable def chanErr {N : ℕ} (p : Fin N → ℝ) (P : Fin N → Fin N → ℝ) : ℝ := 1 - ∑ i : Fin N, p i * P i i
noncomputable def fanoMILB {N : ℕ} (p : Fin N → ℝ) (B : ℕ) : ℝ :=
  max 0 ((shannonH p - (B : ℝ) - 1) / Real.logb 2 (N : ℝ))

lemma gibbs_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (habs : ∀ i, 0 < p i → 0 < q i) (hsum : ∑ i, q i ≤ ∑ i, p i) :
    0 ≤ ∑ i : ι, p i * Real.logb 2 (p i / q i) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : ∑ i : ι, p i * Real.logb 2 (q i / p i) ≤ 0 := by
    calc ∑ i : ι, p i * Real.logb 2 (q i / p i)
        ≤ ∑ i : ι, (q i - p i) / Real.log 2 := Finset.sum_le_sum fun i _ => by
          by_cases h0 : p i = 0
          · rw [h0, zero_mul, sub_zero]; exact div_nonneg (hq i) (le_of_lt hl2)
          · have hpp : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm h0)
            have h1 : Real.logb 2 (q i / p i) ≤ (q i / p i - 1) / Real.log 2 := by
              rw [Real.logb]; exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos (habs i hpp) hpp)) (le_of_lt hl2)
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpp)
            have he : p i * ((q i / p i - 1) / Real.log 2) = (q i - p i) / Real.log 2 := by field_simp
            linarith
      _ = (∑ i, q i - ∑ i, p i) / Real.log 2 := by rw [← Finset.sum_div, Finset.sum_sub_distrib]
      _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hl2)
  have hfl : ∑ i : ι, p i * Real.logb 2 (p i / q i) = - ∑ i : ι, p i * Real.logb 2 (q i / p i) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : p i = 0
    · simp [h0]
    · rw [← inv_div (q i) (p i), Real.logb_inv]; ring
  linarith

lemma shannonH_le_logb_card {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hps : ∑ i : ι, p i = 1) : shannonH p ≤ Real.logb 2 (Fintype.card ι : ℝ) := by
  have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hkl := gibbs_nonneg p (fun _ => 1 / (Fintype.card ι : ℝ)) hp (fun _ => by positivity)
    (fun _ _ => by positivity) (by simp [ne_of_gt hc, hps])
  have hr : ∑ i : ι, p i * Real.logb 2 (p i / (1 / (Fintype.card ι : ℝ))) =
      Real.logb 2 (Fintype.card ι : ℝ) - shannonH p := by
    unfold shannonH
    have ht : ∀ i, p i * Real.logb 2 (p i / (1 / (Fintype.card ι : ℝ))) =
        p i * Real.logb 2 (p i) + p i * Real.logb 2 (Fintype.card ι : ℝ) := fun i => by
      by_cases h0 : p i = 0
      · simp [h0]
      · rw [show p i / (1 / (Fintype.card ι : ℝ)) = p i * (Fintype.card ι : ℝ) by field_simp,
            Real.logb_mul h0 (ne_of_gt hc)]; ring
    simp_rw [ht]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hps, one_mul]; ring
  dsimp only at hkl; linarith

lemma binH_le_one (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : binH u ≤ 1 := by
  have h := shannonH_le_logb_card (fun i : Fin 2 => if i = 0 then u else 1 - u)
    (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
  rw [show shannonH (fun i : Fin 2 => if i = 0 then u else 1 - u) = binH u by unfold shannonH binH; simp [Fin.sum_univ_two]] at h
  simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

lemma mutInfo_le_shannonH_out {N M : ℕ} (p : Fin N → ℝ) (P : Fin N → Fin M → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : ∀ i z, 0 ≤ P i z) (hPs : ∀ i, ∑ z : Fin M, P i z = 1) :
    mutInfo p P ≤ shannonH (chanOut p P) := by
  have h1 : mutInfo p P = shannonH (chanOut p P) + ∑ i : Fin N, ∑ z : Fin M, p i * P i z * Real.logb 2 (P i z) := by
    unfold mutInfo shannonH
    have ht : ∀ i z, p i * P i z * Real.logb 2 (P i z / chanOut p P z) =
        p i * P i z * Real.logb 2 (P i z) - p i * P i z * Real.logb 2 (chanOut p P z) := fun i z => by
      by_cases h0 : p i * P i z = 0
      · simp [h0]
      · have hpos := lt_of_le_of_ne (mul_nonneg (hp i) (hP i z)) (Ne.symm h0)
        have hq : 0 < chanOut p P z := Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (hP j z)) ⟨i, Finset.mem_univ i, hpos⟩
        rw [Real.logb_div (right_ne_zero_of_mul h0) (ne_of_gt hq)]; ring
    simp_rw [ht, Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin N, ∑ z : Fin M, p i * P i z * Real.logb 2 (chanOut p P z) =
        ∑ z : Fin M, chanOut p P z * Real.logb 2 (chanOut p P z) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul]; rfl
    rw [h2]; ring
  rw [h1]
  have hneg : ∑ i : Fin N, ∑ z : Fin M, p i * P i z * Real.logb 2 (P i z) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun z _ => by
      by_cases h0 : P i z = 0
      · simp [h0]
      · have hPp := lt_of_le_of_ne (hP i z) (Ne.symm h0)
        have hP1 : P i z ≤ 1 := by linarith [Finset.single_le_sum (f := fun z' => P i z') (fun z' _ => hP i z') (Finset.mem_univ z), hPs i]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp i) (le_of_lt hPp)) (Real.logb_nonpos (by norm_num) (le_of_lt hPp) hP1)
  linarith

lemma mutInfo_le_logb_card {N M : ℕ} [NeZero M] (p : Fin N → ℝ) (P : Fin N → Fin M → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hps : ∑ i : Fin N, p i = 1) (hP : ∀ i z, 0 ≤ P i z) (hPs : ∀ i, ∑ z : Fin M, P i z = 1) :
    mutInfo p P ≤ Real.logb 2 (M : ℝ) := by
  have hqs : ∑ z : Fin M, chanOut p P z = 1 := by
    unfold chanOut; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hPs, mul_one]; exact hps
  have h2 := shannonH_le_logb_card (chanOut p P) (fun z => Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hP i z)) hqs
  simp only [Fintype.card_fin] at h2
  exact le_trans (mutInfo_le_shannonH_out p P hp hP hPs) h2

lemma fano_inequality {N : ℕ} (hN : 2 ≤ N) (p : Fin N → ℝ) (P : Fin N → Fin N → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hps : ∑ i : Fin N, p i = 1) (hP : ∀ i j, 0 ≤ P i j) (hPs : ∀ i, ∑ j : Fin N, P i j = 1) :
    shannonH p - mutInfo p P ≤ binH (chanErr p P) + chanErr p P * Real.logb 2 ((N : ℝ) - 1) := by
  set D := chanErr p P
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hD_eq : D = ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else p i * P i j := by
    have htot : ∑ i : Fin N, ∑ j : Fin N, p i * P i j = 1 := by simp_rw [← Finset.mul_sum, hPs, mul_one]; exact hps
    have hsp : ∑ i : Fin N, ∑ j : Fin N, p i * P i j =
        (∑ i : Fin N, p i * P i i) + ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else p i * P i j := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]; congr 1
      exact Finset.sum_congr rfl fun j hj => (if_neg (Ne.symm (Finset.mem_erase.1 hj).1)).symm
    unfold D chanErr; linarith
  have hD0 : 0 ≤ D := by rw [hD_eq]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hp i) (hP i j)]
  have hD1 : D ≤ 1 := by unfold D chanErr; linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hp i) (hP i i)]
  let J : Fin N × Fin N → ℝ := fun ij => p ij.1 * P ij.1 ij.2
  let Q : Fin N × Fin N → ℝ := fun ij => chanOut p P ij.2 * (if ij.1 = ij.2 then 1 - D else D / ((N : ℝ) - 1))
  have hJ_sum : ∑ ij : Fin N × Fin N, J ij = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [J, ← Finset.mul_sum, hPs, mul_one]; exact hps
  have hQ_sum : ∑ ij : Fin N × Fin N, Q ij = 1 := by
    rw [Fintype.sum_prod_type_right]
    have hin : ∀ j : Fin N, ∑ i : Fin N, Q (i, j) = chanOut p P j := fun j => by
      dsimp [Q]; rw [← Finset.mul_sum]
      have hs : ∑ i : Fin N, (if i = j then 1 - D else D / ((N : ℝ) - 1)) = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; simp only [↓reduceIte]
        rw [Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.1 hi).1, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, mul_div_cancel₀ _ (ne_of_gt hNm1)]; ring
      rw [hs, mul_one]
    simp_rw [hin]; unfold chanOut; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hPs, mul_one]; exact hps
  have habs : ∀ ij, 0 < J ij → 0 < Q ij := fun ⟨i, j⟩ hpos => by
    dsimp [Q]
    have hqp : 0 < chanOut p P j := Finset.sum_pos' (fun k _ => mul_nonneg (hp k) (hP k j)) ⟨i, Finset.mem_univ i, hpos⟩
    split_ifs with hij
    · subst hij; exact mul_pos hqp (by
        unfold D chanErr; linarith [Finset.sum_pos' (fun k _ => mul_nonneg (hp k) (hP k k)) ⟨i, Finset.mem_univ i, hpos⟩])
    · refine mul_pos hqp (div_pos ?_ hNm1)
      rw [hD_eq]
      exact Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hp k) (hP k l)])
        ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun l _ => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hp i) (hP i l)]) ⟨j, Finset.mem_univ j, by simp [hij]; exact hpos⟩⟩
  have hkl := gibbs_nonneg J Q (fun ij => mul_nonneg (hp ij.1) (hP ij.1 ij.2))
    (fun ij => mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hP i ij.2))
      (by split_ifs <;> [linarith; exact div_nonneg hD0 (le_of_lt hNm1)])) habs (by linarith)
  have hexp : ∑ ij : Fin N × Fin N, J ij * Real.logb 2 (J ij / Q ij) =
      (binH D + D * Real.logb 2 ((N : ℝ) - 1)) - (shannonH p - mutInfo p P) := by
    rw [Fintype.sum_prod_type]
    have ht : ∀ i j : Fin N, J (i, j) * Real.logb 2 (J (i, j) / Q (i, j)) =
        p i * P i j * Real.logb 2 (p i) + p i * P i j * Real.logb 2 (P i j / chanOut p P j) -
        (if i = j then p i * P i j * Real.logb 2 (1 - D) else p i * P i j * Real.logb 2 (D / ((N : ℝ) - 1))) := fun i j => by
      by_cases h0 : J (i, j) = 0
      · simp [J, show p i * P i j = 0 from h0]
      · have hpos := lt_of_le_of_ne (mul_nonneg (hp i) (hP i j)) (Ne.symm h0)
        have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm (left_ne_zero_of_mul h0))
        have hPij : 0 < P i j := lt_of_le_of_ne (hP i j) (Ne.symm (right_ne_zero_of_mul h0))
        have hQp := habs (i, j) hpos
        have hqp : 0 < chanOut p P j := Finset.sum_pos' (fun k _ => mul_nonneg (hp k) (hP k j)) ⟨i, Finset.mem_univ i, hpos⟩
        dsimp [J, Q] at hQp ⊢; split_ifs at hQp ⊢ with hij
        · have hne : 1 - D ≠ 0 := fun h => by rw [h, mul_zero] at hQp; exact lt_irrefl 0 hQp
          rw [show p i * P i j / (chanOut p P j * (1 - D)) = (p i * (P i j / chanOut p P j)) / (1 - D) by field_simp,
              Real.logb_div (by positivity) hne, Real.logb_mul (ne_of_gt hpi) (div_ne_zero (ne_of_gt hPij) (ne_of_gt hqp))]; ring
        · have hne : D / ((N : ℝ) - 1) ≠ 0 := fun h => by rw [h, mul_zero] at hQp; exact lt_irrefl 0 hQp
          rw [show p i * P i j / (chanOut p P j * (D / ((N : ℝ) - 1))) = (p i * (P i j / chanOut p P j)) / (D / ((N : ℝ) - 1)) by field_simp,
              Real.logb_div (by positivity) hne, Real.logb_mul (ne_of_gt hpi) (div_ne_zero (ne_of_gt hPij) (ne_of_gt hqp))]; ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hp1 : ∑ i : Fin N, ∑ j : Fin N, p i * P i j * Real.logb 2 (p i) = -shannonH p := by
      unfold shannonH; rw [neg_neg]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show ∑ j : Fin N, p i * P i j * Real.logb 2 (p i) = p i * (∑ j : Fin N, P i j) * Real.logb 2 (p i) by
          rw [Finset.mul_sum, Finset.sum_mul], hPs i, mul_one]
    have hp3 : ∑ i : Fin N, ∑ j : Fin N, (if i = j then p i * P i j * Real.logb 2 (1 - D)
        else p i * P i j * Real.logb 2 (D / ((N : ℝ) - 1))) = -(binH D + D * Real.logb 2 ((N : ℝ) - 1)) := by
      have hsp3 : ∑ i : Fin N, ∑ j : Fin N, (if i = j then p i * P i j * Real.logb 2 (1 - D)
          else p i * P i j * Real.logb 2 (D / ((N : ℝ) - 1))) =
          (∑ i : Fin N, p i * P i i) * Real.logb 2 (1 - D) +
          (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else p i * P i j) * Real.logb 2 (D / ((N : ℝ) - 1)) := by
        rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.sum_mul]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_mul, zero_add]; congr 1
        exact Finset.sum_congr rfl fun j hj => by simp [Ne.symm (Finset.mem_erase.1 hj).1]
      rw [hsp3, ← hD_eq, show ∑ i : Fin N, p i * P i i = 1 - D by unfold D chanErr; ring]
      unfold binH; by_cases hD0' : D = 0
      · simp [hD0']
      · rw [Real.logb_div hD0' (ne_of_gt hNm1)]; ring
    rw [hp1, hp3]; unfold mutInfo; ring
  linarith

def theorem3a_fano_ba_chains_stmt : Prop :=
  ∀ {N : ℕ}, 2 ≤ N → ∀ (p : Fin N → ℝ) (B : ℕ), (∀ i, 0 ≤ p i) → (∑ i : Fin N, p i = 1) →
    (∀ (P : Fin N → Fin N → ℝ), (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j : Fin N, P i j = 1) →
      mutInfo p P ≤ (B : ℝ) → fanoMILB p B ≤ chanErr p P) ∧
    (∃ (Pstar : Fin N → Fin N → ℝ), (∀ i j, 0 ≤ Pstar i j) ∧ (∀ i, ∑ j : Fin N, Pstar i j = 1) ∧
      mutInfo p Pstar ≤ (B : ℝ) ∧ chanErr p Pstar = optPartitionErr p (2 ^ B)) ∧
    (∀ (Z : ℕ) [NeZero Z] (P_Z : Fin N → Fin Z → ℝ), Z ≤ 2 ^ B →
      (∀ i z, 0 ≤ P_Z i z) → (∀ i, ∑ z : Fin Z, P_Z i z = 1) →
      fanoMILB p B ≤ max 0 ((shannonH p - mutInfo p P_Z - 1) / Real.logb 2 (N : ℝ))) ∧
    (∃ (Zstar : Fin N → Fin (2 ^ B) → ℝ), (∀ i z, 0 ≤ Zstar i z) ∧ (∀ i, ∑ z : Fin (2 ^ B), Zstar i z = 1) ∧
      max 0 ((shannonH p - mutInfo p Zstar - 1) / Real.logb 2 (N : ℝ)) ≤ optPartitionErr p (2 ^ B) ∧
      (0 < optPartitionErr p (2 ^ B) →
        max 0 ((shannonH p - mutInfo p Zstar - 1) / Real.logb 2 (N : ℝ)) < optPartitionErr p (2 ^ B)))

theorem theorem3a_fano_ba_chains : theorem3a_fano_ba_chains_stmt := by
  intro N hN p B hp hps
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlN : 0 < Real.logb 2 (N : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hlNm1 : Real.logb 2 ((N : ℝ) - 1) < Real.logb 2 (N : ℝ) := Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
  obtain ⟨Sstar, _, hSc, _, _, hmin⟩ := lp_strong_dual_attain p (2 ^ B) hp
  have herr := optPartitionErr_eq_of_opt p (2 ^ B) Sstar hSc hmin
  -- If `Sstar` is empty (only if `2^B = 0`, impossible!), we get `Sstar.Nonempty`? Wait: `Sstar` could be smaller if `p = 0` on some elements; build `S1` nonempty of card `≤ 2^B`!
  have h2B : 0 < 2 ^ B := by positivity
  obtain ⟨i₀⟩ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set S1 : Finset (Fin N) := if Sstar.Nonempty then Sstar else {i₀}
  have hS1_ne : S1.Nonempty := by dsimp [S1]; split_ifs with h <;> [exact h; exact Finset.singleton_nonempty i₀]
  have hS1_card : S1.card ≤ 2 ^ B := by
    dsimp [S1]; split_ifs
    · exact hSc
    · simp; omega
  have hS1_err : ∑ i ∈ S1ᶜ, p i = optPartitionErr p (2 ^ B) := by
    apply le_antisymm _ (by rw [herr]; exact hmin S1 hS1_card)
    rw [herr]; dsimp [S1]; split_ifs with h
    · exact le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.1 h]; exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun i _ _ => hp i)
  obtain ⟨i₁, hi₁⟩ := hS1_ne
  let eS := Finset.equivFin S1
  let enc : Fin N → Fin (2 ^ B) := fun i =>
    if hi : i ∈ S1 then ⟨(eS ⟨i, hi⟩).val, lt_of_lt_of_le (eS ⟨i, hi⟩).isLt hS1_card⟩
    else ⟨(eS ⟨i₁, hi₁⟩).val, lt_of_lt_of_le (eS ⟨i₁, hi₁⟩).isLt hS1_card⟩
  let dec : Fin (2 ^ B) → Fin N := fun z => if hz : z.val < S1.card then (eS.symm ⟨z.val, hz⟩).1 else i₁
  have hde_in : ∀ i ∈ S1, dec (enc i) = i := fun i hi => by
    dsimp [enc, dec]; simp only [hi, ↓reduceDIte, (eS ⟨i, hi⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
  have hde_out : ∀ i ∉ S1, dec (enc i) = i₁ := fun i hi => by
    dsimp [enc, dec]; simp only [hi, ↓reduceDIte, (eS ⟨i₁, hi₁⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
  let Pstar : Fin N → Fin N → ℝ := fun i j => if j = dec (enc i) then 1 else 0
  let Zstar : Fin N → Fin (2 ^ B) → ℝ := fun i z => if z = enc i then 1 else 0
  have hPn : ∀ i j, 0 ≤ Pstar i j := fun i j => by dsimp [Pstar]; split_ifs <;> norm_num
  have hPs : ∀ i, ∑ j : Fin N, Pstar i j = 1 := fun i => by simp [Pstar]
  have hZn : ∀ i z, 0 ≤ Zstar i z := fun i z => by dsimp [Zstar]; split_ifs <;> norm_num
  have hZs : ∀ i, ∑ z : Fin (2 ^ B), Zstar i z = 1 := fun i => by simp [Zstar]
  have hPerr : chanErr p Pstar = optPartitionErr p (2 ^ B) := by
    rw [← hS1_err]; unfold chanErr
    have hd : ∑ i : Fin N, p i * Pstar i i = ∑ i ∈ S1, p i := by
      rw [← Finset.union_compl S1, Finset.sum_union disjoint_compl_right]
      have h1 : ∑ i ∈ S1, p i * Pstar i i = ∑ i ∈ S1, p i := Finset.sum_congr rfl fun i hi => by simp [Pstar, hde_in i hi]
      have h2 : ∑ i ∈ S1ᶜ, p i * Pstar i i = 0 := Finset.sum_eq_zero fun i hi => by
        have hni := Finset.mem_compl.1 hi; simp [Pstar, hde_out i hni, show i ≠ i₁ from fun h => hni (h ▸ hi₁)]
      rw [h1, h2, add_zero]
    rw [hd]; have := hps; rw [← Finset.union_compl S1, Finset.sum_union disjoint_compl_right] at this; linarith
  have hI_eq : mutInfo p Pstar = mutInfo p Zstar := by
    have hinj : ∀ i₁' i₂' : Fin N, dec (enc i₁') = dec (enc i₂') ↔ enc i₁' = enc i₂' := fun a b =>
      ⟨fun h => by
        have hlt : ∀ i, (enc i).val < S1.card := fun i => by dsimp [enc]; split_ifs <;> exact (eS _).isLt
        dsimp [dec] at h; simp only [hlt a, hlt b, ↓reduceDIte] at h
        have heq : (⟨(enc a).val, hlt a⟩ : Fin S1.card) = ⟨(enc b).val, hlt b⟩ := eS.symm.injective (Subtype.ext h)
        exact Fin.ext (congrArg (Fin.val : Fin S1.card → ℕ) heq), fun h => by rw [h]⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    have hL : ∑ j : Fin N, p i * Pstar i j * Real.logb 2 (Pstar i j / chanOut p Pstar j) =
        p i * Real.logb 2 (1 / chanOut p Pstar (dec (enc i))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (dec (enc i)))]
      rw [Finset.sum_eq_zero fun j hj => by simp [Pstar, (Finset.mem_erase.1 hj).1], add_zero]; simp [Pstar]
    have hR : ∑ z : Fin (2 ^ B), p i * Zstar i z * Real.logb 2 (Zstar i z / chanOut p Zstar z) =
        p i * Real.logb 2 (1 / chanOut p Zstar (enc i)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (enc i))]
      rw [Finset.sum_eq_zero fun z hz => by simp [Zstar, (Finset.mem_erase.1 hz).1], add_zero]; simp [Zstar]
    have hq : chanOut p Pstar (dec (enc i)) = chanOut p Zstar (enc i) :=
      Finset.sum_congr rfl fun k _ => by dsimp [Pstar, Zstar]; simp only [hinj i k]
    rw [hL, hR, hq]
  haveI : NeZero (2 ^ B) := ⟨by positivity⟩
  have hl2B : Real.logb 2 ((2 ^ B : ℕ) : ℝ) = (B : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hIZ : mutInfo p Zstar ≤ (B : ℝ) := hl2B ▸ mutInfo_le_logb_card p Zstar hp hps hZn hZs
  refine ⟨fun P hP hPs' hI => ?_, ⟨Pstar, hPn, hPs, hI_eq ▸ hIZ, hPerr⟩, fun Z _ P_Z hZB hPZn hPZs => ?_, ⟨Zstar, hZn, hZs, ?_, ?_⟩⟩
  · have hf := fano_inequality hN p P hp hps hP hPs'
    have hD0 : 0 ≤ chanErr p P := by
      unfold chanErr
      have : ∑ i : Fin N, p i * P i i ≤ ∑ i : Fin N, p i := Finset.sum_le_sum fun i _ => by
        have h1 : P i i ≤ 1 := by linarith [Finset.single_le_sum (f := fun j => P i j) (fun j _ => hP i j) (Finset.mem_univ i), hPs' i]
        nlinarith [hp i]
      linarith
    have hD1 : chanErr p P ≤ 1 := by
      unfold chanErr
      have hnn : 0 ≤ ∑ i : Fin N, p i * P i i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hP i i)
      linarith
    exact max_le hD0 ((div_le_iff₀ hlN).2 (by nlinarith [binH_le_one _ hD0 hD1]))
  · have h1 := mutInfo_le_logb_card p P_Z hp hps hPZn hPZs
    have h2 : Real.logb 2 (Z : ℝ) ≤ (B : ℝ) :=
      hl2B ▸ Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.2 (NeZero.pos Z)) (by exact_mod_cast hZB)
    exact max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlN))
  · have hf := fano_inequality hN p Pstar hp hps hPn hPs; rw [hI_eq, hPerr] at hf
    have hE0 : 0 ≤ optPartitionErr p (2 ^ B) := herr ▸ Finset.sum_nonneg fun i _ => hp i
    have hE1 : optPartitionErr p (2 ^ B) ≤ 1 := by rw [herr, ← hps]; exact Finset.sum_le_univ_sum_of_nonneg hp
    exact max_le hE0 ((div_le_iff₀ hlN).2 (by nlinarith [binH_le_one _ hE0 hE1]))
  · intro hEp
    have hf := fano_inequality hN p Pstar hp hps hPn hPs; rw [hI_eq, hPerr] at hf
    have hE1 : optPartitionErr p (2 ^ B) ≤ 1 := by rw [herr, ← hps]; exact Finset.sum_le_univ_sum_of_nonneg hp
    exact max_lt hEp ((div_lt_iff₀ hlN).2 (by nlinarith [binH_le_one _ (le_of_lt hEp) hE1]))

lemma logb_div_ub {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : c * a ≤ b) :
    logb 2 (a / b) ≤ -logb 2 c := by
  have hb : 0 < b := lt_of_lt_of_le (mul_pos hc ha) h
  rw [← logb_inv]
  exact logb_le_logb_of_le (by norm_num) (div_pos ha hb)
    ((div_le_iff₀ hb).2 (by rw [← div_eq_inv_mul, le_div_iff₀ hc]; linarith))

def theorem3a_incomparability_witness_stmt : Prop :=
  (let p4 : Fin 4 → ℝ := fun _ => 1 / 4;
    fanoMILB p4 1 = 0 ∧ optPartitionErr p4 2 = 1 / 2 ∧
    (∀ (P : Fin 4 → Fin 4 → ℝ), (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j : Fin 4, P i j = 1) →
      mutInfo p4 P ≤ 1 → (1 / 8 : ℝ) ≤ chanErr p4 P)) ∧
  (let pS : Fin 1023 → ℝ := fun i => if i.val = 0 then 17 / 20 else (3 / 20) / 1022;
    (∃ (Pid : Fin 1023 → Fin 1023 → ℝ), (∀ i j, 0 ≤ Pid i j) ∧ (∀ i, ∑ j : Fin 1023, Pid i j = 1) ∧
      mutInfo pS Pid ≤ 3 ∧ chanErr pS Pid = 0) ∧
    (∀ (P_Z : Fin 1023 → Fin 8 → ℝ), (∀ i z, 0 ≤ P_Z i z) → (∀ i, ∑ z : Fin 8, P_Z i z = 1) →
      0 < (shannonH pS - mutInfo pS P_Z - 1) / Real.logb 2 1023) ∧
    0 < optPartitionErr pS 8)

theorem theorem3a_incomparability_witness : theorem3a_incomparability_witness_stmt := by
  constructor
  · dsimp only; set p4 : Fin 4 → ℝ := fun _ => 1 / 4
    have hp4 : ∀ i, 0 ≤ p4 i := fun _ => by norm_num [p4]
    have hp4s : ∑ i : Fin 4, p4 i = 1 := by simp [p4]
    have hH4 : shannonH p4 = 2 := by
      unfold shannonH
      have hl : Real.logb 2 (1 / 4 : ℝ) = -2 := by
        rw [one_div, Real.logb_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
            Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
      simp only [p4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hl]; norm_num
    have he4 : optPartitionErr p4 2 = 1 / 2 := by
      let S : Finset (Fin 4) := {0, 1}
      rw [optPartitionErr_eq_of_opt p4 2 S (by decide) fun T hT => by
        simp only [p4, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin, show S.card = 2 by decide]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 - 2 ≤ 4 - T.card)) (by norm_num)]
      simp [p4, show Sᶜ.card = 2 by decide]; norm_num
    refine ⟨by unfold fanoMILB; rw [hH4]; norm_num, he4, fun P hP hPs hI => ?_⟩
    have hf := fano_inequality (by norm_num : 2 ≤ 4) p4 P hp4 hp4s hP hPs
    rw [hH4, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num] at hf
    set D := chanErr p4 P
    have hD0 : 0 ≤ D := by
      unfold D chanErr
      have : ∑ i : Fin 4, p4 i * P i i ≤ ∑ i : Fin 4, p4 i := Finset.sum_le_sum fun i _ => by
        have h1 : P i i ≤ 1 := by linarith [Finset.single_le_sum (f := fun j => P i j) (fun j _ => hP i j) (Finset.mem_univ i), hPs i]
        nlinarith [hp4 i]
      linarith
    by_contra hlt; push_neg at hlt
    by_cases h0 : D = 0
    · rw [h0] at hf; simp [binH] at hf; linarith
    · have hDp : 0 < D := lt_of_le_of_ne hD0 (Ne.symm h0)
      have hkl := gibbs_nonneg (fun i : Fin 2 => if i = 0 then D else 1 - D)
        (fun i : Fin 2 => if i = 0 then 1 / 8 else 7 / 8)
        (fun i => by fin_cases i <;> simp <;> linarith) (fun i => by fin_cases i <;> norm_num)
        (fun i _ => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
      have hke : ∑ i : Fin 2, (if i = 0 then D else 1 - D) * Real.logb 2 ((if i = 0 then D else 1 - D) / (if i = 0 then 1 / 8 else 7 / 8)) =
          -binH D + D * Real.logb 2 8 + (1 - D) * Real.logb 2 (8 / 7) := by
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        rw [show D / (1 / 8 : ℝ) = D * 8 by ring, show (1 - D) / (7 / 8 : ℝ) = (1 - D) * (8 / 7) by ring,
            Real.logb_mul (ne_of_gt hDp) (by norm_num), Real.logb_mul (by linarith) (by norm_num)]
        unfold binH; ring
      have hl21 : Real.logb 2 8 + Real.logb 2 3 - Real.logb 2 (8 / 7) = Real.logb 2 21 := by
        rw [← Real.logb_mul (by norm_num) (by norm_num), ← Real.logb_div (by norm_num) (by norm_num)]; norm_num
      have hlt1 : Real.logb 2 (8 / 7) + (1 / 8 : ℝ) * Real.logb 2 21 < 1 := by
        have h8 : 8 * (Real.logb 2 (8 / 7) + (1 / 8 : ℝ) * Real.logb 2 21) = Real.logb 2 ((8 / 7 : ℝ) ^ 8 * 21) := by
          rw [Real.logb_mul (by positivity) (by norm_num), Real.logb_pow]; ring
        have hlt2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by norm_num : (8 / 7 : ℝ) ^ 8 * 21 < (2 : ℝ) ^ 8)
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlt2; linarith
      have hl21p : 0 < Real.logb 2 21 := Real.logb_pos (by norm_num) (by norm_num)
      nlinarith
  · dsimp only
    set pS : Fin 1023 → ℝ := fun i => if i.val = 0 then 17 / 20 else (3 / 20) / 1022
    have hpS0 : pS 0 = 17 / 20 := rfl
    have hpSne : ∀ i : Fin 1023, i ≠ 0 → pS i = (3 / 20) / 1022 := fun i hi => by
      dsimp [pS]; exact if_neg (fun h => hi (Fin.ext h))
    have hpS : ∀ i, 0 ≤ pS i := fun i => by dsimp [pS]; split_ifs <;> norm_num
    have hpSs : ∑ i : Fin 1023, pS i = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 1023)), hpS0]
      have hc : ∀ i ∈ Finset.univ.erase (0 : Fin 1023), pS i = (3 / 20) / 1022 := fun i hi => hpSne i (Finset.mem_erase.1 hi).1
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hHS : shannonH pS = binH (3 / 20) + (3 / 20 : ℝ) * Real.logb 2 1022 := by
      unfold shannonH binH
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 1023)), hpS0]
      have hc : ∀ i ∈ Finset.univ.erase (0 : Fin 1023), pS i * Real.logb 2 (pS i) = ((3 / 20) / 1022) * Real.logb 2 ((3 / 20) / 1022) :=
        fun i hi => by rw [hpSne i (Finset.mem_erase.1 hi).1]
      have hr : ∑ i ∈ Finset.univ.erase (0 : Fin 1023), pS i * Real.logb 2 (pS i) =
          (3 / 20 : ℝ) * Real.logb 2 ((3 / 20) / 1022) := by
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
      rw [hr, Real.logb_div (by norm_num : (3 / 20 : ℝ) ≠ 0) (by norm_num : (1022 : ℝ) ≠ 0),
          show (1 - (3 / 20 : ℝ)) = 17 / 20 by norm_num]; ring
    have hHlt3 : shannonH pS < 3 := by
      rw [hHS]
      have hl10 : Real.logb 2 (1022 : ℝ) < 10 := by
        have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num : (1022 : ℝ) < (2 : ℝ) ^ (10 : ℕ))
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h; norm_num at h; linarith
      linarith [binH_le_one (3 / 20) (by norm_num) (by norm_num)]
    refine ⟨?_, ?_, ?_⟩
    · let Pid : Fin 1023 → Fin 1023 → ℝ := fun i j => if j = i then 1 else 0
      refine ⟨Pid, fun i j => by dsimp [Pid]; split_ifs <;> norm_num,
        fun i => by dsimp [Pid]; rw [Finset.sum_ite_eq']; simp, ?_,
        by unfold chanErr; simp only [Pid, ↓reduceIte, mul_one, hpSs, sub_self]⟩
      have hq : chanOut pS Pid = pS := funext fun j => by
        unfold chanOut Pid; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        rw [Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_erase.1 hi).1.symm], add_zero]; simp
      have h1 := mutInfo_le_shannonH_out pS Pid hpS (fun i j => by dsimp [Pid]; split_ifs <;> norm_num)
        (fun i => by dsimp [Pid]; rw [Finset.sum_ite_eq']; simp)
      rw [hq] at h1; linarith
    · intro P_Z hPZn hPZs
      apply div_pos _ (Real.logb_pos (by norm_num) (by norm_num))
      set q := chanOut pS P_Z
      let q0 : Fin 8 → ℝ := fun z => P_Z 0 z
      let q1 : Fin 8 → ℝ := fun z => (1 / 1022 : ℝ) * ∑ i ∈ Finset.univ.erase (0 : Fin 1023), P_Z i z
      have hq1n : ∀ z, 0 ≤ q1 z := fun z => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hPZn i z)
      have hq1s : ∑ z : Fin 8, q1 z = 1 := by
        dsimp [q1]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [hPZs]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      have hqd : ∀ z, q z = (17 / 20 : ℝ) * q0 z + (3 / 20 : ℝ) * q1 z := fun z => by
        unfold q chanOut; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 1023)), hpS0]
        have hr : ∑ i ∈ Finset.univ.erase (0 : Fin 1023), pS i * P_Z i z = (3 / 20 : ℝ) * q1 z := by
          dsimp [q1]; rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i hi => by rw [hpSne i (Finset.mem_erase.1 hi).1]; ring
        rw [hr]
      have hIub : mutInfo pS P_Z ≤ binH (3 / 20) + (3 / 20 : ℝ) * shannonH q1 := by
        unfold mutInfo; rw [← add_sum_erase _ _ (mem_univ (0 : Fin 1023))]
        have ht0 : ∑ z : Fin 8, pS 0 * P_Z 0 z * logb 2 (P_Z 0 z / q z) ≤ -(17 / 20 : ℝ) * logb 2 (17 / 20) := by
          calc ∑ z : Fin 8, pS 0 * P_Z 0 z * logb 2 (P_Z 0 z / q z)
              ≤ ∑ z : Fin 8, -(17 / 20 : ℝ) * q0 z * logb 2 (17 / 20) := sum_le_sum fun z _ => by
                rw [hpS0]; by_cases h0 : P_Z 0 z = 0
                · simp [q0, h0]
                · have hq0p : 0 < P_Z 0 z := lt_of_le_of_ne (hPZn 0 z) (Ne.symm h0)
                  have hqge : (17 / 20 : ℝ) * P_Z 0 z ≤ q z := by rw [hqd z]; dsimp [q0]; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) (hq1n z)]
                  have hll := logb_div_ub hq0p (by norm_num : (0 : ℝ) < 17 / 20) hqge
                  dsimp [q0]; linarith [mll hll (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) (le_of_lt hq0p))]
            _ = -(17 / 20 : ℝ) * (∑ z : Fin 8, q0 z) * logb 2 (17 / 20) := by rw [mul_sum, sum_mul]
            _ = -(17 / 20 : ℝ) * logb 2 (17 / 20) := by rw [show ∑ z : Fin 8, q0 z = 1 from hPZs 0, mul_one]
        have htt : ∑ i ∈ univ.erase (0 : Fin 1023), ∑ z : Fin 8, pS i * P_Z i z * logb 2 (P_Z i z / q z) ≤
            -(3 / 20 : ℝ) * logb 2 (3 / 20) + (3 / 20 : ℝ) * shannonH q1 := by
          calc ∑ i ∈ univ.erase (0 : Fin 1023), ∑ z : Fin 8, pS i * P_Z i z * logb 2 (P_Z i z / q z)
              ≤ ∑ i ∈ univ.erase (0 : Fin 1023), ∑ z : Fin 8, -pS i * P_Z i z * logb 2 ((3 / 20 : ℝ) * q1 z) :=
                sum_le_sum fun i hi => sum_le_sum fun z _ => by
                  have hpip : 0 < pS i := by rw [hpSne i (mem_erase.1 hi).1]; norm_num
                  by_cases h0 : P_Z i z = 0
                  · simp [h0]
                  · have hPzp : 0 < P_Z i z := lt_of_le_of_ne (hPZn i z) (Ne.symm h0)
                    have hPz1 : P_Z i z ≤ 1 := by linarith [single_le_sum (f := fun z' => P_Z i z') (fun z' _ => hPZn i z') (mem_univ z), hPZs i]
                    have hq1p : 0 < q1 z := mul_pos (by norm_num) (sum_pos' (fun j _ => hPZn j z) ⟨i, hi, hPzp⟩)
                    have h3q : 0 < (3 / 20 : ℝ) * q1 z := mul_pos (by norm_num) hq1p
                    have hqge : (3 / 20 : ℝ) * q1 z ≤ q z := by rw [hqd z]; linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 20) (hPZn 0 z)]
                    have hll : logb 2 (P_Z i z / q z) ≤ -logb 2 ((3 / 20 : ℝ) * q1 z) := logb_div_ub hPzp h3q (by nlinarith)
                    linarith [mll hll (mul_nonneg (le_of_lt hpip) (le_of_lt hPzp))]
            _ = ∑ z : Fin 8, -(3 / 20 : ℝ) * q1 z * Real.logb 2 ((3 / 20 : ℝ) * q1 z) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
                have hsi : ∑ i ∈ Finset.univ.erase (0 : Fin 1023), pS i * P_Z i z = (3 / 20 : ℝ) * q1 z := by
                  dsimp [q1]; rw [← mul_assoc, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i hi => by rw [hpSne i (Finset.mem_erase.1 hi).1]; ring
                calc ∑ i ∈ Finset.univ.erase (0 : Fin 1023), -pS i * P_Z i z * Real.logb 2 ((3 / 20 : ℝ) * q1 z)
                    = (∑ i ∈ Finset.univ.erase (0 : Fin 1023), (-pS i * P_Z i z)) * Real.logb 2 ((3 / 20 : ℝ) * q1 z) :=
                      (Finset.sum_mul _ _ _).symm
                  _ = -(3 / 20 : ℝ) * q1 z * Real.logb 2 ((3 / 20 : ℝ) * q1 z) := by
                      have hneg : ∑ i ∈ Finset.univ.erase (0 : Fin 1023), (-pS i * P_Z i z) = -(3 / 20 : ℝ) * q1 z := by
                        rw [show -(3 / 20 : ℝ) * q1 z = -((3 / 20 : ℝ) * q1 z) by ring, ← hsi, ← Finset.sum_neg_distrib]
                        exact Finset.sum_congr rfl fun i _ => neg_mul (pS i) (P_Z i z)
                      rw [hneg]
            _ = -(3 / 20 : ℝ) * Real.logb 2 (3 / 20) + (3 / 20 : ℝ) * shannonH q1 := by
                unfold shannonH
                have hsp : ∀ z : Fin 8, -(3 / 20 : ℝ) * q1 z * Real.logb 2 ((3 / 20 : ℝ) * q1 z) =
                    -(3 / 20 : ℝ) * q1 z * Real.logb 2 (3 / 20) - (3 / 20 : ℝ) * (q1 z * Real.logb 2 (q1 z)) := fun z => by
                  by_cases hz : q1 z = 0
                  · simp [hz]
                  · rw [Real.logb_mul (by norm_num) hz]; ring
                simp_rw [hsp]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
                rw [show ∑ z : Fin 8, -(3 / 20 : ℝ) * q1 z * Real.logb 2 (3 / 20) = -(3 / 20 : ℝ) * (∑ z : Fin 8, q1 z) * Real.logb 2 (3 / 20) by
                  rw [Finset.mul_sum, Finset.sum_mul], hq1s, mul_one]; ring
        have hb : binH (3 / 20) = -(3 / 20 : ℝ) * Real.logb 2 (3 / 20) - (17 / 20 : ℝ) * Real.logb 2 (17 / 20) := by
          unfold binH; norm_num; ring
        linarith
      have hHq1 : shannonH q1 ≤ 3 := by
        have h1 := shannonH_le_logb_card q1 hq1n hq1s; simp only [Fintype.card_fin] at h1
        have h8 : Real.logb 2 ((8 : ℕ) : ℝ) = 3 := by
          rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
        linarith
      have hl29 : (29 / 3 : ℝ) < Real.logb 2 1022 := by
        have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by norm_num : (2 : ℝ) ^ (29 : ℕ) < (1022 : ℝ) ^ (3 : ℕ))
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h; norm_num at h; linarith
      rw [hHS]; linarith
    · obtain ⟨Sstar, _, hSc, _, herr, _, _⟩ := (theorem3a_opt_partition_lp_duality pS 8 hpS hpSs).2.1
      rw [herr]
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (show 0 < Sstarᶜ.card by rw [Finset.card_compl, Fintype.card_fin]; omega)
      exact Finset.sum_pos' (fun i _ => hpS i) ⟨j₀, hj₀, by dsimp [pS]; split_ifs <;> norm_num⟩

lemma card_fin_lt (K N : ℕ) (hKN : K ≤ N) :
    (univ.filter fun i : Fin N => i.val < K).card = K := by
  have hb : univ.filter (fun i : Fin N => i.val < K) =
      (range K).attach.image fun j => ⟨j.1, lt_of_lt_of_le (mem_range.1 j.2) hKN⟩ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
    exact ⟨fun h => ⟨i.val, h, rfl⟩, fun ⟨_, ha, h⟩ => h ▸ ha⟩
  rw [hb, card_image_of_injective _ fun _ _ h => Subtype.ext (congrArg Fin.val h)]; simp

lemma er_threshold_iff {K β ε : ℝ} (hK : 0 < K) (h1β : 0 < 1 - β) (hε1 : ε < 1) :
    ((1 - (1 - ε) / K) / (1 - β) - (1 + β) ≥ (β ^ 2 / (1 - β)) * ε) ↔ K⁻¹ ≤ β ^ 2 := by
  have hd : (1 - (1 - ε) / K) / (1 - β) - (1 + β) - (β ^ 2 / (1 - β)) * ε =
      (1 - ε) * (β ^ 2 - K⁻¹) / (1 - β) := by
    have hKne : K ≠ 0 := ne_of_gt hK; have h1βne : 1 - β ≠ 0 := ne_of_gt h1β
    field_simp [hKne, h1βne]; ring
  exact ⟨fun hge => by
    have hnn : 0 ≤ (1 - ε) * (β ^ 2 - K⁻¹) / (1 - β) := by linarith
    linarith [nonneg_of_mul_nonneg_right ((div_nonneg_iff.1 hnn).elim (fun h => h.1) (fun h => by linarith)) (by linarith : 0 < 1 - ε)],
    fun hle => by linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - ε) (by linarith : 0 ≤ β ^ 2 - K⁻¹)) (le_of_lt h1β)]⟩

def theorem3c_uniform_stmt : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    let N := 2 ^ m; let pU : Fin N → ℝ := fun _ => 1 / (N : ℝ)
    shannonH pU = (m : ℝ) ∧ fanoMILB pU (m - 1) = 0 ∧ optPartitionErr pU (2 ^ (m - 1)) = 1 / 2 ∧
    (3 ≤ m → fanoMILB pU (m - 2) = 1 / (m : ℝ) ∧ optPartitionErr pU (2 ^ (m - 2)) = 3 / 4 ∧
      optPartitionErr pU (2 ^ (m - 2)) / fanoMILB pU (m - 2) = (3 / 4 : ℝ) * Real.logb 2 (N : ℝ))

def theorem3c_exogenous_reveal_stmt : Prop :=
  ∀ (B q_mult : ℕ) (ε γ p_res : ℝ),
    2 ≤ q_mult → 0 < ε → ε ≤ 1 - 1 / (q_mult : ℝ) → 0 < γ → γ < 1 → 0 ≤ p_res → p_res < 1 →
    let K := 2 ^ B; let N := q_mult * K
    let w : Fin N → ℝ := fun i => if i.val < K then (1 - ε) / (K : ℝ) else ε / ((N : ℝ) - (K : ℝ))
    let β := γ * (1 - p_res)
    (∑ i : Fin N, w i = 1) ∧ optPartitionErr w K = ε ∧
    (∑' t : ℕ, γ ^ (t + 1) * (1 - p_res) * optPartitionErr w K = (β / (1 - γ)) * ε) ∧
    shannonH w = (B : ℝ) + binH ε + ε * Real.logb 2 ((N : ℝ) / (K : ℝ) - 1) ∧
    (∃ Z_bal : Fin N → Fin K → ℝ, (∀ i z, 0 ≤ Z_bal i z) ∧ (∀ i, ∑ z : Fin K, Z_bal i z = 1) ∧
      mutInfo w Z_bal = (B : ℝ) ∧
      (max 0 ((shannonH w - mutInfo w Z_bal - 1) / Real.logb 2 (N : ℝ)) = 0 ↔
        binH ε + ε * Real.logb 2 ((N : ℝ) / (K : ℝ) - 1) ≤ 1)) ∧
    (((1 - (1 - ε) / (K : ℝ)) / (1 - β) - (1 + β) ≥ (β ^ 2 / (1 - β)) * ε) ↔ ((K : ℝ)⁻¹ ≤ β ^ 2))

def theorem3c_uniform_and_exogenous_reveal_stmt : Prop :=
  theorem3c_uniform_stmt ∧ theorem3c_exogenous_reveal_stmt

private lemma theorem3c_uniform_aux : theorem3c_uniform_stmt := by
  intro m hm; dsimp only; set N := 2 ^ m; let pU : Fin N → ℝ := fun _ => 1 / (N : ℝ)
  have hN : (0 : ℝ) < (N : ℝ) := by positivity
  have hlN : Real.logb 2 (N : ℝ) = (m : ℝ) := by
    dsimp [N]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hHU : shannonH pU = (m : ℝ) := by
    unfold shannonH
    simp only [pU, one_div, Real.logb_inv, hlN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hopt : ∀ K ≤ N, optPartitionErr pU K = ((N - K : ℕ) : ℝ) / (N : ℝ) := fun K hKN => by
    let S : Finset (Fin N) := univ.filter (fun i => i.val < K)
    have hSc : S.card = K := card_fin_lt K N hKN
    rw [optPartitionErr_eq_of_opt pU K S (le_of_eq hSc) fun T hT => by
      simp only [pU, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, hSc]
      exact mlr (by exact_mod_cast (by omega : N - K ≤ N - T.card)) (by positivity)]
    simp [pU, card_compl, Fintype.card_fin, hSc, div_eq_mul_inv]
  refine ⟨hHU, by unfold fanoMILB; rw [hHU, hlN, Nat.cast_sub hm]; simp, ?_, fun hm3 => ?_⟩
  · rw [hopt _ (Nat.pow_le_pow_right (by norm_num) (by omega))]
    have hN2 : N = 2 * 2 ^ (m - 1) := by dsimp [N]; conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [show N - 2 ^ (m - 1) = 2 ^ (m - 1) by omega, hN2]; push_cast; field_simp
  · have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hf2 : fanoMILB pU (m - 2) = 1 / (m : ℝ) := by
      unfold fanoMILB; rw [hHU, hlN, Nat.cast_sub (by omega : 2 ≤ m)]
      rw [show ((m : ℝ) - ((m : ℝ) - (2 : ℕ)) - 1) / (m : ℝ) = 1 / (m : ℝ) by push_cast; ring]
      exact max_eq_right (by positivity)
    have he2 : optPartitionErr pU (2 ^ (m - 2)) = 3 / 4 := by
      rw [hopt _ (Nat.pow_le_pow_right (by norm_num) (by omega))]
      have hN4 : N = 4 * 2 ^ (m - 2) := by
        dsimp [N]; (conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]); ring
      rw [show N - 2 ^ (m - 2) = 3 * 2 ^ (m - 2) by omega, hN4]; push_cast; field_simp
    exact ⟨hf2, he2, by rw [he2, hf2, hlN]; field_simp⟩

private lemma theorem3c_exogenous_reveal_aux : theorem3c_exogenous_reveal_stmt := by
    intro B q_mult ε γ p_res hq2 hε hεle hγ hγ1 hp hp1; dsimp only
    set K := 2 ^ B; set N := q_mult * K
    have hKn : 0 < K := Nat.pos_of_ne_zero (by positivity)
    have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKn
    have hq : (0 : ℝ) < (q_mult : ℝ) := by exact_mod_cast (by omega : 0 < q_mult)
    have hKN : K < N := by dsimp [N]; nlinarith
    have hNK_eq : (N : ℝ) - (K : ℝ) = ((q_mult - 1 : ℕ) : ℝ) * (K : ℝ) := by
      rw [show (N : ℝ) = (q_mult : ℝ) * (K : ℝ) by dsimp [N]; push_cast; rfl,
          Nat.cast_sub (by omega : 1 ≤ q_mult), Nat.cast_one]; ring
    have hNK : 0 < (N : ℝ) - (K : ℝ) := by
      rw [hNK_eq]; have : (1 : ℝ) ≤ ((q_mult - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q_mult - 1)
      positivity
    have hε1 : ε < 1 := by linarith [show (0 : ℝ) < 1 / (q_mult : ℝ) by positivity]
    let w : Fin N → ℝ := fun i => if i.val < K then (1 - ε) / (K : ℝ) else ε / ((N : ℝ) - (K : ℝ))
    let St : Finset (Fin N) := univ.filter (fun i => i.val < K)
    have hStc : St.card = K := card_fin_lt K N (le_of_lt hKN)
    have hSbc : Stᶜ.card = N - K := by rw [card_compl, Fintype.card_fin, hStc]
    have hwn : ∀ i, 0 ≤ w i := fun i => by
      dsimp [w]; split_ifs
      · exact div_nonneg (by linarith) (le_of_lt hK)
      · exact div_nonneg (le_of_lt hε) (le_of_lt hNK)
    have hwnot : ∀ i ∈ Stᶜ, ¬ (i.val < K) := fun i hi h => (mem_compl.1 hi) (mem_filter.2 ⟨mem_univ i, h⟩)
    have hbot : ∑ i ∈ Stᶜ, w i = ε := by
      rw [sum_const_eq Stᶜ w (ε / ((N : ℝ) - (K : ℝ))) fun i hi => by simp [w, hwnot i hi], hSbc, Nat.cast_sub (le_of_lt hKN), mul_div_cancel₀ _ (ne_of_gt hNK)]
    have hws : ∑ i : Fin N, w i = 1 := by
      rw [sum_compl_split St w, hbot, sum_const_eq St w ((1 - ε) / (K : ℝ)) fun i hi => by simp [w, (mem_filter.1 hi).2], hStc, mul_div_cancel₀ _ (ne_of_gt hK)]; ring
    have htop_ge : ε / ((N : ℝ) - (K : ℝ)) ≤ (1 - ε) / (K : ℝ) := by
      rw [div_le_div_iff₀ hNK hK, hNK_eq, Nat.cast_sub (by omega : 1 ≤ q_mult), Nat.cast_one]
      have h1 := mlr hεle (le_of_lt hq); field_simp at h1; nlinarith
    have herr : optPartitionErr w K = ε := by
      rw [optPartitionErr_eq_of_opt w K St (le_of_eq hStc) fun S hS => by
        have hw' := lp_weak_dual_min w K S hS (ε / ((N : ℝ) - (K : ℝ))) (by positivity)
        have hdv : (∑ i : Fin N, min (w i) (ε / ((N : ℝ) - (K : ℝ)))) - (K : ℝ) * (ε / ((N : ℝ) - (K : ℝ))) = ∑ i ∈ Stᶜ, w i := by
          rw [sum_compl_split St, sum_const_eq St _ (ε / ((N : ℝ) - (K : ℝ))) fun i hi => by simp only [w, (mem_filter.1 hi).2, ↓reduceIte]; exact min_eq_right htop_ge, hStc,
              sum_congr rfl (g := w) fun i hi => by simp [w, hwnot i hi]]; ring
        linarith, hbot]
    have hser : ∑' t : ℕ, γ ^ (t + 1) * (1 - p_res) * optPartitionErr w K = (γ * (1 - p_res) / (1 - γ)) * ε := by
      rw [herr, show (fun t : ℕ => γ ^ (t + 1) * (1 - p_res) * ε) = fun t => (γ * (1 - p_res) * ε) * γ ^ t by ext t; rw [pow_succ']; ring,
          tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hγ) hγ1]; ring
    have hlK : logb 2 (K : ℝ) = (B : ℝ) := by
      dsimp [K]; rw [Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    have hH2 : shannonH w = (B : ℝ) + binH ε + ε * logb 2 ((N : ℝ) / (K : ℝ) - 1) := by
      unfold shannonH binH; rw [sum_compl_split St,
        sum_const_eq St _ (((1 - ε) / (K : ℝ)) * logb 2 ((1 - ε) / (K : ℝ))) fun i hi => by simp [w, (mem_filter.1 hi).2], hStc, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hK),
        sum_const_eq Stᶜ _ ((ε / ((N : ℝ) - (K : ℝ))) * logb 2 (ε / ((N : ℝ) - (K : ℝ)))) fun i hi => by simp [w, hwnot i hi], hSbc, Nat.cast_sub (le_of_lt hKN), ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hNK),
        show (N : ℝ) / (K : ℝ) - 1 = ((N : ℝ) - (K : ℝ)) / (K : ℝ) by field_simp,
        logb_div (by linarith) (ne_of_gt hK), logb_div (ne_of_gt hε) (ne_of_gt hNK), logb_div (ne_of_gt hNK) (ne_of_gt hK), hlK]; ring
    let Zb : Fin N → Fin K → ℝ := fun i z => if z = ⟨i.val % K, Nat.mod_lt _ hKn⟩ then 1 else 0
    have hZo : ∀ z : Fin K, chanOut w Zb z = 1 / (K : ℝ) := fun z => by
      unfold chanOut; rw [← Finset.union_compl St, Finset.sum_union disjoint_compl_right]
      have htv : ∑ i ∈ St, w i * Zb i z = (1 - ε) / (K : ℝ) := by
        let iz : Fin N := ⟨z.val, lt_trans z.isLt hKN⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ iz, z.isLt⟩)]
        rw [Finset.sum_eq_zero fun i hi => by
          have hne := (Finset.mem_erase.1 hi).1; have hiK := (Finset.mem_filter.1 (Finset.mem_erase.1 hi).2).2
          have hnz : z ≠ ⟨i.val % K, Nat.mod_lt _ hKn⟩ := fun h => hne (Fin.ext (by
            have hv : z.val = i.val % K := congrArg Fin.val h; rw [Nat.mod_eq_of_lt hiK] at hv; exact hv.symm))
          simp [Zb, hnz], add_zero]
        dsimp [w, Zb, iz]; simp [z.isLt, Nat.mod_eq_of_lt z.isLt]
      have hbv : ∑ i ∈ Stᶜ, w i * Zb i z = ε / (K : ℝ) := by
        let fib := Stᶜ.filter (fun i : Fin N => z = ⟨i.val % K, Nat.mod_lt _ hKn⟩)
        have hcf : fib.card = q_mult - 1 := by
          have hb : fib = (Finset.Ico 1 q_mult).attach.image (fun k => ⟨k.1 * K + z.val, by
              have := (Finset.mem_Ico.1 k.2).2; have := z.isLt; dsimp [N]; nlinarith⟩) := by
            ext i; simp only [fib, Finset.mem_filter, Finset.mem_compl, St, Finset.mem_univ, true_and,
              Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
            constructor
            · intro ⟨hnotK, hm⟩
              have hv : z.val = i.val % K := congrArg Fin.val hm
              have hltN : i.val < q_mult * K := by dsimp [N] at i; exact i.isLt
              refine ⟨i.val / K, ⟨Nat.div_pos (Nat.le_of_not_lt hnotK) hKn, (Nat.div_lt_iff_lt_mul hKn).2 hltN⟩,
                Fin.ext (by have := Nat.div_add_mod i.val K; dsimp; rw [mul_comm, ← hv] at this; exact this)⟩
            · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
              exact ⟨by dsimp; nlinarith [z.isLt], Fin.ext (by dsimp; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.isLt])⟩
          rw [hb, Finset.card_image_of_injective _ fun a b h => Subtype.ext (Nat.eq_of_mul_eq_mul_right hKn (by have := congrArg Fin.val h; dsimp at this; omega))]
          simp
        have hcfv : ∀ i ∈ fib, w i * Zb i z = ε / ((N : ℝ) - (K : ℝ)) := fun i hi => by
          have hn : ¬ (i.val < K) := fun h => (Finset.mem_compl.1 (Finset.mem_filter.1 hi).1) (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
          simp [w, Zb, hn, (Finset.mem_filter.1 hi).2]
        rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N => z = ⟨i.val % K, Nat.mod_lt _ hKn⟩) Stᶜ) (fun i hi hn => by
          simp [Zb, show ¬ (z = ⟨i.val % K, Nat.mod_lt _ hKn⟩) from fun h => hn (Finset.mem_filter.2 ⟨hi, h⟩)]),
          Finset.sum_congr rfl hcfv, Finset.sum_const, nsmul_eq_mul, hcf, hNK_eq]
        have hq1p : (0 : ℝ) < ((q_mult - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q_mult - 1)
        field_simp
      rw [htv, hbv]; ring
    have hIb : mutInfo w Zb = (B : ℝ) := by
      unfold mutInfo
      have ht : ∀ i : Fin N, ∑ z : Fin K, w i * Zb i z * Real.logb 2 (Zb i z / chanOut w Zb z) = w i * (B : ℝ) := fun i => by
        let zi : Fin K := ⟨i.val % K, Nat.mod_lt _ hKn⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zi),
            Finset.sum_eq_zero fun z hz => by simp [Zb, zi, (Finset.mem_erase.1 hz).1], add_zero, hZo zi]
        simp only [Zb, zi, ↓reduceIte, mul_one, show (1 : ℝ) / (1 / (K : ℝ)) = (K : ℝ) by field_simp, hlK]
      simp_rw [ht]; rw [← Finset.sum_mul, hws, one_mul]
    have hlN : 0 < Real.logb 2 (N : ℝ) := Real.logb_pos (by norm_num) (by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp [N]; nlinarith : 2 ≤ N)
      linarith)
    have hiff1 : max 0 ((shannonH w - mutInfo w Zb - 1) / Real.logb 2 (N : ℝ)) = 0 ↔
        binH ε + ε * Real.logb 2 ((N : ℝ) / (K : ℝ) - 1) ≤ 1 := by
      rw [hH2, hIb, show (B : ℝ) + binH ε + ε * Real.logb 2 ((N : ℝ) / (K : ℝ) - 1) - (B : ℝ) - 1 =
        binH ε + ε * Real.logb 2 ((N : ℝ) / (K : ℝ) - 1) - 1 by ring, max_eq_left_iff, div_nonpos_iff]
      exact ⟨fun h => by rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith, fun h => Or.inr ⟨by linarith, le_of_lt hlN⟩⟩
    have hiff2 : ((1 - (1 - ε) / (K : ℝ)) / (1 - γ * (1 - p_res)) - (1 + γ * (1 - p_res)) ≥
        ((γ * (1 - p_res)) ^ 2 / (1 - γ * (1 - p_res))) * ε) ↔ ((K : ℝ)⁻¹ ≤ (γ * (1 - p_res)) ^ 2) :=
      er_threshold_iff hK (by have : γ * (1 - p_res) ≤ γ := mul_le_of_le_one_right (le_of_lt hγ) (by linarith); linarith) hε1
    have hZn : ∀ i z, 0 ≤ Zb i z := fun i z => by dsimp [Zb]; split_ifs <;> norm_num
    have hZs : ∀ i : Fin N, ∑ z : Fin K, Zb i z = 1 := fun i => by
      let zi : Fin K := ⟨i.val % K, Nat.mod_lt _ hKn⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zi),
          Finset.sum_eq_zero fun z hz => by simp only [Zb, zi, if_neg (Finset.mem_erase.1 hz).1], add_zero]
      simp only [Zb, zi, ↓reduceIte]
    exact ⟨hws, herr, hser, hH2, ⟨Zb, hZn, hZs, hIb, hiff1⟩, hiff2⟩

theorem theorem3c_uniform_and_exogenous_reveal : theorem3c_uniform_and_exogenous_reveal_stmt :=
  ⟨theorem3c_uniform_aux, theorem3c_exogenous_reveal_aux⟩

end Theorem3

end H17_01

-- Public target comparisons and axiom reports.
example : H17_01.prop1_regularized_threshold_stmt := H17_01.prop1_regularized_threshold
#print axioms H17_01.prop1_regularized_threshold
example : H17_01.prop1_exact_impossibility_stmt := H17_01.prop1_exact_impossibility
#print axioms H17_01.prop1_exact_impossibility
example : H17_01.prop1_vacuity_threshold_stmt := H17_01.prop1_vacuity_threshold
#print axioms H17_01.prop1_vacuity_threshold
example : H17_01.lemma1_exact_bayes_nonexpansive_stmt := H17_01.lemma1_exact_bayes_nonexpansive
#print axioms H17_01.lemma1_exact_bayes_nonexpansive
example : H17_01.lemma1_tv_le_tanh_hilbert_stmt := H17_01.lemma1_tv_le_tanh_hilbert
#print axioms H17_01.lemma1_tv_le_tanh_hilbert
example : H17_01.lemma1_birkhoff_contraction_stmt := H17_01.lemma1_birkhoff_contraction
#print axioms H17_01.lemma1_birkhoff_contraction
example : H17_01.lemma1_qstar_span_bound_stmt := H17_01.lemma1_qstar_span_bound
#print axioms H17_01.lemma1_qstar_span_bound
example : H17_01.theorem1a_hilbert_recap_stmt := H17_01.theorem1a_hilbert_recap
#print axioms H17_01.theorem1a_hilbert_recap
example : H17_01.theorem1b_ais_bellman_residual_stmt := H17_01.theorem1b_ais_bellman_residual
#print axioms H17_01.theorem1b_ais_bellman_residual
example : H17_01.corollary1_1_joint_projective_diameter_stmt := H17_01.corollary1_1_joint_projective_diameter
#print axioms H17_01.corollary1_1_joint_projective_diameter
example : H17_01.theorem2a_renewal_and_stopping_time_stmt := H17_01.theorem2a_renewal_and_stopping_time
#print axioms H17_01.theorem2a_renewal_and_stopping_time
example : H17_01.theorem2a_dual_certificate_and_regime1_stmt := H17_01.theorem2a_dual_certificate_and_regime1
#print axioms H17_01.theorem2a_dual_certificate_and_regime1
example : H17_01.theorem2a_four_regimes_and_sandwich_stmt := H17_01.theorem2a_four_regimes_and_sandwich
#print axioms H17_01.theorem2a_four_regimes_and_sandwich
example : H17_01.theorem2b_multi_erasure_converse_stmt := H17_01.theorem2b_multi_erasure_converse
#print axioms H17_01.theorem2b_multi_erasure_converse
example : H17_01.theorem2b_symmetric_circular_unimodality_stmt := H17_01.theorem2b_symmetric_circular_unimodality
#print axioms H17_01.theorem2b_symmetric_circular_unimodality
example : H17_01.prop2_z5_nondivisibility_obstruction_stmt := H17_01.prop2_z5_nondivisibility_obstruction
#print axioms H17_01.prop2_z5_nondivisibility_obstruction
example : H17_01.theorem3a_opt_partition_lp_duality_stmt := H17_01.theorem3a_opt_partition_lp_duality
#print axioms H17_01.theorem3a_opt_partition_lp_duality
example : H17_01.theorem3b_kmedians_lp_dual_stmt := H17_01.theorem3b_kmedians_lp_dual
#print axioms H17_01.theorem3b_kmedians_lp_dual
example : H17_01.theorem3a_fano_ba_chains_stmt := H17_01.theorem3a_fano_ba_chains
#print axioms H17_01.theorem3a_fano_ba_chains
example : H17_01.theorem3a_incomparability_witness_stmt := H17_01.theorem3a_incomparability_witness
#print axioms H17_01.theorem3a_incomparability_witness
example : H17_01.theorem3c_uniform_and_exogenous_reveal_stmt := H17_01.theorem3c_uniform_and_exogenous_reveal
#print axioms H17_01.theorem3c_uniform_and_exogenous_reveal

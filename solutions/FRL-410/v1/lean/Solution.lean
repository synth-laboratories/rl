import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace FrontierRL.FallibleBanditExperts410

open scoped BigOperators

section

-- Section 1: Lemma 1 (Elementary Binary Entropy Inequalities)

noncomputable def binEnt (x : ℝ) : ℝ :=
  -(x * Real.log x) - (1 - x) * Real.log (1 - x)

lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by unfold binEnt; ring_nf

lemma continuous_binEnt : Continuous binEnt :=
  (Continuous.neg Real.continuous_mul_log).sub
    (Continuous.comp Real.continuous_mul_log (continuous_const.sub continuous_id))

lemma hasDerivAt_binEnt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (Real.log ((1 - x) / x)) x := by
  have hxne : x ≠ 0 := ne_of_gt hx0
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x_pos
  have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hxne)
  have hd1' : HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-(Real.log x + 1)) x := by
    have h := hd1.neg
    have heq : -(1 * Real.log x + x * x⁻¹) = -(Real.log x + 1) := by
      field_simp [hxne]
    rwa [heq] at h
  have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hd_log1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x_ne).comp x hd_sub
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    hd_sub.mul hd_log1
  have hd2' : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      (-(Real.log (1 - x) + 1)) x := by
    have heq : (-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)) = -(Real.log (1 - x) + 1) := by
      field_simp [h1x_ne]
      ring
    rwa [heq] at hd2
  have hsub := hd1'.sub hd2'
  have hlog : -(Real.log x + 1) - -(Real.log (1 - x) + 1) = Real.log ((1 - x) / x) := by
    rw [Real.log_div h1x_ne hxne]
    ring
  rw [hlog] at hsub
  exact hsub

lemma strictMonoOn_binEnt : StrictMonoOn binEnt (Set.Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (1 / 2))
  · exact continuous_binEnt.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    rw [(hasDerivAt_binEnt hx0 hx1).deriv]
    apply Real.log_pos
    rw [one_lt_div hx0]
    linarith [hx.2]

lemma binEnt_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y :=
  strictMonoOn_binEnt.monotoneOn ⟨hx0, le_trans hxy hy⟩ ⟨le_trans hx0 hxy, hy⟩ hxy

lemma binEnt_bounds {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    x * Real.log (1 / x) + x / 2 ≤ binEnt x ∧ binEnt x ≤ x * Real.log (1 / x) + x := by
  have h1x_ge : (1 / 2 : ℝ) ≤ 1 - x := by linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hlog_inv : -(x * Real.log x) = x * Real.log (1 / x) := by
    rw [one_div, Real.log_inv]
    ring
  constructor
  · have h1 : Real.log (1 - x) ≤ (1 - x) - 1 := Real.log_le_sub_one_of_pos h1x_pos
    have h2 : Real.log (1 - x) ≤ -x := by linarith
    have h3 : -((1 - x) * Real.log (1 - x)) ≥ (1 - x) * x := by nlinarith
    have h4 : (1 - x) * x ≥ x / 2 := by nlinarith
    unfold binEnt
    linarith [hlog_inv, h3, h4]
  · have h1 : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr h1x_pos)
    have h2 : (1 - x) * Real.log (1 / (1 - x)) ≤ (1 - x) * (1 / (1 - x) - 1) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt h1x_pos)
    have h3 : (1 - x) * (1 / (1 - x) - 1) = x := by
      field_simp [ne_of_gt h1x_pos]
      ring
    have h4 : (1 - x) * Real.log (1 / (1 - x)) = -((1 - x) * Real.log (1 - x)) := by
      rw [one_div, Real.log_inv]
      ring
    unfold binEnt
    linarith [hlog_inv, h2, h3, h4]

lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
  linarith

lemma exp_one_gt_nine_fourths : (9 / 4 : ℝ) < Real.exp 1 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  linarith [(abs_le.mp h).1]

lemma exp_one_lt_272 : Real.exp 1 < (272 / 100 : ℝ) := by
  have h := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  linarith

lemma log_eight_lt_three : Real.log 8 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 8)]
  have h : (2 : ℝ) < Real.exp 1 := exp_one_gt_two
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  nlinarith [sq_nonneg (Real.exp 1)]

lemma log_two_gt_two_thirds : (2 / 3 : ℝ) < Real.log 2 := by
  have h8 : (Real.exp 1) ^ 2 < (8 : ℝ) := by
    have hlt := exp_one_lt_272
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have h2 : Real.exp 2 < (8 : ℝ) := by
    have heq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    exact h8
  have hlog : (2 : ℝ) < Real.log 8 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 8)]
    exact h2
  have h8eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

lemma binEnt_diff_ge {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    (7 / 8 : ℝ) * x * Real.log (1 / x) ≤ binEnt x - binEnt (x / 8) ∧
    (1 / 2 : ℝ) * x ≤ binEnt x - binEnt (x / 8) := by
  have hlo := (binEnt_bounds hx0 hx).1
  have hhi := (binEnt_bounds (by linarith : 0 < x / 8) (by linarith : x / 8 ≤ 1 / 2)).2
  have hlog8 : Real.log (1 / (x / 8)) = Real.log 8 + Real.log (1 / x) := by
    have heq : (1 : ℝ) / (x / 8) = 8 * (1 / x) := by field_simp
    rw [heq, Real.log_mul (by norm_num) (one_div_ne_zero (ne_of_gt hx0))]
  have hmain : (7 / 8 : ℝ) * x * Real.log (1 / x) + ((3 - Real.log 8) / 8) * x ≤
      binEnt x - binEnt (x / 8) := by
    rw [hlog8] at hhi
    linarith
  have hpos : 0 < ((3 - Real.log 8) / 8) * x := by
    have h3 : 0 < 3 - Real.log 8 := sub_pos.mpr log_eight_lt_three
    nlinarith
  have hfirst : (7 / 8 : ℝ) * x * Real.log (1 / x) ≤ binEnt x - binEnt (x / 8) := by
    linarith
  refine ⟨hfirst, ?_⟩
  have hinv_ge : (2 : ℝ) ≤ 1 / x := by
    rw [le_div_iff₀ hx0]
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log (1 / x) := Real.log_le_log (by norm_num) hinv_ge
  have h23 : (2 / 3 : ℝ) < Real.log (1 / x) := lt_of_lt_of_le log_two_gt_two_thirds hlog_ge
  nlinarith

lemma four_mul_le_four_pow (k : ℕ) (hk : 2 ≤ k) : 4 * k ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 4 * (m + 1) ≤ 4 * (4 * m) := by omega
    calc
      4 * (m + 1) ≤ 4 * (4 * m) := h1
      _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (m + 1) := by ring

lemma hasDerivAt_neg_mul_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t * Real.log (1 / t)) (-(Real.log x + 1)) x := by
  have hxne : x ≠ 0 := ne_of_gt hx
  have hd : HasDerivAt (fun t : ℝ => -(t * Real.log t)) (-(1 * Real.log x + x * x⁻¹)) x :=
    ((hasDerivAt_id x).mul (Real.hasDerivAt_log hxne)).neg
  have heq : -(1 * Real.log x + x * x⁻¹) = -(Real.log x + 1) := by
    field_simp [hxne]
  rw [heq] at hd
  have hfun : (fun t : ℝ => -(t * Real.log t)) = (fun t : ℝ => t * Real.log (1 / t)) := by
    funext t
    rw [one_div, Real.log_inv]
    ring
  rwa [hfun] at hd

lemma mul_log_inv_ge {k : ℕ} (hk : 2 ≤ k) {x : ℝ}
    (hx_lo : 1 / (4 * (k : ℝ)) ≤ x) (hx_hi : x ≤ 1 / 2) :
    Real.log (4 * (k : ℝ)) / (4 * (k : ℝ)) ≤ x * Real.log (1 / x) ∧
    Real.log (k : ℝ) / (4 * (k : ℝ)) < x * Real.log (1 / x) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) := by linarith
  have hf_cont : Continuous (fun t : ℝ => t * Real.log (1 / t)) := by
    have hfun : (fun t : ℝ => t * Real.log (1 / t)) = (fun t : ℝ => -(t * Real.log t)) := by
      funext t
      rw [one_div, Real.log_inv]
      ring
    rw [hfun]
    exact Continuous.neg Real.continuous_mul_log
  have hinv_e_lo : 1 / (4 * (k : ℝ)) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos 1)
    have hlt := exp_one_lt_272
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hinv_e_hi : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_of_lt exp_one_gt_two
  have hleft_val : (1 / (4 * (k : ℝ))) * Real.log (1 / (1 / (4 * (k : ℝ)))) =
      Real.log (4 * (k : ℝ)) / (4 * (k : ℝ)) := by
    rw [one_div_one_div]
    ring
  have hright_ge : Real.log (4 * (k : ℝ)) / (4 * (k : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (1 / (1 / 2)) := by
    have hpow_nat : (4 * k : ℕ) ≤ 4 ^ k := four_mul_le_four_pow k hk
    have hpow : (4 * (k : ℝ)) ≤ (4 : ℝ) ^ k := by exact_mod_cast hpow_nat
    have hlog : Real.log (4 * (k : ℝ)) ≤ Real.log ((4 : ℝ) ^ k) :=
      Real.log_le_log h4k_pos hpow
    have hlog4 : Real.log ((4 : ℝ) ^ k) = 2 * (k : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
      have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        norm_num
      rw [h4eq]
      ring
    rw [hlog4] at hlog
    have hrhs : (1 / 2 : ℝ) * Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 / 2 := by
      norm_num
      ring
    rw [hrhs, div_le_div_iff₀ h4k_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmain : Real.log (4 * (k : ℝ)) / (4 * (k : ℝ)) ≤ x * Real.log (1 / x) := by
    by_cases hxe : x ≤ Real.exp (-1)
    · have hmono : MonotoneOn (fun t : ℝ => t * Real.log (1 / t))
          (Set.Icc (1 / (4 * (k : ℝ))) (Real.exp (-1))) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf_cont.continuousOn
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 < t := lt_trans (one_div_pos.mpr h4k_pos) ht.1
          exact (hasDerivAt_neg_mul_log ht0).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 < t := lt_trans (one_div_pos.mpr h4k_pos) ht.1
          rw [(hasDerivAt_neg_mul_log ht0).deriv]
          have hlt : Real.log t < -1 := by
            rw [Real.log_lt_iff_lt_exp ht0]
            exact ht.2
          linarith
      have hstep := hmono ⟨le_refl _, hinv_e_lo⟩ ⟨hx_lo, hxe⟩ hx_lo
      dsimp only at hstep
      rwa [hleft_val] at hstep
    · push_neg at hxe
      have hanti : AntitoneOn (fun t : ℝ => t * Real.log (1 / t))
          (Set.Icc (Real.exp (-1)) (1 / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf_cont.continuousOn
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 < t := lt_trans (Real.exp_pos (-1)) ht.1
          exact (hasDerivAt_neg_mul_log ht0).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 < t := lt_trans (Real.exp_pos (-1)) ht.1
          rw [(hasDerivAt_neg_mul_log ht0).deriv]
          have hgt : -1 < Real.log t := by
            rw [Real.lt_log_iff_exp_lt ht0]
            exact ht.1
          linarith
      have hstep := hanti ⟨le_of_lt hxe, hx_hi⟩ ⟨hinv_e_hi, le_refl _⟩ hx_hi
      exact le_trans hright_ge hstep
  refine ⟨hmain, lt_of_lt_of_le ?_ hmain⟩
  apply div_lt_div_of_pos_right _ h4k_pos
  exact Real.log_lt_log hk_pos (by linarith)

lemma div_log_ge_exp {k : ℕ} (hk : 2 ≤ k) :
    Real.exp 1 ≤ (k : ℝ) / Real.log (k : ℝ) ∧ (9 / 4 : ℝ) < (k : ℝ) / Real.log (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.log ((k : ℝ) / Real.exp 1) ≤ (k : ℝ) / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk_pos he_pos)
  rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt he_pos), Real.log_exp] at h1
  have h2 : Real.log (k : ℝ) * Real.exp 1 ≤ (k : ℝ) := by
    have := mul_le_mul_of_nonneg_right (show Real.log (k : ℝ) ≤ (k : ℝ) / Real.exp 1 by linarith)
      (le_of_lt he_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt he_pos)] at this
  have h3 : Real.exp 1 ≤ (k : ℝ) / Real.log (k : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    linarith
  exact ⟨h3, lt_of_lt_of_le exp_one_gt_nine_fourths h3⟩

-- Section 2: Lemma 2 (Finite-Space Entropy and Mutual Information)

def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1

lemma IsProbDist.le_one {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) (a : α) :
    μ a ≤ 1 := by
  calc
    μ a ≤ ∑ x, μ x := Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ a)
    _ = 1 := hμ.2

lemma IsProbDist.nonempty {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsProbDist μ) :
    Nonempty α := by
  by_contra h
  haveI : IsEmpty α := not_nonempty_iff.mp h
  have h0 : ∑ a : α, μ a = 0 := by simp
  linarith [hμ.2]

def law {Ω α : Type*} [Fintype Ω] [DecidableEq α] (μ : Ω → ℝ) (A : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => A ω = a), μ ω

lemma law_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (a : α) :
    0 ≤ law μ A a :=
  Finset.sum_nonneg (fun ω _ => hμ ω)

lemma sum_law {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : Ω → ℝ) (A : Ω → α) :
    ∑ a, law μ A a = ∑ ω, μ ω := by
  unfold law
  rw [← Finset.sum_fiberwise_of_maps_to (g := A) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

lemma isProbDist_law {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) :
    IsProbDist (law μ A) :=
  ⟨fun a => law_nonneg hμ.1 A a, by rw [sum_law, hμ.2]⟩

lemma sum_law_pair_fst {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (A : Ω → α) (B : Ω → β) (b : β) :
    ∑ a : α, law μ (fun ω => (A ω, B ω)) (a, b) = law μ B b := by
  unfold law
  have h1 : ∀ a : α,
      Finset.univ.filter (fun ω => (A ω, B ω) = (a, b)) =
      (Finset.univ.filter (fun ω => B ω = b)).filter (fun ω => A ω = a) := by
    intro a
    ext ω
    simp [and_comm]
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := A) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

lemma sum_law_pair_snd {Ω α β : Type*} [Fintype Ω] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (A : Ω → α) (B : Ω → β) (a : α) :
    ∑ b : β, law μ (fun ω => (A ω, B ω)) (a, b) = law μ A a := by
  unfold law
  have h1 : ∀ b : β,
      Finset.univ.filter (fun ω => (A ω, B ω) = (a, b)) =
      (Finset.univ.filter (fun ω => A ω = a)).filter (fun ω => B ω = b) := by
    intro b
    ext ω
    simp
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := B) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

lemma law_pair_le_snd {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (B : Ω → β) (a : α) (b : β) :
    law μ (fun ω => (A ω, B ω)) (a, b) ≤ law μ B b := by
  unfold law
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hω ⊢
    exact hω.2
  · intro ω _ _
    exact hμ ω

lemma law_pair_le_fst {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (A : Ω → α) (B : Ω → β) (a : α) (b : β) :
    law μ (fun ω => (A ω, B ω)) (a, b) ≤ law μ A a := by
  unfold law
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hω ⊢
    exact hω.1
  · intro ω _ _
    exact hμ ω

noncomputable def entTerm (p : ℝ) : ℝ := -(p * Real.log p)

lemma entTerm_zero : entTerm 0 = 0 := by
  simp [entTerm]

lemma entTerm_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ entTerm p := by
  unfold entTerm
  by_cases h : p = 0
  · subst h; simp
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h)
    have hlog : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
    nlinarith

noncomputable def ent {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, entTerm (p a)

lemma ent_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) : 0 ≤ ent p :=
  Finset.sum_nonneg (fun a _ => entTerm_nonneg (hp.1 a) (hp.le_one a))

lemma ent_le_log_card {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    ent p ≤ Real.log (Fintype.card α : ℝ) := by
  haveI : Nonempty α := hp.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hdiff : ent p - Real.log (Fintype.card α : ℝ) =
      ∑ a, (if p a = 0 then 0 else p a * Real.log (1 / ((Fintype.card α : ℝ) * p a))) := by
    have h1 : Real.log (Fintype.card α : ℝ) = ∑ a : α, p a * Real.log (Fintype.card α : ℝ) := by
      rw [← Finset.sum_mul, hp.2, one_mul]
    rw [h1, ent, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hpa : p a = 0
    · simp [hpa, entTerm]
    · simp only [hpa, ite_false, entTerm]
      rw [one_div, Real.log_inv, Real.log_mul hcard_ne hpa]
      ring
  have hle : ∑ a, (if p a = 0 then 0 else p a * Real.log (1 / ((Fintype.card α : ℝ) * p a))) ≤
      ∑ a : α, (1 / (Fintype.card α : ℝ) - p a) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases hpa : p a = 0
    · simp only [hpa, ite_true, sub_zero]
      exact one_div_nonneg.mpr (le_of_lt hcard_pos)
    · simp only [hpa, ite_false]
      have hpa_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm hpa)
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr (mul_pos hcard_pos hpa_pos))
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpa_pos)
      have heq : p a * (1 / ((Fintype.card α : ℝ) * p a) - 1) = 1 / (Fintype.card α : ℝ) - p a := by
        field_simp [hcard_ne, hpa]
      linarith
  have hsum : ∑ a : α, (1 / (Fintype.card α : ℝ) - p a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp.2]
    field_simp [hcard_ne]
    ring
  linarith

noncomputable def rvEnt {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (μ : Ω → ℝ) (A : Ω → α) : ℝ :=
  ent (law μ A)

noncomputable def condProb {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (A : Ω → α) (B : Ω → β) (b : β) (a : α) : ℝ :=
  if law μ B b = 0 then 0 else law μ (fun ω => (A ω, B ω)) (a, b) / law μ B b

noncomputable def condDist {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β]
    (μ : Ω → ℝ) (B : Ω → β) (b : β) (ω : Ω) : ℝ :=
  if law μ B b = 0 then 0 else if B ω = b then μ ω / law μ B b else 0

lemma isProbDist_condDist {Ω β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (B : Ω → β) {b : β} (hb : 0 < law μ B b) :
    IsProbDist (condDist μ B b) := by
  have hbne : law μ B b ≠ 0 := ne_of_gt hb
  constructor
  · intro ω
    unfold condDist
    simp only [hbne, ite_false]
    split_ifs
    · exact div_nonneg (hμ.1 ω) (le_of_lt hb)
    · exact le_refl 0
  · unfold condDist
    simp only [hbne, ite_false]
    rw [← Finset.sum_filter]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self hbne

lemma law_condDist {Ω α β : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (A : Ω → α) (B : Ω → β) (b : β) (a : α) :
    law (condDist μ B b) A a = condProb μ A B b a := by
  unfold law condDist condProb
  by_cases hb : law μ B b = 0
  · simp [hb]
  · simp only [hb, ite_false]
    rw [← Finset.sum_filter]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω
    simp

lemma isProbDist_condProb {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (B : Ω → β) {b : β} (hb : 0 < law μ B b) :
    IsProbDist (condProb μ A B b) := by
  classical
  have h1 := isProbDist_law (isProbDist_condDist hμ B hb) A
  have heq : law (condDist μ B b) A = condProb μ A B b := by
    funext a
    exact law_condDist μ A B b a
  rwa [heq] at h1

noncomputable def condEntAt {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq β]
    (μ : Ω → ℝ) (A : Ω → α) (B : Ω → β) (b : β) : ℝ :=
  ent (condProb μ A B b)

noncomputable def condEnt {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : Ω → ℝ) (A : Ω → α) (B : Ω → β) : ℝ :=
  ∑ b : β, law μ B b * condEntAt μ A B b

noncomputable def mutInfo {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (μ : Ω → ℝ) (A : Ω → α) (C : Ω → γ) : ℝ :=
  rvEnt μ A - condEnt μ A C

noncomputable def condMutInfo {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Ω → ℝ) (A : Ω → α) (C : Ω → γ) (B : Ω → β) : ℝ :=
  condEnt μ A B - condEnt μ A (fun ω => (B ω, C ω))

lemma rvEnt_nonneg {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) :
    0 ≤ rvEnt μ A :=
  ent_nonneg (isProbDist_law hμ A)

lemma rvEnt_le_log_card {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) :
    rvEnt μ A ≤ Real.log (Fintype.card α : ℝ) :=
  ent_le_log_card (isProbDist_law hμ A)

lemma condEnt_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (B : Ω → β) :
    0 ≤ condEnt μ A B := by
  unfold condEnt
  apply Finset.sum_nonneg
  intro b _
  by_cases hb : law μ B b = 0
  · simp [hb]
  · have hb_pos : 0 < law μ B b := lt_of_le_of_ne (law_nonneg hμ.1 B b) (Ne.symm hb)
    exact mul_nonneg (le_of_lt hb_pos) (ent_nonneg (isProbDist_condProb hμ A B hb_pos))

-- Chain rule: H(A, B) = H(B) + H(A | B).
lemma rvEnt_pair {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (B : Ω → β) :
    rvEnt μ (fun ω => (A ω, B ω)) = rvEnt μ B + condEnt μ A B := by
  unfold rvEnt condEnt condEntAt ent
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : law μ B b = 0
  · have hzero : ∀ a : α, law μ (fun ω => (A ω, B ω)) (a, b) = 0 := by
      intro a
      exact le_antisymm (le_trans (law_pair_le_snd hμ.1 A B a b) (le_of_eq hb))
        (law_nonneg hμ.1 _ _)
    simp [hb, hzero, entTerm]
  · rw [Finset.mul_sum]
    have hpb : entTerm (law μ B b) =
        ∑ a : α, -(law μ (fun ω => (A ω, B ω)) (a, b) * Real.log (law μ B b)) := by
      rw [entTerm, Finset.sum_neg_distrib, ← Finset.sum_mul, sum_law_pair_fst]
    rw [hpb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hab : law μ (fun ω => (A ω, B ω)) (a, b) = 0
    · simp [hab, condProb, entTerm]
    · unfold entTerm condProb
      simp only [hb, ite_false]
      rw [Real.log_div hab hb]
      field_simp [hb]
      ring

lemma rvEnt_comp_equiv {Ω α α' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] (μ : Ω → ℝ) (A : Ω → α) (e : α ≃ α') :
    rvEnt μ (e ∘ A) = rvEnt μ A := by
  unfold rvEnt ent
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro a'
  congr 1
  unfold law
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ω
  simp [Function.comp, Equiv.eq_symm_apply]

lemma rvEnt_pair_comm {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (μ : Ω → ℝ) (A : Ω → α) (B : Ω → β) :
    rvEnt μ (fun ω => (A ω, B ω)) = rvEnt μ (fun ω => (B ω, A ω)) := by
  simpa [Function.comp] using rvEnt_comp_equiv μ (fun ω => (B ω, A ω)) (Equiv.prodComm β α)

lemma rvEnt_pair_self_comp {Ω α α' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] (μ : Ω → ℝ) (A : Ω → α) (f : α → α') :
    rvEnt μ (fun ω => (A ω, f (A ω))) = rvEnt μ A := by
  unfold rvEnt ent
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have hsingle : ∀ a' : α', a' ≠ f a → law μ (fun ω => (A ω, f (A ω))) (a, a') = 0 := by
    intro a' hne
    unfold law
    have hempty : Finset.univ.filter (fun ω => (A ω, f (A ω)) = (a, a')) = ∅ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        Finset.notMem_empty, iff_false, not_and]
      intro ha hfa
      exact hne (by rw [← hfa, ha])
    rw [hempty, Finset.sum_empty]
  rw [Finset.sum_eq_single (f a)]
  · congr 1
    unfold law
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, and_iff_left_iff_imp]
    intro h
    rw [h]
  · intro a' _ hne
    rw [hsingle a' hne, entTerm_zero]
  · intro h
    exact absurd (Finset.mem_univ (f a)) h

lemma condEnt_comp_equiv_right {Ω α β β' : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq β']
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (B : Ω → β) (e : β ≃ β') :
    condEnt μ A (e ∘ B) = condEnt μ A B := by
  have h1 := rvEnt_pair hμ A (e ∘ B)
  have h2 := rvEnt_pair hμ A B
  have h3 := rvEnt_comp_equiv μ B e
  have h4 : rvEnt μ (fun ω => (A ω, (e ∘ B) ω)) = rvEnt μ (fun ω => (A ω, B ω)) := by
    simpa [Function.comp] using
      rvEnt_comp_equiv μ (fun ω => (A ω, B ω)) (Equiv.prodCongr (Equiv.refl α) e)
  linarith

lemma condEnt_of_subsingleton {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Subsingleton β]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (B : Ω → β) :
    condEnt μ A B = rvEnt μ A := by
  have h1 := rvEnt_pair hμ A B
  haveI : Nonempty Ω := hμ.nonempty
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hBconst : ∀ ω, B ω = B ω₀ := fun ω => Subsingleton.elim _ _
  have hHB : rvEnt μ B = 0 := by
    unfold rvEnt ent
    rw [Finset.sum_eq_single (B ω₀)]
    · have hlaw : law μ B (B ω₀) = 1 := by
        unfold law
        have hall : Finset.univ.filter (fun ω => B ω = B ω₀) = Finset.univ := by
          ext ω; simp [hBconst ω]
        rw [hall, hμ.2]
      simp [hlaw, entTerm]
    · intro b _ hne
      exact absurd (Subsingleton.elim b (B ω₀)) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpair : rvEnt μ (fun ω => (A ω, B ω)) = rvEnt μ A := by
    have heq : (fun ω => (A ω, B ω)) = (fun ω => (A ω, (fun _ => B ω₀) (A ω))) := by
      funext ω; simp [hBconst ω]
    rw [heq]
    exact rvEnt_pair_self_comp μ A (fun _ => B ω₀)
  linarith

lemma mutInfo_eq_add_sub {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (C : Ω → γ) :
    mutInfo μ A C = rvEnt μ A + rvEnt μ C - rvEnt μ (fun ω => (A ω, C ω)) := by
  unfold mutInfo
  have h := rvEnt_pair hμ A C
  linarith

lemma mutInfo_comm {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (C : Ω → γ) :
    mutInfo μ A C = mutInfo μ C A := by
  rw [mutInfo_eq_add_sub hμ A C, mutInfo_eq_add_sub hμ C A, rvEnt_pair_comm]
  ring

lemma mutInfo_nonneg {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (C : Ω → γ) :
    0 ≤ mutInfo μ A C := by
  rw [mutInfo_eq_add_sub hμ A C]
  let pAC := law μ (fun ω => (A ω, C ω))
  let pA := law μ A
  let pC := law μ C
  have hneg : -(rvEnt μ A + rvEnt μ C - rvEnt μ (fun ω => (A ω, C ω))) =
      ∑ ac : α × γ, (if pAC ac = 0 then 0 else pAC ac * Real.log (pA ac.1 * pC ac.2 / pAC ac)) := by
    have hA : rvEnt μ A = ∑ ac : α × γ, -(pAC ac * Real.log (pA ac.1)) := by
      rw [rvEnt, ent, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [entTerm, Finset.sum_neg_distrib]
      dsimp only
      rw [← Finset.sum_mul]
      congr 2
      exact (sum_law_pair_snd μ A C a).symm
    have hC : rvEnt μ C = ∑ ac : α × γ, -(pAC ac * Real.log (pC ac.2)) := by
      rw [rvEnt, ent, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro c _
      rw [entTerm, Finset.sum_neg_distrib]
      dsimp only
      rw [← Finset.sum_mul]
      congr 2
      exact (sum_law_pair_fst μ A C c).symm
    have hAC : rvEnt μ (fun ω => (A ω, C ω)) = ∑ ac : α × γ, -(pAC ac * Real.log (pAC ac)) := rfl
    rw [hA, hC, hAC, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ac _
    by_cases h0 : pAC ac = 0
    · simp [h0]
    · simp only [h0, ite_false]
      have hpos : 0 < pAC ac := lt_of_le_of_ne (law_nonneg hμ.1 _ ac) (Ne.symm h0)
      have hpA_pos : 0 < pA ac.1 := lt_of_lt_of_le hpos (law_pair_le_fst hμ.1 A C ac.1 ac.2)
      have hpC_pos : 0 < pC ac.2 := lt_of_lt_of_le hpos (law_pair_le_snd hμ.1 A C ac.1 ac.2)
      rw [Real.log_div (ne_of_gt (mul_pos hpA_pos hpC_pos)) h0,
          Real.log_mul (ne_of_gt hpA_pos) (ne_of_gt hpC_pos)]
      ring
  have hle : ∑ ac : α × γ,
      (if pAC ac = 0 then 0 else pAC ac * Real.log (pA ac.1 * pC ac.2 / pAC ac)) ≤
      ∑ ac : α × γ, (pA ac.1 * pC ac.2 - pAC ac) := by
    apply Finset.sum_le_sum
    intro ac _
    by_cases h0 : pAC ac = 0
    · simp only [h0, ite_true, sub_zero]
      exact mul_nonneg (law_nonneg hμ.1 A ac.1) (law_nonneg hμ.1 C ac.2)
    · simp only [h0, ite_false]
      have hpos : 0 < pAC ac := lt_of_le_of_ne (law_nonneg hμ.1 _ ac) (Ne.symm h0)
      have hpA_pos : 0 < pA ac.1 := lt_of_lt_of_le hpos (law_pair_le_fst hμ.1 A C ac.1 ac.2)
      have hpC_pos : 0 < pC ac.2 := lt_of_lt_of_le hpos (law_pair_le_snd hμ.1 A C ac.1 ac.2)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hpA_pos hpC_pos) hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have heq : pAC ac * (pA ac.1 * pC ac.2 / pAC ac - 1) = pA ac.1 * pC ac.2 - pAC ac := by
        field_simp [h0]
      linarith
  have hsum : ∑ ac : α × γ, (pA ac.1 * pC ac.2 - pAC ac) = 0 := by
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type]
    have h1 : ∑ a : α, ∑ c : γ, pA a * pC c = 1 := by
      have hC1 : ∑ c : γ, pC c = 1 := (isProbDist_law hμ C).2
      have hA1 : ∑ a : α, pA a = 1 := (isProbDist_law hμ A).2
      calc
        ∑ a : α, ∑ c : γ, pA a * pC c = ∑ a : α, pA a * ∑ c : γ, pC c := by
          apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_sum]
        _ = ∑ a : α, pA a := by rw [hC1]; simp
        _ = 1 := hA1
    have h2 : ∑ ac : α × γ, pAC ac = 1 := (isProbDist_law hμ (fun ω => (A ω, C ω))).2
    linarith
  linarith

lemma condEnt_condDist {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (C : Ω → γ) (B : Ω → β) :
    condEnt μ A (fun ω => (B ω, C ω)) =
      ∑ b : β, law μ B b * condEnt (condDist μ B b) A C := by
  unfold condEnt
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : law μ B b = 0
  · rw [hb, zero_mul]
    apply Finset.sum_eq_zero
    intro c _
    have hbc : law μ (fun ω => (B ω, C ω)) (b, c) = 0 :=
      le_antisymm (le_trans (law_pair_le_fst hμ.1 B C b c) (le_of_eq hb)) (law_nonneg hμ.1 _ _)
    simp [hbc]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    have hlc : law (condDist μ B b) C c = law μ (fun ω => (B ω, C ω)) (b, c) / law μ B b := by
      rw [law_condDist]
      unfold condProb
      simp only [hb, ite_false]
      congr 1
      unfold law
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ω; simp [and_comm]
    rw [hlc]
    by_cases hbc : law μ (fun ω => (B ω, C ω)) (b, c) = 0
    · simp [hbc]
    · have hmul : law μ B b * (law μ (fun ω => (B ω, C ω)) (b, c) / law μ B b) =
          law μ (fun ω => (B ω, C ω)) (b, c) := mul_div_cancel₀ _ hb
      rw [← mul_assoc, hmul]
      congr 1
      unfold condEntAt ent
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      have hlc_ne : law (condDist μ B b) C c ≠ 0 := by
        rw [hlc]
        exact div_ne_zero hbc hb
      unfold condProb
      simp only [hbc, hlc_ne, ite_false]
      rw [hlc, law_condDist]
      unfold condProb
      simp only [hb, ite_false]
      have hnum : law μ (fun ω => ((A ω, C ω), B ω)) ((a, c), b) =
          law μ (fun ω => (A ω, (B ω, C ω))) (a, (b, c)) := by
        unfold law
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext ω
        simp [and_comm, and_left_comm]
      rw [hnum]
      field_simp [hb, hbc]

lemma condMutInfo_eq_sum {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (C : Ω → γ) (B : Ω → β) :
    condMutInfo μ A C B = ∑ b : β, law μ B b * mutInfo (condDist μ B b) A C := by
  unfold condMutInfo mutInfo
  rw [condEnt_condDist hμ A C B]
  unfold condEnt
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_sub]
  congr 1
  unfold condEntAt rvEnt
  have heq : law (condDist μ B b) A = condProb μ A B b := by
    funext a; exact law_condDist μ A B b a
  rw [heq]

lemma condMutInfo_nonneg {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (C : Ω → γ) (B : Ω → β) :
    0 ≤ condMutInfo μ A C B := by
  classical
  rw [condMutInfo_eq_sum hμ A C B]
  apply Finset.sum_nonneg
  intro b _
  by_cases hb : law μ B b = 0
  · simp [hb]
  · have hb_pos : 0 < law μ B b := lt_of_le_of_ne (law_nonneg hμ.1 B b) (Ne.symm hb)
    exact mul_nonneg (le_of_lt hb_pos) (mutInfo_nonneg (isProbDist_condDist hμ B hb_pos) A C)

def Indep {Ω α γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq γ]
    (μ : Ω → ℝ) (A : Ω → α) (C : Ω → γ) : Prop :=
  ∀ a c, law μ (fun ω => (A ω, C ω)) (a, c) = law μ A a * law μ C c

def CondIndep {Ω α β γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : Ω → ℝ) (A : Ω → α) (C : Ω → γ) (B : Ω → β) : Prop :=
  ∀ b, 0 < law μ B b → ∀ a c,
    condProb μ (fun ω => (A ω, C ω)) B b (a, c) = condProb μ A B b a * condProb μ C B b c

lemma mutInfo_eq_zero_of_indep {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {A : Ω → α} {C : Ω → γ} (hind : Indep μ A C) :
    mutInfo μ A C = 0 := by
  rw [mutInfo_eq_add_sub hμ A C]
  have hpair : rvEnt μ (fun ω => (A ω, C ω)) = rvEnt μ A + rvEnt μ C := by
    unfold rvEnt ent
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ a : α, ∀ c : γ,
        entTerm (law μ (fun ω => (A ω, C ω)) (a, c)) =
          law μ C c * entTerm (law μ A a) + law μ A a * entTerm (law μ C c) := by
      intro a c
      rw [hind a c]
      by_cases ha : law μ A a = 0
      · simp [ha, entTerm]
      · by_cases hc : law μ C c = 0
        · simp [hc, entTerm]
        · unfold entTerm
          rw [Real.log_mul ha hc]
          ring
    have hsum1 : ∑ a : α, ∑ c : γ, law μ C c * entTerm (law μ A a) = rvEnt μ A := by
      have hC1 : ∑ c : γ, law μ C c = 1 := (isProbDist_law hμ C).2
      calc
        ∑ a : α, ∑ c : γ, law μ C c * entTerm (law μ A a)
            = ∑ a : α, (∑ c : γ, law μ C c) * entTerm (law μ A a) := by
              apply Finset.sum_congr rfl; intro a _; rw [← Finset.sum_mul]
        _ = ∑ a : α, entTerm (law μ A a) := by rw [hC1]; simp
        _ = rvEnt μ A := rfl
    have hsum2 : ∑ a : α, ∑ c : γ, law μ A a * entTerm (law μ C c) = rvEnt μ C := by
      have hA1 : ∑ a : α, law μ A a = 1 := (isProbDist_law hμ A).2
      calc
        ∑ a : α, ∑ c : γ, law μ A a * entTerm (law μ C c)
            = ∑ a : α, law μ A a * ∑ c : γ, entTerm (law μ C c) := by
              apply Finset.sum_congr rfl; intro a _; rw [← Finset.mul_sum]
        _ = (∑ a : α, law μ A a) * rvEnt μ C := by rw [← Finset.sum_mul]; rfl
        _ = rvEnt μ C := by rw [hA1, one_mul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hsum1, hsum2]
    rfl
  linarith

lemma condMutInfo_eq_zero_of_condIndep {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) {A : Ω → α} {C : Ω → γ} {B : Ω → β}
    (hind : CondIndep μ A C B) :
    condMutInfo μ A C B = 0 := by
  classical
  rw [condMutInfo_eq_sum hμ A C B]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : law μ B b = 0
  · simp [hb]
  · have hb_pos : 0 < law μ B b := lt_of_le_of_ne (law_nonneg hμ.1 B b) (Ne.symm hb)
    have hind_b : Indep (condDist μ B b) A C := by
      intro a c
      rw [law_condDist, law_condDist, law_condDist]
      exact hind b hb_pos a c
    rw [mutInfo_eq_zero_of_indep (isProbDist_condDist hμ B hb_pos) hind_b, mul_zero]

lemma mutInfo_data_processing_left {Ω α α' γ : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [Fintype γ] [DecidableEq α] [DecidableEq α'] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (C : Ω → γ) (f : α → α') :
    mutInfo μ (f ∘ A) C ≤ mutInfo μ A C := by
  have h1 : rvEnt μ A = rvEnt μ (f ∘ A) + condEnt μ A (f ∘ A) := by
    have h := rvEnt_pair hμ A (f ∘ A)
    have hself := rvEnt_pair_self_comp μ A f
    simpa [Function.comp] using hself.symm.trans h
  have h2 : condEnt μ A C = condEnt μ (f ∘ A) C + condEnt μ A (fun ω => ((f ∘ A) ω, C ω)) := by
    have hA_C := rvEnt_pair hμ A C
    have hfA_C := rvEnt_pair hμ (f ∘ A) C
    have hA_fAC := rvEnt_pair hμ A (fun ω => ((f ∘ A) ω, C ω))
    have heq1 : rvEnt μ (fun ω => (A ω, ((f ∘ A) ω, C ω))) = rvEnt μ (fun ω => (A ω, C ω)) := by
      let e : (α × α' × γ) ≃ ((α × γ) × α') :=
        { toFun := fun ⟨a, a', c⟩ => ((a, c), a')
          invFun := fun ⟨⟨a, c⟩, a'⟩ => (a, a', c)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have hcomp : rvEnt μ (fun ω => ((A ω, C ω), f (A ω))) =
          rvEnt μ (fun ω => (A ω, ((f ∘ A) ω, C ω))) := by
        simpa [e, Function.comp] using rvEnt_comp_equiv μ (fun ω => (A ω, ((f ∘ A) ω, C ω))) e
      have hself : rvEnt μ (fun ω => ((A ω, C ω), f (A ω))) = rvEnt μ (fun ω => (A ω, C ω)) := by
        simpa using rvEnt_pair_self_comp μ (fun ω => (A ω, C ω)) (fun p => f p.1)
      exact hcomp.symm.trans hself
    linarith
  have hdiff : mutInfo μ A C - mutInfo μ (f ∘ A) C = condMutInfo μ A C (f ∘ A) := by
    unfold mutInfo condMutInfo
    linarith
  have hnonneg : 0 ≤ condMutInfo μ A C (f ∘ A) := condMutInfo_nonneg hμ A C (f ∘ A)
  linarith

lemma mutInfo_data_processing {Ω α α' γ γ' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [Fintype γ] [Fintype γ'] [DecidableEq α] [DecidableEq α'] [DecidableEq γ] [DecidableEq γ']
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (C : Ω → γ) (f : α → α') (g : γ → γ') :
    mutInfo μ (f ∘ A) (g ∘ C) ≤ mutInfo μ A C := by
  calc
    mutInfo μ (f ∘ A) (g ∘ C) = mutInfo μ (g ∘ C) (f ∘ A) := mutInfo_comm hμ _ _
    _ ≤ mutInfo μ C (f ∘ A) := mutInfo_data_processing_left hμ C (f ∘ A) g
    _ = mutInfo μ (f ∘ A) C := mutInfo_comm hμ _ _
    _ ≤ mutInfo μ A C := mutInfo_data_processing_left hμ A C f

lemma rvEnt_bool {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) (Z : Ω → Bool) :
    rvEnt μ Z = binEnt (law μ Z true) := by
  unfold rvEnt ent binEnt entTerm
  rw [Fintype.sum_bool]
  have hsum : law μ Z true + law μ Z false = 1 := by
    simpa [Fintype.sum_bool] using (isProbDist_law hμ Z).2
  have hf : law μ Z false = 1 - law μ Z true := by linarith
  rw [hf]
  ring

lemma mutInfo_bool_ge_binEnt_sub {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    (Z B' : Ω → Bool) :
    binEnt (law μ Z true) - binEnt (∑ ω ∈ Finset.univ.filter (fun ω => Z ω ≠ B' ω), μ ω) ≤
      mutInfo μ Z B' := by
  classical
  let E : Ω → Bool := fun ω => decide (Z ω ≠ B' ω)
  have hElaw : law μ E true = ∑ ω ∈ Finset.univ.filter (fun ω => Z ω ≠ B' ω), μ ω := by
    unfold law E
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω; simp
  have hcond_eq : condEnt μ Z B' = condEnt μ E B' := by
    unfold condEnt
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : law μ B' b = 0
    · simp [hb]
    · congr 1
      unfold condEntAt ent
      cases b
      · -- b = false: on B' ω = false, Z ω = E ω
        apply Finset.sum_congr rfl
        intro z _
        congr 1
        unfold condProb
        simp only [hb, ite_false]
        congr 1
        unfold law
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, E]
        cases hB : B' ω <;> cases hZ : Z ω <;> cases z <;> simp
      · rw [Fintype.sum_bool, Fintype.sum_bool, add_comm]
        have htr : ∀ z : Bool, condProb μ Z B' true z = condProb μ E B' true (!z) := by
          intro z
          unfold condProb
          simp only [hb, ite_false]
          congr 1; unfold law
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, E]
          cases hB : B' ω <;> cases hZ : Z ω <;> cases z <;> simp
        rw [htr true, htr false]; rfl
  have hEB : 0 ≤ mutInfo μ E B' := mutInfo_nonneg hμ E B'
  unfold mutInfo at hEB ⊢
  rw [rvEnt_bool hμ Z, hcond_eq]
  rw [rvEnt_bool hμ E, hElaw] at hEB
  linarith

end

section

-- Section 3: Lemma 3 (Exact Multiclass Conservation & Single-Round Tradeoff)

noncomputable def argMaxFin {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) : Fin k :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin k)) p
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩))

lemma argMaxFin_ge {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (y : Fin k) :
    p y ≤ p (argMaxFin hk p) :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset (Fin k)) p
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩))).2 y (Finset.mem_univ y)

noncomputable def singleRoundPred {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ) (y : Fin k) : ℝ :=
  if (1 / 2 : ℝ) ≤ p (argMaxFin hk p) then
    if y = argMaxFin hk p then 1 else 0
  else
    p y

lemma isProbDist_singleRoundPred {k : ℕ} (hk : 0 < k) {p : Fin k → ℝ} (hp : IsProbDist p) :
    IsProbDist (singleRoundPred hk p) := by
  unfold singleRoundPred
  split_ifs with h
  · constructor
    · intro y
      dsimp only
      split_ifs <;> norm_num
    · simp
  · exact hp

lemma multiclass_mismatch_conservation {Ω : Type*} [Fintype Ω] {k : ℕ}
    (μ : Ω → ℝ) (X Y : Ω → Fin k) :
    ∑ y : Fin k,
        (∑ ω ∈ Finset.univ.filter (fun ω => decide (X ω = y) ≠ decide (Y ω = y)), μ ω) =
      2 * (∑ ω ∈ Finset.univ.filter (fun ω => X ω ≠ Y ω), μ ω) := by
  have hrew : ∀ y : Fin k,
      ∑ ω ∈ Finset.univ.filter (fun ω => decide (X ω = y) ≠ decide (Y ω = y)), μ ω =
        ∑ ω : Ω, (if decide (X ω = y) ≠ decide (Y ω = y) then μ ω else 0) := by
    intro y
    rw [Finset.sum_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hxy : X ω = Y ω
  · simp [hxy]
  · simp only [hxy, ne_eq, not_false_eq_true, ite_true]
    have hfilt : ∑ y : Fin k, (if decide (X ω = y) ≠ decide (Y ω = y) then μ ω else 0) =
        ∑ y ∈ ({X ω, Y ω} : Finset (Fin k)), μ ω := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hx : X ω = y <;> by_cases hy : Y ω = y
      · exact absurd (hx.trans hy.symm) hxy
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy, Ne.symm hx, Ne.symm hy]
    rw [hfilt, Finset.sum_pair hxy]
    ring

lemma single_round_tradeoff {Ω : Type*} [Fintype Ω] {k : ℕ} (hk : 2 ≤ k)
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (X Y : Ω → Fin k) :
    let hk0 : 0 < k := by omega
    let p := law μ X
    let pTilde := singleRoundPred hk0 p
    let ε := ∑ ω ∈ Finset.univ.filter (fun ω => X ω ≠ Y ω), μ ω
    let M := ∑ y : Fin k, pTilde y * (∑ ω ∈ Finset.univ.filter (fun ω => Y ω ≠ y), μ ω)
    let J := ∑ y : Fin k, pTilde y *
      mutInfo μ (fun ω => decide (X ω = y)) (fun ω => decide (Y ω = y))
    M ≤ (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * J + 32 * ε := by
  intro hk0 p pTilde ε M J
  have hp : IsProbDist p := isProbDist_law hμ X
  have hpTilde : IsProbDist pTilde := isProbDist_singleRoundPred hk0 hp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hk_div_pos : 0 < (k : ℝ) / Real.log (k : ℝ) := div_pos hk_pos hlog_pos
  have hk_div_gt : (9 / 4 : ℝ) < (k : ℝ) / Real.log (k : ℝ) := (div_log_ge_exp hk).2
  have hε_nonneg : 0 ≤ ε := Finset.sum_nonneg (fun ω _ => hμ.1 ω)
  have hJ_nonneg : 0 ≤ J :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hpTilde.1 y) (mutInfo_nonneg hμ _ _))
  let yMax := argMaxFin hk0 p
  by_cases hcase : (1 / 2 : ℝ) ≤ p yMax
  · -- Case 1: p(yMax) ≥ 1/2
    have hpTilde_eq : ∀ y : Fin k, pTilde y = if y = yMax then 1 else 0 := by
      intro y
      simp only [pTilde, singleRoundPred, yMax, hcase, ite_true]
    have hM_eq : M = ∑ ω ∈ Finset.univ.filter (fun ω => Y ω ≠ yMax), μ ω := by
      simp only [M, hpTilde_eq]
      simp
    have hJ_eq : J = mutInfo μ (fun ω => decide (X ω = yMax)) (fun ω => decide (Y ω = yMax)) := by
      simp only [J, hpTilde_eq]
      simp
    let Z : Ω → Bool := fun ω => decide (X ω = yMax)
    let B : Ω → Bool := fun ω => decide (Y ω = yMax)
    let q : ℝ := 1 - p yMax
    let δ : ℝ := ∑ ω ∈ Finset.univ.filter (fun ω => Z ω ≠ B ω), μ ω
    have hq_eq : q = ∑ ω ∈ Finset.univ.filter (fun ω => X ω ≠ yMax), μ ω := by
      have hsplit : ∑ ω ∈ Finset.univ.filter (fun ω => X ω = yMax), μ ω +
          ∑ ω ∈ Finset.univ.filter (fun ω => X ω ≠ yMax), μ ω = 1 := by
        simpa [Finset.sum_filter_add_sum_filter_not] using hμ.2
      have hp_def : p yMax = ∑ ω ∈ Finset.univ.filter (fun ω => X ω = yMax), μ ω := rfl
      linarith
    have hq_nonneg : 0 ≤ q := by linarith [hp.le_one yMax]
    have hq_le : q ≤ 1 / 2 := by linarith
    have hM_le : M ≤ q + ε := by
      rw [hM_eq, hq_eq]
      simp only [ε, Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ω _
      have hω := hμ.1 ω
      by_cases hY : Y ω = yMax
      · simp only [hY, ne_eq, not_true_eq_false, ite_false]
        split_ifs <;> linarith
      · by_cases hX : X ω = yMax
        · have hXY : yMax ≠ Y ω := Ne.symm hY
          simp only [hY, hX, hXY, ne_eq, not_false_eq_true, not_true_eq_false, ite_true, ite_false]
          linarith
        · simp only [hY, hX, ne_eq, not_false_eq_true, ite_true]
          split_ifs <;> linarith
    have hδ_nonneg : 0 ≤ δ := Finset.sum_nonneg (fun ω _ => hμ.1 ω)
    have hδ_le : δ ≤ ε := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z, B] at hω ⊢
        intro hXY
        rw [hXY] at hω
        exact hω rfl
      · intro ω _ _; exact hμ.1 ω
    by_cases hsub : q ≤ 8 * ε
    · -- Subcase 1a: q ≤ 8 * ε
      have h1 : M ≤ 32 * ε := by linarith
      have h2 : 0 ≤ (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * J := by positivity
      linarith
    · -- Subcase 1b: q > 8 * ε
      push_neg at hsub
      have hq_pos : 0 < q := by linarith
      have hδ_lt : δ < q / 8 := by linarith
      have hlawZ : law μ Z true = 1 - q := by
        have hlaw_eq : law μ Z true = p yMax := by
          unfold p law Z
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext ω; simp
        rw [hlaw_eq]
        simp [q]
      have hJ_ge1 : binEnt (1 - q) - binEnt δ ≤ J := by
        rw [hJ_eq, ← hlawZ]
        exact mutInfo_bool_ge_binEnt_sub hμ Z B
      have hbin_sym : binEnt (1 - q) = binEnt q := binEnt_symm q
      have hbin_mono : binEnt δ ≤ binEnt (q / 8) :=
        binEnt_mono hδ_nonneg (le_of_lt hδ_lt) (by linarith)
      have hbin_diff : (1 / 2 : ℝ) * q ≤ binEnt q - binEnt (q / 8) :=
        (binEnt_diff_ge hq_pos hq_le).2
      have hJ_ge : (1 / 2 : ℝ) * q ≤ J := by linarith
      have hM_lt : M ≤ (9 / 8 : ℝ) * q := by linarith
      have hM_J : M ≤ (9 / 4 : ℝ) * J := by linarith
      have hcoeff : (9 / 4 : ℝ) ≤ (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) := by nlinarith
      have hmul : (9 / 4 : ℝ) * J ≤ (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * J :=
        mul_le_mul_of_nonneg_right hcoeff hJ_nonneg
      linarith
  · -- Case 2: p(yMax) < 1/2
    push_neg at hcase
    have hpTilde_eq : pTilde = p := by
      funext y
      simp only [pTilde, singleRoundPred, yMax, not_le.mpr hcase, ite_false]
    have hM_le_one : M ≤ 1 := by
      calc
        M = ∑ y : Fin k, pTilde y * (∑ ω ∈ Finset.univ.filter (fun ω => Y ω ≠ y), μ ω) := rfl
        _ ≤ ∑ y : Fin k, pTilde y * 1 := by
          apply Finset.sum_le_sum
          intro y _
          apply mul_le_mul_of_nonneg_left _ (hpTilde.1 y)
          calc
            ∑ ω ∈ Finset.univ.filter (fun ω => Y ω ≠ y), μ ω
                ≤ ∑ ω : Ω, μ ω :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun ω _ _ => hμ.1 ω)
            _ = 1 := hμ.2
        _ = 1 := by simp [hpTilde.2]
    by_cases hsub : (1 / 32 : ℝ) ≤ ε
    · -- Subcase 2a: ε ≥ 1/32
      have hpos : 0 ≤ (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * J := by positivity
      linarith
    · -- Subcase 2b: ε < 1/32
      push_neg at hsub
      let δ : Fin k → ℝ := fun y =>
        ∑ ω ∈ Finset.univ.filter (fun ω => decide (X ω = y) ≠ decide (Y ω = y)), μ ω
      have hδ_nonneg : ∀ y, 0 ≤ δ y := fun y => Finset.sum_nonneg (fun ω _ => hμ.1 ω)
      have hcons : ∑ y : Fin k, δ y = 2 * ε := multiclass_mismatch_conservation μ X Y
      let G : Finset (Fin k) := Finset.univ.filter (fun y => δ y ≤ p y / 8)
      let G' : Finset (Fin k) := G.filter (fun y => 1 / (4 * (k : ℝ)) ≤ p y)
      have hnotG : ∑ y ∈ Finset.univ \ G, p y < 1 / 2 := by
        have hle1 : ∑ y ∈ Finset.univ \ G, p y ≤ 8 * ∑ y ∈ Finset.univ \ G, δ y := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro y hy
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, G] at hy
          linarith
        have hle2 : ∑ y ∈ Finset.univ \ G, δ y ≤ ∑ y : Fin k, δ y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hδ_nonneg y)
        linarith
      have hG_gt : 1 / 2 < ∑ y ∈ G, p y := by
        have hsplit := Finset.sum_sdiff (f := p) (Finset.subset_univ G)
        have huniv : ∑ y ∈ Finset.univ, p y = 1 := hp.2
        linarith
      have hG_diff : ∑ y ∈ G \ G', p y ≤ 1 / 4 := by
        have hle1 : ∑ y ∈ G \ G', p y ≤ ∑ _y ∈ G \ G', (1 / (4 * (k : ℝ))) := by
          apply Finset.sum_le_sum
          intro y hy
          simp only [Finset.mem_sdiff, Finset.mem_filter, G'] at hy
          have hnot : ¬ (1 / (4 * (k : ℝ)) ≤ p y) := fun h => hy.2 ⟨hy.1, h⟩
          linarith
        rw [Finset.sum_const, nsmul_eq_mul] at hle1
        have hcard : ((G \ G').card : ℝ) ≤ (k : ℝ) := by
          have hnat : (G \ G').card ≤ Fintype.card (Fin k) := Finset.card_le_univ _
          simpa using (Nat.cast_le (α := ℝ)).mpr hnat
        have hle2 : ((G \ G').card : ℝ) * (1 / (4 * (k : ℝ))) ≤ (k : ℝ) * (1 / (4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        have hEq : (k : ℝ) * (1 / (4 * (k : ℝ))) = 1 / 4 := by
          field_simp [ne_of_gt hk_pos]
        linarith
      have hG'_gt : 1 / 4 < ∑ y ∈ G', p y := by
        have hsubG : G' ⊆ G := Finset.filter_subset _ G
        have hsplit := Finset.sum_sdiff (f := p) hsubG
        linarith
      have hterm_ge : ∀ y ∈ G',
          (7 * Real.log (k : ℝ)) / (32 * (k : ℝ)) ≤
            mutInfo μ (fun ω => decide (X ω = y)) (fun ω => decide (Y ω = y)) := by
        intro y hy
        have hyG : y ∈ G := (Finset.mem_filter.mp hy).1
        have hpy_lo : 1 / (4 * (k : ℝ)) ≤ p y := (Finset.mem_filter.mp hy).2
        have hδy_le : δ y ≤ p y / 8 := (Finset.mem_filter.mp hyG).2
        have hpy_hi : p y ≤ 1 / 2 := le_of_lt (lt_of_le_of_lt (argMaxFin_ge hk0 p y) hcase)
        have hpy_pos : 0 < p y := lt_of_lt_of_le (by positivity) hpy_lo
        have hlaw_eq : law μ (fun ω => decide (X ω = y)) true = p y := by
          unfold p law
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext ω; simp
        have hmi1 : binEnt (p y) - binEnt (δ y) ≤
            mutInfo μ (fun ω => decide (X ω = y)) (fun ω => decide (Y ω = y)) := by
          rw [← hlaw_eq]
          exact mutInfo_bool_ge_binEnt_sub hμ _ _
        have hbin_mono : binEnt (δ y) ≤ binEnt (p y / 8) :=
          binEnt_mono (hδ_nonneg y) hδy_le (by linarith)
        have hbin_diff : (7 / 8 : ℝ) * p y * Real.log (1 / p y) ≤
            binEnt (p y) - binEnt (p y / 8) :=
          (binEnt_diff_ge hpy_pos hpy_hi).1
        have hml : Real.log (k : ℝ) / (4 * (k : ℝ)) ≤ p y * Real.log (1 / p y) :=
          le_of_lt (mul_log_inv_ge hk hpy_lo hpy_hi).2
        have hcalc : (7 * Real.log (k : ℝ)) / (32 * (k : ℝ)) =
            (7 / 8 : ℝ) * (Real.log (k : ℝ) / (4 * (k : ℝ))) := by ring
        rw [hcalc]
        nlinarith
      have hJ_ge_G' : ∑ y ∈ G', p y * ((7 * Real.log (k : ℝ)) / (32 * (k : ℝ))) ≤ J := by
        calc
          ∑ y ∈ G', p y * ((7 * Real.log (k : ℝ)) / (32 * (k : ℝ)))
              ≤ ∑ y ∈ G', p y * mutInfo μ (fun ω => decide (X ω = y)) (fun ω => decide (Y ω = y)) := by
                apply Finset.sum_le_sum
                intro y hy
                exact mul_le_mul_of_nonneg_left (hterm_ge y hy) (hp.1 y)
          _ ≤ ∑ y : Fin k, p y * mutInfo μ (fun ω => decide (X ω = y)) (fun ω => decide (Y ω = y)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun y _ _ => mul_nonneg (hp.1 y) (mutInfo_nonneg hμ _ _))
          _ = J := by simp [J, hpTilde_eq]
      rw [← Finset.sum_mul] at hJ_ge_G'
      have hconst_pos : 0 < (7 * Real.log (k : ℝ)) / (32 * (k : ℝ)) := by positivity
      have hJ_gt : (7 * Real.log (k : ℝ)) / (128 * (k : ℝ)) < J := by
        have hmul : (1 / 4 : ℝ) * ((7 * Real.log (k : ℝ)) / (32 * (k : ℝ))) <
            (∑ y ∈ G', p y) * ((7 * Real.log (k : ℝ)) / (32 * (k : ℝ))) :=
          mul_lt_mul_of_pos_right hG'_gt hconst_pos
        have hEq : (1 / 4 : ℝ) * ((7 * Real.log (k : ℝ)) / (32 * (k : ℝ))) =
            (7 * Real.log (k : ℝ)) / (128 * (k : ℝ)) := by ring
        linarith
      have hprod_gt : (1 : ℝ) < (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * J := by
        have hscale_pos : 0 < (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) := by positivity
        have hmul := mul_lt_mul_of_pos_left hJ_gt hscale_pos
        have hEq : (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) *
            ((7 * Real.log (k : ℝ)) / (128 * (k : ℝ))) = 1 := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hlog_pos]
        linarith
      linarith

end

section
open MeasureTheory

-- Section 4: Exact Game Model, Behavioral & General Randomized Learners

abbrev ExpertVec (n k : ℕ) := Fin n → Fin k
abbrev RoundData (n k : ℕ) := ExpertVec n k × Fin k
abbrev Seq (n k T : ℕ) := Fin T → RoundData n k

def expertMistakes {n k T : ℕ} (s : Seq n k T) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => (s t).1 i ≠ (s t).2)).card

def IsValidSeq (n k r : ℕ) {T : ℕ} (s : Seq n k T) : Prop :=
  ∃ i : Fin n, expertMistakes s i ≤ r

instance instDecidableIsValidSeq (n k r T : ℕ) (s : Seq n k T) :
    Decidable (IsValidSeq n k r s) := by
  unfold IsValidSeq
  infer_instance

abbrev ValidSeq (n k r T : ℕ) := { s : Seq n k T // IsValidSeq n k r s }

def constValidSeq {n k r T : ℕ} (hn : 0 < n) (hk : 0 < k) : ValidSeq n k r T :=
  ⟨fun _ => (fun _ => ⟨0, hk⟩, ⟨0, hk⟩), ⟨⟨0, hn⟩, by simp [expertMistakes]⟩⟩

abbrev PastHist (n k t : ℕ) := Fin t → (ExpertVec n k × Fin k × Bool)
abbrev Hist (n k t : ℕ) := PastHist n k t × ExpertVec n k
abbrev AllHist (n k : ℕ) := Σ t : ℕ, Hist n k t

def obsPastPrefix {n k T : ℕ} (s : Seq n k T) {t : ℕ} (ht : t ≤ T) (ypre : Fin t → Fin k) :
    PastHist n k t :=
  fun j =>
    let jT : Fin T := ⟨j.1, lt_of_lt_of_le j.2 ht⟩
    ((s jT).1, ypre j, decide (ypre j = (s jT).2))

def obsHistPrefix {n k T : ℕ} (s : Seq n k T) {t : ℕ} (ht : t ≤ T) (ypre : Fin t → Fin k)
    (j : Fin t) : Hist n k j.1 :=
  (obsPastPrefix s (le_of_lt (lt_of_lt_of_le j.2 ht)) (fun i => ypre ⟨i.1, lt_trans i.2 j.2⟩),
    (s ⟨j.1, lt_of_lt_of_le j.2 ht⟩).1)

def obsPast {n k T : ℕ} (s : Seq n k T) (yhat : Fin T → Fin k) {t : ℕ} (ht : t ≤ T) :
    PastHist n k t :=
  obsPastPrefix s ht (fun j => yhat ⟨j.1, lt_of_lt_of_le j.2 ht⟩)

def obsHist {n k T : ℕ} (s : Seq n k T) (yhat : Fin T → Fin k) (t : Fin T) : Hist n k t.1 :=
  (obsPast s yhat (le_of_lt t.2), (s t).1)

def extendPrefix {k t : ℕ} (ypre : Fin t → Fin k) (y : Fin k) : Fin (t + 1) → Fin k :=
  fun j => if hj : j.1 < t then ypre ⟨j.1, hj⟩ else y

lemma extendPrefix_lt {k t : ℕ} (ypre : Fin t → Fin k) (y : Fin k) (j : Fin t) :
    extendPrefix ypre y ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = ypre j := by
  simp [extendPrefix, j.2]

lemma extendPrefix_last {k t : ℕ} (ypre : Fin t → Fin k) (y : Fin k) :
    extendPrefix ypre y ⟨t, Nat.lt_succ_self t⟩ = y := by
  simp [extendPrefix]

lemma extendPrefix_restrict {k T t : ℕ} (ht : t + 1 ≤ T) (yhat : Fin T → Fin k) :
    (fun j : Fin (t + 1) => yhat ⟨j.1, lt_of_lt_of_le j.2 ht⟩) =
      extendPrefix (fun j : Fin t => yhat ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le ht)⟩)
        (yhat ⟨t, ht⟩) := by
  funext j
  simp only [extendPrefix]
  split_ifs with hj
  · rfl
  · congr 1
    ext
    have := j.2
    dsimp only
    omega

lemma obsPastPrefix_congr {n k T : ℕ} (s : Seq n k T) {t : ℕ} (ht : t ≤ T)
    {y1 y2 : Fin t → Fin k} (h : y1 = y2) :
    obsPastPrefix s ht y1 = obsPastPrefix s ht y2 := by
  subst h; rfl

-- Deterministic learners and trajectories

abbrev DetLearner (n k : ℕ) := (t : ℕ) → Hist n k t → Fin k

def detTrajPrefix {n k T : ℕ} (A : DetLearner n k) (s : Seq n k T) :
    (t : ℕ) → t ≤ T → (Fin t → Fin k)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
      let prev := detTrajPrefix A s t (Nat.le_of_succ_le ht)
      let y := A t (obsPastPrefix s (Nat.le_of_succ_le ht) prev, (s ⟨t, ht⟩).1)
      extendPrefix prev y

def detTraj {n k T : ℕ} (A : DetLearner n k) (s : Seq n k T) : Fin T → Fin k :=
  detTrajPrefix A s T (le_refl T)

lemma detTrajPrefix_eq_iff {n k T : ℕ} (A : DetLearner n k) (s : Seq n k T) :
    ∀ (t : ℕ) (ht : t ≤ T) (yhat : Fin T → Fin k),
      detTrajPrefix A s t ht = (fun j : Fin t => yhat ⟨j.1, lt_of_lt_of_le j.2 ht⟩) ↔
        ∀ j : Fin t, A j.1 (obsHist s yhat ⟨j.1, lt_of_lt_of_le j.2 ht⟩) =
          yhat ⟨j.1, lt_of_lt_of_le j.2 ht⟩
  | 0, _, _ => by
      constructor
      · intro _ j; exact Fin.elim0 j
      · intro _; funext j; exact Fin.elim0 j
  | t + 1, ht, yhat => by
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      have ih := detTrajPrefix_eq_iff A s t ht' yhat
      constructor
      · intro heq j
        have hpre : detTrajPrefix A s t ht' =
            (fun i : Fin t => yhat ⟨i.1, lt_of_lt_of_le i.2 ht'⟩) := by
          funext i
          have := congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          simpa [detTrajPrefix, extendPrefix_lt] using this
        by_cases hj : j.1 < t
        · exact (ih.mp hpre) ⟨j.1, hj⟩
        · have hjt : j.1 = t := by omega
          have hlast := congrFun heq ⟨t, Nat.lt_succ_self t⟩
          simp only [detTrajPrefix, extendPrefix_last] at hlast
          rw [hpre] at hlast
          have hjeq : (⟨j.1, lt_of_lt_of_le j.2 ht⟩ : Fin T) = ⟨t, ht⟩ := by
            ext; exact hjt
          cases j with
          | mk jv hjp =>
            dsimp only at hjt
            subst hjt
            simpa [obsHist, obsPast] using hlast
      · intro hall
        have hpre : detTrajPrefix A s t ht' =
            (fun i : Fin t => yhat ⟨i.1, lt_of_lt_of_le i.2 ht'⟩) :=
          ih.mpr (fun i => hall ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        have hlast : A t (obsPastPrefix s ht' (fun i : Fin t => yhat ⟨i.1, lt_of_lt_of_le i.2 ht'⟩),
            (s ⟨t, ht⟩).1) = yhat ⟨t, ht⟩ := by
          simpa [obsHist, obsPast] using hall ⟨t, Nat.lt_succ_self t⟩
        rw [extendPrefix_restrict ht yhat]
        simp only [detTrajPrefix, hpre, hlast]

lemma detTraj_eq_iff {n k T : ℕ} (A : DetLearner n k) (s : Seq n k T) (yhat : Fin T → Fin k) :
    detTraj A s = yhat ↔ ∀ t : Fin T, A t.1 (obsHist s yhat t) = yhat t := by
  simpa [detTraj] using detTrajPrefix_eq_iff A s T (le_refl T) yhat

def trajMistakes {n k T : ℕ} (s : Seq n k T) (yhat : Fin T → Fin k) : ℕ :=
  (Finset.univ.filter (fun t : Fin T => yhat t ≠ (s t).2)).card

def detMistakes {n k T : ℕ} (A : DetLearner n k) (s : Seq n k T) : ℕ :=
  trajMistakes s (detTraj A s)

-- Behavioral randomized learners

structure BehavioralLearner (n k : ℕ) where
  prob : (t : ℕ) → Hist n k t → Fin k → ℝ
  isProb : ∀ t h, IsProbDist (prob t h)

noncomputable def prefixProb {n k T : ℕ} (A : BehavioralLearner n k) (s : Seq n k T)
    {t : ℕ} (ht : t ≤ T) (ypre : Fin t → Fin k) : ℝ :=
  ∏ j : Fin t, A.prob j.1 (obsHistPrefix s ht ypre j) (ypre j)

noncomputable def behavioralTrajProb {n k T : ℕ} (A : BehavioralLearner n k)
    (s : Seq n k T) (yhat : Fin T → Fin k) : ℝ :=
  ∏ t : Fin T, A.prob t.1 (obsHist s yhat t) (yhat t)

lemma prefixProb_full {n k T : ℕ} (A : BehavioralLearner n k) (s : Seq n k T)
    (yhat : Fin T → Fin k) :
    prefixProb A s (le_refl T) yhat = behavioralTrajProb A s yhat := rfl

lemma prefixProb_zero {n k T : ℕ} (A : BehavioralLearner n k) (s : Seq n k T)
    (ypre : Fin 0 → Fin k) :
    prefixProb A s (Nat.zero_le T) ypre = 1 := by
  simp [prefixProb]

lemma prefixProb_nonneg {n k T : ℕ} (A : BehavioralLearner n k) (s : Seq n k T)
    {t : ℕ} (ht : t ≤ T) (ypre : Fin t → Fin k) :
    0 ≤ prefixProb A s ht ypre :=
  Finset.prod_nonneg (fun _ _ => (A.isProb _ _).1 _)

lemma behavioralTrajProb_nonneg {n k T : ℕ} (A : BehavioralLearner n k) (s : Seq n k T)
    (yhat : Fin T → Fin k) :
    0 ≤ behavioralTrajProb A s yhat :=
  prefixProb_nonneg A s (le_refl T) yhat

lemma prefixProb_extend {n k T t : ℕ} (A : BehavioralLearner n k) (s : Seq n k T)
    (ht : t + 1 ≤ T) (ypre : Fin t → Fin k) (y : Fin k) :
    prefixProb A s ht (extendPrefix ypre y) =
      prefixProb A s (Nat.le_of_succ_le ht) ypre *
        A.prob t (obsPastPrefix s (Nat.le_of_succ_le ht) ypre, (s ⟨t, ht⟩).1) y := by
  unfold prefixProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have h1 : extendPrefix ypre y j.castSucc = ypre j := extendPrefix_lt ypre y j
    have h2 : obsHistPrefix s ht (extendPrefix ypre y) j.castSucc =
        obsHistPrefix s (Nat.le_of_succ_le ht) ypre j := by
      unfold obsHistPrefix
      congr 1
      apply obsPastPrefix_congr
      funext i
      exact extendPrefix_lt ypre y ⟨i.1, lt_trans i.2 j.2⟩
    rw [h1, h2]
    rfl
  · have h1 : extendPrefix ypre y (Fin.last t) = y := extendPrefix_last ypre y
    have h2 : obsHistPrefix s ht (extendPrefix ypre y) (Fin.last t) =
        (obsPastPrefix s (Nat.le_of_succ_le ht) ypre, (s ⟨t, ht⟩).1) := by
      unfold obsHistPrefix
      congr 1
      apply obsPastPrefix_congr
      funext i
      exact extendPrefix_lt ypre y i
    rw [h1, h2]
    rfl

-- Core backward summation lemma
lemma sum_behavioralTrajProb_prefix {n k T : ℕ} (A : BehavioralLearner n k) (s : Seq n k T) :
    ∀ (d : ℕ) (t : ℕ) (hd : t + d = T) (ypre : Fin t → Fin k),
      ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k =>
          (fun j : Fin t => yhat ⟨j.1, by omega⟩) = ypre),
          behavioralTrajProb A s yhat =
        prefixProb A s (by omega) ypre
  | 0, t, hd, ypre => by
      have hT : t = T := by omega
      subst hT
      have hsingle : Finset.univ.filter (fun yhat : Fin t → Fin k =>
          (fun j : Fin t => yhat ⟨j.1, by omega⟩) = ypre) = {ypre} := by
        ext yhat
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hsingle, Finset.sum_singleton]
      rfl
  | d + 1, t, hd, ypre => by
      have ht1 : t + 1 ≤ T := by omega
      have ht : t ≤ T := by omega
      have hpart :
          ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k =>
              (fun j : Fin t => yhat ⟨j.1, by omega⟩) = ypre),
              behavioralTrajProb A s yhat =
            ∑ y : Fin k,
              ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k =>
                (fun j : Fin (t + 1) => yhat ⟨j.1, by omega⟩) = extendPrefix ypre y),
                behavioralTrajProb A s yhat := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun yhat : Fin T → Fin k => yhat ⟨t, ht1⟩)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext yhat
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpre, hy⟩
          rw [extendPrefix_restrict ht1 yhat, hpre, hy]
        · intro hext
          refine ⟨?_, ?_⟩
          · funext j
            have := congrFun hext ⟨j.1, Nat.lt_succ_of_lt j.2⟩
            simpa [extendPrefix_lt] using this
          · have := congrFun hext ⟨t, Nat.lt_succ_self t⟩
            simpa [extendPrefix_last] using this
      rw [hpart]
      have hih : ∀ y : Fin k,
          ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k =>
              (fun j : Fin (t + 1) => yhat ⟨j.1, by omega⟩) = extendPrefix ypre y),
              behavioralTrajProb A s yhat =
            prefixProb A s ht1 (extendPrefix ypre y) := by
        intro y
        exact sum_behavioralTrajProb_prefix A s d (t + 1) (by omega) (extendPrefix ypre y)
      simp_rw [hih, prefixProb_extend A s ht1 ypre]
      rw [← Finset.mul_sum, (A.isProb t _).2, mul_one]

lemma isProbDist_behavioralTrajProb {n k T : ℕ} (A : BehavioralLearner n k) (s : Seq n k T) :
    IsProbDist (behavioralTrajProb A s) := by
  refine ⟨behavioralTrajProb_nonneg A s, ?_⟩
  have h := sum_behavioralTrajProb_prefix A s T 0 (by omega) Fin.elim0
  have hall : Finset.univ.filter (fun yhat : Fin T → Fin k =>
      (fun j : Fin 0 => yhat ⟨j.1, by omega⟩) = Fin.elim0) = Finset.univ := by
    ext yhat
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    funext j; exact Fin.elim0 j
  rw [hall, prefixProb_zero] at h
  exact h

noncomputable def behavioralErr {n k T : ℕ} (A : BehavioralLearner n k) (s : Seq n k T) : ℝ :=
  ∑ yhat : Fin T → Fin k, behavioralTrajProb A s yhat * (trajMistakes s yhat : ℝ)

-- General randomized learners on arbitrary probability spaces

structure RandLearner (n k : ℕ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  P : @Measure Ω mΩ
  isProb : @IsProbabilityMeasure Ω mΩ P
  strat : Ω → DetLearner n k
  measurable_mistakes : ∀ {T : ℕ} (s : Seq n k T),
    @Measurable Ω ℝ mΩ _ (fun ω => (detMistakes (strat ω) s : ℝ))

instance RandLearner.instMeasurableSpace {n k : ℕ} (L : RandLearner n k) :
    MeasurableSpace L.Ω := L.mΩ

instance RandLearner.instIsProbabilityMeasure {n k : ℕ} (L : RandLearner n k) :
    IsProbabilityMeasure L.P := L.isProb

noncomputable def RandLearner.expectedMistakes {n k : ℕ} (L : RandLearner n k)
    {T : ℕ} (s : Seq n k T) : ℝ :=
  ∫ ω, (detMistakes (L.strat ω) s : ℝ) ∂L.P

lemma RandLearner.integrable_mistakes {n k : ℕ} (L : RandLearner n k)
    {T : ℕ} (s : Seq n k T) :
    Integrable (fun ω => (detMistakes (L.strat ω) s : ℝ)) L.P := by
  refine Integrable.of_bound (L.measurable_mistakes s).aestronglyMeasurable (T : ℝ) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hle : detMistakes (L.strat ω) s ≤ T := by
    unfold detMistakes trajMistakes
    simpa using Finset.card_le_univ (Finset.univ.filter (fun t : Fin T => detTraj (L.strat ω) s t ≠ (s t).2))
  exact_mod_cast hle

lemma RandLearner.expectedMistakes_nonneg {n k : ℕ} (L : RandLearner n k)
    {T : ℕ} (s : Seq n k T) :
    0 ≤ L.expectedMistakes s :=
  integral_nonneg (fun _ => Nat.cast_nonneg _)

-- Concrete realization of any BehavioralLearner as a RandLearner via Measure.infinitePi

noncomputable def pmfOfIsProbDist {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) : PMF α :=
  ⟨fun a => ENNReal.ofReal (p a), by
    have hsum : ∑ a : α, ENNReal.ofReal (p a) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp.1 a), hp.2, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

def trajCylinder {n k T : ℕ} (s : Seq n k T) (yhat : Fin T → Fin k) :
    Set ((h : AllHist n k) → Fin k) :=
  {ω | detTraj (fun t h => ω ⟨t, h⟩) s = yhat}

lemma trajCylinder_eq_pi {n k T : ℕ} [DecidableEq (AllHist n k)] (s : Seq n k T)
    (yhat : Fin T → Fin k) :
    trajCylinder s yhat =
      Set.pi (↑(Finset.univ.image (fun t : Fin T => (⟨t.1, obsHist s yhat t⟩ : AllHist n k))))
        (fun h => if ht : h.1 < T then {yhat ⟨h.1, ht⟩} else Set.univ) := by
  ext ω'
  simp only [trajCylinder, Set.mem_setOf_eq, detTraj_eq_iff, Set.mem_pi, Finset.mem_coe,
    Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun hall h ⟨t, ht⟩ => by subst ht; simp only [t.2, dite_true, Set.mem_singleton_iff]; exact hall t,
    fun hpi t => by simpa [t.2] using hpi ⟨t.1, obsHist s yhat t⟩ ⟨t, rfl⟩⟩

lemma detMistakes_eq_sum_indicator {n k T : ℕ} (s : Seq n k T) :
    (fun ω : (h : AllHist n k) → Fin k => (detMistakes (fun t h => ω ⟨t, h⟩) s : ℝ)) =
      fun ω => ∑ yhat : Fin T → Fin k,
        Set.indicator (trajCylinder s yhat) (fun _ => (trajMistakes s yhat : ℝ)) ω := by
  funext ω
  rw [Finset.sum_eq_single (detTraj (fun t h => ω ⟨t, h⟩) s)]
  · simp [trajCylinder, detMistakes]
  · intro yhat _ hne; simp [trajCylinder, Set.indicator, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def BehavioralLearner.toRandLearner {n k : ℕ} (A : BehavioralLearner n k) :
    RandLearner n k := by
  classical
  let μ : (h : AllHist n k) → Measure (Fin k) :=
    fun h => (pmfOfIsProbDist (A.isProb h.1 h.2)).toMeasure
  haveI : ∀ h : AllHist n k, IsProbabilityMeasure (μ h) :=
    fun h => PMF.toMeasure.isProbabilityMeasure _
  refine
    { Ω := (h : AllHist n k) → Fin k, mΩ := inferInstance, P := Measure.infinitePi μ,
      isProb := inferInstance, strat := fun ω t h => ω ⟨t, h⟩, measurable_mistakes := ?_ }
  intro T s
  rw [detMistakes_eq_sum_indicator]
  refine Finset.measurable_sum Finset.univ (fun yhat _ => Measurable.indicator measurable_const ?_)
  rw [trajCylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSet.of_discrete)

lemma BehavioralLearner.toRandLearner_expectedMistakes {n k T : ℕ}
    (A : BehavioralLearner n k) (s : Seq n k T) :
    (A.toRandLearner).expectedMistakes s = behavioralErr A s := by
  classical
  let μ : (h : AllHist n k) → Measure (Fin k) :=
    fun h => (pmfOfIsProbDist (A.isProb h.1 h.2)).toMeasure
  haveI : ∀ h : AllHist n k, IsProbabilityMeasure (μ h) :=
    fun h => PMF.toMeasure.isProbabilityMeasure _
  let P : Measure ((h : AllHist n k) → Fin k) := Measure.infinitePi μ
  have hC_meas : ∀ yhat : Fin T → Fin k, MeasurableSet (trajCylinder s yhat) := by
    intro yhat; rw [trajCylinder_eq_pi]
    exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => MeasurableSet.of_discrete)
  have hC_prob : ∀ yhat : Fin T → Fin k,
      P (trajCylinder s yhat) = ENNReal.ofReal (behavioralTrajProb A s yhat) := by
    intro yhat
    rw [trajCylinder_eq_pi, Measure.infinitePi_pi μ (fun _ _ => MeasurableSet.of_discrete)]
    have hinj : Function.Injective (fun t : Fin T => (⟨t.1, obsHist s yhat t⟩ : AllHist n k)) :=
      fun _ _ heq => Fin.ext (congrArg Sigma.fst heq)
    rw [Finset.prod_image (fun _ _ _ _ h => hinj h), behavioralTrajProb,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (A.isProb _ _).1 _)]
    apply Finset.prod_congr rfl
    intro t _
    simp only [t.2, dite_true, μ]
    rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]; rfl
  change ∫ ω, (detMistakes (fun t h => ω ⟨t, h⟩) s : ℝ) ∂P = behavioralErr A s
  rw [detMistakes_eq_sum_indicator, integral_finset_sum]
  · unfold behavioralErr
    apply Finset.sum_congr rfl
    intro yhat _
    rw [integral_indicator_const _ (hC_meas yhat), smul_eq_mul, Measure.real,
        hC_prob yhat, ENNReal.toReal_ofReal (behavioralTrajProb_nonneg A s yhat)]
  · intro yhat _; exact (integrable_const (trajMistakes s yhat : ℝ)).indicator (hC_meas yhat)

-- Minimax mistake bound M(n, k, r) = inf_L sup_{s ∈ S} Err(L, s)

noncomputable def minimaxMistakes (n k r : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ L : RandLearner n k, ∀ T (s : ValidSeq n k r T), L.expectedMistakes s.1 ≤ v }

end

section
open scoped Classical

-- Section 5: Lemma 4 (Finite-Horizon Bayesian Upper Bound)

-- General entropy helpers for Lemma 4

lemma law_congr_on_supp {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {μ : Ω → ℝ} {A₁ A₂ : Ω → α} (h : ∀ ω, μ ω ≠ 0 → A₁ ω = A₂ ω) (a : α) :
    law μ A₁ a = law μ A₂ a := by
  unfold law
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hμ : μ ω = 0
  · simp [hμ]
  · simp [h ω hμ]

lemma mutInfo_of_same_joint_law {Ω₁ Ω₂ α γ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {μ₁ : Ω₁ → ℝ} {μ₂ : Ω₂ → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂)
    (A₁ : Ω₁ → α) (C₁ : Ω₁ → γ) (A₂ : Ω₂ → α) (C₂ : Ω₂ → γ)
    (hjoint : ∀ a c, law μ₁ (fun ω => (A₁ ω, C₁ ω)) (a, c) =
      law μ₂ (fun ω => (A₂ ω, C₂ ω)) (a, c)) :
    mutInfo μ₁ A₁ C₁ = mutInfo μ₂ A₂ C₂ := by
  have hA : ∀ a, law μ₁ A₁ a = law μ₂ A₂ a := by
    intro a
    rw [← sum_law_pair_snd μ₁ A₁ C₁ a, ← sum_law_pair_snd μ₂ A₂ C₂ a]
    exact Finset.sum_congr rfl (fun c _ => hjoint a c)
  have hC : ∀ c, law μ₁ C₁ c = law μ₂ C₂ c := by
    intro c
    rw [← sum_law_pair_fst μ₁ A₁ C₁ c, ← sum_law_pair_fst μ₂ A₂ C₂ c]
    exact Finset.sum_congr rfl (fun a _ => hjoint a c)
  rw [mutInfo_eq_add_sub hμ₁ A₁ C₁, mutInfo_eq_add_sub hμ₂ A₂ C₂]
  unfold rvEnt ent
  have h1 : ∑ a : α, entTerm (law μ₁ A₁ a) = ∑ a : α, entTerm (law μ₂ A₂ a) :=
    Finset.sum_congr rfl (fun a _ => by rw [hA a])
  have h2 : ∑ c : γ, entTerm (law μ₁ C₁ c) = ∑ c : γ, entTerm (law μ₂ C₂ c) :=
    Finset.sum_congr rfl (fun c _ => by rw [hC c])
  have h3 : ∑ ac : α × γ, entTerm (law μ₁ (fun ω => (A₁ ω, C₁ ω)) ac) =
      ∑ ac : α × γ, entTerm (law μ₂ (fun ω => (A₂ ω, C₂ ω)) ac) :=
    Finset.sum_congr rfl (fun ac _ => by rw [hjoint ac.1 ac.2])
  linarith

lemma mutInfo_congr_on_supp {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) {A₁ A₂ : Ω → α} {C₁ C₂ : Ω → γ}
    (hA : ∀ ω, μ ω ≠ 0 → A₁ ω = A₂ ω) (hC : ∀ ω, μ ω ≠ 0 → C₁ ω = C₂ ω) :
    mutInfo μ A₁ C₁ = mutInfo μ A₂ C₂ := by
  apply mutInfo_of_same_joint_law hμ hμ A₁ C₁ A₂ C₂
  intro a c
  exact law_congr_on_supp (fun ω hω => Prod.ext (hA ω hω) (hC ω hω)) (a, c)

lemma condMutInfo_pair_right {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [DecidableEq Ω] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (A : Ω → α) (D : Ω → δ) (B : Ω → β) (C : Ω → γ) :
    condMutInfo μ A D (fun ω => (B ω, C ω)) =
      ∑ b : β, law μ B b * condMutInfo (condDist μ B b) A D C := by
  unfold condMutInfo
  rw [condEnt_condDist hμ A C B]
  have hassoc : condEnt μ A (fun ω => ((B ω, C ω), D ω)) =
      condEnt μ A (fun ω => (B ω, (C ω, D ω))) := by
    let e : ((β × γ) × δ) ≃ (β × (γ × δ)) := Equiv.prodAssoc β γ δ
    simpa [e, Function.comp] using
      (condEnt_comp_equiv_right hμ A (fun ω => ((B ω, C ω), D ω)) e).symm
  rw [hassoc, condEnt_condDist hμ A (fun ω => (C ω, D ω)) B, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_sub]

lemma sum_filter_cond_decomp {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq Ω] [DecidableEq β]
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (B : Ω → β) (E : Ω → Prop) [DecidablePred E] :
    ∑ ω ∈ Finset.univ.filter E, μ ω =
      ∑ b : β, law μ B b * ∑ ω ∈ Finset.univ.filter E, condDist μ B b ω := by
  rw [Finset.sum_filter]
  have hinner : ∀ b : β,
      law μ B b * ∑ ω ∈ Finset.univ.filter E, condDist μ B b ω =
        ∑ ω ∈ Finset.univ.filter (fun ω => B ω = b), if E ω then μ ω else 0 := by
    intro b
    by_cases hb : law μ B b = 0
    · rw [hb, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro ω hω
      have hμ0 : μ ω = 0 := by
        have hle : μ ω ≤ law μ B b := Finset.single_le_sum (fun x _ => hμ.1 x) hω
        exact le_antisymm (le_trans hle (le_of_eq hb)) (hμ.1 ω)
      simp [hμ0]
    · rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      unfold condDist
      simp only [hb, ite_false]
      split_ifs with h1 h2
      · exact mul_div_cancel₀ _ hb
      · simp
      · simp
      · simp
  simp_rw [hinner]
  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := B) (fun _ _ => Finset.mem_univ _) _).symm

-- Canonical valid expert selector and uniform distribution

noncomputable def canonExpert {n k r T : ℕ} (s : ValidSeq n k r T) : Fin n :=
  Classical.choose s.2

lemma canonExpert_mistakes_le {n k r T : ℕ} (s : ValidSeq n k r T) :
    expertMistakes s.1 (canonExpert s) ≤ r :=
  Classical.choose_spec s.2

noncomputable def unifDist {k : ℕ} : Fin k → ℝ := fun _ => 1 / (k : ℝ)

lemma isProbDist_unifDist {k : ℕ} (hk : 0 < k) : IsProbDist (unifDist (k := k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · intro _; unfold unifDist; positivity
  · unfold unifDist
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hk_pos]

-- Full and prefix joint distributions for a prior μ and behavioral learner A

noncomputable def fullJointDist {n k r T : ℕ} (μ : ValidSeq n k r T → ℝ)
    (A : BehavioralLearner n k) (ω : ValidSeq n k r T × (Fin T → Fin k)) : ℝ :=
  μ ω.1 * behavioralTrajProb A ω.1.1 ω.2

lemma isProbDist_fullJointDist {n k r T : ℕ} {μ : ValidSeq n k r T → ℝ} (hμ : IsProbDist μ)
    (A : BehavioralLearner n k) :
    IsProbDist (fullJointDist μ A) := by
  constructor
  · intro ω
    exact mul_nonneg (hμ.1 ω.1) (behavioralTrajProb_nonneg A ω.1.1 ω.2)
  · unfold fullJointDist
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : ValidSeq n k r T,
        ∑ yhat : Fin T → Fin k, μ s * behavioralTrajProb A s.1 yhat = μ s := by
      intro s
      rw [← Finset.mul_sum, (isProbDist_behavioralTrajProb A s.1).2, mul_one]
    simp_rw [hinner]
    exact hμ.2

noncomputable def prefixJointDist {n k r T : ℕ} (μ : ValidSeq n k r T → ℝ)
    (A : BehavioralLearner n k) {t : ℕ} (ht : t ≤ T)
    (ω : ValidSeq n k r T × (Fin t → Fin k)) : ℝ :=
  μ ω.1 * prefixProb A ω.1.1 ht ω.2

lemma law_fullJointDist_prefix {n k r T : ℕ} (μ : ValidSeq n k r T → ℝ)
    (A : BehavioralLearner n k) {t : ℕ} (ht : t ≤ T)
    (s : ValidSeq n k r T) (ypre : Fin t → Fin k) :
    law (fullJointDist μ A)
        (fun ω => (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩)) (s, ypre) =
      prefixJointDist μ A ht (s, ypre) := by
  unfold law fullJointDist prefixJointDist
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · have hrew : ∑ yhat : Fin T → Fin k,
        (if (s, fun j : Fin t => yhat ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = (s, ypre) then
          μ s * behavioralTrajProb A s.1 yhat else 0) =
        μ s * ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k =>
          (fun j : Fin t => yhat ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = ypre),
          behavioralTrajProb A s.1 yhat := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro yhat _
      simp
    rw [hrew]
    congr 1
    exact sum_behavioralTrajProb_prefix A s.1 (T - t) t (by omega) ypre
  · intro s' _ hne
    apply Finset.sum_eq_zero
    intro yhat _
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma isProbDist_prefixJointDist {n k r T : ℕ} {μ : ValidSeq n k r T → ℝ} (hμ : IsProbDist μ)
    (A : BehavioralLearner n k) {t : ℕ} (ht : t ≤ T) :
    IsProbDist (prefixJointDist μ A ht) := by
  have h1 := isProbDist_law (isProbDist_fullJointDist hμ A)
    (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
      (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩))
  have heq : law (fullJointDist μ A)
      (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
        (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩)) =
      prefixJointDist μ A ht := by
    funext ⟨s, ypre⟩
    exact law_fullJointDist_prefix μ A ht s ypre
  rwa [heq] at h1

-- Inductive construction of the Bayesian behavioral learner B_μ

noncomputable def unifBehavioralLearner {n k : ℕ} (hk0 : 0 < k) : BehavioralLearner n k where
  prob := fun _ _ => unifDist
  isProb := fun _ _ => isProbDist_unifDist hk0

noncomputable def bayesStep {n k r T : ℕ} (hk0 : 0 < k) {μ : ValidSeq n k r T → ℝ}
    (hμ : IsProbDist μ) (t : ℕ) (A : BehavioralLearner n k) : BehavioralLearner n k := by
  refine
    { prob := fun j h =>
        if hj : j = t then
          if ht : j < T then
            let Qt := prefixJointDist μ A (le_of_lt ht)
            let Ht : ValidSeq n k r T × (Fin j → Fin k) → Hist n k j :=
              fun ω => (obsPastPrefix ω.1.1 (le_of_lt ht) ω.2, (ω.1.1 ⟨j, ht⟩).1)
            if 0 < law Qt Ht h then
              singleRoundPred hk0
                (condProb Qt (fun ω => (ω.1.1 ⟨j, ht⟩).1 (canonExpert ω.1)) Ht h)
            else
              unifDist
          else
            unifDist
        else
          A.prob j h
      isProb := ?_ }
  intro j h
  dsimp only
  split_ifs with hj ht hpos
  · exact isProbDist_singleRoundPred hk0
      (isProbDist_condProb (isProbDist_prefixJointDist hμ A (le_of_lt ht)) _ _ hpos)
  · exact isProbDist_unifDist hk0
  · exact isProbDist_unifDist hk0
  · exact A.isProb j h

noncomputable def bayesSeq {n k r T : ℕ} (hk0 : 0 < k) {μ : ValidSeq n k r T → ℝ}
    (hμ : IsProbDist μ) : ℕ → BehavioralLearner n k
  | 0 => unifBehavioralLearner hk0
  | t + 1 => bayesStep hk0 hμ t (bayesSeq hk0 hμ t)

noncomputable def bayesLearner {n k r T : ℕ} (hk0 : 0 < k) {μ : ValidSeq n k r T → ℝ}
    (hμ : IsProbDist μ) : BehavioralLearner n k where
  prob := fun t => (bayesSeq hk0 hμ (t + 1)).prob t
  isProb := fun t h => (bayesSeq hk0 hμ (t + 1)).isProb t h

lemma bayesSeq_prob_eq_of_lt {n k r T : ℕ} (hk0 : 0 < k) {μ : ValidSeq n k r T → ℝ}
    (hμ : IsProbDist μ) :
    ∀ (m j : ℕ), j < m → (bayesSeq hk0 hμ m).prob j = (bayesLearner hk0 hμ).prob j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, j, hj => by
      by_cases hjm : j = m
      · subst hjm; rfl
      · have hlt : j < m := by omega
        have hstep : (bayesSeq hk0 hμ (m + 1)).prob j = (bayesSeq hk0 hμ m).prob j := by
          funext h y
          simp only [bayesSeq, bayesStep, hjm, dite_false]
        rw [hstep]
        exact bayesSeq_prob_eq_of_lt hk0 hμ m j hlt

lemma prefixProb_bayesSeq_eq {n k r T : ℕ} (hk0 : 0 < k) {μ : ValidSeq n k r T → ℝ}
    (hμ : IsProbDist μ) (s : Seq n k T) {t : ℕ} (ht : t ≤ T) (ypre : Fin t → Fin k) :
    prefixProb (bayesSeq hk0 hμ t) s ht ypre = prefixProb (bayesLearner hk0 hμ) s ht ypre := by
  unfold prefixProb
  apply Finset.prod_congr rfl
  intro j _
  rw [bayesSeq_prob_eq_of_lt hk0 hμ t j.1 j.2]

lemma prefixJointDist_bayesSeq_eq {n k r T : ℕ} (hk0 : 0 < k) {μ : ValidSeq n k r T → ℝ}
    (hμ : IsProbDist μ) {t : ℕ} (ht : t ≤ T) :
    prefixJointDist μ (bayesSeq hk0 hμ t) ht = prefixJointDist μ (bayesLearner hk0 hμ) ht := by
  funext ⟨s, ypre⟩
  unfold prefixJointDist
  rw [prefixProb_bayesSeq_eq hk0 hμ s.1 ht ypre]

-- Factorization of the full joint distribution conditioned on H_t = h

def ypreOfHist {n k t : ℕ} (h : Hist n k t) : Fin t → Fin k :=
  fun j => (h.1 j).2.1

lemma obsHist_eq_imp_ypre {n k T : ℕ} (s : Seq n k T) (yhat : Fin T → Fin k)
    (t : Fin T) {h : Hist n k t.1} (hh : obsHist s yhat t = h) :
    (fun j : Fin t.1 => yhat ⟨j.1, lt_trans j.2 t.2⟩) = ypreOfHist h := by
  funext j
  have hp : obsPast s yhat (le_of_lt t.2) = h.1 := congrArg Prod.fst hh
  have hj := congrFun hp j
  have hj2 := congrArg (fun x => x.2.1) hj
  simpa [obsPast, obsPastPrefix, ypreOfHist] using hj2

lemma obsHist_eq_iff {n k T : ℕ} (s : Seq n k T) (yhat : Fin T → Fin k)
    (t : Fin T) (h : Hist n k t.1) :
    obsHist s yhat t = h ↔
      (fun j : Fin t.1 => yhat ⟨j.1, lt_trans j.2 t.2⟩) = ypreOfHist h ∧
      (obsPastPrefix s (le_of_lt t.2) (ypreOfHist h), (s t).1) = h := by
  constructor
  · intro hh
    have hy := obsHist_eq_imp_ypre s yhat t hh
    refine ⟨hy, ?_⟩
    rw [← hy]
    exact hh
  · rintro ⟨hy, hh⟩
    unfold obsHist obsPast
    rw [hy]
    exact hh

lemma fullJointDist_factor_at_hist {n k r T : ℕ} (μ : ValidSeq n k r T → ℝ)
    (A : BehavioralLearner n k) (t : Fin T) (h : Hist n k t.1)
    (s : ValidSeq n k r T) (y : Fin k) :
    law (fullJointDist μ A)
        (fun ω => ((ω.1, ω.2 t), obsHist ω.1.1 ω.2 t)) ((s, y), h) =
      law (fullJointDist μ A)
        (fun ω => (ω.1, obsHist ω.1.1 ω.2 t)) (s, h) * A.prob t.1 h y := by
  have hht_eq : (⟨t.1, Nat.succ_le_of_lt t.2⟩ : Fin T) = t := by ext; rfl
  have hsum_single : ∀ {α : Type} [DecidableEq α] (f : ValidSeq n k r T × (Fin T → Fin k) → α)
      (a : α) (Ppred : (Fin T → Fin k) → Prop) [DecidablePred Ppred]
      (hzero : ∀ s' yhat, s' ≠ s → f (s', yhat) ≠ a)
      (hiff : ∀ yhat, f (s, yhat) = a ↔ Ppred yhat),
      law (fullJointDist μ A) f a =
        μ s * ∑ yhat ∈ Finset.univ.filter Ppred, behavioralTrajProb A s.1 yhat := by
    intro α _ f a Ppred _ hzero hiff
    unfold law fullJointDist
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun yhat _ => by simp only [hiff yhat])
    · intro s' _ hne; exact Finset.sum_eq_zero (fun yhat _ => by simp [hzero s' yhat hne])
    · intro hm; exact absurd (Finset.mem_univ s) hm
  by_cases hmatch : (obsPastPrefix s.1 (le_of_lt t.2) (ypreOfHist h), (s.1 t).1) = h
  · have hL : law (fullJointDist μ A)
        (fun ω => ((ω.1, ω.2 t), obsHist ω.1.1 ω.2 t)) ((s, y), h) =
        μ s * prefixProb A s.1 (Nat.succ_le_of_lt t.2) (extendPrefix (ypreOfHist h) y) := by
      rw [hsum_single _ _ (fun yhat =>
          (fun j : Fin (t.1 + 1) => yhat ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt t.2)⟩) =
            extendPrefix (ypreOfHist h) y)
        (fun s' _ hne h' => hne (congrArg (fun p => p.1.1) h'))
        (fun yhat => by
          simp only [Prod.mk.injEq, true_and, obsHist_eq_iff, hmatch, and_true]
          exact ⟨fun ⟨hyt, hpre⟩ => by rw [extendPrefix_restrict (Nat.succ_le_of_lt t.2) yhat, hpre, hht_eq, hyt],
            fun hext => ⟨by simpa [extendPrefix_last, hht_eq] using congrFun hext ⟨t.1, Nat.lt_succ_self t.1⟩,
              funext fun j => by simpa [extendPrefix_lt] using congrFun hext ⟨j.1, Nat.lt_succ_of_lt j.2⟩⟩⟩)]
      congr 1
      exact sum_behavioralTrajProb_prefix A s.1 (T - (t.1 + 1)) (t.1 + 1) (by omega)
        (extendPrefix (ypreOfHist h) y)
    have hR : law (fullJointDist μ A)
        (fun ω => (ω.1, obsHist ω.1.1 ω.2 t)) (s, h) =
        μ s * prefixProb A s.1 (le_of_lt t.2) (ypreOfHist h) := by
      rw [hsum_single _ _ (fun yhat =>
          (fun j : Fin t.1 => yhat ⟨j.1, lt_trans j.2 t.2⟩) = ypreOfHist h)
        (fun s' _ hne h' => hne (congrArg Prod.fst h'))
        (fun yhat => by simp [obsHist_eq_iff, hmatch])]
      congr 1
      exact sum_behavioralTrajProb_prefix A s.1 (T - t.1) t.1 (by omega) (ypreOfHist h)
    rw [hL, hR, prefixProb_extend A s.1 (Nat.succ_le_of_lt t.2) (ypreOfHist h) y, hht_eq, hmatch]
    ring
  · have hL0 : law (fullJointDist μ A)
        (fun ω => ((ω.1, ω.2 t), obsHist ω.1.1 ω.2 t)) ((s, y), h) = 0 := by
      rw [hsum_single _ _ (fun _ => False)
        (fun s' _ hne h' => hne (congrArg (fun p => p.1.1) h'))
        (fun yhat => by
          simp only [Prod.mk.injEq, true_and, iff_false]
          intro ⟨_, hh⟩; exact hmatch ((obsHist_eq_iff s.1 yhat t h).mp hh).2)]
      simp
    have hR0 : law (fullJointDist μ A) (fun ω => (ω.1, obsHist ω.1.1 ω.2 t)) (s, h) = 0 := by
      rw [hsum_single _ _ (fun _ => False)
        (fun s' _ hne h' => hne (congrArg Prod.fst h'))
        (fun yhat => by
          simp only [Prod.mk.injEq, true_and, iff_false]
          intro hh; exact hmatch ((obsHist_eq_iff s.1 yhat t h).mp hh).2)]
      simp
    rw [hL0, hR0, zero_mul]

lemma law_prefixJointDist_pushforward {n k r T t : ℕ} {α : Type*} [DecidableEq α]
    (μ : ValidSeq n k r T → ℝ) (A : BehavioralLearner n k) (ht : t ≤ T)
    (F : ValidSeq n k r T × (Fin t → Fin k) → α) (a : α) :
    law (prefixJointDist μ A ht) F a =
      law (fullJointDist μ A)
        (fun ω => F (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩)) a := by
  unfold law
  rw [Finset.sum_filter, Finset.sum_filter]
  have hpref : ∀ x : ValidSeq n k r T × (Fin t → Fin k),
      prefixJointDist μ A ht x =
        ∑ ω ∈ Finset.univ.filter (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
          (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = x),
          fullJointDist μ A ω := by
    rintro ⟨s, ypre⟩; simpa [law] using (law_fullJointDist_prefix μ A ht s ypre).symm
  have h1 : ∀ x : ValidSeq n k r T × (Fin t → Fin k),
      (if F x = a then prefixJointDist μ A ht x else 0) =
      ∑ ω ∈ Finset.univ.filter (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
        (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = x),
        (if F (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = a then
          fullJointDist μ A ω else 0) := by
    intro x; rw [hpref x]
    split_ifs with hFx
    · exact Finset.sum_congr rfl (fun ω hω => by rw [(Finset.mem_filter.mp hω).2, if_pos hFx])
    · symm; exact Finset.sum_eq_zero (fun ω hω => by rw [(Finset.mem_filter.mp hω).2, if_neg hFx])
  trans ∑ x : ValidSeq n k r T × (Fin t → Fin k),
      ∑ ω ∈ Finset.univ.filter (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
        (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = x),
        (if F (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩) = a then
          fullJointDist μ A ω else 0)
  · exact Finset.sum_congr rfl (fun x _ => by convert h1 x)
  · convert Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
        (ω.1, fun j : Fin t => ω.2 ⟨j.1, lt_of_lt_of_le j.2 ht⟩))
      (fun _ _ => Finset.mem_univ _) _

lemma bayesLearner_prob_eq_singleRoundPred {n k r T : ℕ} (hk0 : 0 < k)
    {μ : ValidSeq n k r T → ℝ} (hμ : IsProbDist μ) (t : Fin T) (h : Hist n k t.1)
    (hpos : 0 < law (fullJointDist μ (bayesLearner hk0 hμ))
      (fun ω => obsHist ω.1.1 ω.2 t) h) :
    (bayesLearner hk0 hμ).prob t.1 h =
      singleRoundPred hk0
        (law (condDist (fullJointDist μ (bayesLearner hk0 hμ))
          (fun ω => obsHist ω.1.1 ω.2 t) h)
          (fun ω => (ω.1.1 t).1 (canonExpert ω.1))) := by
  let B := bayesLearner hk0 hμ
  let P := fullJointDist μ B
  let Qt := prefixJointDist μ (bayesSeq hk0 hμ t.1) (le_of_lt t.2)
  let Ht : ValidSeq n k r T × (Fin t.1 → Fin k) → Hist n k t.1 :=
    fun ω => (obsPastPrefix ω.1.1 (le_of_lt t.2) ω.2, (ω.1.1 t).1)
  have hQt_eq : Qt = prefixJointDist μ B (le_of_lt t.2) :=
    prefixJointDist_bayesSeq_eq hk0 hμ (le_of_lt t.2)
  have hlaw_Ht : law Qt Ht h = law P (fun ω => obsHist ω.1.1 ω.2 t) h := by
    rw [hQt_eq]; exact law_prefixJointDist_pushforward μ B (le_of_lt t.2) Ht h
  have hlaw_pair : ∀ y : Fin k,
      law Qt (fun ω => ((ω.1.1 t).1 (canonExpert ω.1), Ht ω)) (y, h) =
        law P (fun ω => ((ω.1.1 t).1 (canonExpert ω.1), obsHist ω.1.1 ω.2 t)) (y, h) := by
    intro y; rw [hQt_eq]
    exact law_prefixJointDist_pushforward μ B (le_of_lt t.2)
      (fun ω => ((ω.1.1 t).1 (canonExpert ω.1), Ht ω)) (y, h)
  have hcond_eq : condProb Qt (fun ω => (ω.1.1 t).1 (canonExpert ω.1)) Ht h =
      law (condDist P (fun ω => obsHist ω.1.1 ω.2 t) h)
        (fun ω => (ω.1.1 t).1 (canonExpert ω.1)) := by
    funext y; rw [law_condDist]; unfold condProb; dsimp only; rw [hlaw_Ht]
    split_ifs
    · rfl
    · congr 1; convert hlaw_pair y
  have hQt_pos : 0 < law Qt Ht h := by rwa [hlaw_Ht]
  show (bayesStep hk0 hμ t.1 (bayesSeq hk0 hμ t.1)).prob t.1 h = _
  simp only [bayesStep, dite_true, t.2]
  change (if 0 < law Qt Ht h then
      singleRoundPred hk0 (condProb Qt (fun ω => (ω.1.1 t).1 (canonExpert ω.1)) Ht h)
    else unifDist) = _
  rw [if_pos hQt_pos, hcond_eq]

-- Modular conditional facts for any behavioral learner A under fullJointDist μ A

lemma fullJointDist_cond_factor {n k r T : ℕ} {μ : ValidSeq n k r T → ℝ}
    (A : BehavioralLearner n k) (t : Fin T) (h : Hist n k t.1)
    (hh : law (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h ≠ 0)
    (s : ValidSeq n k r T) (y : Fin k) :
    law (condDist (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h)
        (fun ω => (ω.1, ω.2 t)) (s, y) =
      law (condDist (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h) Prod.fst s *
        A.prob t.1 h y := by
  rw [law_condDist, law_condDist]
  unfold condProb
  simp only [hh, ite_false]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  congr 1
  convert fullJointDist_factor_at_hist μ A t h s y

lemma fullJointDist_cond_yhat_law {n k r T : ℕ} {μ : ValidSeq n k r T → ℝ} (hμ : IsProbDist μ)
    (A : BehavioralLearner n k) (t : Fin T) (h : Hist n k t.1)
    (hh_pos : 0 < law (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h) (y : Fin k) :
    law (condDist (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h)
        (fun ω => ω.2 t) y = A.prob t.1 h y := by
  let P := fullJointDist μ A
  have hP : IsProbDist P := isProbDist_fullJointDist hμ A
  let μh := condDist P (fun ω => obsHist ω.1.1 ω.2 t) h
  have hμh : IsProbDist μh := isProbDist_condDist hP _ hh_pos
  rw [← sum_law_pair_fst μh Prod.fst (fun ω => ω.2 t) y]
  have hfac : ∀ s, law μh (fun ω => (ω.1, ω.2 t)) (s, y) = law μh Prod.fst s * A.prob t.1 h y :=
    fun s => fullJointDist_cond_factor A t h (ne_of_gt hh_pos) s y
  simp_rw [hfac, ← Finset.sum_mul, (isProbDist_law hμh Prod.fst).2, one_mul]

lemma fullJointDist_cond_mistake {n k r T : ℕ} {μ : ValidSeq n k r T → ℝ}
    (A : BehavioralLearner n k) (t : Fin T) (h : Hist n k t.1)
    (hh : law (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h ≠ 0) :
    let μh := condDist (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h
    ∑ ω ∈ Finset.univ.filter (fun ω => ω.2 t ≠ (ω.1.1 t).2), μh ω =
      ∑ y : Fin k, A.prob t.1 h y *
        ∑ ω ∈ Finset.univ.filter (fun ω => (ω.1.1 t).2 ≠ y), μh ω := by
  intro μh
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => ω.2 t ≠ (ω.1.1 t).2), μh ω =
      ∑ y : Fin k, ∑ s ∈ Finset.univ.filter (fun s : ValidSeq n k r T => (s.1 t).2 ≠ y),
        law μh (fun ω => (ω.1, ω.2 t)) (s, y) := by
    trans ∑ y : Fin k, ∑ ω ∈ Finset.univ.filter (fun ω => ω.2 t = y ∧ (ω.1.1 t).2 ≠ y), μh ω
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : ValidSeq n k r T × (Fin T → Fin k) => ω.2 t)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hy⟩; exact ⟨hy, by rw [← hy]; exact Ne.symm hne⟩
      · rintro ⟨hy, hne⟩; exact ⟨by rw [hy]; exact Ne.symm hne, hy⟩
    · apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
          (t := Finset.univ.filter (fun s : ValidSeq n k r T => (s.1 t).2 ≠ y))]
      · apply Finset.sum_congr rfl
        intro s hs
        unfold law
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext ω
        have hsy : (s.1 t).2 ≠ y := (Finset.mem_filter.mp hs).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hy, _⟩, hs1⟩; exact ⟨hs1, hy⟩
        · rintro ⟨hs1, hy⟩; exact ⟨⟨hy, by rw [hs1]; exact hsy⟩, hs1⟩
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact hω.2
  rw [h1]
  apply Finset.sum_congr rfl
  intro y _
  have hfac : ∀ s, law μh (fun ω => (ω.1, ω.2 t)) (s, y) = law μh Prod.fst s * A.prob t.1 h y :=
    fun s => fullJointDist_cond_factor A t h hh s y
  simp_rw [hfac, ← Finset.sum_mul, mul_comm (A.prob t.1 h y)]
  congr 1
  unfold law
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (t := Finset.univ.filter (fun s : ValidSeq n k r T => (s.1 t).2 ≠ y))]
  · apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω
    have hsy : (s.1 t).2 ≠ y := (Finset.mem_filter.mp hs).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hωs => ⟨by rw [hωs]; exact hsy, hωs⟩, fun h => h.2⟩
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω

lemma law_comp_fst {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq γ]
    (ν : α × β → ℝ) (f : α → γ) (c : γ) :
    law ν (fun ω => f ω.1) c = ∑ a ∈ Finset.univ.filter (fun a : α => f a = c), law ν Prod.fst a := by
  unfold law
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (t := Finset.univ.filter (fun a : α => f a = c))]
  · apply Finset.sum_congr rfl
    intro a ha
    have hac : f a = c := (Finset.mem_filter.mp ha).2
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hac, h⟩⟩
  · intro ω hω; simpa using hω

lemma fullJointDist_cond_info_gain {n k r T : ℕ} {μ : ValidSeq n k r T → ℝ} (hμ : IsProbDist μ)
    (A : BehavioralLearner n k) (t : Fin T) (h : Hist n k t.1)
    (hh_pos : 0 < law (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h) :
    let μh := condDist (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h
    ∑ y : Fin k, A.prob t.1 h y *
        mutInfo μh (fun ω => decide ((ω.1.1 t).1 (canonExpert ω.1) = y))
          (fun ω => decide ((ω.1.1 t).2 = y)) ≤
      condMutInfo μh (fun ω => canonExpert ω.1)
        (fun ω => decide (ω.2 t = (ω.1.1 t).2)) (fun ω => ω.2 t) := by
  intro μh
  have hP : IsProbDist (fullJointDist μ A) := isProbDist_fullJointDist hμ A
  have hμh : IsProbDist μh := isProbDist_condDist hP _ hh_pos
  have hh : law (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h ≠ 0 := ne_of_gt hh_pos
  rw [condMutInfo_eq_sum hμh]
  apply Finset.sum_le_sum
  intro y _
  have hYlaw : law μh (fun ω => ω.2 t) y = A.prob t.1 h y :=
    fullJointDist_cond_yhat_law hμ A t h hh_pos y
  rw [hYlaw]
  by_cases hpy : A.prob t.1 h y = 0
  · simp [hpy]
  · have hpy_pos : 0 < A.prob t.1 h y := lt_of_le_of_ne ((A.isProb t.1 h).1 y) (Ne.symm hpy)
    have hly_pos : 0 < law μh (fun ω => ω.2 t) y := by rwa [hYlaw]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hpy_pos)
    let μhy := condDist μh (fun ω => ω.2 t) y
    have hμhy : IsProbDist μhy := isProbDist_condDist hμh _ hly_pos
    have hstep1 : mutInfo μhy (fun ω => canonExpert ω.1) (fun ω => decide (ω.2 t = (ω.1.1 t).2)) =
        mutInfo μhy (fun ω => canonExpert ω.1) (fun ω => decide ((ω.1.1 t).2 = y)) := by
      apply mutInfo_congr_on_supp hμhy (fun _ _ => rfl)
      intro ω hω
      have hYy : ω.2 t = y := by by_contra hne; exact hω (by simp [μhy, condDist, hne])
      rw [hYy]; exact decide_eq_decide.mpr eq_comm
    have hlaw_fst : ∀ s, law μhy Prod.fst s = law μh Prod.fst s := by
      intro s; rw [law_condDist]; unfold condProb
      rw [hYlaw, if_neg hpy, fullJointDist_cond_factor A t h hh s y, mul_div_cancel_right₀ _ hpy]
    have hstep2 : mutInfo μhy (fun ω => canonExpert ω.1) (fun ω => decide ((ω.1.1 t).2 = y)) =
        mutInfo μh (fun ω => canonExpert ω.1) (fun ω => decide ((ω.1.1 t).2 = y)) := by
      apply mutInfo_of_same_joint_law hμhy hμh
      intro i b
      rw [law_comp_fst μhy (fun s : ValidSeq n k r T => (canonExpert s, decide ((s.1 t).2 = y))) (i, b),
          law_comp_fst μh (fun s : ValidSeq n k r T => (canonExpert s, decide ((s.1 t).2 = y))) (i, b)]
      exact Finset.sum_congr rfl (fun s _ => hlaw_fst s)
    have hstep3 : mutInfo μh (fun ω => decide (h.2 (canonExpert ω.1) = y))
        (fun ω => decide ((ω.1.1 t).2 = y)) ≤
        mutInfo μh (fun ω => canonExpert ω.1) (fun ω => decide ((ω.1.1 t).2 = y)) :=
      mutInfo_data_processing_left hμh (fun ω => canonExpert ω.1)
        (fun ω => decide ((ω.1.1 t).2 = y)) (fun i => decide (h.2 i = y))
    have hstep4 : mutInfo μh (fun ω => decide ((ω.1.1 t).1 (canonExpert ω.1) = y))
        (fun ω => decide ((ω.1.1 t).2 = y)) =
        mutInfo μh (fun ω => decide (h.2 (canonExpert ω.1) = y))
          (fun ω => decide ((ω.1.1 t).2 = y)) := by
      apply mutInfo_congr_on_supp hμh _ (fun _ _ => rfl)
      intro ω hω
      have hHt : obsHist ω.1.1 ω.2 t = h := by by_contra hne; exact hω (by simp [μh, condDist, hne])
      have h2 : (ω.1.1 t).1 = h.2 := congrArg Prod.snd hHt
      rw [h2]
    linarith

lemma fullJointDist_condIndep {n k r T : ℕ} {μ : ValidSeq n k r T → ℝ} (hμ : IsProbDist μ)
    (A : BehavioralLearner n k) (t : Fin T) :
    CondIndep (fullJointDist μ A) (fun ω => canonExpert ω.1) (fun ω => ω.2 t)
      (fun ω => obsHist ω.1.1 ω.2 t) := by
  intro h hh_pos i y
  let μh := condDist (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h
  have hh : law (fullJointDist μ A) (fun ω => obsHist ω.1.1 ω.2 t) h ≠ 0 := ne_of_gt hh_pos
  have hYlaw : law μh (fun ω => ω.2 t) y = A.prob t.1 h y :=
    fullJointDist_cond_yhat_law hμ A t h hh_pos y
  rw [← law_condDist, ← law_condDist, ← law_condDist, hYlaw]
  have hsum_pair : law μh (fun ω => (canonExpert ω.1, ω.2 t)) (i, y) =
      ∑ s ∈ Finset.univ.filter (fun s : ValidSeq n k r T => canonExpert s = i),
        law μh (fun ω => (ω.1, ω.2 t)) (s, y) := by
    unfold law
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
        (t := Finset.univ.filter (fun s : ValidSeq n k r T => canonExpert s = i))]
    · apply Finset.sum_congr rfl
      intro s hs
      have hsi : canonExpert s = i := (Finset.mem_filter.mp hs).2
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨⟨_, hy⟩, hωs⟩ => ⟨hωs, hy⟩, fun ⟨hωs, hy⟩ => ⟨⟨by rw [hωs]; exact hsi, hy⟩, hωs⟩⟩
    · intro ω hω; simpa using congrArg Prod.fst (Finset.mem_filter.mp hω).2
  rw [hsum_pair, law_comp_fst μh canonExpert i]
  have hfac : ∀ s, law μh (fun ω => (ω.1, ω.2 t)) (s, y) = law μh Prod.fst s * A.prob t.1 h y :=
    fun s => fullJointDist_cond_factor A t h hh s y
  simp_rw [hfac, ← Finset.sum_mul]

-- Bijection PastHist (t + 1) ≃ ((PastHist t × ExpertVec) × Fin k) × Bool for telescoping

def pastHistSuccEquiv (n k t : ℕ) :
    PastHist n k (t + 1) ≃ (Hist n k t × Fin k) × Bool where
  toFun p :=
    (((fun j : Fin t => p ⟨j.1, Nat.lt_succ_of_lt j.2⟩, (p ⟨t, Nat.lt_succ_self t⟩).1),
      (p ⟨t, Nat.lt_succ_self t⟩).2.1),
      (p ⟨t, Nat.lt_succ_self t⟩).2.2)
  invFun q j :=
    if hj : j.1 < t then q.1.1.1 ⟨j.1, hj⟩ else (q.1.1.2, q.1.2, q.2)
  left_inv p := by
    funext j
    dsimp only
    split_ifs with hj
    · rfl
    · have hjt : j = ⟨t, Nat.lt_succ_self t⟩ := by
        ext; have := j.2; dsimp only; omega
      rw [hjt]
  right_inv q := by
    rcases q with ⟨⟨⟨prev, x⟩, y⟩, b⟩
    simp only [Nat.lt_irrefl, dite_false, Prod.mk.injEq, and_true]
    funext j
    simp [j.2]

lemma fullJointDist_sum_info_gain_le_log {n k r T : ℕ} {μ : ValidSeq n k r T → ℝ}
    (hμ : IsProbDist μ) (A : BehavioralLearner n k) :
    ∑ t : Fin T,
      condMutInfo (fullJointDist μ A) (fun ω => canonExpert ω.1)
        (fun ω => decide (ω.2 t = (ω.1.1 t).2))
        (fun ω => (obsHist ω.1.1 ω.2 t, ω.2 t)) ≤ Real.log (n : ℝ) := by
  let P := fullJointDist μ A
  have hP : IsProbDist P := isProbDist_fullJointDist hμ A
  let Istar : ValidSeq n k r T × (Fin T → Fin k) → Fin n := fun ω => canonExpert ω.1
  let f : ℕ → ℝ := fun m =>
    if hm : m ≤ T then condEnt P Istar (fun ω => obsPast ω.1.1 ω.2 hm) else 0
  have hIG_le : ∀ t : Fin T,
      condMutInfo P Istar (fun ω => decide (ω.2 t = (ω.1.1 t).2))
        (fun ω => (obsHist ω.1.1 ω.2 t, ω.2 t)) ≤ f t.1 - f (t.1 + 1) := by
    intro t
    have h1 : 0 ≤ condMutInfo P Istar (fun ω => (ω.1.1 t).1)
        (fun ω => obsPast ω.1.1 ω.2 (le_of_lt t.2)) :=
      condMutInfo_nonneg hP Istar _ _
    have h2 : condMutInfo P Istar (fun ω => ω.2 t) (fun ω => obsHist ω.1.1 ω.2 t) = 0 :=
      condMutInfo_eq_zero_of_condIndep hP (fullJointDist_condIndep hμ A t)
    have hsucc : condEnt P Istar
        (fun ω => ((obsHist ω.1.1 ω.2 t, ω.2 t), decide (ω.2 t = (ω.1.1 t).2))) =
        condEnt P Istar (fun ω => obsPast ω.1.1 ω.2 (Nat.succ_le_of_lt t.2)) := by
      have hcomp : (pastHistSuccEquiv n k t.1) ∘
          (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
            obsPast ω.1.1 ω.2 (Nat.succ_le_of_lt t.2)) =
          (fun ω => ((obsHist ω.1.1 ω.2 t, ω.2 t), decide (ω.2 t = (ω.1.1 t).2))) := by
        funext ω
        simp only [Function.comp_apply, pastHistSuccEquiv, Equiv.coe_fn_mk,
          obsHist, obsPast, obsPastPrefix]
        rfl
      rw [← hcomp]
      exact condEnt_comp_equiv_right hP Istar _ (pastHistSuccEquiv n k t.1)
    have hf1 : f t.1 = condEnt P Istar (fun ω => obsPast ω.1.1 ω.2 (le_of_lt t.2)) := by
      simp [f, le_of_lt t.2]
    have hf2 : f (t.1 + 1) = condEnt P Istar (fun ω => obsPast ω.1.1 ω.2 (Nat.succ_le_of_lt t.2)) := by
      simp [f, Nat.succ_le_of_lt t.2]
    rw [hf1, hf2]
    unfold condMutInfo at h1 h2 ⊢
    dsimp only at h1 h2 ⊢
    have h1' : condEnt P Istar (fun ω => obsHist ω.1.1 ω.2 t) ≤
        condEnt P Istar (fun ω => obsPast ω.1.1 ω.2 (le_of_lt t.2)) := by
      have hsub : 0 ≤ condEnt P Istar (fun ω => obsPast ω.1.1 ω.2 (le_of_lt t.2)) -
          condEnt P Istar (fun ω => obsHist ω.1.1 ω.2 t) := by
        convert h1
      linarith
    have h2' : condEnt P Istar (fun ω => (obsHist ω.1.1 ω.2 t, ω.2 t)) =
        condEnt P Istar (fun ω => obsHist ω.1.1 ω.2 t) := by
      have heq : condEnt P Istar (fun ω => obsHist ω.1.1 ω.2 t) -
          condEnt P Istar (fun ω => (obsHist ω.1.1 ω.2 t, ω.2 t)) = 0 := by
        convert h2
      linarith
    have hsucc' : condEnt P Istar
        (fun ω => ((obsHist ω.1.1 ω.2 t, ω.2 t), decide (ω.2 t = (ω.1.1 t).2))) =
        condEnt P Istar (fun ω => obsPast ω.1.1 ω.2 (Nat.succ_le_of_lt t.2)) := by
      convert hsucc
    linarith
  have hsum1 : ∑ t : Fin T, (f t.1 - f (t.1 + 1)) = f 0 - f T := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f i - f (i + 1)) T]
    exact Finset.sum_range_sub' f T
  have hf0 : f 0 ≤ Real.log (n : ℝ) := by
    simp only [f, Nat.zero_le, dite_true]
    rw [condEnt_of_subsingleton hP Istar]
    simpa using rvEnt_le_log_card hP Istar
  have hfT : 0 ≤ f T := by
    simp only [f, le_refl, dite_true]
    exact condEnt_nonneg hP Istar _
  calc
    ∑ t : Fin T, condMutInfo P Istar (fun ω => decide (ω.2 t = (ω.1.1 t).2))
          (fun ω => (obsHist ω.1.1 ω.2 t, ω.2 t))
        ≤ ∑ t : Fin T, (f t.1 - f (t.1 + 1)) := Finset.sum_le_sum (fun t _ => hIG_le t)
    _ = f 0 - f T := hsum1
    _ ≤ Real.log (n : ℝ) := by linarith

-- Lemma 4: Finite-Horizon Bayesian Upper Bound

theorem finite_horizon_bayesian_bound {n k r T : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {μ : ValidSeq n k r T → ℝ} (hμ : IsProbDist μ) :
    ∃ B : BehavioralLearner n k,
      ∑ s : ValidSeq n k r T, μ s * behavioralErr B s.1 ≤
        (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ) := by
  have hk0 : 0 < k := by omega
  let B := bayesLearner hk0 hμ
  refine ⟨B, ?_⟩
  let P := fullJointDist μ B
  have hP : IsProbDist P := isProbDist_fullJointDist hμ B
  have herr_eq : ∑ s : ValidSeq n k r T, μ s * behavioralErr B s.1 =
      ∑ t : Fin T, ∑ ω ∈ Finset.univ.filter (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
        ω.2 t ≠ (ω.1.1 t).2), P ω := by
    unfold behavioralErr trajMistakes
    have h1 : ∀ s : ValidSeq n k r T,
        μ s * ∑ yhat : Fin T → Fin k,
          behavioralTrajProb B s.1 yhat *
            ((Finset.univ.filter (fun t : Fin T => yhat t ≠ (s.1 t).2)).card : ℝ) =
        ∑ yhat : Fin T → Fin k,
          P (s, yhat) * ∑ t : Fin T, (if yhat t ≠ (s.1 t).2 then (1 : ℝ) else 0) := by
      intro s
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro yhat _
      rw [Finset.sum_boole, ← mul_assoc]
      rfl
    simp_rw [h1]
    rw [← Fintype.sum_prod_type (f := fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
      P ω * ∑ t : Fin T, if ω.2 t ≠ (ω.1.1 t).2 then (1 : ℝ) else 0)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith)
  have hscale_nonneg : 0 ≤ (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) := by positivity
  have hround : ∀ t : Fin T,
      ∑ ω ∈ Finset.univ.filter (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
        ω.2 t ≠ (ω.1.1 t).2), P ω ≤
        (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) *
          condMutInfo P (fun ω => canonExpert ω.1) (fun ω => decide (ω.2 t = (ω.1.1 t).2))
            (fun ω => (obsHist ω.1.1 ω.2 t, ω.2 t)) +
        32 * ∑ ω ∈ Finset.univ.filter (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
          (ω.1.1 t).1 (canonExpert ω.1) ≠ (ω.1.1 t).2), P ω := by
    intro t
    have hIG_decomp : condMutInfo P (fun ω => canonExpert ω.1)
        (fun ω => decide (ω.2 t = (ω.1.1 t).2))
        (fun ω => (obsHist ω.1.1 ω.2 t, ω.2 t)) =
        ∑ h : Hist n k t.1, law P (fun ω => obsHist ω.1.1 ω.2 t) h *
          condMutInfo (condDist P (fun ω => obsHist ω.1.1 ω.2 t) h)
            (fun ω => canonExpert ω.1) (fun ω => decide (ω.2 t = (ω.1.1 t).2))
            (fun ω => ω.2 t) := by
      convert condMutInfo_pair_right hP (fun ω => canonExpert ω.1)
        (fun ω => decide (ω.2 t = (ω.1.1 t).2))
        (fun ω => obsHist ω.1.1 ω.2 t) (fun ω => ω.2 t)
    rw [sum_filter_cond_decomp hP (fun ω => obsHist ω.1.1 ω.2 t),
        sum_filter_cond_decomp hP (fun ω => obsHist ω.1.1 ω.2 t),
        hIG_decomp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    by_cases hh : law P (fun ω => obsHist ω.1.1 ω.2 t) h = 0
    · simp [hh]
    · have hh_pos : 0 < law P (fun ω => obsHist ω.1.1 ω.2 t) h :=
        lt_of_le_of_ne (law_nonneg hP.1 _ h) (Ne.symm hh)
      have hμh : IsProbDist (condDist P (fun ω => obsHist ω.1.1 ω.2 t) h) :=
        isProbDist_condDist hP _ hh_pos
      have hMh := fullJointDist_cond_mistake B t h hh
      have hJh := fullJointDist_cond_info_gain hμ B t h hh_pos
      have hBeq := bayesLearner_prob_eq_singleRoundPred hk0 hμ t h hh_pos
      have hL3 := single_round_tradeoff hk hμh
        (fun ω => (ω.1.1 t).1 (canonExpert ω.1)) (fun ω => (ω.1.1 t).2)
      dsimp only at hMh hJh hL3
      rw [← hBeq] at hL3
      have hmul_J := mul_le_mul_of_nonneg_left hJh hscale_nonneg
      have hpoint : ∑ ω ∈ Finset.univ.filter (fun ω => ω.2 t ≠ (ω.1.1 t).2),
          condDist P (fun ω => obsHist ω.1.1 ω.2 t) h ω ≤
          (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) *
            condMutInfo (condDist P (fun ω => obsHist ω.1.1 ω.2 t) h)
              (fun ω => canonExpert ω.1) (fun ω => decide (ω.2 t = (ω.1.1 t).2))
              (fun ω => ω.2 t) +
          32 * ∑ ω ∈ Finset.univ.filter (fun ω => (ω.1.1 t).1 (canonExpert ω.1) ≠ (ω.1.1 t).2),
            condDist P (fun ω => obsHist ω.1.1 ω.2 t) h ω := by
        rw [hMh]; linarith
      have hscaled := mul_le_mul_of_nonneg_left hpoint (le_of_lt hh_pos)
      linarith
  have hsum_IG := fullJointDist_sum_info_gain_le_log hμ B
  have hsum_eps : ∑ t : Fin T,
      ∑ ω ∈ Finset.univ.filter (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
        (ω.1.1 t).1 (canonExpert ω.1) ≠ (ω.1.1 t).2), P ω ≤ (r : ℝ) := by
    have hrew : ∑ t : Fin T,
        ∑ ω ∈ Finset.univ.filter (fun ω : ValidSeq n k r T × (Fin T → Fin k) =>
          (ω.1.1 t).1 (canonExpert ω.1) ≠ (ω.1.1 t).2), P ω =
        ∑ ω : ValidSeq n k r T × (Fin T → Fin k),
          P ω * (expertMistakes ω.1.1 (canonExpert ω.1) : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      unfold expertMistakes
      rw [← Finset.sum_boole (R := ℝ), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> ring
    rw [hrew]
    calc
      ∑ ω : ValidSeq n k r T × (Fin T → Fin k),
          P ω * (expertMistakes ω.1.1 (canonExpert ω.1) : ℝ)
          ≤ ∑ ω : ValidSeq n k r T × (Fin T → Fin k), P ω * (r : ℝ) := by
            apply Finset.sum_le_sum
            intro ω _
            apply mul_le_mul_of_nonneg_left _ (hP.1 ω)
            exact_mod_cast canonExpert_mistakes_le ω.1
      _ = (r : ℝ) := by rw [← Finset.sum_mul, hP.2, one_mul]
  rw [herr_eq]
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hround t)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htot
  have hIG_mul := mul_le_mul_of_nonneg_left hsum_IG hscale_nonneg
  have hEq : (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * Real.log (n : ℝ) =
      (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) := by ring
  have _ : 0 < n := by omega
  linarith

end

section
open scoped Classical
open Filter Topology

-- Section 6: Finite-Matrix Von Neumann Minimax & Lemma 5 (Kuhn + Padding)

lemma isCompact_probSimplex (α : Type*) [Fintype α] :
    IsCompact { p : α → ℝ | IsProbDist p } := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : { p : α → ℝ | IsProbDist p } ⊆ Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro p hp a _
    exact ⟨hp.1 a, hp.le_one a⟩
  have hclosed : IsClosed { p : α → ℝ | IsProbDist p } := by
    have heq : { p : α → ℝ | IsProbDist p } =
        (⋂ a : α, { p : α → ℝ | (0 : ℝ) ≤ p a }) ∩ { p : α → ℝ | ∑ a : α, p a = 1 } := by
      ext p
      simp [IsProbDist]
    rw [heq]
    apply IsClosed.inter
    · exact isClosed_iInter (fun a => isClosed_le continuous_const (continuous_apply a))
    · exact isClosed_eq (continuous_finset_sum _ (fun a _ => continuous_apply a)) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

lemma max_add_zero_sq_le (x s : ℝ) : (max (x + s) 0) ^ 2 ≤ (max x 0 + s) ^ 2 := by
  by_cases h : x + s ≤ 0
  · rw [max_eq_right h]
    nlinarith
  · push_neg at h
    rw [max_eq_left (le_of_lt h)]
    have hx : x ≤ max x 0 := le_max_left x 0
    nlinarith

theorem vonNeumann_minimax {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (M : α → β → ℝ) (B : ℝ)
    (hbayes : ∀ μ : β → ℝ, IsProbDist μ → ∃ a : α, ∑ b : β, μ b * M a b ≤ B) :
    ∃ π : α → ℝ, IsProbDist π ∧ ∀ b : β, ∑ a : α, π a * M a b ≤ B := by
  let S : Set (α → ℝ) := { π : α → ℝ | IsProbDist π }
  have hS_comp : IsCompact S := isCompact_probSimplex α
  obtain ⟨a_init⟩ := ‹Nonempty α›
  have hS_ne : S.Nonempty := by
    refine ⟨fun a => if a = a_init then 1 else 0, ?_, ?_⟩
    · intro a; dsimp only; split_ifs <;> norm_num
    · simp
  let g : (α → ℝ) → ℝ := fun π => ∑ b : β, (max ((∑ a : α, π a * M a b) - B) 0) ^ 2
  have hg_cont : Continuous g := by
    apply continuous_finset_sum
    intro b _
    have hlin : Continuous (fun π : α → ℝ => (∑ a : α, π a * M a b) - B) :=
      (continuous_finset_sum _ (fun a _ => (continuous_apply a).mul continuous_const)).sub
        continuous_const
    exact (hlin.max continuous_const).pow 2
  obtain ⟨πstar, hπstar_mem, hπstar_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
  refine ⟨πstar, hπstar_mem, ?_⟩
  by_contra hnot
  push_neg at hnot
  obtain ⟨b₀, hb₀⟩ := hnot
  let vstar : β → ℝ := fun b => (∑ a : α, πstar a * M a b) - B
  let w : β → ℝ := fun b => max (vstar b) 0
  have hw_nonneg : ∀ b, 0 ≤ w b := fun b => le_max_right _ _
  have hw0_pos : 0 < w b₀ := by
    dsimp only [w, vstar]
    exact lt_of_lt_of_le (sub_pos.mpr hb₀) (le_max_left _ _)
  let E : ℝ := ∑ b : β, (w b) ^ 2
  let W : ℝ := ∑ b : β, w b
  have hE_pos : 0 < E := by
    have hle : (w b₀) ^ 2 ≤ E :=
      Finset.single_le_sum (fun b _ => sq_nonneg (w b)) (Finset.mem_univ b₀)
    nlinarith
  have hW_pos : 0 < W :=
    lt_of_lt_of_le hw0_pos (Finset.single_le_sum (fun b _ => hw_nonneg b) (Finset.mem_univ b₀))
  let μ : β → ℝ := fun b => w b / W
  have hμ : IsProbDist μ := by
    constructor
    · intro b; exact div_nonneg (hw_nonneg b) (le_of_lt hW_pos)
    · unfold μ
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact div_self (ne_of_gt hW_pos)
  obtain ⟨a₀, ha₀⟩ := hbayes μ hμ
  have hwM : ∑ b : β, w b * (M a₀ b - B) ≤ 0 := by
    have h1 : ∑ b : β, w b * M a₀ b ≤ W * B := by
      have hmul := mul_le_mul_of_nonneg_left ha₀ (le_of_lt hW_pos)
      rw [Finset.mul_sum] at hmul
      have hrew : ∑ b : β, W * (μ b * M a₀ b) = ∑ b : β, w b * M a₀ b := by
        apply Finset.sum_congr rfl
        intro b _
        dsimp only [μ]
        field_simp [ne_of_gt hW_pos]
      linarith
    have h2 : ∑ b : β, w b * (M a₀ b - B) = (∑ b : β, w b * M a₀ b) - W * B := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    linarith
  let π₁ : α → ℝ := fun a => if a = a₀ then 1 else 0
  have hπ₁ : IsProbDist π₁ := by
    constructor
    · intro a; dsimp only [π₁]; split_ifs <;> norm_num
    · simp [π₁]
  let d : β → ℝ := fun b => (M a₀ b - B) - vstar b
  let D : ℝ := ∑ b : β, (d b) ^ 2
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg (fun b _ => sq_nonneg (d b))
  let t : ℝ := min 1 (E / (D + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hE_pos (by linarith))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_div : t ≤ E / (D + 1) := min_le_right _ _
  let πt : α → ℝ := fun a => (1 - t) * πstar a + t * π₁ a
  have hπt_mem : πt ∈ S := by
    constructor
    · intro a
      dsimp only [πt]
      exact add_nonneg (mul_nonneg (by linarith) (hπstar_mem.1 a))
        (mul_nonneg (le_of_lt ht_pos) (hπ₁.1 a))
    · dsimp only [πt]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hπstar_mem.2, hπ₁.2]
      ring
  have hv_t : ∀ b : β, (∑ a : α, πt a * M a b) - B = vstar b + t * d b := by
    intro b
    have hsum : ∑ a : α, πt a * M a b =
        (1 - t) * (∑ a : α, πstar a * M a b) + t * M a₀ b := by
      dsimp only [πt]
      have h1 : ∀ a : α, ((1 - t) * πstar a + t * π₁ a) * M a b =
          (1 - t) * (πstar a * M a b) + t * (π₁ a * M a b) := fun a => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      simp [π₁]
    rw [hsum]
    dsimp only [vstar, d]
    ring
  have hwd : ∑ b : β, w b * d b ≤ -E := by
    have hws : ∀ b : β, w b * vstar b = (w b) ^ 2 := by
      intro b
      dsimp only [w]
      by_cases h : 0 ≤ vstar b
      · rw [max_eq_left h]; ring
      · push_neg at h; rw [max_eq_right (le_of_lt h)]; ring
    have heq : ∑ b : β, w b * d b = (∑ b : β, w b * (M a₀ b - B)) - E := by
      dsimp only [d, E]
      simp_rw [mul_sub, hws, Finset.sum_sub_distrib]
    linarith
  have hg_lt : g πt < g πstar := by
    have hle1 : g πt ≤ ∑ b : β, (w b + t * d b) ^ 2 := by
      dsimp only [g]
      apply Finset.sum_le_sum
      intro b _
      rw [hv_t b]
      exact max_add_zero_sq_le (vstar b) (t * d b)
    have hexp : ∑ b : β, (w b + t * d b) ^ 2 =
        E + 2 * t * (∑ b : β, w b * d b) + t ^ 2 * D := by
      have hsq : ∀ b : β, (w b + t * d b) ^ 2 =
          (w b) ^ 2 + 2 * t * (w b * d b) + t ^ 2 * (d b) ^ 2 := fun b => by ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have htD : t * D ≤ E := by
      have h1 : t * (D + 1) ≤ E := by
        have := mul_le_mul_of_nonneg_right ht_le_div (by linarith : 0 ≤ D + 1)
        rwa [div_mul_cancel₀ _ (by linarith : D + 1 ≠ 0)] at this
      nlinarith
    have hstrict : E + 2 * t * (∑ b : β, w b * d b) + t ^ 2 * D < E := by
      have h1 : 2 * t * (∑ b : β, w b * d b) ≤ -2 * t * E := by nlinarith
      have h2 : t ^ 2 * D ≤ t * E := by nlinarith
      nlinarith
    have hgstar : g πstar = E := rfl
    linarith
  have hmin : g πstar ≤ g πt := hπstar_min hπt_mem
  linarith

-- Universal product distribution cylinder marginal lemma (via Fintype.prod_sum)

lemma prod_dist_cylinder {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (q : ι → α → ℝ) (hq : ∀ i, ∑ a : α, q i a = 1)
    (S : Finset ι) (f : ι → α) :
    ∑ x ∈ Finset.univ.filter (fun x : ι → α => ∀ i ∈ S, x i = f i), ∏ i : ι, q i (x i) =
      ∏ i ∈ S, q i (f i) := by
  let g : ι → α → ℝ := fun i a => if i ∈ S then (if a = f i then q i a else 0) else q i a
  have hlhs : ∏ i : ι, ∑ a : α, g i a = ∏ i ∈ S, q i (f i) := by
    have hterm : ∀ i : ι, ∑ a : α, g i a = if i ∈ S then q i (f i) else 1 := by
      intro i
      dsimp only [g]
      split_ifs with hi
      · simp
      · exact hq i
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext i; simp
  have hrhs : ∑ x : ι → α, ∏ i : ι, g i (x i) =
      ∑ x ∈ Finset.univ.filter (fun x : ι → α => ∀ i ∈ S, x i = f i), ∏ i : ι, q i (x i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hall : ∀ i ∈ S, x i = f i
    · rw [if_pos hall]
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [g]
      split_ifs with hi hxf
      · rfl
      · exact absurd (hall i hi) hxf
      · rfl
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨i₀, hi₀, hne⟩ := hall
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      simp [g, hi₀, hne]
  rw [← hrhs, ← Fintype.prod_sum, hlhs]

-- Horizon-T finite deterministic strategy space

abbrev HistUpTo (n k T : ℕ) := Σ t : Fin T, Hist n k t.1
abbrev DetStrat (n k T : ℕ) := (h : HistUpTo n k T) → Fin k

def DetStrat.toDetLearner {n k T : ℕ} (hk0 : 0 < k) (A : DetStrat n k T) : DetLearner n k :=
  fun t h => if ht : t < T then A ⟨⟨t, ht⟩, h⟩ else ⟨0, hk0⟩

lemma detTraj_toDetLearner_eq_iff {n k T : ℕ} (hk0 : 0 < k) (A : DetStrat n k T)
    (s : Seq n k T) (yhat : Fin T → Fin k) :
    detTraj (A.toDetLearner hk0) s = yhat ↔
      ∀ t : Fin T, A ⟨t, obsHist s yhat t⟩ = yhat t := by
  rw [detTraj_eq_iff]
  apply forall_congr'
  intro t
  simp [DetStrat.toDetLearner, t.2]

-- Step 1: Behavioral → mixed product measure on DetStrat n k T

noncomputable def prodMixed {n k T : ℕ} (B : BehavioralLearner n k) (A : DetStrat n k T) : ℝ :=
  ∏ h : HistUpTo n k T, B.prob h.1.1 h.2 (A h)

lemma isProbDist_prodMixed {n k T : ℕ} (hk0 : 0 < k) (B : BehavioralLearner n k) :
    IsProbDist (prodMixed (T := T) B) := by
  constructor
  · intro A
    exact Finset.prod_nonneg (fun h _ => (B.isProb h.1.1 h.2).1 (A h))
  · have hcyl := prod_dist_cylinder (ι := HistUpTo n k T) (α := Fin k)
      (fun h y => B.prob h.1.1 h.2 y) (fun h => (B.isProb h.1.1 h.2).2)
      ∅ (fun _ => ⟨0, hk0⟩)
    simpa [prodMixed] using hcyl

lemma prodMixed_traj_prob {n k T : ℕ} (hk0 : 0 < k) (B : BehavioralLearner n k)
    (s : Seq n k T) (yhat : Fin T → Fin k) :
    ∑ A ∈ Finset.univ.filter (fun A : DetStrat n k T => detTraj (A.toDetLearner hk0) s = yhat),
        prodMixed B A =
      behavioralTrajProb B s yhat := by
  let S : Finset (HistUpTo n k T) :=
    Finset.univ.image (fun t : Fin T => (⟨t, obsHist s yhat t⟩ : HistUpTo n k T))
  let f : HistUpTo n k T → Fin k := fun h => yhat h.1
  have hfilt : Finset.univ.filter (fun A : DetStrat n k T => detTraj (A.toDetLearner hk0) s = yhat) =
      Finset.univ.filter (fun A : DetStrat n k T => ∀ h ∈ S, A h = f h) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, detTraj_toDetLearner_eq_iff,
      Finset.mem_image, S, f]
    constructor
    · intro hall h ⟨t, ht⟩
      subst ht
      exact hall t
    · intro hall t
      exact hall ⟨t, obsHist s yhat t⟩ ⟨t, rfl⟩
  rw [hfilt]
  unfold prodMixed
  rw [prod_dist_cylinder (fun h y => B.prob h.1.1 h.2 y) (fun h => (B.isProb h.1.1 h.2).2) S f]
  have hinj : Function.Injective (fun t : Fin T => (⟨t, obsHist s yhat t⟩ : HistUpTo n k T)) := by
    intro t1 t2 heq
    exact congrArg Sigma.fst heq
  rw [Finset.prod_image (fun t1 _ t2 _ h => hinj h)]
  rfl

lemma prodMixed_expected_mistakes {n k T : ℕ} (hk0 : 0 < k) (B : BehavioralLearner n k)
    (s : Seq n k T) :
    ∑ A : DetStrat n k T, prodMixed B A * (detMistakes (A.toDetLearner hk0) s : ℝ) =
      behavioralErr B s := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : DetStrat n k T => detTraj (A.toDetLearner hk0) s)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  unfold behavioralErr
  apply Finset.sum_congr rfl
  intro yhat _
  have hconst : ∑ A ∈ Finset.univ.filter (fun A : DetStrat n k T =>
      detTraj (A.toDetLearner hk0) s = yhat),
      prodMixed B A * (detMistakes (A.toDetLearner hk0) s : ℝ) =
      (∑ A ∈ Finset.univ.filter (fun A : DetStrat n k T =>
        detTraj (A.toDetLearner hk0) s = yhat), prodMixed B A) * (trajMistakes s yhat : ℝ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A hA
    have htr := (Finset.mem_filter.mp hA).2
    unfold detMistakes
    rw [htr]
  rw [hconst, prodMixed_traj_prob hk0 B s yhat]

-- Step 3: Kuhn mixed → behavioral conversion on DetStrat n k T

def histPrefix {n k t : ℕ} (h : Hist n k t) (j : Fin t) : Hist n k j.1 :=
  (fun i : Fin j.1 => h.1 ⟨i.1, lt_trans i.2 j.2⟩, (h.1 j).1)

noncomputable def consistentSet {n k T : ℕ} (t : Fin T) (h : Hist n k t.1) :
    Finset (DetStrat n k T) :=
  Finset.univ.filter (fun A : DetStrat n k T =>
    ∀ j : Fin t.1, A ⟨⟨j.1, lt_trans j.2 t.2⟩, histPrefix h j⟩ = (h.1 j).2.1)

noncomputable def kuhnLearner {n k T : ℕ} (hk0 : 0 < k) {π : DetStrat n k T → ℝ}
    (hπ : IsProbDist π) : BehavioralLearner n k := by
  refine
    { prob := fun t h =>
        if ht : t < T then
          let E := consistentSet (T := T) ⟨t, ht⟩ h
          let mE := ∑ A ∈ E, π A
          if 0 < mE then
            fun y => (∑ A ∈ E.filter (fun A => A ⟨⟨t, ht⟩, h⟩ = y), π A) / mE
          else
            unifDist
        else
          unifDist
      isProb := ?_ }
  intro t h
  dsimp only
  split_ifs with ht hmE
  · constructor
    · intro y
      exact div_nonneg (Finset.sum_nonneg (fun A _ => hπ.1 A)) (le_of_lt hmE)
    · simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      have hpart : ∑ y : Fin k, ∑ A ∈ (consistentSet (T := T) ⟨t, ht⟩ h).filter
          (fun A => A ⟨⟨t, ht⟩, h⟩ = y), π A = ∑ A ∈ consistentSet (T := T) ⟨t, ht⟩ h, π A :=
        Finset.sum_fiberwise_of_maps_to (g := fun A : DetStrat n k T => A ⟨⟨t, ht⟩, h⟩)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _
      rw [hpart]
      exact div_self (ne_of_gt hmE)
  · exact isProbDist_unifDist hk0
  · exact isProbDist_unifDist hk0

lemma kuhnLearner_prefixProb {n k T : ℕ} (hk0 : 0 < k) {π : DetStrat n k T → ℝ}
    (hπ : IsProbDist π) (s : Seq n k T) :
    ∀ (t : ℕ) (ht : t ≤ T) (ypre : Fin t → Fin k),
      prefixProb (kuhnLearner hk0 hπ) s ht ypre =
        ∑ A ∈ Finset.univ.filter (fun A : DetStrat n k T =>
          ∀ j : Fin t, A ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, obsHistPrefix s ht ypre j⟩ = ypre j),
          π A
  | 0, ht, ypre => by
      rw [prefixProb_zero]
      have hall : Finset.univ.filter (fun A : DetStrat n k T =>
          ∀ j : Fin 0, A ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, obsHistPrefix s ht ypre j⟩ = ypre j) =
          Finset.univ := by
        ext A; simp
      rw [hall, hπ.2]
  | t + 1, ht, ypre => by
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      let ypre' : Fin t → Fin k := fun j => ypre ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      let ylast : Fin k := ypre ⟨t, Nat.lt_succ_self t⟩
      have hypre_eq : ypre = extendPrefix ypre' ylast := by
        funext j
        dsimp only [extendPrefix, ypre', ylast]
        split_ifs with hj
        · rfl
        · congr 1; ext; have := j.2; dsimp only; omega
      rw [hypre_eq, prefixProb_extend (kuhnLearner hk0 hπ) s ht ypre' ylast]
      rw [kuhnLearner_prefixProb hk0 hπ s t ht' ypre']
      let h : Hist n k t := (obsPastPrefix s ht' ypre', (s ⟨t, ht⟩).1)
      let E := consistentSet (T := T) ⟨t, ht⟩ h
      have hE_eq : Finset.univ.filter (fun A : DetStrat n k T =>
          ∀ j : Fin t, A ⟨⟨j.1, lt_of_lt_of_le j.2 ht'⟩, obsHistPrefix s ht' ypre' j⟩ = ypre' j) =
          E := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, consistentSet, h]
        apply forall_congr'
        intro j
        rfl
      have hE_next : E.filter (fun A : DetStrat n k T => A ⟨⟨t, ht⟩, h⟩ = ylast) =
          Finset.univ.filter (fun A : DetStrat n k T =>
            ∀ j : Fin (t + 1),
              A ⟨⟨j.1, lt_of_lt_of_le j.2 ht⟩, obsHistPrefix s ht (extendPrefix ypre' ylast) j⟩ =
                extendPrefix ypre' ylast j) := by
        have hhist_lt : ∀ j : Fin t,
            obsHistPrefix s ht (extendPrefix ypre' ylast) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
              obsHistPrefix s ht' ypre' j := by
          intro j; unfold obsHistPrefix; congr 1
          exact obsPastPrefix_congr s _ (funext fun i => extendPrefix_lt ypre' ylast ⟨i.1, lt_trans i.2 j.2⟩)
        have hhist_last : obsHistPrefix s ht (extendPrefix ypre' ylast) ⟨t, Nat.lt_succ_self t⟩ = h := by
          unfold obsHistPrefix h; congr 1
          exact obsPastPrefix_congr s _ (funext fun i => extendPrefix_lt ypre' ylast i)
        ext A
        rw [← hE_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hprev, hcur⟩ j
          by_cases hj : j.1 < t
          · have hjeq : j = ⟨j.1, Nat.lt_succ_of_lt hj⟩ := by ext; rfl
            rw [hjeq, extendPrefix_lt ypre' ylast ⟨j.1, hj⟩, hhist_lt ⟨j.1, hj⟩]
            exact hprev ⟨j.1, hj⟩
          · have hjt : j.1 = t := by have := j.2; omega
            cases j with
            | mk jv jlt =>
              dsimp only at hjt; subst hjt
              rw [extendPrefix_last, hhist_last]; exact hcur
        · intro hall
          refine ⟨fun j => ?_, ?_⟩
          · have hstep := hall ⟨j.1, Nat.lt_succ_of_lt j.2⟩
            rwa [extendPrefix_lt, hhist_lt j] at hstep
          · have hstep := hall ⟨t, Nat.lt_succ_self t⟩
            rwa [extendPrefix_last, hhist_last] at hstep
      rw [hE_eq, ← hE_next]
      have hkuhn_val : (kuhnLearner hk0 hπ).prob t h ylast =
          if 0 < ∑ A ∈ E, π A then
            (∑ A ∈ E.filter (fun A => A ⟨⟨t, ht⟩, h⟩ = ylast), π A) / (∑ A ∈ E, π A)
          else unifDist ylast := by
        unfold kuhnLearner
        dsimp only
        rw [dif_pos (Nat.lt_of_succ_le ht)]
        split_ifs <;> rfl
      rw [hkuhn_val]
      by_cases hmE : 0 < ∑ A ∈ E, π A
      · rw [if_pos hmE]
        exact mul_div_cancel₀ _ (ne_of_gt hmE)
      · rw [if_neg hmE]
        have hmE0 : ∑ A ∈ E, π A = 0 :=
          le_antisymm (not_lt.mp hmE) (Finset.sum_nonneg (fun A _ => hπ.1 A))
        have hsub0 : ∑ A ∈ E.filter (fun A => A ⟨⟨t, ht⟩, h⟩ = ylast), π A = 0 := by
          apply le_antisymm _ (Finset.sum_nonneg (fun A _ => hπ.1 A))
          calc
            ∑ A ∈ E.filter (fun A => A ⟨⟨t, ht⟩, h⟩ = ylast), π A
                ≤ ∑ A ∈ E, π A :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun A _ _ => hπ.1 A)
            _ = 0 := hmE0
        rw [hmE0, zero_mul, hsub0]

lemma kuhnLearner_expected_mistakes {n k T : ℕ} (hk0 : 0 < k) {π : DetStrat n k T → ℝ}
    (hπ : IsProbDist π) (s : Seq n k T) :
    behavioralErr (kuhnLearner hk0 hπ) s =
      ∑ A : DetStrat n k T, π A * (detMistakes (A.toDetLearner hk0) s : ℝ) := by
  have htraj : ∀ yhat : Fin T → Fin k,
      behavioralTrajProb (kuhnLearner hk0 hπ) s yhat =
        ∑ A ∈ Finset.univ.filter (fun A : DetStrat n k T =>
          detTraj (A.toDetLearner hk0) s = yhat), π A := by
    intro yhat
    rw [← prefixProb_full, kuhnLearner_prefixProb hk0 hπ s T (le_refl T) yhat]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, detTraj_toDetLearner_eq_iff]
    rfl
  unfold behavioralErr
  simp_rw [htraj]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : DetStrat n k T => detTraj (A.toDetLearner hk0) s)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro yhat _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A hA
  have htr := (Finset.mem_filter.mp hA).2
  unfold detMistakes
  rw [htr]

-- Step 4: Padding shorter sequences L ≤ T

def padSeq {n k L T : ℕ} (hk0 : 0 < k) (s : Seq n k L) : Seq n k T :=
  fun t => if ht : t.1 < L then s ⟨t.1, ht⟩ else (fun _ => ⟨0, hk0⟩, ⟨0, hk0⟩)

lemma isValidSeq_padSeq {n k r L T : ℕ} (hk0 : 0 < k) {s : Seq n k L}
    (hs : IsValidSeq n k r s) :
    IsValidSeq n k r (padSeq (T := T) hk0 s) := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨i, le_trans ?_ hi⟩
  unfold expertMistakes
  have h1 : (Finset.univ.filter (fun t : Fin T => (padSeq hk0 s t).1 i ≠ (padSeq hk0 s t).2)).card ≤
      ((Finset.univ.filter (fun j : Fin L => (s j).1 i ≠ (s j).2)).image Fin.val).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, padSeq] at ht
      have hlt : t.1 < L := by
        by_contra hnot
        simp [hnot] at ht
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨t.1, hlt⟩, ?_, rfl⟩
      simpa [hlt] using ht
    · intro t1 _ t2 _ heq
      exact Fin.ext heq
  have h2 : ((Finset.univ.filter (fun j : Fin L => (s j).1 i ≠ (s j).2)).image Fin.val).card =
      (Finset.univ.filter (fun j : Fin L => (s j).1 i ≠ (s j).2)).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  omega

lemma behavioralErr_le_padSeq {n k L T : ℕ} (hk0 : 0 < k) (hLT : L ≤ T)
    (A : BehavioralLearner n k) (s : Seq n k L) :
    behavioralErr A s ≤ behavioralErr A (padSeq (T := T) hk0 s) := by
  unfold behavioralErr
  have hgrp : ∑ yhat : Fin T → Fin k,
      behavioralTrajProb A (padSeq hk0 s) yhat * (trajMistakes (padSeq hk0 s) yhat : ℝ) =
      ∑ ypre : Fin L → Fin k,
        ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k =>
          (fun j : Fin L => yhat ⟨j.1, lt_of_lt_of_le j.2 hLT⟩) = ypre),
          behavioralTrajProb A (padSeq hk0 s) yhat * (trajMistakes (padSeq hk0 s) yhat : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to
      (g := fun yhat : Fin T → Fin k => (fun j : Fin L => yhat ⟨j.1, lt_of_lt_of_le j.2 hLT⟩))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _) _).symm
  rw [hgrp]
  apply Finset.sum_le_sum
  intro ypre _
  have hpref_eq : prefixProb A (padSeq hk0 s) hLT ypre = behavioralTrajProb A s ypre := by
    unfold prefixProb behavioralTrajProb
    apply Finset.prod_congr rfl
    intro j _
    have hhist : obsHistPrefix (padSeq (T := T) hk0 s) hLT ypre j = obsHist s ypre j := by
      unfold obsHistPrefix obsHist obsPast obsPastPrefix
      apply Prod.ext
      · funext i
        have hi : i.1 < L := lt_trans i.2 j.2
        simp only [padSeq, hi, dite_true]
      · simp only [padSeq, j.2, dite_true]
    rw [hhist]
  have hsum_prob := sum_behavioralTrajProb_prefix A (padSeq (T := T) hk0 s) (T - L) L (by omega) ypre
  rw [← hpref_eq, ← hsum_prob, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro yhat hyhat
  have hypre : (fun j : Fin L => yhat ⟨j.1, lt_of_lt_of_le j.2 hLT⟩) = ypre :=
    (Finset.mem_filter.mp hyhat).2
  apply mul_le_mul_of_nonneg_left _ (behavioralTrajProb_nonneg A _ yhat)
  have hcard : trajMistakes s ypre ≤ trajMistakes (padSeq hk0 s) yhat := by
    unfold trajMistakes
    apply Finset.card_le_card_of_injOn (fun j : Fin L => (⟨j.1, lt_of_lt_of_le j.2 hLT⟩ : Fin T))
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hyj : yhat ⟨j.1, lt_of_lt_of_le j.2 hLT⟩ = ypre j := congrFun hypre j
      rw [hyj]
      simpa [padSeq, j.2] using hj
    · intro j1 _ j2 _ heq
      have hval : j1.1 = j2.1 := congrArg (Fin.val (n := T)) heq
      exact Fin.ext hval
  exact_mod_cast hcard

-- Lemma 5: Finite-Horizon Minimax Bound (with Kuhn conversion and length ≤ T padding)

theorem finite_horizon_minimax_bound {n k r T : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ A : BehavioralLearner n k, ∀ L : ℕ, L ≤ T → ∀ s : ValidSeq n k r L,
      behavioralErr A s.1 ≤
        (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ) := by
  have hk0 : 0 < k := by omega
  let B : ℝ := (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ)
  let M : DetStrat n k T → ValidSeq n k r T → ℝ :=
    fun A s => (detMistakes (A.toDetLearner hk0) s.1 : ℝ)
  haveI : Nonempty (DetStrat n k T) := ⟨fun _ => ⟨0, hk0⟩⟩
  have hbayes : ∀ μ : ValidSeq n k r T → ℝ, IsProbDist μ →
      ∃ A : DetStrat n k T, ∑ s : ValidSeq n k r T, μ s * M A s ≤ B := by
    intro μ hμ
    obtain ⟨Bμ, hBμ⟩ := finite_horizon_bayesian_bound (T := T) hk hkn hμ
    let πμ := prodMixed (T := T) Bμ
    have hπμ : IsProbDist πμ := isProbDist_prodMixed hk0 Bμ
    have havg : ∑ A : DetStrat n k T, πμ A * (∑ s : ValidSeq n k r T, μ s * M A s) ≤ B := by
      have hswap : ∑ A : DetStrat n k T, πμ A * (∑ s : ValidSeq n k r T, μ s * M A s) =
          ∑ s : ValidSeq n k r T, μ s * (∑ A : DetStrat n k T, πμ A * M A s) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro A _
        ring
      rw [hswap]
      have hinner : ∀ s : ValidSeq n k r T, ∑ A : DetStrat n k T, πμ A * M A s = behavioralErr Bμ s.1 :=
        fun s => prodMixed_expected_mistakes hk0 Bμ s.1
      simp_rw [hinner]
      exact hBμ
    by_contra hnot
    push_neg at hnot
    have hstrict : B < ∑ A : DetStrat n k T, πμ A * (∑ s : ValidSeq n k r T, μ s * M A s) := by
      have h1 : B = ∑ A : DetStrat n k T, πμ A * B := by rw [← Finset.sum_mul, hπμ.2, one_mul]
      rw [h1]
      have hex : ∃ A₀ : DetStrat n k T, 0 < πμ A₀ := by
        by_contra hall0
        push_neg at hall0
        have hsum0 : ∑ A : DetStrat n k T, πμ A = 0 :=
          Finset.sum_eq_zero (fun A _ => le_antisymm (hall0 A) (hπμ.1 A))
        linarith [hπμ.2]
      obtain ⟨A₀, hA₀⟩ := hex
      apply Finset.sum_lt_sum
      · intro A _
        exact mul_le_mul_of_nonneg_left (le_of_lt (hnot A)) (hπμ.1 A)
      · exact ⟨A₀, Finset.mem_univ A₀, mul_lt_mul_of_pos_left (hnot A₀) hA₀⟩
    linarith
  obtain ⟨π, hπ, hπ_bound⟩ := vonNeumann_minimax M B hbayes
  refine ⟨kuhnLearner hk0 hπ, ?_⟩
  intro L hLT s
  let spad : ValidSeq n k r T := ⟨padSeq hk0 s.1, isValidSeq_padSeq hk0 s.2⟩
  calc
    behavioralErr (kuhnLearner hk0 hπ) s.1
        ≤ behavioralErr (kuhnLearner hk0 hπ) spad.1 :=
          behavioralErr_le_padSeq hk0 hLT (kuhnLearner hk0 hπ) s.1
    _ = ∑ A : DetStrat n k T, π A * M A spad := kuhnLearner_expected_mistakes hk0 hπ spad.1
    _ ≤ B := hπ_bound spad

-- Section 7: Lemma 6 (Extension to Unbounded Finite Horizon via Compactness)

theorem unbounded_horizon_behavioral_upper_bound {n k r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ A : BehavioralLearner n k, ∀ T : ℕ, ∀ s : ValidSeq n k r T,
      behavioralErr A s.1 ≤
        (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ) := by
  let B : ℝ := (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ)
  choose AT hAT using fun T : ℕ => finite_horizon_minimax_bound (n := n) (k := k) (r := r) (T := T) hk hkn
  let X := AllHist n k → Fin k → ℝ
  let K : Set X := Set.pi Set.univ (fun _ : AllHist n k => { p : Fin k → ℝ | IsProbDist p })
  have hK_comp : IsCompact K := isCompact_univ_pi (fun _ => isCompact_probSimplex (Fin k))
  haveI : Countable (AllHist n k) := inferInstance
  have hK_seq : IsSeqCompact K := hK_comp.isSeqCompact
  let seq : ℕ → X := fun T h => (AT T).prob h.1 h.2
  have hseq_mem : ∀ T : ℕ, seq T ∈ K := fun T h _ => (AT T).isProb h.1 h.2
  obtain ⟨aStar, haStar_mem, φ, hφ_mono, hφ_tendsto⟩ := hK_seq hseq_mem
  let Astar : BehavioralLearner n k :=
    { prob := fun t h => aStar ⟨t, h⟩
      isProb := fun t h => haStar_mem ⟨t, h⟩ trivial }
  refine ⟨Astar, ?_⟩
  intro L s
  have hcoord : ∀ (t : Fin L) (h : Hist n k t.1) (y : Fin k),
      Tendsto (fun m => (AT (φ m)).prob t.1 h y) atTop (nhds (Astar.prob t.1 h y)) := by
    intro t h y
    have h1 := (tendsto_pi_nhds.mp hφ_tendsto) ⟨t.1, h⟩
    exact (tendsto_pi_nhds.mp h1) y
  have herr_tendsto :
      Tendsto (fun m => behavioralErr (AT (φ m)) s.1) atTop (nhds (behavioralErr Astar s.1)) := by
    unfold behavioralErr
    apply tendsto_finset_sum
    intro yhat _
    refine (Tendsto.mul ?_ tendsto_const_nhds)
    unfold behavioralTrajProb
    apply tendsto_finset_prod
    intro t _
    exact hcoord t (obsHist s.1 yhat t) (yhat t)
  have hevent : ∀ᶠ m in atTop, behavioralErr (AT (φ m)) s.1 ≤ B := by
    filter_upwards [Filter.eventually_ge_atTop L] with m hm
    exact hAT (φ m) L (le_trans hm (hφ_mono.id_le m)) s
  exact le_of_tendsto herr_tendsto hevent

theorem minimaxMistakes_le_upper_bound {n k r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    minimaxMistakes n k r ≤
      (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ) := by
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨A, hA⟩ := unbounded_horizon_behavioral_upper_bound (n := n) (k := k) (r := r) hk hkn
  let B : ℝ := (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ)
  have hmem : B ∈ { v : ℝ | ∃ L : RandLearner n k, ∀ T (s : ValidSeq n k r T), L.expectedMistakes s.1 ≤ v } := by
    refine ⟨A.toRandLearner, fun T s => ?_⟩
    rw [BehavioralLearner.toRandLearner_expectedMistakes]
    exact hA T s
  have hbdd : BddBelow { v : ℝ | ∃ L : RandLearner n k, ∀ T (s : ValidSeq n k r T), L.expectedMistakes s.1 ≤ v } := by
    refine ⟨0, ?_⟩
    rintro v ⟨L, hL⟩
    exact le_trans (L.expectedMistakes_nonneg (constValidSeq (r := r) (T := 0) hn0 hk0).1)
      (hL 0 (constValidSeq hn0 hk0))
  exact csInf_le hbdd hmem

end

section
open scoped Classical
open MeasureTheory

-- Section 8: Lemma 7 (Matching Lower Bound) and Main Theorem 1

-- Yao / Tonelli lower bound against any general randomized learner

lemma yao_lower_bound {n k r T : ℕ} (L : RandLearner n k)
    {α : Type*} [Fintype α] [Nonempty α] (seqOf : α → ValidSeq n k r T) (B : ℝ)
    (hdet : ∀ A : DetLearner n k,
      B ≤ (∑ a : α, (detMistakes A (seqOf a).1 : ℝ)) / (Fintype.card α : ℝ)) :
    ∃ s : ValidSeq n k r T, B ≤ L.expectedMistakes s.1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have havg : B ≤ (∑ a : α, L.expectedMistakes (seqOf a).1) / (Fintype.card α : ℝ) := by
    have hsum_int : (∑ a : α, L.expectedMistakes (seqOf a).1) / (Fintype.card α : ℝ) =
        ∫ ω, ((∑ a : α, (detMistakes (L.strat ω) (seqOf a).1 : ℝ)) / (Fintype.card α : ℝ)) ∂L.P := by
      unfold RandLearner.expectedMistakes
      rw [← integral_finset_sum _ (fun a _ => L.integrable_mistakes (seqOf a).1), ← integral_div]
    rw [hsum_int]
    have hconst : B = ∫ _ω : L.Ω, B ∂L.P := by
      rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    rw [hconst]
    refine integral_mono (integrable_const B) ?_ (fun ω => hdet (L.strat ω))
    exact (integrable_finset_sum _ (fun a _ => L.integrable_mistakes (seqOf a).1)).div_const _
  by_contra hnot
  push_neg at hnot
  have hlt : ∑ a : α, L.expectedMistakes (seqOf a).1 < ∑ _a : α, B := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    exact Finset.sum_lt_sum (fun a _ => le_of_lt (hnot (seqOf a)))
      ⟨a₀, Finset.mem_univ a₀, hnot (seqOf a₀)⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hlt_div : (∑ a : α, L.expectedMistakes (seqOf a).1) / (Fintype.card α : ℝ) < B := by
    rw [div_lt_iff₀ hcard_pos]
    linarith
  linarith

-- Coordinate swap involution for double-counting over product index sets

def swapAtEquiv {ι α : Type*} [DecidableEq ι] (j : ι) : (ι → α) × α ≃ (ι → α) × α where
  toFun p := (Function.update p.1 j p.2, p.1 j)
  invFun p := (Function.update p.1 j p.2, p.1 j)
  left_inv p := by
    ext x
    · by_cases hx : x = j
      · subst hx; simp
      · simp [hx]
    · simp
  right_inv p := by
    ext x
    · by_cases hx : x = j
      · subst hx; simp
      · simp [hx]
    · simp

lemma sum_update_eq {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (j : ι) (F : (ι → α) → ℝ) :
    ∑ f : ι → α, ∑ y : α, F (Function.update f j y) =
      (Fintype.card α : ℝ) * ∑ f : ι → α, F f := by
  rw [← Fintype.sum_prod_type (f := fun p : (ι → α) × α => F (Function.update p.1 j p.2))]
  have hswap := Fintype.sum_equiv (swapAtEquiv (α := α) j)
    (fun p : (ι → α) × α => F (Function.update p.1 j p.2))
    (fun p : (ι → α) × α => F p.1)
    (fun _ => rfl)
  rw [hswap, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

-- Causality of deterministic trajectories

lemma detTraj_congr_of_lt {n k T : ℕ} (A : DetLearner n k) (s₁ s₂ : Seq n k T) :
    ∀ (m : ℕ) (hm : m < T),
      (∀ j : Fin T, j.1 < m → s₁ j = s₂ j) → (s₁ ⟨m, hm⟩).1 = (s₂ ⟨m, hm⟩).1 →
        detTraj A s₁ ⟨m, hm⟩ = detTraj A s₂ ⟨m, hm⟩ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hlt hx
    have h1 := (detTraj_eq_iff A s₁ (detTraj A s₁)).mp rfl ⟨m, hm⟩
    have h2 := (detTraj_eq_iff A s₂ (detTraj A s₂)).mp rfl ⟨m, hm⟩
    rw [← h1, ← h2]
    congr 1
    unfold obsHist obsPast obsPastPrefix
    apply Prod.ext
    · funext j
      have hj : j.1 < m := j.2
      have hjT : j.1 < T := lt_trans hj hm
      have hsj : s₁ ⟨j.1, hjT⟩ = s₂ ⟨j.1, hjT⟩ := hlt ⟨j.1, hjT⟩ hj
      have htr : detTraj A s₁ ⟨j.1, hjT⟩ = detTraj A s₂ ⟨j.1, hjT⟩ :=
        ih j.1 hj hjT (fun i hi => hlt i (lt_trans hi hj)) (congrArg Prod.fst hsj)
      simp only [hsj, htr]
    · exact hx

-- Tail-sum counting lemma for the phase-m first-hit time τ(y)

def firstHit {k : ℕ} (g : Fin k → Fin k) (y : Fin k) : ℕ :=
  if h : (Finset.univ.filter (fun j : Fin k => g j = y)).Nonempty then
    ((Finset.univ.filter (fun j : Fin k => g j = y)).min' h).1
  else k

lemma firstHit_le {k : ℕ} (g : Fin k → Fin k) (y : Fin k) : firstHit g y ≤ k := by
  unfold firstHit
  split_ifs with h
  · exact le_of_lt ((Finset.univ.filter (fun j : Fin k => g j = y)).min' h).2
  · exact le_refl k

lemma g_ne_of_lt_firstHit {k : ℕ} (g : Fin k → Fin k) (y : Fin k) (j : Fin k)
    (hj : j.1 < firstHit g y) : g j ≠ y := by
  intro heq
  have hne : (Finset.univ.filter (fun i : Fin k => g i = y)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩⟩
  have hmin : ((Finset.univ.filter (fun i : Fin k => g i = y)).min' hne) ≤ j :=
    Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
  have hval : firstHit g y = ((Finset.univ.filter (fun i : Fin k => g i = y)).min' hne).1 := by
    simp [firstHit, hne]
  have hle : firstHit g y ≤ j.1 := by rw [hval]; exact hmin
  omega

lemma exists_le_of_firstHit_le {k : ℕ} (g : Fin k → Fin k) (y : Fin k) (j : Fin k)
    (hle : firstHit g y ≤ j.1) : ∃ i : Fin k, i.1 ≤ j.1 ∧ g i = y := by
  have hlt : firstHit g y < k := lt_of_le_of_lt hle j.2
  have hne : (Finset.univ.filter (fun i : Fin k => g i = y)).Nonempty := by
    by_contra h
    have : firstHit g y = k := by simp [firstHit, h]
    omega
  let i0 := (Finset.univ.filter (fun i : Fin k => g i = y)).min' hne
  have hi0_mem : i0 ∈ Finset.univ.filter (fun i : Fin k => g i = y) := Finset.min'_mem _ hne
  have hval : firstHit g y = i0.1 := by simp [firstHit, hne, i0]
  exact ⟨i0, by omega, (Finset.mem_filter.mp hi0_mem).2⟩

lemma sum_lt_card_eq {k m : ℕ} (hm : m ≤ k) :
    (m : ℝ) = ∑ j : Fin k, (if j.1 < m then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  have heq : (Finset.univ.filter (fun j : Fin k => j.1 < m)).image Fin.val = Finset.range m := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hj, h⟩ => h ▸ hj, fun hq => ⟨⟨q, lt_of_lt_of_le hq hm⟩, hq, rfl⟩⟩
  have hcard : (Finset.univ.filter (fun j : Fin k => j.1 < m)).card = m := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
  exact_mod_cast hcard.symm

lemma sum_firstHit_ge {k : ℕ} (g : Fin k → Fin k) :
    ((k : ℝ) * ((k : ℝ) - 1)) / 2 ≤ ∑ y : Fin k, (firstHit g y : ℝ) := by
  have htail : ∀ y : Fin k, (firstHit g y : ℝ) =
      ∑ j : Fin k, (if j.1 < firstHit g y then (1 : ℝ) else 0) :=
    fun y => sum_lt_card_eq (firstHit_le g y)
  simp_rw [htail]
  rw [Finset.sum_comm]
  have hper_j : ∀ j : Fin k,
      ((k : ℝ) - 1 - (j.1 : ℝ)) ≤ ∑ y : Fin k, (if j.1 < firstHit g y then (1 : ℝ) else 0) := by
    intro j
    rw [Finset.sum_boole]
    have hcomp : (Finset.univ.filter (fun y : Fin k => j.1 < firstHit g y)).card +
        (Finset.univ.filter (fun y : Fin k => firstHit g y ≤ j.1)).card = k := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin k)))
        (p := fun y : Fin k => j.1 < firstHit g y)
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hsub : Finset.univ.filter (fun y : Fin k => firstHit g y ≤ j.1) ⊆
        (Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1)).image g := by
      intro y hy
      obtain ⟨i, hi, hgi⟩ := exists_le_of_firstHit_le g y j (Finset.mem_filter.mp hy).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hgi⟩
    have hcard_le : (Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1)).card = j.1 + 1 := by
      have heq : (Finset.univ.filter (fun i : Fin k => i.1 ≤ j.1)).image Fin.val =
          Finset.range (j.1 + 1) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro hm; exact ⟨⟨m, by omega⟩, by dsimp only; omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    have hbad : (Finset.univ.filter (fun y : Fin k => firstHit g y ≤ j.1)).card ≤ j.1 + 1 :=
      le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq hcard_le))
    have hnat : k ≤ (Finset.univ.filter (fun y : Fin k => j.1 < firstHit g y)).card + (j.1 + 1) := by
      omega
    have hreal : (k : ℝ) ≤ ((Finset.univ.filter (fun y : Fin k => j.1 < firstHit g y)).card : ℝ) +
        ((j.1 : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hsum_j : ∑ j : Fin k, ((k : ℝ) - 1 - (j.1 : ℝ)) = ((k : ℝ) * ((k : ℝ) - 1)) / 2 := by
    have hrev : ∑ j : Fin k, ((k : ℝ) - 1 - (j.1 : ℝ)) = ∑ j : Fin k, (j.1 : ℝ) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ ?_
      intro j
      have hval : (Fin.revPerm j).1 = k - 1 - j.1 := by
        change (j.rev).1 = k - 1 - j.1
        rw [Fin.val_rev]
        omega
      rw [hval]
      have hle : j.1 ≤ k - 1 := by omega
      have hk1 : 1 ≤ k := by omega
      rw [Nat.cast_sub hle, Nat.cast_sub hk1, Nat.cast_one]
    have hadd : ∑ j : Fin k, ((k : ℝ) - 1 - (j.1 : ℝ)) + ∑ j : Fin k, (j.1 : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ j : Fin k, ((k : ℝ) - 1 - (j.1 : ℝ)) + (j.1 : ℝ) = (k : ℝ) - 1 :=
        fun _ => by ring
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  calc
    ((k : ℝ) * ((k : ℝ) - 1)) / 2 = ∑ j : Fin k, ((k : ℝ) - 1 - (j.1 : ℝ)) := hsum_j.symm
    _ ≤ ∑ j : Fin k, ∑ y : Fin k, (if j.1 < firstHit g y then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun j _ => hper_j j)

-- All-zero-feedback predictions during phase m

def zeroFbPast {n k T : ℕ} (A : DetLearner n k) (s : Seq n k T) (x : ExpertVec n k)
    (base : ℕ) (hbase : base ≤ T) :
    (j : ℕ) → PastHist n k (base + j)
  | 0 => obsPast s (detTraj A s) hbase
  | j + 1 =>
      let prev := zeroFbPast A s x base hbase j
      let gj := A (base + j) (prev, x)
      fun i => if hi : i.1 < base + j then prev ⟨i.1, hi⟩ else (x, gj, false)

lemma zeroFbPast_last {n k T : ℕ} (A : DetLearner n k) (s : Seq n k T) (x : ExpertVec n k)
    (base : ℕ) (hbase : base ≤ T) (j : ℕ) :
    zeroFbPast A s x base hbase (j + 1) ⟨base + j, Nat.lt_succ_self _⟩ =
      (x, A (base + j) (zeroFbPast A s x base hbase j, x), false) := by
  simp [zeroFbPast]

-- Bound 1: M(n, k, r) ≥ ((k - 1) / 2) * ⌊log_k n⌋ + ((k - 1) / k) * r

lemma pow_floor_log_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let d := Nat.floor (Real.log (n : ℝ) / Real.log (k : ℝ))
    1 ≤ d ∧ k ^ d ≤ n := by
  intro d
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hratio_ge : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log (k : ℝ) := by
    rw [one_le_div hlogk_pos]
    exact Real.log_le_log hk_pos hkn_r
  have hd_ge : 1 ≤ d := Nat.le_floor (by exact_mod_cast hratio_ge)
  have hd_le : (d : ℝ) ≤ Real.log (n : ℝ) / Real.log (k : ℝ) :=
    Nat.floor_le (by linarith)
  have hlog_pow : Real.log ((k : ℝ) ^ d) ≤ Real.log (n : ℝ) := by
    rw [Real.log_pow]
    exact (le_div_iff₀ hlogk_pos).mp hd_le
  have hpow_r : (k : ℝ) ^ d ≤ (n : ℝ) := by
    have hpow_pos : (0 : ℝ) < (k : ℝ) ^ d := pow_pos hk_pos d
    exact (Real.log_le_log_iff hpow_pos hn_pos).mp hlog_pow
  have hpow_nat : k ^ d ≤ n := by exact_mod_cast hpow_r
  exact ⟨hd_ge, hpow_nat⟩

theorem lower_bound_one {n k r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (L : RandLearner n k) :
    let d := Nat.floor (Real.log (n : ℝ) / Real.log (k : ℝ))
    ∃ T : ℕ, ∃ s : ValidSeq n k r T,
      (((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ) ≤
        L.expectedMistakes s.1 := by
  intro d
  have hk0 : 0 < k := by omega
  have hd_props := pow_floor_log_le hk hkn
  have hd_ge : 1 ≤ d := hd_props.1
  have hkd_le : k ^ d ≤ n := hd_props.2
  have hmj_lt_kd : ∀ (m : Fin d) (j : Fin k), k * m.1 + j.1 < k * d := by
    intro m j
    have hm : m.1 + 1 ≤ d := m.2
    have hj : j.1 < k := j.2
    nlinarith
  have hmj_lt_T : ∀ (m : Fin d) (j : Fin k), k * m.1 + j.1 < k * d + r := by
    intro m j; have := hmj_lt_kd m j; omega
  have hdiv_lt : ∀ {q : ℕ}, q < k * d → q / k < d := fun hq => Nat.div_lt_of_lt_mul hq
  let e : Fin (k ^ d) ≃ (Fin d → Fin k) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let phaseX : Fin d → ExpertVec n k := fun m i =>
    if hi : i.1 < k ^ d then e ⟨i.1, hi⟩ m else ⟨0, hk0⟩
  let seqOfRaw : (Fin d → Fin k) × (Fin r → Fin k) → Seq n k (k * d + r) := fun ⟨sstar, z⟩ t =>
    if ht : t.1 < k * d then
      let m : Fin d := ⟨t.1 / k, hdiv_lt ht⟩
      (phaseX m, sstar m)
    else
      let j : Fin r := ⟨t.1 - k * d, by omega⟩
      (fun _ => ⟨0, hk0⟩, z j)
  have hvalid : ∀ p : (Fin d → Fin k) × (Fin r → Fin k), IsValidSeq n k r (seqOfRaw p) := by
    rintro ⟨sstar, z⟩
    let iStar : Fin n := ⟨(e.symm sstar).1, lt_of_lt_of_le (e.symm sstar).2 hkd_le⟩
    refine ⟨iStar, ?_⟩
    unfold expertMistakes
    have hcard : (Finset.univ.filter (fun t : Fin (k * d + r) =>
        (seqOfRaw (sstar, z) t).1 iStar ≠ (seqOfRaw (sstar, z) t).2)).card ≤
        ((Finset.univ : Finset (Fin r)).image (fun j : Fin r => k * d + j.1)).card := by
      apply Finset.card_le_card_of_injOn Fin.val
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have hnotlt : ¬ t.1 < k * d := by
          intro hlt
          have hi_lt : iStar.1 < k ^ d := (e.symm sstar).2
          have heq : (seqOfRaw (sstar, z) t).1 iStar = (seqOfRaw (sstar, z) t).2 := by
            simp only [seqOfRaw, hlt, dite_true, phaseX, hi_lt]
            have : (⟨iStar.1, hi_lt⟩ : Fin (k ^ d)) = e.symm sstar := by ext; rfl
            rw [this, e.apply_symm_apply]
          exact ht heq
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨t.1 - k * d, by omega⟩, by dsimp only; omega⟩
      · intro t1 _ t2 _ heq; exact Fin.ext heq
    have hcard_r : ((Finset.univ : Finset (Fin r)).image (fun j : Fin r => k * d + j.1)).card ≤ r := by
      calc
        ((Finset.univ : Finset (Fin r)).image (fun j : Fin r => k * d + j.1)).card
            ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
    omega
  let seqOf : (Fin d → Fin k) × (Fin r → Fin k) → ValidSeq n k r (k * d + r) :=
    fun p => ⟨seqOfRaw p, hvalid p⟩
  haveI : Nonempty ((Fin d → Fin k) × (Fin r → Fin k)) :=
    ⟨(fun _ => ⟨0, hk0⟩, fun _ => ⟨0, hk0⟩)⟩
  refine ⟨k * d + r, ?_⟩
  apply yao_lower_bound L seqOf
  intro A
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  -- Split mistakes of A on seqOfRaw (sstar, z) into d phases + r final rounds
  have hsplit : ∀ (sstar : Fin d → Fin k) (z : Fin r → Fin k),
      (detMistakes A (seqOfRaw (sstar, z)) : ℝ) =
        (∑ m : Fin d, ∑ j : Fin k,
          if detTraj A (seqOfRaw (sstar, z)) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ ≠ sstar m
          then (1 : ℝ) else 0) +
        (∑ j : Fin r,
          if detTraj A (seqOfRaw (sstar, z)) ⟨k * d + j.1, by omega⟩ ≠ z j
          then (1 : ℝ) else 0) := by
    intro sstar z
    unfold detMistakes trajMistakes
    rw [← Finset.sum_boole (R := ℝ)]
    let eT : Fin (k * d + r) ≃ (Fin d × Fin k) ⊕ Fin r :=
      { toFun := fun t =>
          if ht : t.1 < k * d then
            Sum.inl (⟨t.1 / k, hdiv_lt ht⟩, ⟨t.1 % k, Nat.mod_lt t.1 hk0⟩)
          else
            Sum.inr ⟨t.1 - k * d, by omega⟩
        invFun := fun
          | Sum.inl (m, j) => ⟨k * m.1 + j.1, hmj_lt_T m j⟩
          | Sum.inr j => ⟨k * d + j.1, by omega⟩
        left_inv := fun t => by
          dsimp only
          split_ifs with ht
          · ext; dsimp only; exact Nat.div_add_mod t.1 k
          · ext; dsimp only; omega
        right_inv := fun u => by
          rcases u with ⟨m, j⟩ | j
          · have hlt : k * m.1 + j.1 < k * d := hmj_lt_kd m j
            simp only [hlt, dite_true, Sum.inl.injEq, Prod.mk.injEq]
            constructor
            · ext; dsimp only; rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt j.2, add_zero]
            · ext; dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
          · have hnot : ¬ k * d + j.1 < k * d := by omega
            simp only [hnot, dite_false, Sum.inr.injEq]
            ext; dsimp only; omega }
    rw [Fintype.sum_equiv eT _ (fun u => match u with
        | Sum.inl (m, j) =>
            if detTraj A (seqOfRaw (sstar, z)) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ ≠ sstar m
            then (1 : ℝ) else 0
        | Sum.inr j =>
            if detTraj A (seqOfRaw (sstar, z)) ⟨k * d + j.1, by omega⟩ ≠ z j
            then (1 : ℝ) else 0)]
    · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    · intro t
      dsimp only [eT]
      simp only [Equiv.coe_fn_mk]
      by_cases ht : t.1 < k * d
      · rw [dif_pos ht]
        have hidx : (⟨k * (t.1 / k) + t.1 % k, hmj_lt_T ⟨t.1 / k, hdiv_lt ht⟩ ⟨t.1 % k, Nat.mod_lt t.1 hk0⟩⟩ : Fin (k * d + r)) = t := by
          ext; dsimp only; exact Nat.div_add_mod t.1 k
        dsimp only
        rw [hidx]
        simp only [seqOfRaw, ht, dite_true]
      · rw [dif_neg ht]
        have hidx : (⟨k * d + (t.1 - k * d), by omega⟩ : Fin (k * d + r)) = t := by
          ext; dsimp only; omega
        dsimp only
        rw [hidx]
        simp only [seqOfRaw, ht, dite_false]
  -- Average over all (sstar, z)
  have hcard_eq : (Fintype.card ((Fin d → Fin k) × (Fin r → Fin k)) : ℝ) =
      (Fintype.card (Fin d → Fin k) : ℝ) * (Fintype.card (Fin r → Fin k) : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  -- Phase m lower bound summed over all (sstar, z)
  have hphase_bound : ∀ m : Fin d,
      (((k : ℝ) - 1) / 2) * ((Fintype.card (Fin d → Fin k) : ℝ) * (Fintype.card (Fin r → Fin k) : ℝ)) ≤
        ∑ p : (Fin d → Fin k) × (Fin r → Fin k),
          ∑ j : Fin k,
            if detTraj A (seqOfRaw p) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ ≠ p.1 m
            then (1 : ℝ) else 0 := by
    intro m
    rw [Fintype.sum_prod_type_right]
    have hper_z : ∀ z : Fin r → Fin k,
        (((k : ℝ) - 1) / 2) * (Fintype.card (Fin d → Fin k) : ℝ) ≤
          ∑ sstar : Fin d → Fin k,
            ∑ j : Fin k,
              if detTraj A (seqOfRaw (sstar, z)) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ ≠ sstar m
              then (1 : ℝ) else 0 := by
      intro z
      let F : (Fin d → Fin k) → ℝ := fun sstar =>
        ∑ j : Fin k,
          if detTraj A (seqOfRaw (sstar, z)) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ ≠ sstar m
          then (1 : ℝ) else 0
      have hupd := sum_update_eq m F
      have hper_s : ∀ sstar : Fin d → Fin k,
          ((k : ℝ) * ((k : ℝ) - 1)) / 2 ≤ ∑ y : Fin k, F (Function.update sstar m y) := by
        intro sstar
        have hbase_kd : k * m.1 ≤ k * d := Nat.mul_le_mul_left k (le_of_lt m.2)
        have hbase : k * m.1 ≤ k * d + r := by omega
        let g : Fin k → Fin k := fun j =>
          A (k * m.1 + j.1) (zeroFbPast A (seqOfRaw (sstar, z)) (phaseX m) (k * m.1) hbase j.1, phaseX m)
        have hy_ge : ∀ y : Fin k, (firstHit g y : ℝ) ≤ F (Function.update sstar m y) := by
          intro y
          let sstar' := Function.update sstar m y
          have hki_le : ∀ i : ℕ, i ≤ firstHit g y → k * m.1 + i ≤ k * d + r := by
            intro i hi
            have hm1 : m.1 + 1 ≤ d := m.2
            have hi_k : i ≤ k := le_trans hi (firstHit_le g y)
            nlinarith
          have hseq_at : ∀ j : Fin k, seqOfRaw (sstar', z) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ = (phaseX m, y) := by
            intro j
            have hidx_lt : k * m.1 + j.1 < k * d := hmj_lt_kd m j
            simp only [seqOfRaw, hidx_lt, dite_true]
            have hm_eq : (⟨(k * m.1 + j.1) / k, hdiv_lt hidx_lt⟩ : Fin d) = m := by
              ext; dsimp only; rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt j.2, add_zero]
            rw [hm_eq]; simp [sstar']
          have hmatch : ∀ (i : ℕ) (hi : i ≤ firstHit g y),
              obsPast (seqOfRaw (sstar', z)) (detTraj A (seqOfRaw (sstar', z))) (hki_le i hi) =
                zeroFbPast A (seqOfRaw (sstar, z)) (phaseX m) (k * m.1) hbase i := by
            intro i
            induction i with
            | zero =>
              intro _
              simp only [zeroFbPast]
              unfold obsPast obsPastPrefix
              funext u
              have hu_lt : u.1 < k * m.1 := u.2
              have huT : u.1 < k * d + r := lt_of_lt_of_le hu_lt hbase
              have hseq_eq : ∀ q : Fin (k * d + r), q.1 < k * m.1 →
                  seqOfRaw (sstar', z) q = seqOfRaw (sstar, z) q := by
                intro q hq
                have hqkd : q.1 < k * d := lt_of_lt_of_le hq hbase_kd
                simp only [seqOfRaw, hqkd, dite_true]
                have hdiv_lt_m : q.1 / k < m.1 := Nat.div_lt_of_lt_mul hq
                have hne_m : (⟨q.1 / k, hdiv_lt hqkd⟩ : Fin d) ≠ m := by
                  intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
                simp only [sstar', Function.update_of_ne hne_m]
              have hsu := hseq_eq ⟨u.1, huT⟩ hu_lt
              have htr : detTraj A (seqOfRaw (sstar', z)) ⟨u.1, huT⟩ =
                  detTraj A (seqOfRaw (sstar, z)) ⟨u.1, huT⟩ :=
                detTraj_congr_of_lt A _ _ u.1 huT
                  (fun q hq => hseq_eq q (lt_trans hq hu_lt)) (congrArg Prod.fst hsu)
              simp only [hsu, htr]
            | succ i ih =>
              intro hi
              have hi_lt : i < firstHit g y := by omega
              have hi_k : i < k := lt_of_lt_of_le hi_lt (firstHit_le g y)
              have hprev := ih (le_of_lt hi_lt)
              have hidxT : k * m.1 + i < k * d + r := hmj_lt_T m ⟨i, hi_k⟩
              have hseq_i := hseq_at ⟨i, hi_k⟩
              have hdet_i : detTraj A (seqOfRaw (sstar', z)) ⟨k * m.1 + i, hidxT⟩ = g ⟨i, hi_k⟩ := by
                have hstep := (detTraj_eq_iff A (seqOfRaw (sstar', z))
                  (detTraj A (seqOfRaw (sstar', z)))).mp rfl ⟨k * m.1 + i, hidxT⟩
                rw [← hstep]; unfold obsHist; dsimp only [g]; rw [hprev, hseq_i]
              have hne_i : g ⟨i, hi_k⟩ ≠ y := g_ne_of_lt_firstHit g y ⟨i, hi_k⟩ hi_lt
              funext u
              by_cases hu : u.1 < k * m.1 + i
              · have hL : obsPast (seqOfRaw (sstar', z)) (detTraj A (seqOfRaw (sstar', z)))
                    (hki_le (i + 1) hi) u =
                    obsPast (seqOfRaw (sstar', z)) (detTraj A (seqOfRaw (sstar', z)))
                    (hki_le i (le_of_lt hi_lt)) ⟨u.1, hu⟩ := rfl
                have hR : zeroFbPast A (seqOfRaw (sstar, z)) (phaseX m) (k * m.1) hbase (i + 1) u =
                    zeroFbPast A (seqOfRaw (sstar, z)) (phaseX m) (k * m.1) hbase i ⟨u.1, hu⟩ := by
                  simp [zeroFbPast, hu]
                rw [hL, hR, hprev]
              · have hu_eq : u.1 = k * m.1 + i := by have := u.2; omega
                have hL : obsPast (seqOfRaw (sstar', z)) (detTraj A (seqOfRaw (sstar', z)))
                    (hki_le (i + 1) hi) u = (phaseX m, g ⟨i, hi_k⟩, false) := by
                  unfold obsPast obsPastPrefix
                  have hu_fin : (⟨u.1, lt_of_lt_of_le u.2 (hki_le (i + 1) hi)⟩ : Fin (k * d + r)) =
                      ⟨k * m.1 + i, hidxT⟩ := by ext; exact hu_eq
                  dsimp only; rw [hu_fin, hseq_i, hdet_i]; simp [hne_i]
                have hR : zeroFbPast A (seqOfRaw (sstar, z)) (phaseX m) (k * m.1) hbase (i + 1) u =
                    (phaseX m, g ⟨i, hi_k⟩, false) := by
                  have hu_fin : u = ⟨k * m.1 + i, Nat.lt_succ_self _⟩ := by ext; exact hu_eq
                  rw [hu_fin, zeroFbPast_last]
                rw [hL, hR]
          rw [sum_lt_card_eq (firstHit_le g y)]
          dsimp only [F]
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : j.1 < firstHit g y
          · rw [if_pos hj]
            have hdet_j : detTraj A (seqOfRaw (sstar', z)) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ = g j := by
              have hstep := (detTraj_eq_iff A (seqOfRaw (sstar', z))
                (detTraj A (seqOfRaw (sstar', z)))).mp rfl ⟨k * m.1 + j.1, hmj_lt_T m j⟩
              rw [← hstep]; unfold obsHist; dsimp only [g]; rw [hmatch j.1 (le_of_lt hj), hseq_at j]
            have hne_j : detTraj A (seqOfRaw (sstar', z)) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ ≠ sstar' m := by
              rw [hdet_j]; simpa [sstar'] using g_ne_of_lt_firstHit g y j hj
            rw [if_pos hne_j]
          · rw [if_neg hj]; split_ifs <;> norm_num
        calc
          ((k : ℝ) * ((k : ℝ) - 1)) / 2 ≤ ∑ y : Fin k, (firstHit g y : ℝ) := sum_firstHit_ge g
          _ ≤ ∑ y : Fin k, F (Function.update sstar m y) := Finset.sum_le_sum (fun y _ => hy_ge y)
      have htot := Finset.sum_le_sum (s := Finset.univ) (fun sstar _ => hper_s sstar)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hupd] at htot
      simp only [Fintype.card_fin] at htot
      have hdiv : (((k : ℝ) - 1) / 2) * (Fintype.card (Fin d → Fin k) : ℝ) ≤ ∑ sstar, F sstar := by
        nlinarith
      exact hdiv
    have hsum_z := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hper_z z)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_z
    linarith
  -- Final round j lower bound summed over all (sstar, z)
  have hfinal_bound : ∀ j : Fin r,
      (((k : ℝ) - 1) / (k : ℝ)) * ((Fintype.card (Fin d → Fin k) : ℝ) * (Fintype.card (Fin r → Fin k) : ℝ)) ≤
        ∑ p : (Fin d → Fin k) × (Fin r → Fin k),
          if detTraj A (seqOfRaw p) ⟨k * d + j.1, by omega⟩ ≠ p.2 j then (1 : ℝ) else 0 := by
    intro j
    rw [Fintype.sum_prod_type]
    have hper_s : ∀ sstar : Fin d → Fin k,
        (((k : ℝ) - 1) / (k : ℝ)) * (Fintype.card (Fin r → Fin k) : ℝ) ≤
          ∑ z : Fin r → Fin k,
            if detTraj A (seqOfRaw (sstar, z)) ⟨k * d + j.1, by omega⟩ ≠ z j
            then (1 : ℝ) else 0 := by
      intro sstar
      let F : (Fin r → Fin k) → ℝ := fun z =>
        if detTraj A (seqOfRaw (sstar, z)) ⟨k * d + j.1, by omega⟩ ≠ z j then (1 : ℝ) else 0
      have hupd := sum_update_eq j F
      have hper_z : ∀ z : Fin r → Fin k,
          ((k : ℝ) - 1) ≤ ∑ y : Fin k, F (Function.update z j y) := by
        intro z
        let pred := detTraj A (seqOfRaw (sstar, z)) ⟨k * d + j.1, by omega⟩
        have hpred_eq : ∀ y : Fin k,
            detTraj A (seqOfRaw (sstar, Function.update z j y)) ⟨k * d + j.1, by omega⟩ = pred := by
          intro y
          apply detTraj_congr_of_lt A _ _ (k * d + j.1) (by omega)
          · intro q hq
            by_cases hqkd : q.1 < k * d
            · simp [seqOfRaw, hqkd]
            · simp only [seqOfRaw, hqkd, dite_false, Prod.mk.injEq, true_and]
              have hne : (⟨q.1 - k * d, by omega⟩ : Fin r) ≠ j := by
                intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              simp [Function.update_of_ne hne]
          · have hnot : ¬ k * d + j.1 < k * d := by omega
            simp [seqOfRaw, hnot]
        have hsum_y : ∑ y : Fin k, F (Function.update z j y) = (k : ℝ) - 1 := by
          have hterm : ∀ y : Fin k, F (Function.update z j y) = if pred ≠ y then (1 : ℝ) else 0 := by
            intro y
            dsimp only [F]
            rw [hpred_eq y, Function.update_self]
          simp_rw [hterm]
          rw [Finset.sum_boole]
          have hcard : (Finset.univ.filter (fun y : Fin k => pred ≠ y)).card = k - 1 := by
            have heq : Finset.univ.filter (fun y : Fin k => pred ≠ y) = Finset.univ.erase pred := by
              ext y; simp [eq_comm]
            rw [heq, Finset.card_erase_of_mem (Finset.mem_univ pred), Finset.card_univ, Fintype.card_fin]
          rw [hcard, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        linarith
      have htot := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hper_z z)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hupd] at htot
      simp only [Fintype.card_fin] at htot
      have hdiv : (((k : ℝ) - 1) / (k : ℝ)) * (Fintype.card (Fin r → Fin k) : ℝ) ≤ ∑ z, F z := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
        linarith
      exact hdiv
    have hsum_s := Finset.sum_le_sum (s := Finset.univ) (fun sstar _ => hper_s sstar)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_s
    linarith
  -- Combine all d phases and all r final rounds
  have hsum_all :
      ((((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ)) *
        (Fintype.card ((Fin d → Fin k) × (Fin r → Fin k)) : ℝ) ≤
      ∑ p : (Fin d → Fin k) × (Fin r → Fin k), (detMistakes A (seqOf p).1 : ℝ) := by
    have hrew : ∑ p : (Fin d → Fin k) × (Fin r → Fin k), (detMistakes A (seqOf p).1 : ℝ) =
        (∑ m : Fin d, ∑ p : (Fin d → Fin k) × (Fin r → Fin k),
          ∑ j : Fin k,
            if detTraj A (seqOfRaw p) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ ≠ p.1 m
            then (1 : ℝ) else 0) +
        (∑ j : Fin r, ∑ p : (Fin d → Fin k) × (Fin r → Fin k),
          if detTraj A (seqOfRaw p) ⟨k * d + j.1, by omega⟩ ≠ p.2 j
          then (1 : ℝ) else 0) := by
      have h1 : ∀ p : (Fin d → Fin k) × (Fin r → Fin k),
          (detMistakes A (seqOf p).1 : ℝ) =
            (∑ m : Fin d, ∑ j : Fin k,
              if detTraj A (seqOfRaw p) ⟨k * m.1 + j.1, hmj_lt_T m j⟩ ≠ p.1 m
              then (1 : ℝ) else 0) +
            (∑ j : Fin r,
              if detTraj A (seqOfRaw p) ⟨k * d + j.1, by omega⟩ ≠ p.2 j
              then (1 : ℝ) else 0) := fun ⟨sstar, z⟩ => hsplit sstar z
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.sum_comm]
    rw [hrew, hcard_eq]
    have hsum_d := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun m _ => hphase_bound m)
    have hsum_r := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun j _ => hfinal_bound j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_d hsum_r
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card ((Fin d → Fin k) × (Fin r → Fin k)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := (Fin d → Fin k) × (Fin r → Fin k))
  rw [le_div_iff₀ hcard_pos]
  exact hsum_all

-- Bound 2: M(n, k, r) ≥ r

def fin2ToFinK {k : ℕ} (hk : 2 ≤ k) (b : Fin 2) : Fin k :=
  ⟨b.1, lt_of_lt_of_le b.2 hk⟩

theorem lower_bound_two {n k r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (L : RandLearner n k) :
    ∃ T : ℕ, ∃ s : ValidSeq n k r T, (r : ℝ) ≤ L.expectedMistakes s.1 := by
  have hk0 : 0 < k := by omega
  have hk1 : 1 < k := by omega
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  let T : ℕ := 2 * r
  let xConst : ExpertVec n k := fun i => if i.1 = 1 then ⟨1, hk1⟩ else ⟨0, hk0⟩
  let seqOfRaw : (Fin T → Fin 2) → Seq n k T := fun z t => (xConst, fin2ToFinK hk (z t))
  have hvalid : ∀ z : Fin T → Fin 2, IsValidSeq n k r (seqOfRaw z) := by
    intro z
    have hsum : expertMistakes (seqOfRaw z) ⟨0, hn0⟩ + expertMistakes (seqOfRaw z) ⟨1, hn1⟩ = 2 * r := by
      unfold expertMistakes
      have hdisj : Disjoint
          (Finset.univ.filter (fun t : Fin T => (seqOfRaw z t).1 ⟨0, hn0⟩ ≠ (seqOfRaw z t).2))
          (Finset.univ.filter (fun t : Fin T => (seqOfRaw z t).1 ⟨1, hn1⟩ ≠ (seqOfRaw z t).2)) := by
        rw [Finset.disjoint_filter]
        intro t _ h0 h1
        have hz2 := (z t).2
        have hne0 : (z t).1 ≠ 0 := by
          intro h; apply h0; ext; simp [seqOfRaw, xConst, fin2ToFinK, h]
        have hne1 : (z t).1 ≠ 1 := by
          intro h; apply h1; ext; simp [seqOfRaw, xConst, fin2ToFinK, h]
        omega
      have hunion :
          (Finset.univ.filter (fun t : Fin T => (seqOfRaw z t).1 ⟨0, hn0⟩ ≠ (seqOfRaw z t).2)) ∪
          (Finset.univ.filter (fun t : Fin T => (seqOfRaw z t).1 ⟨1, hn1⟩ ≠ (seqOfRaw z t).2)) =
          Finset.univ := by
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h0 : (z t).1 = 0
        · right; intro h; have := congrArg Fin.val h; simp [seqOfRaw, xConst, fin2ToFinK, h0] at this
        · left; intro h; have := congrArg Fin.val h; simp [seqOfRaw, xConst, fin2ToFinK] at this; exact h0 this.symm
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    by_cases h0 : expertMistakes (seqOfRaw z) ⟨0, hn0⟩ ≤ r
    · exact ⟨⟨0, hn0⟩, h0⟩
    · exact ⟨⟨1, hn1⟩, by omega⟩
  let seqOf : (Fin T → Fin 2) → ValidSeq n k r T := fun z => ⟨seqOfRaw z, hvalid z⟩
  haveI : Nonempty (Fin T → Fin 2) := ⟨fun _ => 0⟩
  refine ⟨T, ?_⟩
  apply yao_lower_bound L seqOf
  intro A
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin T → Fin 2) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin T → Fin 2)
  have hper_t : ∀ t : Fin T,
      (1 / 2 : ℝ) * (Fintype.card (Fin T → Fin 2) : ℝ) ≤
        ∑ z : Fin T → Fin 2,
          if detTraj A (seqOfRaw z) t ≠ fin2ToFinK hk (z t)
          then (1 : ℝ) else 0 := by
    intro t
    let F : (Fin T → Fin 2) → ℝ := fun z =>
      if detTraj A (seqOfRaw z) t ≠ fin2ToFinK hk (z t) then (1 : ℝ) else 0
    have hupd := sum_update_eq t F
    have hper_z : ∀ z : Fin T → Fin 2, (1 : ℝ) ≤ ∑ b : Fin 2, F (Function.update z t b) := by
      intro z
      let pred := detTraj A (seqOfRaw z) t
      have hpred_eq : ∀ b : Fin 2, detTraj A (seqOfRaw (Function.update z t b)) t = pred := by
        intro b
        apply detTraj_congr_of_lt A _ _ t.1 t.2
        · intro q hq
          have hne : q ≠ t := by intro h; rw [h] at hq; exact lt_irrefl _ hq
          simp [seqOfRaw, Function.update_of_ne hne]
        · rfl
      rw [Fin.sum_univ_two]
      have h0 : F (Function.update z t 0) = if pred ≠ fin2ToFinK hk 0 then (1 : ℝ) else 0 := by
        dsimp only [F]; rw [hpred_eq 0, Function.update_self]
      have h1 : F (Function.update z t 1) = if pred ≠ fin2ToFinK hk 1 then (1 : ℝ) else 0 := by
        dsimp only [F]; rw [hpred_eq 1, Function.update_self]
      rw [h0, h1]
      by_cases hp0 : pred = fin2ToFinK hk 0
      · have hp1 : pred ≠ fin2ToFinK hk 1 := by
          intro h; have := congrArg Fin.val (hp0.symm.trans h); simp [fin2ToFinK] at this
        rw [if_pos hp1]
        split_ifs <;> norm_num
      · simp only [hp0, ne_eq, not_false_eq_true, ite_true]
        split_ifs <;> norm_num
    have htot := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hper_z z)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hupd] at htot
    simp only [Fintype.card_fin, Nat.cast_ofNat] at htot
    linarith
  have hsum_all : (r : ℝ) * (Fintype.card (Fin T → Fin 2) : ℝ) ≤
      ∑ z : Fin T → Fin 2, (detMistakes A (seqOf z).1 : ℝ) := by
    have hrew : ∑ z : Fin T → Fin 2, (detMistakes A (seqOf z).1 : ℝ) =
        ∑ t : Fin T, ∑ z : Fin T → Fin 2,
          if detTraj A (seqOfRaw z) t ≠ fin2ToFinK hk (z t)
          then (1 : ℝ) else 0 := by
      have h1 : ∀ z : Fin T → Fin 2, (detMistakes A (seqOf z).1 : ℝ) =
          ∑ t : Fin T, if detTraj A (seqOfRaw z) t ≠ fin2ToFinK hk (z t)
          then (1 : ℝ) else 0 := by
        intro z
        unfold detMistakes trajMistakes
        rw [← Finset.sum_boole (R := ℝ)]
      simp_rw [h1]
      rw [Finset.sum_comm]
    rw [hrew]
    have hsum_t := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) (fun t _ => hper_t t)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_t
    have hTcast : (T : ℝ) = 2 * (r : ℝ) := by simp [T]
    rw [hTcast] at hsum_t
    linarith
  rw [le_div_iff₀ hcard_pos]
  exact hsum_all

-- Simplified universal-constant lower bound inequality

lemma lower_bound_simplified {n k r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let d := Nat.floor (Real.log (n : ℝ) / Real.log (k : ℝ))
    (1 / 8 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + (1 / 2 : ℝ) * (r : ℝ) ≤
      max ((((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ)) (r : ℝ) := by
  intro d
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd_ge : 1 ≤ d := (pow_floor_log_le hk hkn).1
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  have hfloor_lt : Real.log (n : ℝ) / Real.log (k : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd_half : (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) ≤ (d : ℝ) := by linarith
  have hk_half : (k : ℝ) / 4 ≤ ((k : ℝ) - 1) / 2 := by linarith
  have hkr_half : (1 / 2 : ℝ) ≤ ((k : ℝ) - 1) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) / Real.log (k : ℝ) :=
    div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt (Real.log_pos (by linarith)))
  have h1 : (1 / 8 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) ≤
      (((k : ℝ) - 1) / 2) * (d : ℝ) := by
    nlinarith
  have h2 : (1 / 2 : ℝ) * (r : ℝ) ≤ (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ) :=
    mul_le_mul_of_nonneg_right hkr_half (Nat.cast_nonneg r)
  exact le_trans (by linarith) (le_max_left _ _)

-- Full Lemma 7: Lower bound on minimaxMistakes M(n, k, r)

theorem minimaxMistakes_ge_lower_bound {n k r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let d := Nat.floor (Real.log (n : ℝ) / Real.log (k : ℝ))
    max ((((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ)) (r : ℝ) ≤
      minimaxMistakes n k r := by
  intro d
  obtain ⟨A, hA⟩ := unbounded_horizon_behavioral_upper_bound (n := n) (k := k) (r := r) hk hkn
  let S : Set ℝ :=
    { v : ℝ | ∃ L : RandLearner n k, ∀ T (s : ValidSeq n k r T), L.expectedMistakes s.1 ≤ v }
  have hS_ne : S.Nonempty := by
    refine ⟨(128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ),
      A.toRandLearner, fun T s => ?_⟩
    rw [BehavioralLearner.toRandLearner_expectedMistakes]
    exact hA T s
  apply le_csInf hS_ne
  rintro v ⟨L, hL⟩
  apply max_le
  · obtain ⟨T, s, hs⟩ := lower_bound_one (r := r) hk hkn L
    exact le_trans hs (hL T s)
  · obtain ⟨T, s, hs⟩ := lower_bound_two (r := r) hk hkn L
    exact le_trans hs (hL T s)

-- Main Theorem 1: Sharp Minimax Characterization of M(n, k, r)

theorem sharp_minimax_characterization {n k r : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let d := Nat.floor (Real.log (n : ℝ) / Real.log (k : ℝ))
    let logkn := Real.log (n : ℝ) / Real.log (k : ℝ)
    (max ((((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ)) (r : ℝ) ≤
        minimaxMistakes n k r ∧
      minimaxMistakes n k r ≤ (128 / 7 : ℝ) * (k : ℝ) * logkn + 32 * (r : ℝ)) ∧
    ((1 / 8 : ℝ) * (k : ℝ) * logkn + (1 / 2 : ℝ) * (r : ℝ) ≤ minimaxMistakes n k r ∧
      minimaxMistakes n k r ≤ 19 * (k : ℝ) * logkn + 32 * (r : ℝ)) := by
  intro d logkn
  have hlo := minimaxMistakes_ge_lower_bound (n := n) (k := k) (r := r) hk hkn
  have hhi := minimaxMistakes_le_upper_bound (n := n) (k := k) (r := r) hk hkn
  have hsimp := lower_bound_simplified (n := n) (k := k) (r := r) hk hkn
  have hlog_pos : 0 ≤ (k : ℝ) * logkn := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hratio : 0 ≤ logkn := div_nonneg hlogn (le_of_lt hlogk)
    nlinarith
  refine ⟨⟨hlo, hhi⟩, ⟨le_trans hsimp hlo, ?_⟩⟩
  linarith

end

section
open scoped Classical

-- Section 9: Corollary 8 (Budget-Agnostic Doubling Wrapper)

def bestExpertMistakes {n k T : ℕ} (hn : 0 < n) (s : Seq n k T) : ℕ :=
  (Finset.univ.image (fun i : Fin n => expertMistakes s i)).min'
    (Finset.Nonempty.image (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) _)

lemma exists_expertMistakes_eq_best {n k T : ℕ} (hn : 0 < n) (s : Seq n k T) :
    ∃ i : Fin n, expertMistakes s i = bestExpertMistakes hn s := by
  have hmem := Finset.min'_mem (Finset.univ.image (fun i : Fin n => expertMistakes s i))
    (Finset.Nonempty.image (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) _)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

-- Deterministic stage tracker on observed feedback bits

def stageTrack (θ : ℕ → ℕ) : (t : ℕ) → (Fin t → Bool) → ℕ × ℕ × ℕ
  | 0, _ => (0, 0, 0)
  | t + 1, bs =>
      let st := stageTrack θ t (fun j => bs ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      if bs ⟨t, Nat.lt_succ_self t⟩ then
        st
      else if θ st.1 ≤ st.2.1 + 1 then
        (st.1 + 1, 0, t + 1)
      else
        (st.1, st.2.1 + 1, st.2.2)

lemma stageTrack_congr_len (θ : ℕ → ℕ) {t₁ t₂ : ℕ} (heq : t₁ = t₂)
    (b₁ : Fin t₁ → Bool) (b₂ : Fin t₂ → Bool)
    (hb : ∀ (i : ℕ) (h1 : i < t₁) (h2 : i < t₂), b₁ ⟨i, h1⟩ = b₂ ⟨i, h2⟩) :
    stageTrack θ t₁ b₁ = stageTrack θ t₂ b₂ := by
  subst heq
  congr 1
  funext j
  exact hb j.1 j.2 j.2

lemma stageTrack_start_le (θ : ℕ → ℕ) :
    ∀ (t : ℕ) (bs : Fin t → Bool), (stageTrack θ t bs).2.2 ≤ t
  | 0, _ => le_refl 0
  | t + 1, bs => by
      have ih := stageTrack_start_le θ t (fun j => bs ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      unfold stageTrack
      dsimp only
      split_ifs
      · omega
      · dsimp only; omega
      · dsimp only; omega

lemma stageTrack_stage_le_time (θ : ℕ → ℕ) :
    ∀ (t : ℕ) (bs : Fin t → Bool), (stageTrack θ t bs).1 ≤ t
  | 0, _ => le_refl 0
  | t + 1, bs => by
      have ih := stageTrack_stage_le_time θ t (fun j => bs ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      unfold stageTrack
      dsimp only
      split_ifs
      · omega
      · dsimp only; omega
      · dsimp only; omega

lemma stageTrack_count_lt (θ : ℕ → ℕ) (hθ : ∀ m, 0 < θ m) :
    ∀ (t : ℕ) (bs : Fin t → Bool), (stageTrack θ t bs).2.1 < θ (stageTrack θ t bs).1
  | 0, _ => hθ 0
  | t + 1, bs => by
      have ih := stageTrack_count_lt θ hθ t (fun j => bs ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      unfold stageTrack
      dsimp only
      split_ifs with h1 h2
      · exact ih
      · exact hθ _
      · dsimp only; omega

lemma stageTrack_mono (θ : ℕ → ℕ) {T : ℕ} (bs : Fin T → Bool) :
    ∀ {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ T),
      (stageTrack θ t₁ (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 (le_trans h12 h2)⟩)).1 ≤
        (stageTrack θ t₂ (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 h2⟩)).1 := by
  intro t₁ t₂ h12 h2
  induction t₂, h12 using Nat.le_induction with
  | base => exact le_refl _
  | succ t h1t ih =>
    have ih' := ih (Nat.le_of_succ_le h2)
    have hstep : (stageTrack θ t (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le h2)⟩)).1 ≤
        (stageTrack θ (t + 1) (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 h2⟩)).1 := by
      let st := stageTrack θ t (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le h2)⟩)
      have hnext : stageTrack θ (t + 1) (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 h2⟩) =
          if bs ⟨t, h2⟩ then st
          else if θ st.1 ≤ st.2.1 + 1 then (st.1 + 1, 0, t + 1)
          else (st.1, st.2.1 + 1, st.2.2) := rfl
      rw [hnext]
      change st.1 ≤ _
      split_ifs
      · omega
      · dsimp only; omega
      · dsimp only; omega
    exact le_trans ih' hstep

lemma card_filter_fin_succ {t : ℕ} (P : Fin (t + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun j : Fin t => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).card +
      (if P ⟨t, Nat.lt_succ_self t⟩ then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

lemma stageTrack_count_eq_mistakes_in_stage (θ : ℕ → ℕ) (hθ : ∀ m, 0 < θ m)
    {T : ℕ} (bs : Fin T → Bool) :
    ∀ (t : ℕ) (ht : t ≤ T) (m : ℕ),
      (Finset.univ.filter (fun j : Fin t =>
        bs ⟨j.1, lt_of_lt_of_le j.2 ht⟩ = false ∧
        (stageTrack θ j.1 (fun i => bs ⟨i.1, lt_of_lt_of_le (lt_trans i.2 j.2) ht⟩)).1 = m)).card =
      if m < (stageTrack θ t (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 ht⟩)).1 then θ m
      else if m = (stageTrack θ t (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 ht⟩)).1 then
        (stageTrack θ t (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 ht⟩)).2.1
      else 0 := by
  intro t
  induction t with
  | zero =>
    intro _ m
    simp [stageTrack]
  | succ t ih =>
    intro ht m
    have ht' : t ≤ T := Nat.le_of_succ_le ht
    have hih := ih ht' m
    have hsplit := card_filter_fin_succ (fun j : Fin (t + 1) =>
      bs ⟨j.1, lt_of_lt_of_le j.2 ht⟩ = false ∧
      (stageTrack θ j.1 (fun i => bs ⟨i.1, lt_of_lt_of_le (lt_trans i.2 j.2) ht⟩)).1 = m)
    rw [hsplit, hih]
    let st := stageTrack θ t (fun i => bs ⟨i.1, lt_of_lt_of_le i.2 ht'⟩)
    have hcnt_lt : st.2.1 < θ st.1 := stageTrack_count_lt θ hθ t _
    have hnext : stageTrack θ (t + 1) (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 ht⟩) =
        if bs ⟨t, ht⟩ then st
        else if θ st.1 ≤ st.2.1 + 1 then (st.1 + 1, 0, t + 1)
        else (st.1, st.2.1 + 1, st.2.2) := rfl
    rw [hnext]
    change (if m < st.1 then θ m else if m = st.1 then st.2.1 else 0) +
      (if bs ⟨t, ht⟩ = false ∧ st.1 = m then 1 else 0) = _
    cases hbs : bs ⟨t, ht⟩
    · simp only [Bool.false_eq_true, ite_false, true_and]
      by_cases hhit : θ st.1 ≤ st.2.1 + 1
      · rw [if_pos hhit]
        dsimp only
        by_cases hlt : m < st.1
        · rw [if_pos hlt, if_neg (by omega : ¬ st.1 = m), if_pos (by omega : m < st.1 + 1)]
          omega
        · by_cases heq : m = st.1
          · rw [if_neg hlt, if_pos heq, if_pos heq.symm, if_pos (by omega : m < st.1 + 1)]
            rw [heq]; omega
          · rw [if_neg hlt, if_neg heq, if_neg (by omega : ¬ st.1 = m),
                if_neg (by omega : ¬ m < st.1 + 1)]
            split_ifs <;> omega
      · rw [if_neg hhit]
        dsimp only
        by_cases hlt : m < st.1
        · rw [if_pos hlt, if_neg (by omega : ¬ st.1 = m), if_pos hlt]; omega
        · by_cases heq : m = st.1
          · rw [if_neg hlt, if_pos heq, if_pos heq.symm, if_neg hlt, if_pos heq]
          · rw [if_neg hlt, if_neg heq, if_neg (by omega : ¬ st.1 = m), if_neg hlt, if_neg heq]
    · simp

-- Staying in stage m after entering at τ while suffix mistakes < θ m

lemma stageTrack_after_entry (θ : ℕ → ℕ) {T : ℕ} (bs : Fin T → Bool) {τ m : ℕ}
    (hτ : τ ≤ T) (hentry : stageTrack θ τ (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hτ⟩) = (m, 0, τ)) :
    ∀ (d : ℕ) (hd : τ + d ≤ T),
      (Finset.univ.filter (fun j : Fin d => bs ⟨τ + j.1, by omega⟩ = false)).card < θ m →
        stageTrack θ (τ + d) (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hd⟩) =
          (m, (Finset.univ.filter (fun j : Fin d => bs ⟨τ + j.1, by omega⟩ = false)).card, τ) := by
  intro d
  induction d with
  | zero =>
    intro _ _
    simpa using hentry
  | succ d ih =>
    intro hd hlt
    have hd' : τ + d ≤ T := by omega
    have hsplit := card_filter_fin_succ (fun j : Fin (d + 1) => bs ⟨τ + j.1, by omega⟩ = false)
    dsimp only at hsplit
    have hlt_prev : (Finset.univ.filter (fun j : Fin d => bs ⟨τ + j.1, by omega⟩ = false)).card < θ m := by
      omega
    have hprev := ih hd' hlt_prev
    have hstep : stageTrack θ (τ + (d + 1)) (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hd⟩) =
        let st := stageTrack θ (τ + d) (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hd'⟩)
        if bs ⟨τ + d, by omega⟩ then st
        else if θ st.1 ≤ st.2.1 + 1 then (st.1 + 1, 0, τ + d + 1)
        else (st.1, st.2.1 + 1, st.2.2) := rfl
    rw [hstep, hprev, hsplit]
    dsimp only
    cases hbs : bs ⟨τ + d, by omega⟩
    · have hnot : ¬ θ m ≤ (Finset.univ.filter (fun j : Fin d => bs ⟨τ + j.1, by omega⟩ = false)).card + 1 := by
        rw [hbs] at hsplit
        simp only [ite_true] at hsplit
        omega
      simp [hnot]
    · simp

lemma stageTrack_reach_succ_iff (θ : ℕ → ℕ) (hθ : ∀ m, 0 < θ m) {T : ℕ} (bs : Fin T → Bool)
    {τ m : ℕ} (hτ : τ ≤ T)
    (hentry : stageTrack θ τ (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hτ⟩) = (m, 0, τ)) :
    m + 1 ≤ (stageTrack θ T bs).1 ↔
      θ m ≤ (Finset.univ.filter (fun j : Fin (T - τ) => bs ⟨τ + j.1, by omega⟩ = false)).card := by
  constructor
  · intro hreach
    by_contra hlt
    push_neg at hlt
    have hst := stageTrack_after_entry θ bs hτ hentry (T - τ) (by omega) hlt
    have hcongr : stageTrack θ (τ + (T - τ)) (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) =
        stageTrack θ T bs :=
      stageTrack_congr_len θ (by omega) _ _ (fun _ _ _ => rfl)
    have hstT : (stageTrack θ T bs).1 = m := by
      rw [← hcongr, hst]
    omega
  · intro hge
    by_contra hnot
    push_neg at hnot
    have hmono := stageTrack_mono θ bs hτ (le_refl T)
    have hcongrT : stageTrack θ T (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 (le_refl T)⟩) =
        stageTrack θ T bs :=
      stageTrack_congr_len θ rfl _ _ (fun _ _ _ => rfl)
    rw [hentry, hcongrT] at hmono
    have hfin_eq : (stageTrack θ T bs).1 = m := by omega
    have hcnt := stageTrack_count_eq_mistakes_in_stage θ hθ bs T (le_refl T) m
    have hcnt_lt : (stageTrack θ T bs).2.1 < θ m := by
      rw [← hfin_eq]
      exact stageTrack_count_lt θ hθ T bs
    have hsub : (Finset.univ.filter (fun j : Fin (T - τ) => bs ⟨τ + j.1, by omega⟩ = false)).card ≤
        (Finset.univ.filter (fun j : Fin T =>
          bs j = false ∧ (stageTrack θ j.1 (fun i => bs ⟨i.1, lt_trans i.2 j.2⟩)).1 = m)).card := by
      apply Finset.card_le_card_of_injOn (fun j : Fin (T - τ) => (⟨τ + j.1, by omega⟩ : Fin T))
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨hj, ?_⟩
        have hlo := stageTrack_mono θ bs (by omega : τ ≤ τ + j.1) (by omega : τ + j.1 ≤ T)
        have hhi := stageTrack_mono θ bs (by omega : τ + j.1 ≤ T) (le_refl T)
        rw [hentry] at hlo
        rw [hcongrT] at hhi
        dsimp only at hlo hhi
        omega
      · intro j1 _ j2 _ heq
        have hval : τ + j1.1 = τ + j2.1 := congrArg (Fin.val (n := T)) heq
        exact Fin.ext (by omega)
    have hcnt' : (Finset.univ.filter (fun j : Fin T =>
        bs j = false ∧ (stageTrack θ j.1 (fun i => bs ⟨i.1, lt_trans i.2 j.2⟩)).1 = m)).card =
        (stageTrack θ T bs).2.1 := by
      rw [hcongrT] at hcnt
      simpa [hfin_eq] using hcnt
    omega

-- Unique first entry time τ for any stage m ≤ finalStage

lemma stageTrack_entry_unique (θ : ℕ → ℕ) {T : ℕ} (bs : Fin T → Bool) (m : ℕ)
    (hm : m ≤ (stageTrack θ T bs).1) :
    ∃! τ : Fin (T + 1),
      stageTrack θ τ.1 (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ τ.2)⟩) = (m, 0, τ.1) ∧
      ∀ (t : ℕ) (ht : t < τ.1),
        (stageTrack θ t (fun j => bs ⟨j.1, by have := τ.2; omega⟩)).1 < m := by
  have hex : ∃ t : ℕ, ∃ ht : t ≤ T, m ≤ (stageTrack θ t (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 ht⟩)).1 :=
    ⟨T, le_refl T, by simpa using hm⟩
  let τ := Nat.find hex
  have hτ_spec := Nat.find_spec hex
  have hτ_le : τ ≤ T := hτ_spec.1
  have hτ_ge : m ≤ (stageTrack θ τ (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hτ_le⟩)).1 := hτ_spec.2
  have hτ_min : ∀ (t : ℕ) (ht : t < τ),
      (stageTrack θ t (fun j => bs ⟨j.1, by omega⟩)).1 < m := by
    intro t ht
    by_contra hge
    push_neg at hge
    exact Nat.find_min hex ht ⟨by omega, hge⟩
  have hτ_state : stageTrack θ τ (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hτ_le⟩) = (m, 0, τ) := by
    by_cases hτ0 : τ = 0
    · have hcongr := stageTrack_congr_len θ hτ0 (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hτ_le⟩)
        Fin.elim0 (fun i h1 h2 => absurd h2 (Nat.not_lt_zero i))
      rw [hcongr] at hτ_ge ⊢
      simp only [stageTrack] at hτ_ge ⊢
      have hm0 : m = 0 := by omega
      simp [hm0, hτ0]
    · have hτ_succ : τ = (τ - 1) + 1 := by omega
      have ht_le : (τ - 1) + 1 ≤ T := by omega
      have hcongr := stageTrack_congr_len θ hτ_succ (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 hτ_le⟩)
        (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 ht_le⟩) (fun _ _ _ => rfl)
      rw [hcongr] at hτ_ge ⊢
      let st := stageTrack θ (τ - 1) (fun j => bs ⟨j.1, by omega⟩)
      have hprev_lt : st.1 < m := hτ_min (τ - 1) (by omega)
      have hnext : stageTrack θ ((τ - 1) + 1) (fun j => bs ⟨j.1, lt_of_lt_of_le j.2 ht_le⟩) =
          if bs ⟨τ - 1, by omega⟩ then st
          else if θ st.1 ≤ st.2.1 + 1 then (st.1 + 1, 0, (τ - 1) + 1)
          else (st.1, st.2.1 + 1, st.2.2) := rfl
      rw [hnext] at hτ_ge ⊢
      split_ifs at hτ_ge ⊢ with h1 h2
      · omega
      · dsimp only at hτ_ge
        have heq : st.1 + 1 = m := by omega
        simp [heq, hτ_succ.symm]
      · dsimp only at hτ_ge; omega
  refine ⟨⟨τ, Nat.lt_succ_of_le hτ_le⟩, ⟨hτ_state, hτ_min⟩, ?_⟩
  rintro ⟨τ', hτ'lt⟩ ⟨hstate', hmin'⟩
  ext
  dsimp only
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hτ_min τ' hlt
    rw [hstate'] at this
    exact lt_irrefl m this
  · have := hmin' τ hgt
    rw [hτ_state] at this
    exact lt_irrefl m this

-- Pure BehavioralLearner definition of the doubling wrapper

noncomputable def doublingLearner {n k : ℕ} (θ : ℕ → ℕ) (Am : ℕ → BehavioralLearner n k) :
    BehavioralLearner n k where
  prob := fun t h =>
    let bs : Fin t → Bool := fun j => (h.1 j).2.2
    let st := stageTrack θ t bs
    have hτ : st.2.2 ≤ t := stageTrack_start_le θ t bs
    let pastSuf : PastHist n k (t - st.2.2) := fun j => h.1 ⟨st.2.2 + j.1, by omega⟩
    (Am st.1).prob (t - st.2.2) (pastSuf, h.2)
  isProb := fun t h => (Am _).isProb _ _

-- Suffix sequence & concatenation helpers

def seqSuffix {n k T : ℕ} (s : Seq n k T) {τ : ℕ} (hτ : τ ≤ T) : Seq n k (T - τ) :=
  fun j => s ⟨τ + j.1, by omega⟩

lemma isValidSeq_seqSuffix {n k r T : ℕ} (hn : 0 < n) (s : Seq n k T) {τ : ℕ} (hτ : τ ≤ T)
    (hr : bestExpertMistakes hn s ≤ r) :
    IsValidSeq n k r (seqSuffix s hτ) := by
  obtain ⟨i, hi⟩ := exists_expertMistakes_eq_best hn s
  refine ⟨i, le_trans ?_ (by omega : expertMistakes s i ≤ r)⟩
  unfold expertMistakes
  apply Finset.card_le_card_of_injOn (fun j : Fin (T - τ) => (⟨τ + j.1, by omega⟩ : Fin T))
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, seqSuffix] at hj ⊢
    exact hj
  · intro j1 _ j2 _ heq
    have hval : τ + j1.1 = τ + j2.1 := congrArg (Fin.val (n := T)) heq
    exact Fin.ext (by omega)

def concatTraj {k T τ : ℕ} (hτ : τ ≤ T) (u : Fin τ → Fin k) (v : Fin (T - τ) → Fin k) :
    Fin T → Fin k :=
  fun t => if ht : t.1 < τ then u ⟨t.1, ht⟩ else v ⟨t.1 - τ, by omega⟩

lemma concatTraj_prefix {k T τ : ℕ} (hτ : τ ≤ T) (u : Fin τ → Fin k) (v : Fin (T - τ) → Fin k) :
    (fun j : Fin τ => concatTraj hτ u v ⟨j.1, lt_of_lt_of_le j.2 hτ⟩) = u := by
  funext j; simp [concatTraj, j.2]

lemma concatTraj_suffix {k T τ : ℕ} (hτ : τ ≤ T) (u : Fin τ → Fin k) (v : Fin (T - τ) → Fin k)
    (j : Fin (T - τ)) :
    concatTraj hτ u v ⟨τ + j.1, by omega⟩ = v j := by
  have hnot : ¬ τ + j.1 < τ := by omega
  simp only [concatTraj, hnot, dite_false]
  congr 1; ext; dsimp only; omega

-- Shifted behavioral learner after observing a fixed prefix (s_{<τ}, u)

noncomputable def shiftedLearner {n k T τ : ℕ} (A : BehavioralLearner n k) (s : Seq n k T)
    (hτ : τ ≤ T) (u : Fin τ → Fin k) : BehavioralLearner n k where
  prob := fun j h =>
    let pastFull : PastHist n k (τ + j) := fun i =>
      if hi : i.1 < τ then obsPastPrefix s hτ u ⟨i.1, hi⟩
      else h.1 ⟨i.1 - τ, by omega⟩
    A.prob (τ + j) (pastFull, h.2)
  isProb := fun _ _ => A.isProb _ _

lemma behavioralTrajProb_concat {n k T τ : ℕ} (A : BehavioralLearner n k) (s : Seq n k T)
    (hτ : τ ≤ T) (u : Fin τ → Fin k) (v : Fin (T - τ) → Fin k) :
    behavioralTrajProb A s (concatTraj hτ u v) =
      prefixProb A s hτ u * behavioralTrajProb (shiftedLearner A s hτ u) (seqSuffix s hτ) v := by
  unfold behavioralTrajProb prefixProb
  let e : Fin T ≃ Fin τ ⊕ Fin (T - τ) :=
    { toFun := fun t => if ht : t.1 < τ then Sum.inl ⟨t.1, ht⟩ else Sum.inr ⟨t.1 - τ, by omega⟩
      invFun := fun
        | Sum.inl j => ⟨j.1, lt_of_lt_of_le j.2 hτ⟩
        | Sum.inr j => ⟨τ + j.1, by omega⟩
      left_inv := fun t => by
        dsimp only
        split_ifs with ht
        · rfl
        · ext; dsimp only; omega
      right_inv := fun x => by
        rcases x with j | j
        · simp [j.2]
        · have hnot : ¬ τ + j.1 < τ := by omega
          simp only [hnot, dite_false, Sum.inr.injEq]
          ext; dsimp only; omega }
  rw [Fintype.prod_equiv e _ (fun x => match x with
      | Sum.inl j => A.prob j.1 (obsHistPrefix s hτ u j) (u j)
      | Sum.inr j => (shiftedLearner A s hτ u).prob j.1 (obsHist (seqSuffix s hτ) v j) (v j))]
  · rw [Fintype.prod_sum_type]
  · intro t
    dsimp only [e]
    simp only [Equiv.coe_fn_mk]
    by_cases ht : t.1 < τ
    · rw [dif_pos ht]
      dsimp only
      have hval : concatTraj hτ u v t = u ⟨t.1, ht⟩ := by simp [concatTraj, ht]
      have hhist : obsHist s (concatTraj hτ u v) t = obsHistPrefix s hτ u ⟨t.1, ht⟩ := by
        unfold obsHist obsHistPrefix obsPast obsPastPrefix
        apply Prod.ext
        · funext i
          have hi : i.1 < τ := lt_trans i.2 ht
          simp [concatTraj, hi]
        · rfl
      rw [hval, hhist]
    · rw [dif_neg ht]
      dsimp only
      let j0 : Fin (T - τ) := ⟨t.1 - τ, by omega⟩
      have hval : concatTraj hτ u v t = v j0 := by simp [concatTraj, ht, j0]
      have hhist_eq : ∀ (j : Fin (T - τ)),
          A.prob (τ + j.1) (obsHist s (concatTraj hτ u v) ⟨τ + j.1, by omega⟩) (v j) =
          (shiftedLearner A s hτ u).prob j.1 (obsHist (seqSuffix s hτ) v j) (v j) := by
        intro j
        unfold shiftedLearner
        dsimp only
        congr 1
        apply Prod.ext
        · funext i
          dsimp only [obsHist, obsPast, obsPastPrefix, seqSuffix]
          split_ifs with hi
          · simp [concatTraj, hi]
          · have hsub : τ + (i.1 - τ) = i.1 := by omega
            have hfin : (⟨τ + (i.1 - τ), by have := i.2; omega⟩ : Fin T) =
                ⟨i.1, by have := i.2; omega⟩ := by ext; exact hsub
            simp only [concatTraj, hi, dite_false, hfin]
        · rfl
      have ht_fin : t = ⟨τ + j0.1, by omega⟩ := by ext; dsimp only [j0]; omega
      have hmove : ∀ (t1 t2 : Fin T), t1 = t2 →
          A.prob t1.1 (obsHist s (concatTraj hτ u v) t1) (v j0) =
          A.prob t2.1 (obsHist s (concatTraj hτ u v) t2) (v j0) := by
        intro t1 t2 heq; subst heq; rfl
      rw [hval]
      exact (hmove t ⟨τ + j0.1, by omega⟩ ht_fin).trans (hhist_eq j0)

-- Five-line complement trick: if B₁, B₂ agree on all trajectories with < θ mistakes,
-- they have identical probability of incurring ≥ θ mistakes

lemma prob_ge_mistakes_eq_of_agree_lt {n k L : ℕ} (B₁ B₂ : BehavioralLearner n k)
    (s : Seq n k L) (θ : ℕ)
    (hagree : ∀ v : Fin L → Fin k, trajMistakes s v < θ →
      behavioralTrajProb B₁ s v = behavioralTrajProb B₂ s v) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin L → Fin k => θ ≤ trajMistakes s v),
        behavioralTrajProb B₁ s v =
      ∑ v ∈ Finset.univ.filter (fun v : Fin L → Fin k => θ ≤ trajMistakes s v),
        behavioralTrajProb B₂ s v := by
  have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun v : Fin L → Fin k => θ ≤ trajMistakes s v) (f := behavioralTrajProb B₁ s)
  have h2 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun v : Fin L → Fin k => θ ≤ trajMistakes s v) (f := behavioralTrajProb B₂ s)
  rw [(isProbDist_behavioralTrajProb B₁ s).2] at h1
  rw [(isProbDist_behavioralTrajProb B₂ s).2] at h2
  have hlt_eq : ∑ v ∈ Finset.univ.filter (fun v : Fin L → Fin k => ¬ θ ≤ trajMistakes s v),
        behavioralTrajProb B₁ s v =
      ∑ v ∈ Finset.univ.filter (fun v : Fin L → Fin k => ¬ θ ≤ trajMistakes s v),
        behavioralTrajProb B₂ s v := by
    apply Finset.sum_congr rfl
    intro v hv
    exact hagree v (not_le.mp (Finset.mem_filter.mp hv).2)
  linarith

-- Stage transition probability bound: P(stage ≥ m + 1) ≤ (1 / 4) * P(stage ≥ m)

lemma doubling_stage_prob_step {n k T : ℕ} (θ : ℕ → ℕ) (hθ : ∀ m, 0 < θ m)
    (Am : ℕ → BehavioralLearner n k) (s : Seq n k T) (m : ℕ) (E : ℝ)
    (hAm : ∀ (τ : ℕ) (hτ : τ ≤ T), behavioralErr (Am m) (seqSuffix s hτ) ≤ E)
    (hθE : 4 * E ≤ (θ m : ℝ)) :
    let D := doublingLearner θ Am
    let fb : (Fin T → Fin k) → Fin T → Bool := fun yhat t => decide (yhat t = (s t).2)
    ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k => m + 1 ≤ (stageTrack θ T (fb yhat)).1),
        behavioralTrajProb D s yhat ≤
      (1 / 4 : ℝ) *
      ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k => m ≤ (stageTrack θ T (fb yhat)).1),
        behavioralTrajProb D s yhat := by
  intro D fb
  let Entry := Σ τ : Fin (T + 1), Fin τ.1 → Fin k
  let isEntry : Entry → Prop := fun ⟨τ, u⟩ =>
    let bu : Fin τ.1 → Bool := fun j => decide (u j = (s ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ τ.2)⟩).2)
    stageTrack θ τ.1 bu = (m, 0, τ.1) ∧
    ∀ (t : ℕ) (ht : t < τ.1), (stageTrack θ t (fun j => bu ⟨j.1, lt_trans j.2 ht⟩)).1 < m
  let entryOf : (yhat : Fin T → Fin k) → Entry := fun yhat =>
    if h : m ≤ (stageTrack θ T (fb yhat)).1 then
      let τ := Classical.choose (stageTrack_entry_unique θ (fb yhat) m h)
      ⟨τ, fun j => yhat ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ τ.2)⟩⟩
    else ⟨⟨0, Nat.zero_lt_succ T⟩, Fin.elim0⟩
  have hentry_mem : ∀ yhat : Fin T → Fin k, m ≤ (stageTrack θ T (fb yhat)).1 →
      isEntry (entryOf yhat) := by
    intro yhat hm
    simp only [entryOf, hm, dite_true, isEntry]
    exact (Classical.choose_spec (stageTrack_entry_unique θ (fb yhat) m hm)).1
  have hentry_iff : ∀ (yhat : Fin T → Fin k) (e : Entry), isEntry e →
      ((m ≤ (stageTrack θ T (fb yhat)).1 ∧ entryOf yhat = e) ↔
        (fun j : Fin e.1.1 => yhat ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ e.1.2)⟩) = e.2) := by
    intro yhat ⟨τ, u⟩ he
    constructor
    · rintro ⟨hm, hEq⟩
      have h1 : entryOf yhat = ⟨τ, u⟩ := hEq
      simp only [entryOf, hm, dite_true] at h1
      cases h1
      rfl
    · intro hpre
      dsimp only at hpre
      have hτ_le : τ.1 ≤ T := Nat.le_of_lt_succ τ.2
      have hbu_eq : (fun j : Fin τ.1 => fb yhat ⟨j.1, lt_of_lt_of_le j.2 hτ_le⟩) =
          (fun j : Fin τ.1 => decide (u j = (s ⟨j.1, lt_of_lt_of_le j.2 hτ_le⟩).2)) := by
        funext j; simp only [fb]; rw [← congrFun hpre j]
      have hst_τ : stageTrack θ τ.1 (fun j => fb yhat ⟨j.1, lt_of_lt_of_le j.2 hτ_le⟩) = (m, 0, τ.1) := by
        rw [hbu_eq]; exact he.1
      have hmono := stageTrack_mono θ (fb yhat) hτ_le (le_refl T)
      have hcongrT := stageTrack_congr_len θ rfl
        (fun j => fb yhat ⟨j.1, lt_of_lt_of_le j.2 (le_refl T)⟩) (fb yhat) (fun _ _ _ => rfl)
      rw [hst_τ, hcongrT] at hmono
      have hm : m ≤ (stageTrack θ T (fb yhat)).1 := hmono
      refine ⟨hm, ?_⟩
      simp only [entryOf, hm, dite_true]
      have huniq := (Classical.choose_spec (stageTrack_entry_unique θ (fb yhat) m hm)).2 τ
        ⟨hst_τ, fun t ht => by
          have h1 := he.2 t ht
          have hbu_t : (fun j : Fin t => fb yhat ⟨j.1, by have := τ.2; omega⟩) =
              (fun j : Fin t => decide (u ⟨j.1, lt_trans j.2 ht⟩ = (s ⟨j.1, by have := τ.2; omega⟩).2)) := by
            funext j; simp only [fb]; rw [← congrFun hpre ⟨j.1, lt_trans j.2 ht⟩]
          rw [hbu_t]; exact h1⟩
      cases huniq
      congr 1
  have hRHS : ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k => m ≤ (stageTrack θ T (fb yhat)).1),
        behavioralTrajProb D s yhat =
      ∑ e ∈ Finset.univ.filter isEntry, prefixProb D s (Nat.le_of_lt_succ e.1.2) e.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun yhat : Fin T → Fin k => m ≤ (stageTrack θ T (fb yhat)).1))
        (g := entryOf) (t := Finset.univ.filter isEntry)
        (fun yhat hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hentry_mem yhat (Finset.mem_filter.mp hy).2⟩)]
    apply Finset.sum_congr rfl
    intro e he
    have he_is : isEntry e := (Finset.mem_filter.mp he).2
    have hfilt : (Finset.univ.filter (fun yhat : Fin T → Fin k => m ≤ (stageTrack θ T (fb yhat)).1)).filter
        (fun yhat => entryOf yhat = e) =
        Finset.univ.filter (fun yhat : Fin T → Fin k =>
          (fun j : Fin e.1.1 => yhat ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ e.1.2)⟩) = e.2) := by
      ext yhat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hentry_iff yhat e he_is
    rw [hfilt]
    exact sum_behavioralTrajProb_prefix D s (T - e.1.1) e.1.1 (by omega) e.2
  have hLHS : ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k => m + 1 ≤ (stageTrack θ T (fb yhat)).1),
        behavioralTrajProb D s yhat =
      ∑ e ∈ Finset.univ.filter isEntry,
        prefixProb D s (Nat.le_of_lt_succ e.1.2) e.2 *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (T - e.1.1) → Fin k =>
            θ m ≤ trajMistakes (seqSuffix s (Nat.le_of_lt_succ e.1.2)) v),
            behavioralTrajProb (Am m) (seqSuffix s (Nat.le_of_lt_succ e.1.2)) v := by
    rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun yhat : Fin T → Fin k => m + 1 ≤ (stageTrack θ T (fb yhat)).1))
        (g := entryOf) (t := Finset.univ.filter isEntry)
        (fun yhat hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hentry_mem yhat (by have := (Finset.mem_filter.mp hy).2; omega)⟩)]
    apply Finset.sum_congr rfl
    intro e he
    have he_is : isEntry e := (Finset.mem_filter.mp he).2
    rcases e with ⟨τ, u⟩
    have hτ_le : τ.1 ≤ T := Nat.le_of_lt_succ τ.2
    let sSuf := seqSuffix s hτ_le
    let B₁ := shiftedLearner D s hτ_le u
    have hentry_of_pre : ∀ yhat : Fin T → Fin k,
        (fun j : Fin τ.1 => yhat ⟨j.1, lt_of_lt_of_le j.2 hτ_le⟩) = u →
        stageTrack θ τ.1 (fun i => fb yhat ⟨i.1, lt_of_lt_of_le i.2 hτ_le⟩) = (m, 0, τ.1) := by
      intro yhat hpre
      have hbu : (fun i : Fin τ.1 => fb yhat ⟨i.1, lt_of_lt_of_le i.2 hτ_le⟩) =
          (fun i : Fin τ.1 => decide (u i = (s ⟨i.1, lt_of_lt_of_le i.2 hτ_le⟩).2)) := by
        funext i; simp only [fb]; rw [← congrFun hpre i]
      rw [hbu]; exact he_is.1
    have hagree : ∀ v : Fin (T - τ.1) → Fin k, trajMistakes sSuf v < θ m →
        behavioralTrajProb B₁ sSuf v = behavioralTrajProb (Am m) sSuf v := by
      intro v hv
      unfold behavioralTrajProb
      apply Finset.prod_congr rfl
      intro j _
      let yhat := concatTraj hτ_le u v
      have hentry_y := hentry_of_pre yhat (concatTraj_prefix hτ_le u v)
      have hmist_lt : (Finset.univ.filter (fun i : Fin j.1 => fb yhat ⟨τ.1 + i.1, by omega⟩ = false)).card < θ m := by
        have hle : (Finset.univ.filter (fun i : Fin j.1 => fb yhat ⟨τ.1 + i.1, by omega⟩ = false)).card ≤
            trajMistakes sSuf v := by
          unfold trajMistakes
          apply Finset.card_le_card_of_injOn (fun i : Fin j.1 => (⟨i.1, lt_trans i.2 j.2⟩ : Fin (T - τ.1)))
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, fb, yhat,
              decide_eq_false_iff_not, sSuf, seqSuffix] at hi ⊢
            have hcs := concatTraj_suffix hτ_le u v ⟨i.1, lt_trans i.2 j.2⟩
            dsimp only at hcs
            rwa [hcs] at hi
          · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (Fin.val (n := T - τ.1)) heq)
        omega
      have hst_j := stageTrack_after_entry θ (fb yhat) hτ_le hentry_y j.1 (by omega) hmist_lt
      unfold B₁ shiftedLearner D doublingLearner
      dsimp only
      have hbs_eq : (fun i : Fin (τ.1 + j.1) =>
          (if hi : i.1 < τ.1 then obsPastPrefix s hτ_le u ⟨i.1, hi⟩
           else (obsHist sSuf v j).1 ⟨i.1 - τ.1, by omega⟩).2.2) =
          (fun i : Fin (τ.1 + j.1) => fb yhat ⟨i.1, by omega⟩) := by
        funext i
        dsimp only [fb, yhat, obsHist, obsPast, obsPastPrefix, sSuf, seqSuffix]
        split_ifs with hi
        · simp [concatTraj, hi]
        · have hsub : τ.1 + (i.1 - τ.1) = i.1 := by omega
          have hfin : (⟨τ.1 + (i.1 - τ.1), by have := i.2; omega⟩ : Fin T) =
              ⟨i.1, by have := i.2; omega⟩ := by ext; exact hsub
          simp only [concatTraj, hi, dite_false, hfin]
      have hst_eval : stageTrack θ (τ.1 + j.1)
          (fun i : Fin (τ.1 + j.1) =>
            (if hi : i.1 < τ.1 then obsPastPrefix s hτ_le u ⟨i.1, hi⟩
             else (obsHist sSuf v j).1 ⟨i.1 - τ.1, by omega⟩).2.2) =
          (m, (Finset.univ.filter (fun i : Fin j.1 => fb yhat ⟨τ.1 + i.1, by omega⟩ = false)).card, τ.1) := by
        rw [hbs_eq]; exact hst_j
      set st := stageTrack θ (τ.1 + j.1)
          (fun i : Fin (τ.1 + j.1) =>
            (if hi : i.1 < τ.1 then obsPastPrefix s hτ_le u ⟨i.1, hi⟩
             else (obsHist sSuf v j).1 ⟨i.1 - τ.1, by omega⟩).2.2)
      have hst1 : st.1 = m := by rw [hst_eval]
      have hst2 : st.2.2 = τ.1 := by rw [hst_eval]
      have harg_gen : ∀ (a : ℕ) (ha : a = τ.1) (hle : a ≤ τ.1 + j.1),
          (⟨τ.1 + j.1 - a,
            (fun i : Fin (τ.1 + j.1 - a) =>
              (if hi : a + i.1 < τ.1 then obsPastPrefix s hτ_le u ⟨a + i.1, hi⟩
               else (obsHist sSuf v j).1 ⟨a + i.1 - τ.1, by omega⟩),
              (obsHist sSuf v j).2)⟩ : AllHist n k) =
          ⟨j.1, obsHist sSuf v j⟩ := by
        intro a ha _
        subst ha
        have hsub0 : τ.1 + j.1 - τ.1 = j.1 := Nat.add_sub_cancel_left τ.1 j.1
        have hEq1 : ∀ (d : ℕ) (hd : d = j.1),
            (⟨d, (fun i : Fin d =>
              (if hi : τ.1 + i.1 < τ.1 then obsPastPrefix s hτ_le u ⟨τ.1 + i.1, hi⟩
               else (obsHist sSuf v j).1 ⟨τ.1 + i.1 - τ.1, by omega⟩),
              (obsHist sSuf v j).2)⟩ : AllHist n k) = ⟨j.1, obsHist sSuf v j⟩ := by
          intro d hd
          subst hd
          congr 1
          apply Prod.ext
          · funext i
            have hnot : ¬ τ.1 + i.1 < τ.1 := by omega
            simp only [hnot, dite_false]
            apply congrArg (obsHist sSuf v j).1
            apply Fin.ext
            dsimp only
            omega
          · rfl
        exact hEq1 (τ.1 + j.1 - τ.1) hsub0
      have harg := harg_gen st.2.2 hst2 (stageTrack_start_le θ (τ.1 + j.1) _)
      have hstep1 := congrArg (fun p : AllHist n k => (Am m).prob p.1 p.2 (v j)) harg
      rw [hst1]
      exact hstep1
    have hfib_eq : ∑ yhat ∈ (Finset.univ.filter (fun yhat : Fin T → Fin k =>
          m + 1 ≤ (stageTrack θ T (fb yhat)).1)).filter (fun yhat => entryOf yhat = ⟨τ, u⟩),
          behavioralTrajProb D s yhat =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (T - τ.1) → Fin k => θ m ≤ trajMistakes sSuf v),
          behavioralTrajProb D s (concatTraj hτ_le u v) := by
      refine Finset.sum_bij (fun yhat _ => fun j : Fin (T - τ.1) => yhat ⟨τ.1 + j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro yhat hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hm : m ≤ (stageTrack θ T (fb yhat)).1 := by omega
        have hpre := (hentry_iff yhat ⟨τ, u⟩ he_is).mp ⟨hm, hy.2⟩
        dsimp only at hpre
        have hreach := (stageTrack_reach_succ_iff θ hθ (fb yhat) hτ_le (hentry_of_pre yhat hpre)).mp hy.1
        simpa [trajMistakes, sSuf, seqSuffix, fb] using hreach
      · intro y1 hy1 y2 hy2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        have hpre1 := (hentry_iff y1 ⟨τ, u⟩ he_is).mp ⟨by omega, hy1.2⟩
        have hpre2 := (hentry_iff y2 ⟨τ, u⟩ he_is).mp ⟨by omega, hy2.2⟩
        funext t
        by_cases ht : t.1 < τ.1
        · have h1 := congrFun hpre1 ⟨t.1, ht⟩
          have h2 := congrFun hpre2 ⟨t.1, ht⟩
          exact h1.trans h2.symm
        · have h1 := congrFun heq ⟨t.1 - τ.1, by omega⟩
          have hfin : (⟨τ.1 + (t.1 - τ.1), by omega⟩ : Fin T) = t := by ext; dsimp only; omega
          simpa [hfin] using h1
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨concatTraj hτ_le u v, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hpre := concatTraj_prefix hτ_le u v
          have hentry_eq := (hentry_iff (concatTraj hτ_le u v) ⟨τ, u⟩ he_is).mpr hpre
          have hreach : m + 1 ≤ (stageTrack θ T (fb (concatTraj hτ_le u v))).1 := by
            rw [stageTrack_reach_succ_iff θ hθ (fb (concatTraj hτ_le u v)) hτ_le
                (hentry_of_pre (concatTraj hτ_le u v) hpre)]
            have hcard_eq : (Finset.univ.filter (fun j : Fin (T - τ.1) =>
                fb (concatTraj hτ_le u v) ⟨τ.1 + j.1, by omega⟩ = false)).card = trajMistakes sSuf v := by
              unfold trajMistakes sSuf seqSuffix
              congr 1; ext j; simp [fb, concatTraj_suffix]
            rw [hcard_eq]
            exact hv
          exact ⟨hreach, hentry_eq.2⟩
        · funext j; exact concatTraj_suffix hτ_le u v j
      · intro yhat hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hpre := (hentry_iff yhat ⟨τ, u⟩ he_is).mp ⟨by omega, hy.2⟩
        dsimp only at hpre
        congr 1
        funext t
        dsimp only [concatTraj]
        split_ifs with ht
        · exact congrFun hpre ⟨t.1, ht⟩
        · congr 1; ext; dsimp only; omega
    rw [hfib_eq]
    simp_rw [behavioralTrajProb_concat D s hτ_le u, ← Finset.mul_sum]
    congr 1
    exact prob_ge_mistakes_eq_of_agree_lt B₁ (Am m) sSuf (θ m) hagree
  rw [hLHS, hRHS, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [mul_comm (1 / 4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (prefixProb_nonneg D s (Nat.le_of_lt_succ e.1.2) e.2)
  have hθ_pos : (0 : ℝ) < (θ m : ℝ) := by exact_mod_cast hθ m
  let sS := seqSuffix s (Nat.le_of_lt_succ e.1.2)
  let Fset := Finset.univ.filter (fun v : Fin (T - e.1.1) → Fin k => θ m ≤ trajMistakes sS v)
  have hmarkov : (θ m : ℝ) * ∑ v ∈ Fset, behavioralTrajProb (Am m) sS v ≤ E := by
    calc
      (θ m : ℝ) * ∑ v ∈ Fset, behavioralTrajProb (Am m) sS v
          = ∑ v ∈ Fset, behavioralTrajProb (Am m) sS v * (θ m : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ ≤ ∑ v ∈ Fset, behavioralTrajProb (Am m) sS v * (trajMistakes sS v : ℝ) :=
            Finset.sum_le_sum (fun v hv => mul_le_mul_of_nonneg_left
              (by exact_mod_cast (Finset.mem_filter.mp hv).2) (behavioralTrajProb_nonneg _ _ v))
      _ ≤ behavioralErr (Am m) sS :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun v _ _ => mul_nonneg (behavioralTrajProb_nonneg _ _ v) (Nat.cast_nonneg _))
      _ ≤ E := hAm e.1.1 (Nat.le_of_lt_succ e.1.2)
  nlinarith

-- Modular decomposition of expected mistakes of doublingLearner into stage probabilities

lemma doubling_err_le_sum_stages {n k T : ℕ} (θm : ℕ → ℕ) (hθ : ∀ m, 0 < θm m)
    (Am : ℕ → BehavioralLearner n k) (s : Seq n k T) :
    let D := doublingLearner θm Am
    let fb : (Fin T → Fin k) → Fin T → Bool := fun yhat t => decide (yhat t = (s t).2)
    behavioralErr D s ≤
      ∑ m ∈ Finset.range (T + 1),
        (∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k =>
          m ≤ (stageTrack θm T (fb yhat)).1), behavioralTrajProb D s yhat) * (θm m : ℝ) := by
  intro D fb
  unfold behavioralErr
  have hpoint : ∀ yhat : Fin T → Fin k,
      (trajMistakes s yhat : ℝ) ≤
        ∑ m ∈ Finset.range (T + 1),
          if m ≤ (stageTrack θm T (fb yhat)).1 then (θm m : ℝ) else 0 := by
    intro yhat
    have hdecomp : trajMistakes s yhat =
        ∑ m ∈ Finset.range (T + 1),
          (Finset.univ.filter (fun t : Fin T =>
            fb yhat t = false ∧
            (stageTrack θm t.1 (fun i => fb yhat ⟨i.1, lt_trans i.2 t.2⟩)).1 = m)).card := by
      unfold trajMistakes
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun t : Fin T => yhat t ≠ (s t).2))
        (t := Finset.range (T + 1))
        (f := fun t : Fin T => (stageTrack θm t.1 (fun i => fb yhat ⟨i.1, lt_trans i.2 t.2⟩)).1)
        (fun t _ => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (le_trans (stageTrack_stage_le_time θm t.1 _) (le_of_lt t.2))))
      rw [hpart]
      apply Finset.sum_congr rfl
      intro m _
      congr 1; ext t; simp [fb]
    rw [hdecomp, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro m _
    have hcnt := stageTrack_count_eq_mistakes_in_stage θm hθ (fb yhat) T (le_refl T) m
    have hcnt_lt := stageTrack_count_lt θm hθ T (fb yhat)
    have hcongrT := stageTrack_congr_len θm rfl
      (fun j => fb yhat ⟨j.1, lt_of_lt_of_le j.2 (le_refl T)⟩) (fb yhat) (fun _ _ _ => rfl)
    rw [hcongrT] at hcnt
    have hcnt' : (Finset.univ.filter (fun t : Fin T =>
        fb yhat t = false ∧
        (stageTrack θm t.1 (fun i => fb yhat ⟨i.1, lt_trans i.2 t.2⟩)).1 = m)).card =
        if m < (stageTrack θm T (fb yhat)).1 then θm m
        else if m = (stageTrack θm T (fb yhat)).1 then (stageTrack θm T (fb yhat)).2.1
        else 0 := by
      simpa using hcnt
    rw [hcnt']
    by_cases hlt : m < (stageTrack θm T (fb yhat)).1
    · rw [if_pos hlt, if_pos (le_of_lt hlt)]
    · rw [if_neg hlt]
      by_cases heq : m = (stageTrack θm T (fb yhat)).1
      · rw [if_pos heq, if_pos (le_of_eq heq)]
        exact_mod_cast le_of_lt (by rw [heq]; exact hcnt_lt)
      · rw [if_neg heq, if_neg (by omega : ¬ m ≤ (stageTrack θm T (fb yhat)).1)]
        simp
  calc
    ∑ yhat : Fin T → Fin k, behavioralTrajProb D s yhat * (trajMistakes s yhat : ℝ)
        ≤ ∑ yhat : Fin T → Fin k, behavioralTrajProb D s yhat *
            ∑ m ∈ Finset.range (T + 1),
              if m ≤ (stageTrack θm T (fb yhat)).1 then (θm m : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro yhat _
          exact mul_le_mul_of_nonneg_left (hpoint yhat) (behavioralTrajProb_nonneg D s yhat)
    _ = ∑ m ∈ Finset.range (T + 1),
          (∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k =>
            m ≤ (stageTrack θm T (fb yhat)).1), behavioralTrajProb D s yhat) * (θm m : ℝ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.sum_mul, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro yhat _
          split_ifs <;> ring

-- Pure real/nat geometric-sum arithmetic for Corollary 8

lemma sum_quarter_pow_le (N : ℕ) :
    ∑ i ∈ Finset.range N, ((1 / 4 : ℝ) ^ i) ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have hrew : ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by ring
  rw [hrew]
  have hnonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N := by positivity
  linarith

lemma sum_half_pow_le (N : ℕ) :
    ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hrew : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
  rw [hrew]
  have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

lemma doubling_sum_algebra (L : ℝ) (hL : 2 ≤ L) (rStar N : ℕ)
    (pStage : ℕ → ℝ) (hp0 : ∀ m, 0 ≤ pStage m) (hp1 : ∀ m, pStage m ≤ 1)
    (r0 : ℕ) (hr0_ge : L ≤ (r0 : ℝ)) (hr0_lt : (r0 : ℝ) < L + 1)
    (θm : ℕ → ℕ)
    (hθ_lt : ∀ m, (θm m : ℝ) < 4 * ((128 / 7 : ℝ) * L + 32 * ((2 ^ m * r0 : ℕ) : ℝ)) + 1)
    (hstep : ∀ m, rStar ≤ 2 ^ m * r0 → pStage (m + 1) ≤ (1 / 4 : ℝ) * pStage m) :
    ∑ m ∈ Finset.range N, pStage m * (θm m : ℝ) ≤ 483 * L + 916 * (rStar : ℝ) := by
  have hr0_le_half : (r0 : ℝ) ≤ (3 / 2 : ℝ) * L := by linarith
  have h1_le_half : (1 : ℝ) ≤ (1 / 2 : ℝ) * L := by linarith
  have hdecay : ∀ j₀ : ℕ, rStar ≤ 2 ^ j₀ * r0 → ∀ i : ℕ, pStage (j₀ + i) ≤ (1 / 4 : ℝ) ^ i := by
    intro j₀ hj₀ i
    induction i with
    | zero => simpa using hp1 j₀
    | succ i ih =>
      have hge : rStar ≤ 2 ^ (j₀ + i) * r0 := by
        have hpow : 2 ^ j₀ ≤ 2 ^ (j₀ + i) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right j₀ i)
        have hmul := Nat.mul_le_mul_right r0 hpow
        omega
      have hst := hstep (j₀ + i) hge
      calc
        pStage (j₀ + (i + 1)) = pStage ((j₀ + i) + 1) := by ring_nf
        _ ≤ (1 / 4 : ℝ) * pStage (j₀ + i) := hst
        _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i := by linarith
        _ = (1 / 4 : ℝ) ^ (i + 1) := by ring
  have htail : ∀ (j₀ M : ℕ), rStar ≤ 2 ^ j₀ * r0 →
      ∑ i ∈ Finset.range M, pStage (j₀ + i) * (θm (j₀ + i) : ℝ) ≤
        (4 / 3 : ℝ) * (4 * (128 / 7 : ℝ) * L + 1) + 8 * 32 * ((2 ^ j₀ * r0 : ℕ) : ℝ) := by
    intro j₀ M hj₀
    let A0 : ℝ := 4 * (128 / 7 : ℝ) * L + 1
    let B0 : ℝ := 4 * 32 * ((2 ^ j₀ * r0 : ℕ) : ℝ)
    have hterm : ∀ i : ℕ, pStage (j₀ + i) * (θm (j₀ + i) : ℝ) ≤
        (1 / 4 : ℝ) ^ i * A0 + (1 / 2 : ℝ) ^ i * B0 := by
      intro i
      have hp := hdecay j₀ hj₀ i
      have hθi := le_of_lt (hθ_lt (j₀ + i))
      have hrm_eq : ((2 ^ (j₀ + i) * r0 : ℕ) : ℝ) = (2 : ℝ) ^ i * ((2 ^ j₀ * r0 : ℕ) : ℝ) := by
        rw [pow_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
        norm_num; ring
      rw [hrm_eq] at hθi
      have h1 : pStage (j₀ + i) * (θm (j₀ + i) : ℝ) ≤ (1 / 4 : ℝ) ^ i * (A0 + (2 : ℝ) ^ i * B0) :=
        le_trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left (by dsimp only [A0, B0]; linarith) (by positivity))
      have hpow_simp : (1 / 4 : ℝ) ^ i * ((2 : ℝ) ^ i * B0) = (1 / 2 : ℝ) ^ i * B0 := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      linarith
    calc
      ∑ i ∈ Finset.range M, pStage (j₀ + i) * (θm (j₀ + i) : ℝ)
          ≤ ∑ i ∈ Finset.range M, ((1 / 4 : ℝ) ^ i * A0 + (1 / 2 : ℝ) ^ i * B0) :=
            Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i ∈ Finset.range M, (1 / 4 : ℝ) ^ i) * A0 + (∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i) * B0 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (4 / 3 : ℝ) * A0 + 2 * B0 := by
            have hA : 0 ≤ A0 := by dsimp only [A0]; linarith
            have hB : 0 ≤ B0 := by dsimp only [B0]; positivity
            have h1 := mul_le_mul_of_nonneg_right (sum_quarter_pow_le M) hA
            have h2 := mul_le_mul_of_nonneg_right (sum_half_pow_le M) hB
            linarith
      _ = (4 / 3 : ℝ) * A0 + 8 * 32 * ((2 ^ j₀ * r0 : ℕ) : ℝ) := by dsimp only [B0]; ring
  by_cases hcase : rStar ≤ r0
  · have hrm0 : rStar ≤ 2 ^ 0 * r0 := by simpa using hcase
    have ht0 := htail 0 N hrm0
    simp only [zero_add, pow_zero, one_mul] at ht0
    have hrStar_nn : (0 : ℝ) ≤ (rStar : ℝ) := Nat.cast_nonneg rStar
    linarith
  · push_neg at hcase
    have hr0_pos : 0 < r0 := by
      have : (0 : ℝ) < (r0 : ℝ) := by linarith
      exact_mod_cast this
    have hex_j : ∃ j : ℕ, rStar ≤ 2 ^ j * r0 := by
      refine ⟨rStar, ?_⟩
      have hlt : rStar < 2 ^ rStar := Nat.lt_two_pow_self
      have hmul : 2 ^ rStar * 1 ≤ 2 ^ rStar * r0 := Nat.mul_le_mul_left _ hr0_pos
      omega
    let j := Nat.find hex_j
    have hj_ge : rStar ≤ 2 ^ j * r0 := Nat.find_spec hex_j
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      have : rStar ≤ r0 := by simpa [hj0] using hj_ge
      omega
    have hj_prev : 2 ^ (j - 1) * r0 < rStar := by
      have hnot := Nat.find_min hex_j (by omega : j - 1 < j)
      omega
    have hrmj_lt : ((2 ^ j * r0 : ℕ) : ℝ) < 2 * (rStar : ℝ) := by
      have h2j : 2 ^ j * r0 = 2 * (2 ^ (j - 1) * r0) := by
        have : 2 ^ j = 2 * 2 ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          ring
        rw [this]; ring
      have hnat : 2 ^ j * r0 < 2 * rStar := by omega
      exact_mod_cast hnat
    have hsplit_sum : ∑ m ∈ Finset.range N, pStage m * (θm m : ℝ) ≤
        (∑ m ∈ Finset.range j, (θm m : ℝ)) +
        ∑ i ∈ Finset.range N, pStage (j + i) * (θm (j + i) : ℝ) := by
      by_cases hjN : j ≤ N
      · have hsplit := Finset.sum_range_add (fun m => pStage m * (θm m : ℝ)) j (N - j)
        have hadd : j + (N - j) = N := by omega
        rw [hadd] at hsplit
        rw [hsplit]
        apply add_le_add
        · apply Finset.sum_le_sum
          intro m _
          have h1 := hp1 m
          have h2 : (0 : ℝ) ≤ (θm m : ℝ) := Nat.cast_nonneg _
          nlinarith
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega : N - j ≤ N))
            (fun i _ _ => mul_nonneg (hp0 _) (Nat.cast_nonneg _))
      · push_neg at hjN
        have h1 : ∑ m ∈ Finset.range N, pStage m * (θm m : ℝ) ≤ ∑ m ∈ Finset.range j, (θm m : ℝ) := by
          calc
            ∑ m ∈ Finset.range N, pStage m * (θm m : ℝ)
                ≤ ∑ m ∈ Finset.range N, (θm m : ℝ) := by
                  apply Finset.sum_le_sum
                  intro m _
                  have hle := hp1 m
                  have hnn : (0 : ℝ) ≤ (θm m : ℝ) := Nat.cast_nonneg _
                  nlinarith
            _ ≤ ∑ m ∈ Finset.range j, (θm m : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt hjN))
                    (fun _ _ _ => Nat.cast_nonneg _)
        have h2 : 0 ≤ ∑ i ∈ Finset.range N, pStage (j + i) * (θm (j + i) : ℝ) :=
          Finset.sum_nonneg (fun i _ => mul_nonneg (hp0 _) (Nat.cast_nonneg _))
        linarith
    have hhead : ∑ m ∈ Finset.range j, (θm m : ℝ) ≤
        (8 * (128 / 7 : ℝ) + 1 + 8 * 32) * (rStar : ℝ) := by
      have hterm : ∀ m : ℕ,
          (θm m : ℝ) ≤ (4 * (128 / 7 : ℝ) + 1 / 2) * (r0 : ℝ) + 4 * 32 * (2 : ℝ) ^ m * (r0 : ℝ) := by
        intro m
        have h1 := le_of_lt (hθ_lt m)
        rw [Nat.cast_mul, Nat.cast_pow] at h1
        norm_num at h1
        linarith
      have hsum_pow : ∑ m ∈ Finset.range j, (2 : ℝ) ^ m = (2 : ℝ) ^ j - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        ring
      have hj_le_pow : (j : ℝ) ≤ (2 : ℝ) ^ j := by
        have hnat : j ≤ 2 ^ j := le_of_lt Nat.lt_two_pow_self
        exact_mod_cast hnat
      have hrmj_eq : ((2 ^ j * r0 : ℕ) : ℝ) = (2 : ℝ) ^ j * (r0 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow]; norm_num
      have hstep1 : ∑ m ∈ Finset.range j, (θm m : ℝ) ≤
          (j : ℝ) * ((4 * (128 / 7 : ℝ) + 1 / 2) * (r0 : ℝ)) +
          4 * 32 * (r0 : ℝ) * ((2 : ℝ) ^ j - 1) := by
        calc
          ∑ m ∈ Finset.range j, (θm m : ℝ)
              ≤ ∑ m ∈ Finset.range j,
                  ((4 * (128 / 7 : ℝ) + 1 / 2) * (r0 : ℝ) + 4 * 32 * (2 : ℝ) ^ m * (r0 : ℝ)) :=
                Finset.sum_le_sum (fun m _ => hterm m)
          _ = (j : ℝ) * ((4 * (128 / 7 : ℝ) + 1 / 2) * (r0 : ℝ)) +
              4 * 32 * (r0 : ℝ) * ∑ m ∈ Finset.range j, (2 : ℝ) ^ m := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro m _; ring
          _ = (j : ℝ) * ((4 * (128 / 7 : ℝ) + 1 / 2) * (r0 : ℝ)) +
              4 * 32 * (r0 : ℝ) * ((2 : ℝ) ^ j - 1) := by rw [hsum_pow]
      have hr0_nn : (0 : ℝ) ≤ (r0 : ℝ) := Nat.cast_nonneg r0
      have hA : (j : ℝ) * ((4 * (128 / 7 : ℝ) + 1 / 2) * (r0 : ℝ)) ≤
          (2 : ℝ) ^ j * ((4 * (128 / 7 : ℝ) + 1 / 2) * (r0 : ℝ)) :=
        mul_le_mul_of_nonneg_right hj_le_pow (by linarith)
      have hB : 4 * 32 * (r0 : ℝ) * ((2 : ℝ) ^ j - 1) ≤ 4 * 32 * (r0 : ℝ) * (2 : ℝ) ^ j := by
        linarith
      have hstep2 : (2 : ℝ) ^ j * ((4 * (128 / 7 : ℝ) + 1 / 2) * (r0 : ℝ)) +
          4 * 32 * (r0 : ℝ) * (2 : ℝ) ^ j =
          (4 * (128 / 7 : ℝ) + 1 / 2 + 4 * 32) * ((2 ^ j * r0 : ℕ) : ℝ) := by
        rw [hrmj_eq]; ring
      linarith
    have htail_j := htail j N hj_ge
    linarith

-- Corollary 8: Budget-Agnostic Doubling Wrapper

theorem budget_agnostic_doubling_bound {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    let hn0 : 0 < n := by omega
    let logkn : ℝ := Real.log (n : ℝ) / Real.log (k : ℝ)
    ∃ A : BehavioralLearner n k, ∀ T : ℕ, ∀ s : Seq n k T,
      behavioralErr A s ≤ 483 * (k : ℝ) * logkn + 916 * (bestExpertMistakes hn0 s : ℝ) := by
  intro hn0 logkn
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlogkn_ge1 : (1 : ℝ) ≤ logkn := by
    dsimp only [logkn]
    rw [one_le_div hlogk_pos]
    exact Real.log_le_log hk_pos hkn_r
  have hklog_ge2 : (2 : ℝ) ≤ (k : ℝ) * logkn := by nlinarith
  let L : ℝ := (k : ℝ) * logkn
  let r0 : ℕ := Nat.ceil L
  let Em : ℕ → ℝ := fun m => (128 / 7 : ℝ) * L + 32 * ((2 ^ m * r0 : ℕ) : ℝ)
  let θm : ℕ → ℕ := fun m => Nat.ceil (4 * Em m)
  have hθ_pos : ∀ m, 0 < θm m := by
    intro m
    refine Nat.lt_ceil.mpr ?_
    have hEm_pos : 0 < Em m := by
      dsimp only [Em]
      have : (0 : ℝ) ≤ ((2 ^ m * r0 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    simp only [Nat.cast_zero]
    linarith
  have hθ_ge : ∀ m, 4 * Em m ≤ (θm m : ℝ) := fun m => Nat.le_ceil _
  have hθ_lt : ∀ m, (θm m : ℝ) < 4 * Em m + 1 := by
    intro m
    apply Nat.ceil_lt_add_one
    dsimp only [Em]
    have : (0 : ℝ) ≤ ((2 ^ m * r0 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  choose Am hAm using fun m : ℕ =>
    unbounded_horizon_behavioral_upper_bound (n := n) (k := k) (r := 2 ^ m * r0) hk hkn
  let D : BehavioralLearner n k := doublingLearner θm Am
  refine ⟨D, ?_⟩
  intro T s
  let fb : (Fin T → Fin k) → Fin T → Bool := fun yhat t => decide (yhat t = (s t).2)
  let pStage : ℕ → ℝ := fun m =>
    ∑ yhat ∈ Finset.univ.filter (fun yhat : Fin T → Fin k => m ≤ (stageTrack θm T (fb yhat)).1),
      behavioralTrajProb D s yhat
  have herr_le := doubling_err_le_sum_stages θm hθ_pos Am s
  have halg : ∑ m ∈ Finset.range (T + 1), pStage m * (θm m : ℝ) ≤
      483 * L + 916 * (bestExpertMistakes hn0 s : ℝ) := by
    apply doubling_sum_algebra L hklog_ge2 (bestExpertMistakes hn0 s) (T + 1) pStage
    · intro m; exact Finset.sum_nonneg (fun yhat _ => behavioralTrajProb_nonneg D s yhat)
    · intro m
      calc
        pStage m ≤ ∑ yhat : Fin T → Fin k, behavioralTrajProb D s yhat :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun yhat _ _ => behavioralTrajProb_nonneg D s yhat)
        _ = 1 := (isProbDist_behavioralTrajProb D s).2
    · exact Nat.le_ceil L
    · exact Nat.ceil_lt_add_one (by linarith)
    · exact hθ_lt
    · intro m hm
      apply doubling_stage_prob_step θm hθ_pos Am s m (Em m) _ (hθ_ge m)
      intro τ hτ
      let sValid : ValidSeq n k (2 ^ m * r0) (T - τ) :=
        ⟨seqSuffix s hτ, isValidSeq_seqSuffix hn0 s hτ hm⟩
      have hbound := hAm m (T - τ) sValid
      have hEq : (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) +
          32 * ((2 ^ m * r0 : ℕ) : ℝ) = Em m := by
        dsimp only [Em, L, logkn]; ring
      linarith
  have hL_eq : 483 * L = 483 * (k : ℝ) * logkn := by dsimp only [L]; ring
  rw [← hL_eq]
  exact le_trans herr_le halg

-- Section 10: Public Certificate Specifications & Checked Declarations

namespace Certificate

def binaryEntropySpec : Prop :=
  (∀ x : ℝ, binEnt (1 - x) = binEnt x) ∧
  StrictMonoOn binEnt (Set.Icc 0 (1 / 2)) ∧
  (∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
    x * Real.log (1 / x) + x / 2 ≤ binEnt x ∧ binEnt x ≤ x * Real.log (1 / x) + x) ∧
  (∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
    (7 / 8 : ℝ) * x * Real.log (1 / x) ≤ binEnt x - binEnt (x / 8) ∧
    (1 / 2 : ℝ) * x ≤ binEnt x - binEnt (x / 8)) ∧
  (∀ k : ℕ, 2 ≤ k → ∀ x : ℝ, 1 / (4 * (k : ℝ)) ≤ x → x ≤ 1 / 2 →
    Real.log (4 * (k : ℝ)) / (4 * (k : ℝ)) ≤ x * Real.log (1 / x) ∧
    Real.log (k : ℝ) / (4 * (k : ℝ)) < x * Real.log (1 / x)) ∧
  (∀ k : ℕ, 2 ≤ k → Real.exp 1 ≤ (k : ℝ) / Real.log (k : ℝ) ∧ (9 / 4 : ℝ) < (k : ℝ) / Real.log (k : ℝ))

theorem checkedBinaryEntropy : binaryEntropySpec :=
  ⟨binEnt_symm, strictMonoOn_binEnt,
   fun _ hx0 hx => binEnt_bounds hx0 hx,
   fun _ hx0 hx => binEnt_diff_ge hx0 hx,
   fun _ hk _ hlo hhi => mul_log_inv_ge hk hlo hhi,
   fun _ hk => div_log_ge_exp hk⟩

def discreteInfoTheorySpec : Prop :=
  (∀ {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α] {μ : Ω → ℝ},
    IsProbDist μ → ∀ A : Ω → α, 0 ≤ rvEnt μ A ∧ rvEnt μ A ≤ Real.log (Fintype.card α : ℝ)) ∧
  (∀ {Ω α γ : Type} [Fintype Ω] [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {μ : Ω → ℝ}, IsProbDist μ → ∀ (A : Ω → α) (C : Ω → γ), 0 ≤ mutInfo μ A C) ∧
  (∀ {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {μ : Ω → ℝ},
    IsProbDist μ → ∀ (A : Ω → α) (C : Ω → γ) (B : Ω → β),
      CondIndep μ A C B → condMutInfo μ A C B = 0) ∧
  (∀ {Ω α α' γ γ' : Type} [Fintype Ω] [Fintype α] [Fintype α'] [Fintype γ] [Fintype γ']
    [DecidableEq α] [DecidableEq α'] [DecidableEq γ] [DecidableEq γ'] {μ : Ω → ℝ},
    IsProbDist μ → ∀ (A : Ω → α) (C : Ω → γ) (f : α → α') (g : γ → γ'),
      mutInfo μ (f ∘ A) (g ∘ C) ≤ mutInfo μ A C) ∧
  (∀ {Ω : Type} [Fintype Ω] {μ : Ω → ℝ}, IsProbDist μ → ∀ (Z B' : Ω → Bool),
    binEnt (law μ Z true) - binEnt (∑ ω ∈ Finset.univ.filter (fun ω => Z ω ≠ B' ω), μ ω) ≤
      mutInfo μ Z B')

theorem checkedDiscreteInfoTheory : discreteInfoTheorySpec :=
  ⟨fun hμ A => ⟨rvEnt_nonneg hμ A, rvEnt_le_log_card hμ A⟩,
   fun hμ A C => mutInfo_nonneg hμ A C,
   fun hμ _ _ _ hind => condMutInfo_eq_zero_of_condIndep hμ hind,
   fun hμ A C f g => mutInfo_data_processing hμ A C f g,
   fun hμ Z B' => mutInfo_bool_ge_binEnt_sub hμ Z B'⟩

def singleRoundTradeoffSpec : Prop :=
  (∀ {Ω : Type} [Fintype Ω] {k : ℕ} (μ : Ω → ℝ) (X Y : Ω → Fin k),
    ∑ y : Fin k,
        (∑ ω ∈ Finset.univ.filter (fun ω => decide (X ω = y) ≠ decide (Y ω = y)), μ ω) =
      2 * (∑ ω ∈ Finset.univ.filter (fun ω => X ω ≠ Y ω), μ ω)) ∧
  (∀ {Ω : Type} [Fintype Ω] {k : ℕ} (hk : 2 ≤ k) {μ : Ω → ℝ}, IsProbDist μ →
    ∀ (X Y : Ω → Fin k),
      let hk0 : 0 < k := by omega
      let pTilde := singleRoundPred hk0 (law μ X)
      let ε := ∑ ω ∈ Finset.univ.filter (fun ω => X ω ≠ Y ω), μ ω
      let M := ∑ y : Fin k, pTilde y * (∑ ω ∈ Finset.univ.filter (fun ω => Y ω ≠ y), μ ω)
      let J := ∑ y : Fin k, pTilde y *
        mutInfo μ (fun ω => decide (X ω = y)) (fun ω => decide (Y ω = y))
      M ≤ (128 / 7 : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) * J + 32 * ε)

theorem checkedSingleRoundTradeoff : singleRoundTradeoffSpec :=
  ⟨fun μ X Y => multiclass_mismatch_conservation μ X Y,
   fun hk _ hμ X Y => single_round_tradeoff hk hμ X Y⟩

def finiteHorizonBayesSpec : Prop :=
  ∀ {n k r T : ℕ}, 2 ≤ k → k ≤ n → ∀ {μ : ValidSeq n k r T → ℝ}, IsProbDist μ →
    ∃ B : BehavioralLearner n k,
      ∑ s : ValidSeq n k r T, μ s * behavioralErr B s.1 ≤
        (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ)

theorem checkedFiniteHorizonBayes : finiteHorizonBayesSpec :=
  fun hk hkn _ hμ => finite_horizon_bayesian_bound hk hkn hμ

def finiteHorizonMinimaxSpec : Prop :=
  ∀ {n k r T : ℕ}, 2 ≤ k → k ≤ n →
    ∃ A : BehavioralLearner n k, ∀ L : ℕ, L ≤ T → ∀ s : ValidSeq n k r L,
      behavioralErr A s.1 ≤
        (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ)

theorem checkedFiniteHorizonMinimax : finiteHorizonMinimaxSpec :=
  fun hk hkn => finite_horizon_minimax_bound hk hkn

def unboundedHorizonUpperSpec : Prop :=
  ∀ {n k r : ℕ}, 2 ≤ k → k ≤ n →
    (∃ A : BehavioralLearner n k, ∀ T : ℕ, ∀ s : ValidSeq n k r T,
      behavioralErr A s.1 ≤
        (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ)) ∧
    minimaxMistakes n k r ≤
      (128 / 7 : ℝ) * (k : ℝ) * (Real.log (n : ℝ) / Real.log (k : ℝ)) + 32 * (r : ℝ)

theorem checkedUnboundedHorizonUpper : unboundedHorizonUpperSpec :=
  fun hk hkn =>
    ⟨unbounded_horizon_behavioral_upper_bound hk hkn, minimaxMistakes_le_upper_bound hk hkn⟩

def matchingLowerBoundSpec : Prop :=
  ∀ {n k r : ℕ}, 2 ≤ k → k ≤ n →
    let d := Nat.floor (Real.log (n : ℝ) / Real.log (k : ℝ))
    (∀ L : RandLearner n k,
      ∃ T : ℕ, ∃ s : ValidSeq n k r T,
        max ((((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ)) (r : ℝ) ≤
          L.expectedMistakes s.1) ∧
    max ((((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ)) (r : ℝ) ≤
      minimaxMistakes n k r

theorem checkedMatchingLowerBound : matchingLowerBoundSpec := by
  intro n k r hk hkn
  dsimp only
  refine ⟨fun L => ?_, minimaxMistakes_ge_lower_bound hk hkn⟩
  let d := Nat.floor (Real.log (n : ℝ) / Real.log (k : ℝ))
  by_cases hcmp : (r : ℝ) ≤ (((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ)
  · obtain ⟨T, s, hs⟩ := lower_bound_one (r := r) hk hkn L
    exact ⟨T, s, by rwa [max_eq_left hcmp]⟩
  · push_neg at hcmp
    obtain ⟨T, s, hs⟩ := lower_bound_two (r := r) hk hkn L
    exact ⟨T, s, by rwa [max_eq_right (le_of_lt hcmp)]⟩

def sharpCharacterizationSpec : Prop :=
  ∀ {n k r : ℕ}, 2 ≤ k → k ≤ n →
    let d := Nat.floor (Real.log (n : ℝ) / Real.log (k : ℝ))
    let logkn := Real.log (n : ℝ) / Real.log (k : ℝ)
    (max ((((k : ℝ) - 1) / 2) * (d : ℝ) + (((k : ℝ) - 1) / (k : ℝ)) * (r : ℝ)) (r : ℝ) ≤
        minimaxMistakes n k r ∧
      minimaxMistakes n k r ≤ (128 / 7 : ℝ) * (k : ℝ) * logkn + 32 * (r : ℝ)) ∧
    ((1 / 8 : ℝ) * (k : ℝ) * logkn + (1 / 2 : ℝ) * (r : ℝ) ≤ minimaxMistakes n k r ∧
      minimaxMistakes n k r ≤ 19 * (k : ℝ) * logkn + 32 * (r : ℝ))

theorem checkedSharpCharacterization : sharpCharacterizationSpec :=
  fun hk hkn => sharp_minimax_characterization hk hkn

def budgetAgnosticDoublingSpec : Prop :=
  ∀ {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n),
    let hn0 : 0 < n := by omega
    let logkn : ℝ := Real.log (n : ℝ) / Real.log (k : ℝ)
    ∃ A : BehavioralLearner n k, ∀ T : ℕ, ∀ s : Seq n k T,
      behavioralErr A s ≤ 483 * (k : ℝ) * logkn + 916 * (bestExpertMistakes hn0 s : ℝ) ∧
      (A.toRandLearner).expectedMistakes s ≤
        483 * (k : ℝ) * logkn + 916 * (bestExpertMistakes hn0 s : ℝ)

theorem checkedBudgetAgnosticDoubling : budgetAgnosticDoublingSpec := by
  intro n k hk hkn
  dsimp only
  obtain ⟨A, hA⟩ := budget_agnostic_doubling_bound hk hkn
  refine ⟨A, fun T s => ?_⟩
  rw [BehavioralLearner.toRandLearner_expectedMistakes]
  exact ⟨hA T s, hA T s⟩

end Certificate

end

end FrontierRL.FallibleBanditExperts410

-- Public target comparisons and axiom reports.
example : FrontierRL.FallibleBanditExperts410.Certificate.binaryEntropySpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedBinaryEntropy
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedBinaryEntropy
example : FrontierRL.FallibleBanditExperts410.Certificate.discreteInfoTheorySpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedDiscreteInfoTheory
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedDiscreteInfoTheory
example : FrontierRL.FallibleBanditExperts410.Certificate.singleRoundTradeoffSpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedSingleRoundTradeoff
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedSingleRoundTradeoff
example : FrontierRL.FallibleBanditExperts410.Certificate.finiteHorizonBayesSpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedFiniteHorizonBayes
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedFiniteHorizonBayes
example : FrontierRL.FallibleBanditExperts410.Certificate.finiteHorizonMinimaxSpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedFiniteHorizonMinimax
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedFiniteHorizonMinimax
example : FrontierRL.FallibleBanditExperts410.Certificate.unboundedHorizonUpperSpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedUnboundedHorizonUpper
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedUnboundedHorizonUpper
example : FrontierRL.FallibleBanditExperts410.Certificate.matchingLowerBoundSpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedMatchingLowerBound
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedMatchingLowerBound
example : FrontierRL.FallibleBanditExperts410.Certificate.sharpCharacterizationSpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedSharpCharacterization
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedSharpCharacterization
example : FrontierRL.FallibleBanditExperts410.Certificate.budgetAgnosticDoublingSpec := FrontierRL.FallibleBanditExperts410.Certificate.checkedBudgetAgnosticDoubling
#print axioms FrontierRL.FallibleBanditExperts410.Certificate.checkedBudgetAgnosticDoubling

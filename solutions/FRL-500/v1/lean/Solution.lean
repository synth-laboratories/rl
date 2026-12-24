import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace FrontierRL.ForwardKL500

open MeasureTheory Finset
open scoped BigOperators ENNReal Classical

noncomputable section

-- Section 1: Core model definitions matching the frozen FRL-500 v1 specification.

abbrev Prob (ι : Type) [Fintype ι] : Type :=
  { p : ι → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 }

abbrev PosProb (ι : Type) [Fintype ι] : Type :=
  { p : ι → ℝ // (∀ i, 0 < p i) ∧ ∑ i, p i = 1 }

def PosProb.toProb {ι : Type} [Fintype ι] (p : PosProb ι) : Prob ι :=
  ⟨p.1, fun i => (p.2.1 i).le, p.2.2⟩

@[simp] lemma PosProb.coe_toProb {ι : Type} [Fintype ι] (p : PosProb ι) :
    p.toProb.1 = p.1 := rfl

abbrev Policy (S A : ℕ) : Type := Fin S → Prob (Fin A)

abbrev PosPolicy (S A : ℕ) : Type := Fin S → PosProb (Fin A)

def PosPolicy.toPolicy {S A : ℕ} (b : PosPolicy S A) : Policy S A :=
  fun s => (b s).toProb

@[simp] lemma PosPolicy.toPolicy_apply {S A : ℕ} (b : PosPolicy S A) (s : Fin S) :
    b.toPolicy s = (b s).toProb := rfl

def FullSupport {S A : ℕ} (π : Policy S A) : Prop :=
  ∀ s a, 0 < (π s).1 a

def phi (x : ℝ) : ℝ := x - 1 - Real.log x

def tanh (x : ℝ) : ℝ := (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))

def klDivReal {A : ℕ} (b : PosProb (Fin A)) (π : Prob (Fin A)) : ℝ :=
  ∑ a : Fin A, b.1 a * Real.log (b.1 a / π.1 a)

def objJContextReal {A : ℕ} (b : PosProb (Fin A)) (r : Fin A → ℝ) (η : ℝ)
    (π : Prob (Fin A)) : ℝ :=
  ∑ a : Fin A, π.1 a * r a - η⁻¹ * klDivReal b π

def objJReal {S A : ℕ} (ρ : PosProb (Fin S)) (b : PosPolicy S A)
    (r : Fin S → Fin A → ℝ) (η : ℝ) (π : Policy S A) : ℝ :=
  ∑ s : Fin S, ρ.1 s * objJContextReal (b s) (r s) η (π s)

def objJ {S A : ℕ} (ρ : PosProb (Fin S)) (b : PosPolicy S A)
    (r : Fin S → Fin A → ℝ) (η : ℝ) (π : Policy S A) : EReal :=
  if FullSupport π then (objJReal ρ b r η π : EReal) else ⊥

structure RewardLaw : Type where
  law : Measure ℝ
  prob : IsProbabilityMeasure law
  support : law (Set.Icc (0 : ℝ) 1)ᶜ = 0

attribute [instance] RewardLaw.prob

def RewardLaw.mean (P : RewardLaw) : ℝ := ∫ x, x ∂P.law

def RewardLaw.var (P : RewardLaw) : ℝ := ∫ x, (x - P.mean) ^ 2 ∂P.law

lemma RewardLaw.ae_mem_Icc (P : RewardLaw) : ∀ᵐ x ∂P.law, x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ae_iff.mpr P.support

lemma RewardLaw.integrable_id (P : RewardLaw) : Integrable (fun x : ℝ => x) P.law := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) measurable_id.aestronglyMeasurable ?_
  filter_upwards [P.ae_mem_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

lemma RewardLaw.integrable_sq (P : RewardLaw) : Integrable (fun x : ℝ => x ^ 2) P.law := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (measurable_id.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [P.ae_mem_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  nlinarith [hx.1, hx.2]

lemma RewardLaw.mean_mem_Icc (P : RewardLaw) : 0 ≤ P.mean ∧ P.mean ≤ 1 := by
  constructor
  · unfold RewardLaw.mean
    refine integral_nonneg_of_ae ?_
    filter_upwards [P.ae_mem_Icc] with x hx using hx.1
  · unfold RewardLaw.mean
    calc ∫ x, x ∂P.law ≤ ∫ _x, (1 : ℝ) ∂P.law := by
          refine integral_mono_ae P.integrable_id (integrable_const 1) ?_
          filter_upwards [P.ae_mem_Icc] with x hx using hx.2
      _ = 1 := by simp

lemma RewardLaw.var_le (P : RewardLaw) : P.var ≤ P.mean * (1 - P.mean) := by
  have h1 := P.integrable_sq
  have h2 : Integrable (fun x : ℝ => 2 * P.mean * x) P.law := P.integrable_id.const_mul (2 * P.mean)
  have h3 : Integrable (fun _ : ℝ => P.mean ^ 2) P.law := integrable_const _
  have h12 : Integrable (fun x : ℝ => x ^ 2 - 2 * P.mean * x) P.law := h1.sub h2
  have hsq : ∫ x, x ^ 2 ∂P.law ≤ P.mean := by
    refine integral_mono_ae P.integrable_sq P.integrable_id ?_
    filter_upwards [P.ae_mem_Icc] with x hx
    nlinarith [hx.1, hx.2]
  have heq : P.var = (∫ x, x ^ 2 ∂P.law) - P.mean ^ 2 := by
    unfold RewardLaw.var
    calc ∫ x, (x - P.mean) ^ 2 ∂P.law
        = ∫ x, (x ^ 2 - 2 * P.mean * x + P.mean ^ 2) ∂P.law := by
          congr 1; ext x; ring
      _ = (∫ x, (x ^ 2 - 2 * P.mean * x) ∂P.law) + ∫ _x, P.mean ^ 2 ∂P.law :=
          integral_add h12 h3
      _ = (∫ x, x ^ 2 ∂P.law) - (∫ x, 2 * P.mean * x ∂P.law) + ∫ _x, P.mean ^ 2 ∂P.law := by
          rw [integral_sub h1 h2]
      _ = (∫ x, x ^ 2 ∂P.law) - 2 * P.mean * P.mean + P.mean ^ 2 := by
          rw [integral_const_mul]
          simp [RewardLaw.mean]
      _ = (∫ x, x ^ 2 ∂P.law) - P.mean ^ 2 := by ring
  rw [heq]
  nlinarith

structure Instance (S A : ℕ) : Type where
  ρ : PosProb (Fin S)
  b : PosPolicy S A
  rewardLaw : Fin S → Fin A → RewardLaw

def Instance.mean {S A : ℕ} (I : Instance S A) (s : Fin S) (a : Fin A) : ℝ :=
  (I.rewardLaw s a).mean

abbrev Sample (S A : ℕ) : Type := Fin S × Fin A × ℝ

abbrev Log (S A n : ℕ) : Type := Fin n → Sample S A

def sampleMeasure {S A : ℕ} (I : Instance S A) : Measure (Sample S A) :=
  ∑ s : Fin S, ∑ a : Fin A,
    ENNReal.ofReal (I.ρ.1 s * (I.b s).1 a) •
      Measure.map (fun r : ℝ => (s, a, r)) (I.rewardLaw s a).law

lemma sampleMeasure_isProbability {S A : ℕ} (I : Instance S A) :
    IsProbabilityMeasure (sampleMeasure I) := by
  constructor
  unfold sampleMeasure
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  have hmap : ∀ s a,
      (Measure.map (fun r : ℝ => (s, a, r)) (I.rewardLaw s a).law) Set.univ = 1 := by
    intro s a
    have hm : Measurable (fun r : ℝ => (s, a, r)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp_rw [hmap, mul_one]
  have hsum : ∑ s : Fin S, ∑ a : Fin A, ENNReal.ofReal (I.ρ.1 s * (I.b s).1 a) =
      ENNReal.ofReal (∑ s : Fin S, ∑ a : Fin A, I.ρ.1 s * (I.b s).1 a) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro s _
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro a _
      exact mul_nonneg (I.ρ.2.1 s).le ((I.b s).2.1 a).le
    · intro s _
      exact Finset.sum_nonneg (fun a _ => mul_nonneg (I.ρ.2.1 s).le ((I.b s).2.1 a).le)
  rw [hsum]
  have hone : ∑ s : Fin S, ∑ a : Fin A, I.ρ.1 s * (I.b s).1 a = 1 := by
    have hinner : ∀ s : Fin S, ∑ a : Fin A, I.ρ.1 s * (I.b s).1 a = I.ρ.1 s := fun s => by
      rw [← Finset.mul_sum, (I.b s).2.2, mul_one]
    simp_rw [hinner]
    exact I.ρ.2.2
  rw [hone, ENNReal.ofReal_one]

def logMeasure {S A : ℕ} (I : Instance S A) (n : ℕ) : Measure (Log S A n) :=
  Measure.pi (fun _ : Fin n => sampleMeasure I)

lemma logMeasure_isProbability {S A : ℕ} (I : Instance S A) (n : ℕ) :
    IsProbabilityMeasure (logMeasure I n) := by
  letI : IsProbabilityMeasure (sampleMeasure I) := sampleMeasure_isProbability I
  unfold logMeasure
  infer_instance

-- MeasurableSpace instances for Prob (Fin A) and Policy S A come from Subtype and Pi.

structure Estimator (S A n : ℕ) : Type 1 where
  Seed : Type
  instMeas : MeasurableSpace Seed
  seedLaw : @Measure Seed instMeas
  seedProb : @IsProbabilityMeasure Seed instMeas seedLaw
  decide : PosPolicy S A → Seed × Log S A n → Policy S A
  measurable_decide : ∀ b : PosPolicy S A,
    @Measurable (Seed × Log S A n) (Policy S A)
      (@Prod.instMeasurableSpace Seed (Log S A n) instMeas inferInstance)
      inferInstance (decide b)

def M (n S A : ℕ) (η C : ℝ) : ℝ :=
  min 1 (min (Real.sqrt (C * (S : ℝ) * (A : ℝ) / (n : ℝ)))
    (η * (S : ℝ) * (A : ℝ) * C ^ 2 / (n : ℝ)))

def upperBoundExpr (n S A : ℕ) (η C : ℝ) : ℝ :=
  min 1 (min (Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))))
    (η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1))))

lemma upperBoundExpr_le_M (n S A : ℕ) (η C : ℝ)
    (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n) (hη : 4 ≤ η) (hC : 4 ≤ C) :
    upperBoundExpr n S A η C ≤ M n S A η C := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hAr : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold upperBoundExpr M
  apply min_le_min_left 1
  apply min_le_min
  · apply Real.sqrt_le_sqrt
    have hnum : 0 ≤ C * (S : ℝ) * (A : ℝ) := by positivity
    have hden : (n : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith
    exact div_le_div_of_nonneg_left hnum hnr hden
  · have hnum : 0 ≤ η * (S : ℝ) * (A : ℝ) * C ^ 2 := by positivity
    have hden : (n : ℝ) ≤ 8 * ((n : ℝ) + 1) := by linarith
    exact div_le_div_of_nonneg_left hnum hnr hden

-- Section 2: Elementary scalar inequalities.

lemma phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ phi x := by
  unfold phi
  linarith [Real.log_le_sub_one_of_pos hx]

lemma phi_eq_zero_iff {x : ℝ} (hx : 0 < x) : phi x = 0 ↔ x = 1 := by
  unfold phi
  constructor
  · intro h
    by_contra hne
    have hy : x - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hlt : x < Real.exp (x - 1) := by
      have := Real.add_one_lt_exp hy
      linarith
    have hlog : Real.log x < x - 1 := (Real.log_lt_iff_lt_exp hx).mpr hlt
    linarith
  · rintro rfl
    simp

lemma phi_ge_quad {x : ℝ} (hx : 0 < x) :
    (x - 1) ^ 2 / (2 * max 1 x) ≤ phi x := by
  by_cases h1 : 1 ≤ x
  · rw [max_eq_right h1]
    let f₁ : ℝ → ℝ := fun t => t / 2 - (2 * t)⁻¹ - Real.log t
    have hf₁_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f₁ (1 / 2 - -(2 / (2 * t) ^ 2) - t⁻¹) t := by
      intro t ht0
      have hd1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      have hd2 : HasDerivAt (fun u : ℝ => (2 * u)⁻¹) (-(2 / (2 * t) ^ 2)) t := by
        have hm : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        have hi := hm.inv (by positivity : 2 * t ≠ 0)
        convert hi using 1
        ring
      have hd3 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      exact (hd1.sub hd2).sub hd3
    have hf₁_mono : MonotoneOn f₁ (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · intro t ht
        exact (hf₁_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := lt_trans zero_lt_one (by simpa [interior_Ici] using ht)
        exact (hf₁_deriv t ht0).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := lt_trans zero_lt_one (by simpa [interior_Ici] using ht)
        rw [(hf₁_deriv t ht0).deriv]
        have heq : 1 / 2 - -(2 / (2 * t) ^ 2) - t⁻¹ = (t - 1) ^ 2 / (2 * t ^ 2) := by
          field_simp [ht0.ne']
          ring
        rw [heq]
        positivity
    have hval : f₁ 1 ≤ f₁ x := hf₁_mono (Set.left_mem_Ici) h1 h1
    have hf₁1 : f₁ 1 = 0 := by simp [f₁]
    rw [hf₁1] at hval
    have hdiff : phi x - (x - 1) ^ 2 / (2 * x) = f₁ x := by
      unfold phi
      simp only [f₁]
      field_simp [hx.ne']
      ring
    linarith
  · push_neg at h1
    rw [max_eq_left h1.le]
    let f₂ : ℝ → ℝ := fun t => t - 1 - Real.log t - (t - 1) ^ 2 / 2
    have hf₂_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f₂ (1 - t⁻¹ - (t - 1)) t := by
      intro t ht0
      have hd1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have hd3 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2 / 2) (t - 1) t := by
        have hp := ((hasDerivAt_id t).sub_const 1).pow 2
        have hq := hp.div_const 2
        convert hq using 1
        simp only [id_eq, Nat.cast_ofNat]
        ring
      exact (hd1.sub hd2).sub hd3
    have hf₂_anti : AntitoneOn f₂ (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      · intro t ht
        exact (hf₂_deriv t ht.1).continuousAt.continuousWithinAt
      · intro t ht
        have ht0 : 0 < t := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 1).1
        exact (hf₂_deriv t ht0).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 < t := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 1).1
        rw [(hf₂_deriv t ht0).deriv]
        have heq : 1 - t⁻¹ - (t - 1) = -((t - 1) ^ 2 / t) := by
          field_simp [ht0.ne']
          ring
        rw [heq]
        have hpos : 0 ≤ (t - 1) ^ 2 / t := by positivity
        linarith
    have hval : f₂ 1 ≤ f₂ x := hf₂_anti ⟨hx, h1.le⟩ ⟨zero_lt_one, le_rfl⟩ h1.le
    have hf₂1 : f₂ 1 = 0 := by simp [f₂]
    rw [hf₂1] at hval
    unfold phi
    simp only [f₂] at hval
    linarith

lemma phi_ge_quarter {x : ℝ} (hx : 4 ≤ x) : x / 4 ≤ phi x := by
  have hx0 : 0 < x := by linarith
  set u := Real.sqrt x
  have hu2 : 2 ≤ u := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt hx
  have hu0 : 0 < u := by linarith
  have husq : u ^ 2 = x := Real.sq_sqrt hx0.le
  have hlog : Real.log x = 2 * Real.log u := by
    rw [← husq, Real.log_pow]
    ring
  have hle : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  unfold phi
  rw [hlog, ← husq]
  nlinarith

lemma phi_harmonic_min {x q₁ q₂ : ℝ} (hx : 0 < x) (h₁ : 0 < q₁) (h₂ : 0 < q₂) :
    Real.log ((q₁ + q₂) ^ 2 / (4 * q₁ * q₂)) ≤ phi (x / q₁) + phi (x / q₂) := by
  set z := x * (q₁ + q₂) / (2 * q₁ * q₂)
  have hz : 0 < z := by positivity
  have hsum : x / q₁ + x / q₂ = 2 * z := by
    simp only [z]
    field_simp [h₁.ne', h₂.ne']
    ring
  have hprod : (x / q₁) * (x / q₂) = z ^ 2 * (((q₁ + q₂) ^ 2 / (4 * q₁ * q₂))⁻¹) := by
    simp only [z]
    have h12 : q₁ + q₂ ≠ 0 := (add_pos h₁ h₂).ne'
    field_simp [h₁.ne', h₂.ne', h12]
    ring
  have hlog : Real.log (x / q₁) + Real.log (x / q₂) =
      2 * Real.log z - Real.log ((q₁ + q₂) ^ 2 / (4 * q₁ * q₂)) := by
    rw [← Real.log_mul (div_pos hx h₁).ne' (div_pos hx h₂).ne', hprod,
      Real.log_mul (sq_pos_of_pos hz).ne' (by positivity), Real.log_pow, Real.log_inv]
    ring
  have hid : phi (x / q₁) + phi (x / q₂) =
      2 * phi z + Real.log ((q₁ + q₂) ^ 2 / (4 * q₁ * q₂)) := by
    unfold phi
    linarith [hsum, hlog]
  linarith [phi_nonneg hz]

lemma log_one_add_ge {w : ℝ} (hw : 0 ≤ w) : w / (1 + w) ≤ Real.log (1 + w) := by
  have hpos : 0 < 1 + w := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have heq : (1 + w)⁻¹ - 1 = -(w / (1 + w)) := by
    field_simp [hpos.ne']
    ring
  linarith

lemma half_log_ratio_le {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ ≤ 1 / 4) :
    (1 / 2 : ℝ) * Real.log ((1 + 2 * Δ) / (1 - 2 * Δ)) ≤ 3 * Δ := by
  have hden : 0 < 1 - 2 * Δ := by linarith
  have hnum : 0 < 1 + 2 * Δ := by linarith
  set u := Real.sqrt ((1 + 2 * Δ) / (1 - 2 * Δ))
  have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos hnum hden)
  have husq : u ^ 2 = (1 + 2 * Δ) / (1 - 2 * Δ) := Real.sq_sqrt (div_pos hnum hden).le
  have hlog : (1 / 2 : ℝ) * Real.log ((1 + 2 * Δ) / (1 - 2 * Δ)) = Real.log u := by
    rw [← husq, Real.log_pow]
    ring
  have hpoly : (1 + 2 * Δ) / (1 - 2 * Δ) ≤ (1 + 3 * Δ) ^ 2 := by
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg Δ]
  have hule : u ≤ 1 + 3 * Δ := by
    have hsq : u ≤ Real.sqrt ((1 + 3 * Δ) ^ 2) := Real.sqrt_le_sqrt hpoly
    rwa [Real.sqrt_sq (by linarith)] at hsq
  rw [hlog]
  linarith [Real.log_le_sub_one_of_pos hu0]

lemma abs_tanh_le_abs (x : ℝ) : |tanh x| ≤ |x| := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → tanh t ≤ t := by
    intro t ht
    let f : ℝ → ℝ := fun u => u * (Real.exp u + Real.exp (-u)) - (Real.exp u - Real.exp (-u))
    have hf_deriv : ∀ u : ℝ, HasDerivAt f (u * (Real.exp u - Real.exp (-u))) u := by
      intro u
      have hneg : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u := by
        simpa using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      have hsum : HasDerivAt (fun v : ℝ => Real.exp v + Real.exp (-v))
          (Real.exp u + -Real.exp (-u)) u := (Real.hasDerivAt_exp u).add hneg
      have hdiff : HasDerivAt (fun v : ℝ => Real.exp v - Real.exp (-v))
          (Real.exp u - -Real.exp (-u)) u := (Real.hasDerivAt_exp u).sub hneg
      have hd := ((hasDerivAt_id u).mul hsum).sub hdiff
      convert hd using 1
      simp only [id_eq]
      ring
    have hf_mono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun u _ => (hf_deriv u).continuousAt.continuousWithinAt
      · exact fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hf_deriv u).deriv]
        have hexp : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg hu0 (sub_nonneg.mpr hexp)
    have hf0 : f 0 ≤ f t := hf_mono Set.left_mem_Ici ht ht
    have hzero : f 0 = 0 := by simp [f]
    rw [hzero] at hf0
    have hden : 0 < Real.exp t + Real.exp (-t) := by positivity
    unfold tanh
    rw [div_le_iff₀ hden]
    simp only [f] at hf0
    linarith
  have hodd : tanh (-x) = -tanh x := by
    unfold tanh
    simp only [neg_neg]
    ring
  by_cases hx : 0 ≤ x
  · have hpos : 0 ≤ tanh x := by
      unfold tanh
      apply div_nonneg
      · linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
      · positivity
    rw [abs_of_nonneg hpos, abs_of_nonneg hx]
    exact hnonneg x hx
  · push_neg at hx
    have hnx : 0 ≤ -x := by linarith
    have hpos : 0 ≤ tanh (-x) := by
      unfold tanh
      apply div_nonneg
      · linarith [Real.exp_le_exp.mpr (show -(-x) ≤ -x by linarith)]
      · positivity
    have hneg : tanh x ≤ 0 := by linarith [hodd]
    rw [abs_of_nonpos hneg, abs_of_neg hx, ← hodd]
    exact hnonneg (-x) hnx

lemma log_eight_gt_two : (2 : ℝ) < Real.log 8 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 16 : ℝ))
    linarith
  have h2 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
    rw [Real.exp_neg, inv_eq_one_div] at h1
    have hpos : 0 < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
    rw [le_div_iff₀ hpos] at h1
    linarith
  have hpow : (Real.exp (1 / 16 : ℝ)) ^ (32 : ℕ) ≤ (16 / 15 : ℝ) ^ (32 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 32
  have hexp2 : Real.exp (2 : ℝ) = (Real.exp (1 / 16 : ℝ)) ^ (32 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp2]
  have hnum : (16 / 15 : ℝ) ^ (32 : ℕ) < 8 := by norm_num
  linarith

lemma hoeffding_bernoulli_mgf {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * Real.exp (t * (1 - (2 * p - 1))) + (1 - p) * Real.exp (t * (-1 - (2 * p - 1))) ≤
      Real.exp (t ^ 2 / 2) := by
  by_cases h0 : p = 0
  · subst h0
    simp only [zero_mul, sub_zero, zero_add, one_mul]
    have heq : t * (-1 - (2 * 0 - 1)) = 0 := by ring
    rw [heq, Real.exp_zero]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : p = 1
  · subst h1
    simp only [one_mul, sub_self, zero_mul, add_zero]
    have heq : t * (1 - (2 * 1 - 1)) = 0 := by ring
    rw [heq, Real.exp_zero]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  let D : ℝ → ℝ := fun u => (1 - p) + p * Real.exp u
  have hD_pos : ∀ u, 0 < D u := fun u => by simp only [D]; positivity
  let g : ℝ → ℝ := fun u => u ^ 2 / 8 - Real.log (D u) + p * u
  let g' : ℝ → ℝ := fun u => u / 4 - p * Real.exp u / D u + p
  have hdD : ∀ u, HasDerivAt D (p * Real.exp u) u := fun u => by
    have h := (hasDerivAt_const u (1 - p)).add ((Real.hasDerivAt_exp u).const_mul p)
    convert h using 1
    ring
  have hg_deriv : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have hd1 : HasDerivAt (fun v : ℝ => v ^ 2 / 8) (u / 4) u := by
      convert ((hasDerivAt_pow 2 u).div_const 8) using 1
      ring
    have hd2 : HasDerivAt (fun v : ℝ => Real.log (D v)) (p * Real.exp u / D u) u := by
      have hlog := (Real.hasDerivAt_log (hD_pos u).ne').comp u (hdD u)
      convert hlog using 1
      ring
    have hd3 : HasDerivAt (fun v : ℝ => p * v) p u := by
      simpa using (hasDerivAt_id u).const_mul p
    exact (hd1.sub hd2).add hd3
  have hg'_deriv : ∀ u, HasDerivAt g' (((1 - p - p * Real.exp u) / (2 * D u)) ^ 2) u := by
    intro u
    have hd1 : HasDerivAt (fun v : ℝ => v / 4) (1 / 4) u := by
      simpa using (hasDerivAt_id u).div_const 4
    have hdN : HasDerivAt (fun v : ℝ => p * Real.exp v) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    have hdQ := hdN.div (hdD u) (hD_pos u).ne'
    have h := (hd1.sub hdQ).add (hasDerivAt_const u p)
    convert h using 1
    have hDne : D u ≠ 0 := (hD_pos u).ne'
    simp only [D] at hDne ⊢
    field_simp [hDne]
    ring
  have hg'_mono : Monotone g' := by
    apply monotone_of_deriv_nonneg
    · exact fun u => (hg'_deriv u).differentiableAt
    · intro u
      rw [(hg'_deriv u).deriv]
      exact sq_nonneg _
  have hg'0 : g' 0 = 0 := by
    simp only [g', D, Real.exp_zero, mul_one]
    ring
  have hg_nonneg : ∀ u, 0 ≤ g u := by
    intro u
    have hg0 : g 0 = 0 := by
      have hD0 : D 0 = 1 := by simp [D]
      simp [g, hD0]
    by_cases hu : 0 ≤ u
    · have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun v _ => (hg_deriv v).continuousAt.continuousWithinAt
        · exact fun v _ => (hg_deriv v).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [(hg_deriv v).deriv]
          have hv0 : 0 ≤ v := le_of_lt (by simpa [interior_Ici] using hv)
          linarith [hg'_mono hv0, hg'0]
      linarith [hmono Set.left_mem_Ici hu hu]
    · push_neg at hu
      have hanti : AntitoneOn g (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun v _ => (hg_deriv v).continuousAt.continuousWithinAt
        · exact fun v _ => (hg_deriv v).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [(hg_deriv v).deriv]
          have hv0 : v ≤ 0 := le_of_lt (by simpa [interior_Iic] using hv)
          linarith [hg'_mono hv0, hg'0]
      linarith [hanti hu.le Set.right_mem_Iic hu.le]
  have hlog_le : Real.log (D (2 * t)) ≤ t ^ 2 / 2 + 2 * p * t := by
    have h := hg_nonneg (2 * t)
    simp only [g] at h
    linarith
  have hexp_le : D (2 * t) ≤ Real.exp (t ^ 2 / 2 + 2 * p * t) := by
    rwa [← Real.log_le_iff_le_exp (hD_pos (2 * t))]
  have hlhs : p * Real.exp (t * (1 - (2 * p - 1))) + (1 - p) * Real.exp (t * (-1 - (2 * p - 1))) =
      D (2 * t) * Real.exp (-(2 * p * t)) := by
    simp only [D]
    rw [add_mul, mul_assoc p, ← Real.exp_add]
    have e1 : t * (1 - (2 * p - 1)) = 2 * t + -(2 * p * t) := by ring
    have e2 : t * (-1 - (2 * p - 1)) = -(2 * p * t) := by ring
    rw [e1, e2]
    ring
  rw [hlhs]
  calc D (2 * t) * Real.exp (-(2 * p * t))
      ≤ Real.exp (t ^ 2 / 2 + 2 * p * t) * Real.exp (-(2 * p * t)) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    _ = Real.exp (t ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

lemma laplace_mse_bound {k : ℕ} {r σsq : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hσ : σsq ≤ r * (1 - r)) :
    ((1 / 2 - r) ^ 2 + (k : ℝ) * σsq) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (4 * ((k : ℝ) + 1)) := by
  have hbias : (1 / 2 - r) ^ 2 ≤ 1 / 4 := by nlinarith
  have hvar : σsq ≤ 1 / 4 := by nlinarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  have hnum : (1 / 2 - r) ^ 2 + (k : ℝ) * σsq ≤ ((k : ℝ) + 1) / 4 := by nlinarith
  calc ((1 / 2 - r) ^ 2 + (k : ℝ) * σsq) / ((k : ℝ) + 1) ^ 2
      ≤ (((k : ℝ) + 1) / 4) / ((k : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right hnum hden.le
    _ = 1 / (4 * ((k : ℝ) + 1)) := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]

lemma binomial_inv_succ_expectation (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / ((k : ℝ) + 1) ≤
      1 / (((n : ℝ) + 1) * q) := by
  have hpos : 0 < ((n : ℝ) + 1) * q := by positivity
  rw [le_div_iff₀ hpos]
  rw [Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / ((k : ℝ) + 1) * (((n : ℝ) + 1) * q) =
      (Nat.choose (n + 1) (k + 1) : ℝ) * q ^ (k + 1) * (1 - q) ^ ((n + 1) - (k + 1)) := by
    intro k _
    have hnat : (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
      have h := Nat.succ_mul_choose_eq n k
      linarith [mul_comm (Nat.choose (n + 1) (k + 1)) (k + 1)]
    have hreal : ((n : ℝ) + 1) * (Nat.choose n k : ℝ) =
        ((k : ℝ) + 1) * (Nat.choose (n + 1) (k + 1) : ℝ) := by
      exact_mod_cast hnat
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hsub : (n + 1) - (k + 1) = n - k := Nat.succ_sub_succ n k
    rw [hsub, pow_succ]
    have hmul : (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / ((k : ℝ) + 1) * (((n : ℝ) + 1) * q) =
        (((n : ℝ) + 1) * (Nat.choose n k : ℝ)) / ((k : ℝ) + 1) * (q ^ k * q) * (1 - q) ^ (n - k) := by
      ring
    rw [hmul, hreal, mul_div_cancel_left₀ _ hk1]
  rw [Finset.sum_congr rfl hterm]
  have hbinom : (q + (1 - q)) ^ (n + 1) =
      ∑ j ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) j : ℝ) * q ^ j * (1 - q) ^ ((n + 1) - j) := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Finset.sum_range_succ'] at hbinom
  have h1 : (q + (1 - q)) ^ (n + 1) = 1 := by ring
  rw [h1] at hbinom
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero] at hbinom
  have hrem : 0 ≤ (1 - q) ^ (n + 1) := pow_nonneg (by linarith) _
  linarith

-- Section 3: Forward-KL optimization, strong duality, and constrained water-filling.

def waterSum {A : ℕ} (b : PosProb (Fin A)) (r : Fin A → ℝ) (η lam : ℝ) : ℝ :=
  ∑ a : Fin A, b.1 a / (η * (lam - r a))

lemma waterSum_strictAntiOn {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) :
    StrictAntiOn (waterSum b r η) { lam : ℝ | ∀ a, r a < lam } := by
  intro lam₁ h₁ lam₂ h₂ hlt
  unfold waterSum
  apply Finset.sum_lt_sum
  · intro a _
    have hd1 : 0 < η * (lam₁ - r a) := mul_pos hη (sub_pos.mpr (h₁ a))
    have hd2 : 0 < η * (lam₂ - r a) := mul_pos hη (sub_pos.mpr (h₂ a))
    exact div_le_div_of_nonneg_left (b.2.1 a).le hd1 (by nlinarith)
  · refine ⟨⟨0, hA⟩, Finset.mem_univ _, ?_⟩
    have hd1 : 0 < η * (lam₁ - r ⟨0, hA⟩) := mul_pos hη (sub_pos.mpr (h₁ ⟨0, hA⟩))
    exact div_lt_div_of_pos_left (b.2.1 ⟨0, hA⟩) hd1 (by nlinarith)

lemma existsUnique_optLambda {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃! lam : ℝ, (∀ a, r a < lam) ∧ waterSum b r η lam = 1 := by
  haveI : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
  set rMax := Finset.univ.sup' Finset.univ_nonempty r
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
  have hr_le : ∀ a, r a ≤ rMax := fun a => Finset.le_sup' r (Finset.mem_univ a)
  set lam₁ := rMax + b.1 a₀ / (2 * η)
  set lam₂ := rMax + 2 / η
  have hba0_le : b.1 a₀ ≤ 1 := by
    have hle := Finset.single_le_sum (fun a _ => (b.2.1 a).le) (Finset.mem_univ a₀)
    linarith [b.2.2]
  have hlam₁_gt : ∀ a, r a < lam₁ := fun a => by
    have hb0 : 0 < b.1 a₀ := b.2.1 a₀
    have hpos : 0 < b.1 a₀ / (2 * η) := by positivity
    linarith [hr_le a]
  have hlam₁_le_lam₂ : lam₁ ≤ lam₂ := by
    simp only [lam₁, lam₂]
    have : b.1 a₀ / (2 * η) ≤ 2 / η := by
      rw [div_le_div_iff₀ (by positivity) hη]
      nlinarith
    linarith
  have hcont : ContinuousOn (waterSum b r η) (Set.Icc lam₁ lam₂) := by
    apply continuousOn_finset_sum
    intro a _
    refine continuousOn_const.div ?_ ?_
    · exact continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
    · intro lam hlam
      have hgt : r a < lam := lt_of_lt_of_le (hlam₁_gt a) hlam.1
      exact (mul_pos hη (sub_pos.mpr hgt)).ne'
  have hval₁ : 1 ≤ waterSum b r η lam₁ := by
    unfold waterSum
    have hsingle := Finset.single_le_sum
      (f := fun a : Fin A => b.1 a / (η * (lam₁ - r a)))
      (fun a _ => div_nonneg (b.2.1 a).le (mul_pos hη (sub_pos.mpr (hlam₁_gt a))).le)
      (Finset.mem_univ a₀)
    have ha0_eq : b.1 a₀ / (η * (lam₁ - r a₀)) = 2 := by
      have ha₀' : rMax = r a₀ := ha₀
      simp only [lam₁, ha₀']
      have hb0 : b.1 a₀ ≠ 0 := (b.2.1 a₀).ne'
      field_simp [hη.ne', hb0]
      ring
    linarith
  have hval₂ : waterSum b r η lam₂ ≤ 1 := by
    unfold waterSum
    calc ∑ a : Fin A, b.1 a / (η * (lam₂ - r a))
        ≤ ∑ a : Fin A, b.1 a / 2 := by
          apply Finset.sum_le_sum
          intro a _
          have hden : 2 ≤ η * (lam₂ - r a) := by
            have h1 : 2 / η ≤ lam₂ - r a := by
              simp only [lam₂]
              linarith [hr_le a]
            have h2 := mul_le_mul_of_nonneg_left h1 hη.le
            rwa [mul_div_cancel₀ _ hη.ne'] at h2
          exact div_le_div_of_nonneg_left (b.2.1 a).le (by norm_num) hden
      _ = (∑ a : Fin A, b.1 a) / 2 := by rw [← Finset.sum_div]
      _ = 1 / 2 := by rw [b.2.2]
      _ ≤ 1 := by norm_num
  have hmem : (1 : ℝ) ∈ Set.Icc (waterSum b r η lam₂) (waterSum b r η lam₁) := ⟨hval₂, hval₁⟩
  obtain ⟨lamStar, hlamStar_mem, hlamStar_eq⟩ :=
    intermediate_value_Icc' hlam₁_le_lam₂ hcont hmem
  have hgt : ∀ a, r a < lamStar := fun a => lt_of_lt_of_le (hlam₁_gt a) hlamStar_mem.1
  refine ⟨lamStar, ⟨hgt, hlamStar_eq⟩, ?_⟩
  intro lam ⟨hlam_gt, hlam_eq⟩
  have hanti := waterSum_strictAntiOn hA b r hη
  rcases lt_trichotomy lam lamStar with hlt | heq | hgt'
  · exact False.elim ((hanti hlam_gt hgt hlt).ne (by linarith))
  · exact heq
  · exact False.elim ((hanti hgt hlam_gt hgt').ne (by linarith))

def optLambda {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) : ℝ :=
  Classical.choose (existsUnique_optLambda hA b r hη)

lemma optLambda_gt {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) (a : Fin A) :
    r a < optLambda hA b r hη :=
  (Classical.choose_spec (existsUnique_optLambda hA b r hη)).1.1 a

lemma optLambda_waterSum {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) :
    waterSum b r η (optLambda hA b r hη) = 1 :=
  (Classical.choose_spec (existsUnique_optLambda hA b r hη)).1.2

lemma optLambda_unique {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) {lam : ℝ} (hgt : ∀ a, r a < lam) (hsum : waterSum b r η lam = 1) :
    lam = optLambda hA b r hη :=
  (Classical.choose_spec (existsUnique_optLambda hA b r hη)).2 lam ⟨hgt, hsum⟩

def optPolicyContext {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) : PosProb (Fin A) :=
  ⟨fun a => b.1 a / (η * (optLambda hA b r hη - r a)),
   fun a => div_pos (b.2.1 a) (mul_pos hη (sub_pos.mpr (optLambda_gt hA b r hη a))),
   optLambda_waterSum hA b r hη⟩

def optPolicy {S A : ℕ} (hA : 1 ≤ A) (b : PosPolicy S A) (r : Fin S → Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) : PosPolicy S A :=
  fun s => optPolicyContext hA (b s) (r s) hη

def valV {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) : ℝ :=
  objJContextReal b r η (optPolicyContext hA b r hη).toProb

def dualF {A : ℕ} (b : PosProb (Fin A)) (r : Fin A → ℝ) (η lam : ℝ) : ℝ :=
  lam - η⁻¹ - η⁻¹ * ∑ a : Fin A, b.1 a * Real.log (η * (lam - r a))

-- Lemma 1(2): Exact Bregman excess-risk identity (single-context and multi-context).

lemma objJContextReal_sub_eq_bregman {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) (π : Prob (Fin A)) (hπ : ∀ a, 0 < π.1 a) :
    objJContextReal b r η (optPolicyContext hA b r hη).toProb - objJContextReal b r η π =
      η⁻¹ * ∑ a : Fin A, b.1 a * phi (π.1 a / (optPolicyContext hA b r hη).1 a) := by
  set lam := optLambda hA b r hη
  set πs := optPolicyContext hA b r hη
  have hπs_pos : ∀ a, 0 < πs.1 a := πs.2.1
  have hr : ∀ a, r a = lam - b.1 a / (η * πs.1 a) := by
    intro a
    have hdef : πs.1 a = b.1 a / (η * (lam - r a)) := rfl
    have hd : lam - r a ≠ 0 := (sub_pos.mpr (optLambda_gt hA b r hη a)).ne'
    have hba : b.1 a ≠ 0 := (b.2.1 a).ne'
    rw [hdef]
    field_simp [hη.ne', hd, hba]
    ring
  have hlam_cancel : ∑ a : Fin A, (πs.1 a - π.1 a) * lam = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, πs.2.2, π.2.2, sub_self, zero_mul]
  have hterm : ∀ a : Fin A,
      (πs.1 a - π.1 a) * (-(b.1 a / (η * πs.1 a))) -
        η⁻¹ * (b.1 a * Real.log (b.1 a / πs.1 a) - b.1 a * Real.log (b.1 a / π.1 a)) =
      η⁻¹ * (b.1 a * phi (π.1 a / πs.1 a)) := by
    intro a
    have hba : 0 < b.1 a := b.2.1 a
    have h1 : 0 < πs.1 a := hπs_pos a
    have h2 : 0 < π.1 a := hπ a
    have hlog : Real.log (b.1 a / πs.1 a) - Real.log (b.1 a / π.1 a) =
        Real.log (π.1 a / πs.1 a) := by
      rw [Real.log_div hba.ne' h1.ne', Real.log_div hba.ne' h2.ne',
        Real.log_div h2.ne' h1.ne']
      ring
    unfold phi
    rw [← mul_sub, hlog]
    field_simp [hη.ne', h1.ne']
    ring
  unfold objJContextReal klDivReal
  simp only [PosProb.coe_toProb]
  calc (∑ a : Fin A, πs.1 a * r a - η⁻¹ * ∑ a : Fin A, b.1 a * Real.log (b.1 a / πs.1 a)) -
        (∑ a : Fin A, π.1 a * r a - η⁻¹ * ∑ a : Fin A, b.1 a * Real.log (b.1 a / π.1 a))
      = ∑ a : Fin A, (πs.1 a - π.1 a) * r a -
          η⁻¹ * ∑ a : Fin A, (b.1 a * Real.log (b.1 a / πs.1 a) -
            b.1 a * Real.log (b.1 a / π.1 a)) := by
        have h1 : ∑ a : Fin A, (πs.1 a - π.1 a) * r a =
            ∑ a : Fin A, πs.1 a * r a - ∑ a : Fin A, π.1 a * r a := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun a _ => by ring)
        rw [h1, Finset.sum_sub_distrib]
        ring
    _ = ∑ a : Fin A, (πs.1 a - π.1 a) * lam +
          ∑ a : Fin A, (πs.1 a - π.1 a) * (-(b.1 a / (η * πs.1 a))) -
          η⁻¹ * ∑ a : Fin A, (b.1 a * Real.log (b.1 a / πs.1 a) -
            b.1 a * Real.log (b.1 a / π.1 a)) := by
        rw [← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [hr a]
        ring
    _ = ∑ a : Fin A, ((πs.1 a - π.1 a) * (-(b.1 a / (η * πs.1 a))) -
          η⁻¹ * (b.1 a * Real.log (b.1 a / πs.1 a) - b.1 a * Real.log (b.1 a / π.1 a))) := by
        rw [hlam_cancel, zero_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = ∑ a : Fin A, η⁻¹ * (b.1 a * phi (π.1 a / πs.1 a)) :=
        Finset.sum_congr rfl (fun a _ => hterm a)
    _ = η⁻¹ * ∑ a : Fin A, b.1 a * phi (π.1 a / πs.1 a) := by rw [← Finset.mul_sum]

lemma objJContextReal_le_valV {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) (π : Prob (Fin A)) (hπ : ∀ a, 0 < π.1 a) :
    objJContextReal b r η π ≤ valV hA b r hη := by
  have hid := objJContextReal_sub_eq_bregman hA b r hη π hπ
  have hnonneg : 0 ≤ η⁻¹ * ∑ a : Fin A, b.1 a * phi (π.1 a / (optPolicyContext hA b r hη).1 a) := by
    apply mul_nonneg (inv_pos.mpr hη).le
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (b.2.1 a).le (phi_nonneg (div_pos (hπ a) ((optPolicyContext hA b r hη).2.1 a)))
  unfold valV
  linarith

lemma objJContextReal_eq_valV_iff {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) (π : Prob (Fin A)) (hπ : ∀ a, 0 < π.1 a) :
    objJContextReal b r η π = valV hA b r hη ↔ π = (optPolicyContext hA b r hη).toProb := by
  constructor
  · intro heq
    have hid := objJContextReal_sub_eq_bregman hA b r hη π hπ
    unfold valV at heq
    rw [heq, sub_self] at hid
    have hsum0 : ∑ a : Fin A, b.1 a * phi (π.1 a / (optPolicyContext hA b r hη).1 a) = 0 := by
      have hne : η⁻¹ ≠ 0 := (inv_pos.mpr hη).ne'
      exact (mul_eq_zero.mp hid.symm).resolve_left hne
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      mul_nonneg (b.2.1 a).le (phi_nonneg (div_pos (hπ a) ((optPolicyContext hA b r hη).2.1 a))))).mp hsum0
    apply Subtype.ext
    funext a
    have ha := hall a (Finset.mem_univ a)
    have hphi0 : phi (π.1 a / (optPolicyContext hA b r hη).1 a) = 0 :=
      (mul_eq_zero.mp ha).resolve_left (b.2.1 a).ne'
    have hdiv1 := (phi_eq_zero_iff (div_pos (hπ a) ((optPolicyContext hA b r hη).2.1 a))).mp hphi0
    exact (div_eq_one_iff_eq ((optPolicyContext hA b r hη).2.1 a).ne').mp hdiv1
  · rintro rfl
    rfl

lemma objJReal_sub_eq_bregman {S A : ℕ} (hA : 1 ≤ A) (ρ : PosProb (Fin S)) (b : PosPolicy S A)
    (r : Fin S → Fin A → ℝ) {η : ℝ} (hη : 0 < η) (π : Policy S A) (hπ : FullSupport π) :
    objJReal ρ b r η (optPolicy hA b r hη).toPolicy - objJReal ρ b r η π =
      η⁻¹ * ∑ s : Fin S, ρ.1 s *
        ∑ a : Fin A, (b s).1 a * phi ((π s).1 a / (optPolicy hA b r hη s).1 a) := by
  unfold objJReal
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [PosPolicy.toPolicy_apply]
  dsimp only [optPolicy]
  rw [← mul_sub, objJContextReal_sub_eq_bregman hA (b s) (r s) hη (π s) (hπ s)]
  ring

lemma objJ_le_opt {S A : ℕ} (hA : 1 ≤ A) (ρ : PosProb (Fin S)) (b : PosPolicy S A)
    (r : Fin S → Fin A → ℝ) {η : ℝ} (hη : 0 < η) (π : Policy S A) :
    objJ ρ b r η π ≤ objJ ρ b r η (optPolicy hA b r hη).toPolicy := by
  have hopt_fs : FullSupport (optPolicy hA b r hη).toPolicy :=
    fun s a => (optPolicy hA b r hη s).2.1 a
  unfold objJ
  rw [if_pos hopt_fs]
  by_cases hπ : FullSupport π
  · rw [if_pos hπ]
    exact EReal.coe_le_coe_iff.mpr (by
      unfold objJReal
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (objJContextReal_le_valV hA (b s) (r s) hη (π s) (hπ s))
        (ρ.2.1 s).le)
  · rw [if_neg hπ]
    exact bot_le

-- Lemma 1(3): Strong duality V_b(r) = min_{λ > max r} F_b(λ; r).

lemma dualF_sub_objJContextReal {A : ℕ} (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η lam : ℝ} (hη : 0 < η) (hlam : ∀ a, r a < lam)
    (π : Prob (Fin A)) (hπ : ∀ a, 0 < π.1 a) :
    dualF b r η lam - objJContextReal b r η π =
      η⁻¹ * ∑ a : Fin A, b.1 a * phi (π.1 a * η * (lam - r a) / b.1 a) := by
  have hterm : ∀ a : Fin A,
      b.1 a * phi (π.1 a * η * (lam - r a) / b.1 a) =
      η * (π.1 a * (lam - r a)) - b.1 a - b.1 a * Real.log (η * (lam - r a)) +
        b.1 a * Real.log (b.1 a / π.1 a) := by
    intro a
    have hba : 0 < b.1 a := b.2.1 a
    have hπa : 0 < π.1 a := hπ a
    have hda : 0 < η * (lam - r a) := mul_pos hη (sub_pos.mpr (hlam a))
    have hlog : Real.log (π.1 a * η * (lam - r a) / b.1 a) =
        Real.log (η * (lam - r a)) - Real.log (b.1 a / π.1 a) := by
      have harg : π.1 a * η * (lam - r a) / b.1 a = (η * (lam - r a)) / (b.1 a / π.1 a) := by
        field_simp [hba.ne', hπa.ne']
      rw [harg, Real.log_div hda.ne' (div_pos hba hπa).ne']
    unfold phi
    rw [hlog]
    field_simp [hba.ne']
    ring
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  have hsum_lam : ∑ a : Fin A, π.1 a * (lam - r a) = lam - ∑ a : Fin A, π.1 a * r a := by
    calc ∑ a : Fin A, π.1 a * (lam - r a)
        = ∑ a : Fin A, (π.1 a * lam - π.1 a * r a) :=
          Finset.sum_congr rfl (fun a _ => by ring)
      _ = (∑ a : Fin A, π.1 a) * lam - ∑ a : Fin A, π.1 a * r a := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = lam - ∑ a : Fin A, π.1 a * r a := by rw [π.2.2, one_mul]
  have hsplit : ∑ a : Fin A, (η * (π.1 a * (lam - r a)) - b.1 a -
        b.1 a * Real.log (η * (lam - r a)) + b.1 a * Real.log (b.1 a / π.1 a)) =
      η * (lam - ∑ a : Fin A, π.1 a * r a) - 1 -
        ∑ a : Fin A, b.1 a * Real.log (η * (lam - r a)) +
        ∑ a : Fin A, b.1 a * Real.log (b.1 a / π.1 a) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_lam, b.2.2]
  rw [hsplit]
  unfold dualF objJContextReal klDivReal
  field_simp [hη.ne']
  ring

lemma valV_le_dualF {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η lam : ℝ} (hη : 0 < η) (hlam : ∀ a, r a < lam) :
    valV hA b r hη ≤ dualF b r η lam := by
  have hid := dualF_sub_objJContextReal b r hη hlam (optPolicyContext hA b r hη).toProb
    (optPolicyContext hA b r hη).2.1
  simp only [PosProb.coe_toProb] at hid
  have hnonneg : 0 ≤ η⁻¹ * ∑ a : Fin A,
      b.1 a * phi ((optPolicyContext hA b r hη).1 a * η * (lam - r a) / b.1 a) := by
    apply mul_nonneg (inv_pos.mpr hη).le
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (b.2.1 a).le (phi_nonneg (div_pos
      (mul_pos (mul_pos ((optPolicyContext hA b r hη).2.1 a) hη) (sub_pos.mpr (hlam a)))
      (b.2.1 a)))
  unfold valV
  linarith

lemma valV_eq_dualF_opt {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ)
    {η : ℝ} (hη : 0 < η) :
    valV hA b r hη = dualF b r η (optLambda hA b r hη) := by
  have hid := dualF_sub_objJContextReal b r hη (optLambda_gt hA b r hη)
    (optPolicyContext hA b r hη).toProb (optPolicyContext hA b r hη).2.1
  simp only [PosProb.coe_toProb] at hid
  have hzero : ∀ a : Fin A,
      (optPolicyContext hA b r hη).1 a * η * (optLambda hA b r hη - r a) / b.1 a = 1 := by
    intro a
    change (b.1 a / (η * (optLambda hA b r hη - r a))) * η * (optLambda hA b r hη - r a) /
      b.1 a = 1
    have hba : b.1 a ≠ 0 := (b.2.1 a).ne'
    have hda : optLambda hA b r hη - r a ≠ 0 := (sub_pos.mpr (optLambda_gt hA b r hη a)).ne'
    field_simp [hba, hη.ne', hda]
  simp_rw [hzero] at hid
  have hphi1 : phi 1 = 0 := by simp [phi]
  simp only [hphi1, mul_zero, Finset.sum_const_zero] at hid
  unfold valV
  linarith

-- Excess risk in ENNReal, coverage class, and minimax risk.

def optObjReal {S A : ℕ} (hA : 1 ≤ A) (I : Instance S A) {η : ℝ} (hη : 0 < η) : ℝ :=
  objJReal I.ρ I.b I.mean η (optPolicy hA I.b I.mean hη).toPolicy

def excessRisk {S A : ℕ} (hA : 1 ≤ A) (I : Instance S A) {η : ℝ} (hη : 0 < η)
    (π : Policy S A) : ℝ≥0∞ :=
  if FullSupport π then
    ENNReal.ofReal (optObjReal hA I hη - objJReal I.ρ I.b I.mean η π)
  else ⊤

lemma excessRisk_eq_top_of_not_fullSupport {S A : ℕ} (hA : 1 ≤ A) (I : Instance S A)
    {η : ℝ} (hη : 0 < η) {π : Policy S A} (hπ : ¬ FullSupport π) :
    excessRisk hA I hη π = ⊤ := by
  unfold excessRisk
  rw [if_neg hπ]

lemma excessRisk_measurable {S A : ℕ} (hA : 1 ≤ A) (I : Instance S A) {η : ℝ} (hη : 0 < η) :
    Measurable (excessRisk hA I hη) := by
  have hcoord : ∀ s a, Measurable (fun π : Policy S A => (π s).1 a) := fun s a =>
    (measurable_pi_apply a).comp (measurable_subtype_coe.comp (measurable_pi_apply s))
  have hfs_set : MeasurableSet { π : Policy S A | FullSupport π } := by
    have heq : { π : Policy S A | FullSupport π } =
        ⋂ s : Fin S, ⋂ a : Fin A, { π : Policy S A | 0 < (π s).1 a } := by
      ext π
      simp [FullSupport]
    rw [heq]
    refine MeasurableSet.iInter (fun s => MeasurableSet.iInter (fun a => ?_))
    exact measurableSet_lt measurable_const (hcoord s a)
  have hobj_meas : Measurable (fun π : Policy S A => objJReal I.ρ I.b I.mean η π) := by
    unfold objJReal objJContextReal klDivReal
    refine Finset.measurable_sum _ (fun s _ => measurable_const.mul ?_)
    refine (Finset.measurable_sum _ (fun a _ => (hcoord s a).mul measurable_const)).sub ?_
    refine measurable_const.mul (Finset.measurable_sum _ (fun a _ => measurable_const.mul ?_))
    exact Real.measurable_log.comp (measurable_const.div (hcoord s a))
  have hreal : Measurable (fun π : Policy S A =>
      ENNReal.ofReal (optObjReal hA I hη - objJReal I.ρ I.b I.mean η π)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hobj_meas)
  exact Measurable.ite hfs_set hreal measurable_const

def InClass {S A : ℕ} (hA : 1 ≤ A) (η C : ℝ) (hη : 0 < η) (I : Instance S A) : Prop :=
  ∀ s a, (optPolicy hA I.b I.mean hη s).1 a ≤ C * (I.b s).1 a

def expectedExcessRisk {S A n : ℕ} (hA : 1 ≤ A) (I : Instance S A) {η : ℝ} (hη : 0 < η)
    (E : Estimator S A n) : ℝ≥0∞ :=
  letI := E.instMeas
  ∫⁻ p, excessRisk hA I hη (E.decide I.b p) ∂(E.seedLaw.prod (logMeasure I n))

def worstCaseRisk (n S A : ℕ) (hA : 1 ≤ A) (η C : ℝ) (hη : 0 < η)
    (E : Estimator S A n) : ℝ≥0∞ :=
  ⨆ (I : Instance S A) (_ : InClass hA η C hη I), expectedExcessRisk hA I hη E

def minimaxRiskENN (n S A : ℕ) (hA : 1 ≤ A) (η C : ℝ) (hη : 0 < η) : ℝ≥0∞ :=
  ⨅ (E : Estimator S A n), worstCaseRisk n S A hA η C hη E

def minimaxRisk (n S A : ℕ) (hA : 1 ≤ A) (η C : ℝ) (hη : 0 < η) : ℝ :=
  (minimaxRiskENN n S A hA η C hη).toReal

-- Constrained KKT water-filling for the upper bound estimator.

def cappedWaterSum {A : ℕ} (b : PosProb (Fin A)) (rHat : Fin A → ℝ) (η C lam : ℝ) : ℝ :=
  ∑ a : Fin A, b.1 a / max C⁻¹ (η * (lam - rHat a))

lemma cappedWaterSum_anti {A : ℕ} (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    Antitone (cappedWaterSum b rHat η C) := by
  intro lam₁ lam₂ hle
  unfold cappedWaterSum
  apply Finset.sum_le_sum
  intro a _
  have hpos : 0 < max C⁻¹ (η * (lam₁ - rHat a)) := lt_of_lt_of_le (inv_pos.mpr hC) (le_max_left _ _)
  exact div_le_div_of_nonneg_left (b.2.1 a).le hpos
    (max_le_max_left C⁻¹ (mul_le_mul_of_nonneg_left (by linarith) hη.le))

lemma cappedWaterSum_strict_lt {A : ℕ} (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C lam₁ lam₂ : ℝ} (hη : 0 < η) (hC : 0 < C) (hlt : lam₁ < lam₂)
    (hcap : cappedWaterSum b rHat η C lam₂ < C) :
    cappedWaterSum b rHat η C lam₂ < cappedWaterSum b rHat η C lam₁ := by
  have hex : ∃ a : Fin A, C⁻¹ < η * (lam₂ - rHat a) := by
    by_contra hall
    push_neg at hall
    have heq : cappedWaterSum b rHat η C lam₂ = C := by
      unfold cappedWaterSum
      calc ∑ a : Fin A, b.1 a / max C⁻¹ (η * (lam₂ - rHat a))
          = ∑ a : Fin A, b.1 a / C⁻¹ := by
            apply Finset.sum_congr rfl
            intro a _
            rw [max_eq_left (hall a)]
        _ = ∑ a : Fin A, C * b.1 a := by
            apply Finset.sum_congr rfl
            intro a _
            rw [div_inv_eq_mul, mul_comm]
        _ = C * ∑ a : Fin A, b.1 a := by rw [← Finset.mul_sum]
        _ = C := by rw [b.2.2, mul_one]
    linarith
  obtain ⟨a₀, ha₀⟩ := hex
  unfold cappedWaterSum
  apply Finset.sum_lt_sum
  · intro a _
    have hpos : 0 < max C⁻¹ (η * (lam₁ - rHat a)) :=
      lt_of_lt_of_le (inv_pos.mpr hC) (le_max_left _ _)
    exact div_le_div_of_nonneg_left (b.2.1 a).le hpos
      (max_le_max_left C⁻¹ (mul_le_mul_of_nonneg_left (by linarith) hη.le))
  · refine ⟨a₀, Finset.mem_univ a₀, ?_⟩
    have hpos₁ : 0 < max C⁻¹ (η * (lam₁ - rHat a₀)) :=
      lt_of_lt_of_le (inv_pos.mpr hC) (le_max_left _ _)
    have hlt_max : max C⁻¹ (η * (lam₁ - rHat a₀)) < max C⁻¹ (η * (lam₂ - rHat a₀)) := by
      rw [max_eq_right ha₀.le]
      exact max_lt ha₀ (mul_lt_mul_of_pos_left (by linarith) hη)
    exact div_lt_div_of_pos_left (b.2.1 a₀) hpos₁ hlt_max

lemma existsUnique_cappedOptLambda {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C) :
    ∃! lam : ℝ, cappedWaterSum b rHat η C lam = 1 := by
  haveI : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
  have hC0 : 0 < C := by linarith
  set rMin := Finset.univ.inf' Finset.univ_nonempty rHat
  set rMax := Finset.univ.sup' Finset.univ_nonempty rHat
  have hmin_le : ∀ a, rMin ≤ rHat a := fun a => Finset.inf'_le rHat (Finset.mem_univ a)
  have hle_max : ∀ a, rHat a ≤ rMax := fun a => Finset.le_sup' rHat (Finset.mem_univ a)
  have hr_le : rMin ≤ rMax := le_trans (hmin_le ⟨0, hA⟩) (hle_max ⟨0, hA⟩)
  set lam₁ := rMin + (η * C)⁻¹
  set lam₂ := rMax + 2 / η
  have hlam_le : lam₁ ≤ lam₂ := by
    simp only [lam₁, lam₂]
    have hinv : (η * C)⁻¹ ≤ 2 / η := by
      rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hη hC0) hη]
      nlinarith
    linarith
  have hcont : ContinuousOn (cappedWaterSum b rHat η C) (Set.Icc lam₁ lam₂) := by
    apply continuousOn_finset_sum
    intro a _
    refine continuousOn_const.div ?_ ?_
    · exact (continuous_const.max
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    · intro lam _
      exact (lt_of_lt_of_le (inv_pos.mpr hC0) (le_max_left _ _)).ne'
  have hval₁ : 1 ≤ cappedWaterSum b rHat η C lam₁ := by
    have heq : cappedWaterSum b rHat η C lam₁ = C := by
      unfold cappedWaterSum
      calc ∑ a : Fin A, b.1 a / max C⁻¹ (η * (lam₁ - rHat a))
          = ∑ a : Fin A, b.1 a / C⁻¹ := by
            apply Finset.sum_congr rfl
            intro a _
            have hle : η * (lam₁ - rHat a) ≤ C⁻¹ := by
              have h1 : lam₁ - rHat a ≤ (η * C)⁻¹ := by
                simp only [lam₁]
                linarith [hmin_le a]
              calc η * (lam₁ - rHat a) ≤ η * (η * C)⁻¹ := mul_le_mul_of_nonneg_left h1 hη.le
                _ = C⁻¹ := by field_simp [hη.ne', hC0.ne']
            rw [max_eq_left hle]
        _ = C * ∑ a : Fin A, b.1 a := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            rw [div_inv_eq_mul, mul_comm]
        _ = C := by rw [b.2.2, mul_one]
    linarith
  have hval₂ : cappedWaterSum b rHat η C lam₂ ≤ 1 := by
    unfold cappedWaterSum
    calc ∑ a : Fin A, b.1 a / max C⁻¹ (η * (lam₂ - rHat a))
        ≤ ∑ a : Fin A, b.1 a / 2 := by
          apply Finset.sum_le_sum
          intro a _
          have hge : 2 ≤ max C⁻¹ (η * (lam₂ - rHat a)) := by
            apply le_trans _ (le_max_right _ _)
            have h1 : 2 / η ≤ lam₂ - rHat a := by
              simp only [lam₂]
              linarith [hle_max a]
            have h2 := mul_le_mul_of_nonneg_left h1 hη.le
            rwa [mul_div_cancel₀ _ hη.ne'] at h2
          exact div_le_div_of_nonneg_left (b.2.1 a).le (by norm_num) hge
      _ = (∑ a : Fin A, b.1 a) / 2 := by rw [← Finset.sum_div]
      _ = 1 / 2 := by rw [b.2.2]
      _ ≤ 1 := by norm_num
  obtain ⟨lamHat, _, hlamHat_eq⟩ :=
    intermediate_value_Icc' hlam_le hcont ⟨hval₂, hval₁⟩
  refine ⟨lamHat, hlamHat_eq, ?_⟩
  intro lam hlam_eq
  rcases lt_trichotomy lam lamHat with hlt | heq | hgt
  · have := cappedWaterSum_strict_lt b rHat hη hC0 hlt (by linarith)
    linarith
  · exact heq
  · have := cappedWaterSum_strict_lt b rHat hη hC0 hgt (by linarith)
    linarith

def cappedOptLambda {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C) : ℝ :=
  Classical.choose (existsUnique_cappedOptLambda hA b rHat hη hC)

lemma cappedOptLambda_sum {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C) :
    cappedWaterSum b rHat η C (cappedOptLambda hA b rHat hη hC) = 1 :=
  (Classical.choose_spec (existsUnique_cappedOptLambda hA b rHat hη hC)).1

lemma cappedOptLambda_le_one_add_inv {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C) (hr : ∀ a, rHat a ≤ 1) :
    cappedOptLambda hA b rHat hη hC ≤ 1 + η⁻¹ := by
  by_contra hgt
  push_neg at hgt
  have hsum_lt : cappedWaterSum b rHat η C (cappedOptLambda hA b rHat hη hC) < 1 := by
    haveI : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
    unfold cappedWaterSum
    calc ∑ a : Fin A, b.1 a / max C⁻¹ (η * (cappedOptLambda hA b rHat hη hC - rHat a))
        < ∑ a : Fin A, b.1 a := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro a _
          have hden : 1 < max C⁻¹ (η * (cappedOptLambda hA b rHat hη hC - rHat a)) := by
            apply lt_of_lt_of_le _ (le_max_right _ _)
            have h1 : η⁻¹ < cappedOptLambda hA b rHat hη hC - rHat a := by linarith [hr a]
            have h2 := mul_lt_mul_of_pos_left h1 hη
            rwa [mul_inv_cancel₀ hη.ne'] at h2
          exact (div_lt_self (b.2.1 a) hden)
      _ = 1 := b.2.2
  linarith [cappedOptLambda_sum hA b rHat hη hC]

lemma cappedOptLambda_lipschitz {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A))
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C) :
    LipschitzWith 1 (fun rHat : Fin A → ℝ => cappedOptLambda hA b rHat hη hC) := by
  have hC0 : 0 < C := by linarith
  refine LipschitzWith.of_dist_le_mul (fun r₁ r₂ => ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  set lam₁ := cappedOptLambda hA b r₁ hη hC
  set lam₂ := cappedOptLambda hA b r₂ hη hC
  set ε := dist r₁ r₂
  have hstep : ∀ (u v : Fin A → ℝ),
      cappedOptLambda hA b v hη hC ≤ cappedOptLambda hA b u hη hC + dist u v := by
    intro u v
    set lu := cappedOptLambda hA b u hη hC
    set lv := cappedOptLambda hA b v hη hC
    set d := dist u v
    by_contra hlt
    push_neg at hlt
    have hcomp : cappedWaterSum b v η C (lu + d) ≤ cappedWaterSum b u η C lu := by
      unfold cappedWaterSum
      apply Finset.sum_le_sum
      intro a _
      have hda : v a - u a ≤ d := by
        have h1 : |u a - v a| ≤ d := by
          simpa [Real.dist_eq] using dist_le_pi_dist u v a
        linarith [(abs_le.mp h1).1]
      have hpos : 0 < max C⁻¹ (η * (lu - u a)) :=
        lt_of_lt_of_le (inv_pos.mpr hC0) (le_max_left _ _)
      exact div_le_div_of_nonneg_left (b.2.1 a).le hpos
        (max_le_max_left C⁻¹ (mul_le_mul_of_nonneg_left (by linarith) hη.le))
    have hstrict := cappedWaterSum_strict_lt b v hη hC0 hlt
      (by rw [cappedOptLambda_sum hA b v hη hC]; exact hC)
    rw [cappedOptLambda_sum hA b u hη hC] at hcomp
    rw [cappedOptLambda_sum hA b v hη hC] at hstrict
    linarith
  have h1 := hstep r₁ r₂
  have h2 := hstep r₂ r₁
  rw [dist_comm] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def cappedOptPolicyContext {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C) : PosProb (Fin A) :=
  ⟨fun a => b.1 a / max C⁻¹ (η * (cappedOptLambda hA b rHat hη hC - rHat a)),
   fun a => div_pos (b.2.1 a) (lt_of_lt_of_le (inv_pos.mpr (by linarith)) (le_max_left _ _)),
   cappedOptLambda_sum hA b rHat hη hC⟩

lemma cappedOptPolicyContext_le_C_mul {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A))
    (rHat : Fin A → ℝ) {η C : ℝ} (hη : 0 < η) (hC : 1 < C) (a : Fin A) :
    (cappedOptPolicyContext hA b rHat hη hC).1 a ≤ C * b.1 a := by
  have hC0 : 0 < C := by linarith
  change b.1 a / max C⁻¹ (η * (cappedOptLambda hA b rHat hη hC - rHat a)) ≤ C * b.1 a
  calc b.1 a / max C⁻¹ (η * (cappedOptLambda hA b rHat hη hC - rHat a))
      ≤ b.1 a / C⁻¹ :=
        div_le_div_of_nonneg_left (b.2.1 a).le (inv_pos.mpr hC0) (le_max_left _ _)
    _ = C * b.1 a := by rw [div_inv_eq_mul, mul_comm]

lemma cappedOptPolicyContext_continuous {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A))
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C) (a : Fin A) :
    Continuous (fun rHat : Fin A → ℝ => (cappedOptPolicyContext hA b rHat hη hC).1 a) := by
  have hC0 : 0 < C := by linarith
  have hlam : Continuous (fun rHat : Fin A → ℝ => cappedOptLambda hA b rHat hη hC) :=
    (cappedOptLambda_lipschitz hA b hη hC).continuous
  refine continuous_const.div ?_ ?_
  · exact continuous_const.max (continuous_const.mul (hlam.sub (continuous_apply a)))
  · intro rHat
    exact (lt_of_lt_of_le (inv_pos.mpr hC0) (le_max_left _ _)).ne'

-- Direct KKT variational inequality and Bregman lower bound.

lemma cappedOpt_var_ineq {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C)
    (π : Prob (Fin A)) (hπ : ∀ a, π.1 a ≤ C * b.1 a) :
    ∑ a : Fin A,
      (rHat a + b.1 a / (η * (cappedOptPolicyContext hA b rHat hη hC).1 a)) *
        (π.1 a - (cappedOptPolicyContext hA b rHat hη hC).1 a) ≤ 0 := by
  set lam := cappedOptLambda hA b rHat hη hC
  set πh := cappedOptPolicyContext hA b rHat hη hC
  have hC0 : 0 < C := by linarith
  have hzero : ∑ a : Fin A, lam * (π.1 a - πh.1 a) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, π.2.2, πh.2.2, sub_self, mul_zero]
  have hsub : ∑ a : Fin A, (rHat a + b.1 a / (η * πh.1 a)) * (π.1 a - πh.1 a) =
      ∑ a : Fin A, (rHat a + b.1 a / (η * πh.1 a) - lam) * (π.1 a - πh.1 a) := by
    have h := Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun a : Fin A => (rHat a + b.1 a / (η * πh.1 a)) * (π.1 a - πh.1 a))
      (g := fun a : Fin A => lam * (π.1 a - πh.1 a))
    rw [hzero, sub_zero] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsub]
  apply Finset.sum_nonpos
  intro a _
  by_cases hact : C⁻¹ ≤ η * (lam - rHat a)
  · have hπha : πh.1 a = b.1 a / (η * (lam - rHat a)) := by
      change b.1 a / max C⁻¹ (η * (lam - rHat a)) = _
      rw [max_eq_right hact]
    have hpos : 0 < η * (lam - rHat a) := lt_of_lt_of_le (inv_pos.mpr hC0) hact
    have hfac : rHat a + b.1 a / (η * πh.1 a) - lam = 0 := by
      rw [hπha]
      have hba : b.1 a ≠ 0 := (b.2.1 a).ne'
      field_simp [hη.ne', hpos.ne', hba]
      ring
    rw [hfac, zero_mul]
  · push_neg at hact
    have hπha : πh.1 a = C * b.1 a := by
      change b.1 a / max C⁻¹ (η * (lam - rHat a)) = _
      rw [max_eq_left hact.le, div_inv_eq_mul, mul_comm]
    have hfac1 : 0 ≤ rHat a + b.1 a / (η * πh.1 a) - lam := by
      rw [hπha]
      have hba : b.1 a ≠ 0 := (b.2.1 a).ne'
      have heq : rHat a + b.1 a / (η * (C * b.1 a)) - lam =
          η⁻¹ * (C⁻¹ - η * (lam - rHat a)) := by
        field_simp [hη.ne', hC0.ne', hba]
        ring
      rw [heq]
      exact mul_nonneg (inv_pos.mpr hη).le (sub_nonneg.mpr hact.le)
    have hfac2 : π.1 a - πh.1 a ≤ 0 := by
      rw [hπha]
      linarith [hπ a]
    exact mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2

lemma cappedOpt_bregman_lb {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C)
    (π : Prob (Fin A)) (hπ_pos : ∀ a, 0 < π.1 a) (hπ_cap : ∀ a, π.1 a ≤ C * b.1 a) :
    η⁻¹ * ∑ a : Fin A, b.1 a * phi (π.1 a / (cappedOptPolicyContext hA b rHat hη hC).1 a) ≤
      objJContextReal b rHat η (cappedOptPolicyContext hA b rHat hη hC).toProb -
        objJContextReal b rHat η π := by
  set πh := cappedOptPolicyContext hA b rHat hη hC
  have hvar := cappedOpt_var_ineq hA b rHat hη hC π hπ_cap
  have hid : objJContextReal b rHat η πh.toProb - objJContextReal b rHat η π -
      η⁻¹ * ∑ a : Fin A, b.1 a * phi (π.1 a / πh.1 a) =
      -(∑ a : Fin A, (rHat a + b.1 a / (η * πh.1 a)) * (π.1 a - πh.1 a)) := by
    unfold objJContextReal klDivReal phi
    simp only [PosProb.coe_toProb]
    have hcomb : (∑ a : Fin A, πh.1 a * rHat a - η⁻¹ * ∑ a : Fin A, b.1 a * Real.log (b.1 a / πh.1 a)) -
        (∑ a : Fin A, π.1 a * rHat a - η⁻¹ * ∑ a : Fin A, b.1 a * Real.log (b.1 a / π.1 a)) -
        η⁻¹ * ∑ a : Fin A, b.1 a * (π.1 a / πh.1 a - 1 - Real.log (π.1 a / πh.1 a)) =
        ∑ a : Fin A, ((πh.1 a - π.1 a) * rHat a -
          η⁻¹ * (b.1 a * Real.log (b.1 a / πh.1 a) - b.1 a * Real.log (b.1 a / π.1 a)) -
          η⁻¹ * (b.1 a * (π.1 a / πh.1 a - 1 - Real.log (π.1 a / πh.1 a)))) := by
      have h1 : ∑ a : Fin A, (πh.1 a - π.1 a) * rHat a =
          ∑ a : Fin A, πh.1 a * rHat a - ∑ a : Fin A, π.1 a * rHat a := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring)
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [h1]
      ring
    rw [hcomb, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hba : 0 < b.1 a := b.2.1 a
    have h1 : 0 < πh.1 a := πh.2.1 a
    have h2 : 0 < π.1 a := hπ_pos a
    have hlog : Real.log (b.1 a / πh.1 a) - Real.log (b.1 a / π.1 a) =
        Real.log (π.1 a / πh.1 a) := by
      rw [Real.log_div hba.ne' h1.ne', Real.log_div hba.ne' h2.ne',
        Real.log_div h2.ne' h1.ne']
      ring
    rw [← mul_sub, hlog]
    field_simp [hη.ne', h1.ne']
    ring
  linarith

-- Pointwise fast-rate and slow-rate bounds for the constrained plug-in policy.

lemma objJContextReal_cancel_kl {A : ℕ} (b : PosProb (Fin A)) (r rHat : Fin A → ℝ)
    (η : ℝ) (π₁ π₂ : Prob (Fin A)) :
    (objJContextReal b r η π₁ - objJContextReal b r η π₂) +
      (objJContextReal b rHat η π₂ - objJContextReal b rHat η π₁) =
      ∑ a : Fin A, (π₁.1 a - π₂.1 a) * (r a - rHat a) := by
  unfold objJContextReal
  have h1 : (∑ a : Fin A, π₁.1 a * r a - ∑ a : Fin A, π₂.1 a * r a) +
      (∑ a : Fin A, π₂.1 a * rHat a - ∑ a : Fin A, π₁.1 a * rHat a) =
      ∑ a : Fin A, (π₁.1 a - π₂.1 a) * (r a - rHat a) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  linarith

lemma pointwise_fast_bound {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C)
    (hcap : ∀ a, (optPolicyContext hA b r hη).1 a ≤ C * b.1 a) :
    objJContextReal b r η (optPolicyContext hA b r hη).toProb -
      objJContextReal b r η (cappedOptPolicyContext hA b rHat hη hC).toProb ≤
      (η * C ^ 2 / 2) * ∑ a : Fin A, b.1 a * (r a - rHat a) ^ 2 := by
  set πs := optPolicyContext hA b r hη
  set πh := cappedOptPolicyContext hA b rHat hη hC
  have hC0 : 0 < C := by linarith
  have hbreg := cappedOpt_bregman_lb hA b rHat hη hC πs.toProb πs.2.1 hcap
  have hquad : (2 * η * C ^ 2)⁻¹ * ∑ a : Fin A, (πs.1 a - πh.1 a) ^ 2 / b.1 a ≤
      η⁻¹ * ∑ a : Fin A, b.1 a * phi (πs.1 a / πh.1 a) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have hba : 0 < b.1 a := b.2.1 a
    have hπsa : 0 < πs.1 a := πs.2.1 a
    have hπha : 0 < πh.1 a := πh.2.1 a
    have hph := phi_ge_quad (div_pos hπsa hπha)
    have hmax_le : πh.1 a * max (πh.1 a) (πs.1 a) ≤ C ^ 2 * b.1 a ^ 2 := by
      have h1 := cappedOptPolicyContext_le_C_mul hA b rHat hη hC a
      have h2 := hcap a
      have hm : max (πh.1 a) (πs.1 a) ≤ C * b.1 a := max_le h1 h2
      nlinarith [hπha, hba]
    have hmax_eq : πh.1 a * max 1 (πs.1 a / πh.1 a) = max (πh.1 a) (πs.1 a) := by
      rw [mul_max_of_nonneg _ _ hπha.le, mul_one, mul_div_cancel₀ _ hπha.ne']
    have hratio : (πs.1 a / πh.1 a - 1) ^ 2 / (2 * max 1 (πs.1 a / πh.1 a)) =
        (πs.1 a - πh.1 a) ^ 2 / (2 * (πh.1 a * max (πh.1 a) (πs.1 a))) := by
      have hmax_pos : 0 < max (πh.1 a) (πs.1 a) := lt_of_lt_of_le hπha (le_max_left _ _)
      have hmax1_pos : 0 < max 1 (πs.1 a / πh.1 a) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [← hmax_eq]
      field_simp [hπha.ne', hmax1_pos.ne']
    calc (2 * η * C ^ 2)⁻¹ * ((πs.1 a - πh.1 a) ^ 2 / b.1 a)
        = η⁻¹ * (b.1 a * ((πs.1 a - πh.1 a) ^ 2 / (2 * (C ^ 2 * b.1 a ^ 2)))) := by
          field_simp [hη.ne', hC0.ne', hba.ne']
      _ ≤ η⁻¹ * (b.1 a * ((πs.1 a - πh.1 a) ^ 2 / (2 * (πh.1 a * max (πh.1 a) (πs.1 a))))) := by
          apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hη).le
          apply mul_le_mul_of_nonneg_left _ hba.le
          have hdpos : 0 < 2 * (πh.1 a * max (πh.1 a) (πs.1 a)) := by
            have hmaxp : 0 < max (πh.1 a) (πs.1 a) := lt_of_lt_of_le hπha (le_max_left _ _)
            positivity
          exact div_le_div_of_nonneg_left (sq_nonneg _) hdpos (by linarith)
      _ = η⁻¹ * (b.1 a * ((πs.1 a / πh.1 a - 1) ^ 2 / (2 * max 1 (πs.1 a / πh.1 a)))) := by
          rw [hratio]
      _ ≤ η⁻¹ * (b.1 a * phi (πs.1 a / πh.1 a)) := by
          apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hη).le
          exact mul_le_mul_of_nonneg_left hph hba.le
  have hcancel := objJContextReal_cancel_kl b r rHat η πs.toProb πh.toProb
  have hsq : ∑ a : Fin A, (πs.1 a - πh.1 a) * (r a - rHat a) -
      (2 * η * C ^ 2)⁻¹ * ∑ a : Fin A, (πs.1 a - πh.1 a) ^ 2 / b.1 a ≤
      (η * C ^ 2 / 2) * ∑ a : Fin A, b.1 a * (r a - rHat a) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro a _
    have hba : 0 < b.1 a := b.2.1 a
    have hc : 0 < η * C ^ 2 * b.1 a := by positivity
    have hcsq : 0 ≤ ((πs.1 a - πh.1 a) - η * C ^ 2 * b.1 a * (r a - rHat a)) ^ 2 /
        (2 * η * C ^ 2 * b.1 a) := by positivity
    have hid : (η * C ^ 2 / 2) * (b.1 a * (r a - rHat a) ^ 2) -
        ((πs.1 a - πh.1 a) * (r a - rHat a) -
          (2 * η * C ^ 2)⁻¹ * ((πs.1 a - πh.1 a) ^ 2 / b.1 a)) =
        ((πs.1 a - πh.1 a) - η * C ^ 2 * b.1 a * (r a - rHat a)) ^ 2 /
          (2 * η * C ^ 2 * b.1 a) := by
      field_simp [hη.ne', hC0.ne', hba.ne']
      ring
    linarith
  simp only [PosProb.coe_toProb] at hbreg hcancel
  change η⁻¹ * ∑ a : Fin A, b.1 a * phi (πs.1 a / πh.1 a) ≤
    objJContextReal b rHat η πh.toProb - objJContextReal b rHat η πs.toProb at hbreg
  linarith

lemma chi_sq_le_two_C {A : ℕ} (hA : 1 ≤ A) (b : PosProb (Fin A)) (r rHat : Fin A → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C)
    (hcap : ∀ a, (optPolicyContext hA b r hη).1 a ≤ C * b.1 a) :
    ∑ a : Fin A,
      ((optPolicyContext hA b r hη).1 a - (cappedOptPolicyContext hA b rHat hη hC).1 a) ^ 2 /
        b.1 a ≤ 2 * C := by
  set πs := optPolicyContext hA b r hη
  set πh := cappedOptPolicyContext hA b rHat hη hC
  calc ∑ a : Fin A, (πs.1 a - πh.1 a) ^ 2 / b.1 a
      ≤ ∑ a : Fin A, (C * πs.1 a + C * πh.1 a) := by
        apply Finset.sum_le_sum
        intro a _
        have hba : 0 < b.1 a := b.2.1 a
        have h1 : 0 < πs.1 a := πs.2.1 a
        have h2 : 0 < πh.1 a := πh.2.1 a
        have hc1 : πs.1 a ≤ C * b.1 a := hcap a
        have hc2 : πh.1 a ≤ C * b.1 a := cappedOptPolicyContext_le_C_mul hA b rHat hη hC a
        rw [div_le_iff₀ hba]
        nlinarith [mul_nonneg h1.le h2.le]
    _ = C * ∑ a : Fin A, πs.1 a + C * ∑ a : Fin A, πh.1 a := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * C := by rw [πs.2.2, πh.2.2]; ring

lemma pointwise_slow_bound {S A : ℕ} (hA : 1 ≤ A) (ρ : PosProb (Fin S)) (b : PosPolicy S A)
    (r rHat : Fin S → Fin A → ℝ) {η C : ℝ} (hη : 0 < η) (hC : 1 < C)
    (hcap : ∀ s a, (optPolicy hA b r hη s).1 a ≤ C * (b s).1 a) :
    objJReal ρ b r η (optPolicy hA b r hη).toPolicy -
      objJReal ρ b r η (fun s => (cappedOptPolicyContext hA (b s) (rHat s) hη hC).toProb) ≤
      Real.sqrt (2 * C) *
        Real.sqrt (∑ s : Fin S, ∑ a : Fin A,
          ρ.1 s * (b s).1 a * (r s a - rHat s a) ^ 2) := by
  set πs := optPolicy hA b r hη
  set πh : PosPolicy S A := fun s => cappedOptPolicyContext hA (b s) (rHat s) hη hC
  have hC0 : 0 < C := by linarith
  have hle_lin : objJReal ρ b r η πs.toPolicy - objJReal ρ b r η πh.toPolicy ≤
      ∑ s : Fin S, ∑ a : Fin A, ρ.1 s * ((πs s).1 a - (πh s).1 a) * (r s a - rHat s a) := by
    unfold objJReal
    rw [← Finset.sum_sub_distrib]
    calc ∑ s : Fin S, (ρ.1 s * objJContextReal (b s) (r s) η (πs s).toProb -
            ρ.1 s * objJContextReal (b s) (r s) η (πh s).toProb)
        ≤ ∑ s : Fin S, ρ.1 s * ∑ a : Fin A, ((πs s).1 a - (πh s).1 a) * (r s a - rHat s a) := by
          apply Finset.sum_le_sum
          intro s _
          rw [← mul_sub]
          apply mul_le_mul_of_nonneg_left _ (ρ.2.1 s).le
          have hcancel := objJContextReal_cancel_kl (b s) (r s) (rHat s) η (πs s).toProb (πh s).toProb
          have hbreg := cappedOpt_bregman_lb hA (b s) (rHat s) hη hC (πs s).toProb
            (πs s).2.1 (hcap s)
          have hnonneg : 0 ≤ η⁻¹ * ∑ a : Fin A, (b s).1 a * phi ((πs s).1 a / (πh s).1 a) := by
            apply mul_nonneg (inv_pos.mpr hη).le
            apply Finset.sum_nonneg
            intro a _
            exact mul_nonneg ((b s).2.1 a).le (phi_nonneg (div_pos ((πs s).2.1 a) ((πh s).2.1 a)))
          simp only [PosProb.coe_toProb] at hcancel hbreg
          change η⁻¹ * ∑ a : Fin A, (b s).1 a * phi ((πs s).1 a / (πh s).1 a) ≤
            objJContextReal (b s) (rHat s) η (πh s).toProb -
              objJContextReal (b s) (rHat s) η (πs s).toProb at hbreg
          linarith
      _ = ∑ s : Fin S, ∑ a : Fin A, ρ.1 s * ((πs s).1 a - (πh s).1 a) * (r s a - rHat s a) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => by ring)
  set Z := ∑ s : Fin S, ∑ a : Fin A, ρ.1 s * (b s).1 a * (r s a - rHat s a) ^ 2
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun a _ =>
    mul_nonneg (mul_nonneg (ρ.2.1 s).le ((b s).2.1 a).le) (sq_nonneg _)))
  set f : Fin S × Fin A → ℝ := fun p =>
    Real.sqrt (ρ.1 p.1) * ((πs p.1).1 p.2 - (πh p.1).1 p.2) / Real.sqrt ((b p.1).1 p.2)
  set g : Fin S × Fin A → ℝ := fun p =>
    Real.sqrt (ρ.1 p.1 * (b p.1).1 p.2) * (r p.1 p.2 - rHat p.1 p.2)
  have hfg : ∑ s : Fin S, ∑ a : Fin A, ρ.1 s * ((πs s).1 a - (πh s).1 a) * (r s a - rHat s a) =
      ∑ p : Fin S × Fin A, f p * g p := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    simp only [f, g]
    have hρs : 0 < ρ.1 s := ρ.2.1 s
    have hbsa : 0 < (b s).1 a := (b s).2.1 a
    rw [Real.sqrt_mul hρs.le]
    have hsb : Real.sqrt ((b s).1 a) ≠ 0 := (Real.sqrt_pos.mpr hbsa).ne'
    have hsρ : Real.sqrt (ρ.1 s) * Real.sqrt (ρ.1 s) = ρ.1 s := Real.mul_self_sqrt hρs.le
    field_simp [hsb]
    linear_combination ((πs s).1 a - (πh s).1 a) * (r s a - rHat s a) * hsρ.symm
  have hf2 : ∑ p : Fin S × Fin A, f p ^ 2 ≤ 2 * C := by
    rw [Fintype.sum_prod_type]
    calc ∑ s : Fin S, ∑ a : Fin A, f (s, a) ^ 2
        = ∑ s : Fin S, ρ.1 s * ∑ a : Fin A, ((πs s).1 a - (πh s).1 a) ^ 2 / (b s).1 a := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          simp only [f]
          rw [div_pow, mul_pow, Real.sq_sqrt (ρ.2.1 s).le, Real.sq_sqrt ((b s).2.1 a).le]
          ring
      _ ≤ ∑ s : Fin S, ρ.1 s * (2 * C) := by
          apply Finset.sum_le_sum
          intro s _
          exact mul_le_mul_of_nonneg_left
            (chi_sq_le_two_C hA (b s) (r s) (rHat s) hη hC (hcap s)) (ρ.2.1 s).le
      _ = 2 * C := by rw [← Finset.sum_mul, ρ.2.2, one_mul]
  have hg2 : ∑ p : Fin S × Fin A, g p ^ 2 = Z := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro a _
    simp only [g]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (ρ.2.1 s).le ((b s).2.1 a).le)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hsq_le : (∑ p : Fin S × Fin A, f p * g p) ^ 2 ≤ (2 * C) * Z := by
    rw [hg2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hf2 hZ)
  have hle_sqrt : ∑ p : Fin S × Fin A, f p * g p ≤ Real.sqrt (2 * C) * Real.sqrt Z := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hsq_le
  change objJReal ρ b r η πs.toPolicy - objJReal ρ b r η πh.toPolicy ≤
    Real.sqrt (2 * C) * Real.sqrt Z
  linarith

-- Section 4: Theorem 1 — Simultaneous fast/slow/bounded upper bound across all n ≥ 1.

lemma klDivReal_self {A : ℕ} (b : PosProb (Fin A)) : klDivReal b b.toProb = 0 := by
  unfold klDivReal
  simp only [PosProb.coe_toProb]
  apply Finset.sum_eq_zero
  intro a _
  rw [div_self (b.2.1 a).ne', Real.log_one, mul_zero]

lemma klDivReal_nonneg {A : ℕ} (b : PosProb (Fin A)) (π : Prob (Fin A))
    (hπ : ∀ a, 0 < π.1 a) : 0 ≤ klDivReal b π := by
  unfold klDivReal
  have hid : ∑ a : Fin A, b.1 a * Real.log (b.1 a / π.1 a) =
      ∑ a : Fin A, b.1 a * phi (π.1 a / b.1 a) := by
    have hsum_diff : ∑ a : Fin A, (b.1 a - π.1 a) = 0 := by
      rw [Finset.sum_sub_distrib, b.2.2, π.2.2, sub_self]
    have hterm : ∀ a : Fin A,
        b.1 a * Real.log (b.1 a / π.1 a) = b.1 a * phi (π.1 a / b.1 a) + (b.1 a - π.1 a) := by
      intro a
      have hba : 0 < b.1 a := b.2.1 a
      have hπa : 0 < π.1 a := hπ a
      have hlog : Real.log (b.1 a / π.1 a) = -Real.log (π.1 a / b.1 a) := by
        rw [Real.log_div hba.ne' hπa.ne', Real.log_div hπa.ne' hba.ne']
        ring
      unfold phi
      rw [hlog]
      field_simp [hba.ne']
      ring
    calc ∑ a : Fin A, b.1 a * Real.log (b.1 a / π.1 a)
        = ∑ a : Fin A, (b.1 a * phi (π.1 a / b.1 a) + (b.1 a - π.1 a)) :=
          Finset.sum_congr rfl (fun a _ => hterm a)
      _ = (∑ a : Fin A, b.1 a * phi (π.1 a / b.1 a)) + ∑ a : Fin A, (b.1 a - π.1 a) :=
          Finset.sum_add_distrib
      _ = ∑ a : Fin A, b.1 a * phi (π.1 a / b.1 a) := by rw [hsum_diff, add_zero]
  rw [hid]
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (b.2.1 a).le (phi_nonneg (div_pos (hπ a) (b.2.1 a)))

lemma optObjReal_sub_ref_le_one {S A : ℕ} (hA : 1 ≤ A) (I : Instance S A)
    {η : ℝ} (hη : 0 < η) :
    optObjReal hA I hη - objJReal I.ρ I.b I.mean η I.b.toPolicy ≤ 1 := by
  unfold optObjReal objJReal
  rw [← Finset.sum_sub_distrib]
  calc ∑ s : Fin S, (I.ρ.1 s * objJContextReal (I.b s) (I.mean s) η (optPolicy hA I.b I.mean hη s).toProb -
          I.ρ.1 s * objJContextReal (I.b s) (I.mean s) η (I.b s).toProb)
      ≤ ∑ s : Fin S, I.ρ.1 s * 1 := by
        apply Finset.sum_le_sum
        intro s _
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (I.ρ.2.1 s).le
        unfold objJContextReal
        rw [klDivReal_self]
        have hkl : 0 ≤ klDivReal (I.b s) (optPolicy hA I.b I.mean hη s).toProb :=
          klDivReal_nonneg (I.b s) _ (optPolicy hA I.b I.mean hη s).2.1
        have h1 : ∑ a : Fin A, (optPolicy hA I.b I.mean hη s).toProb.1 a * I.mean s a ≤ 1 := by
          calc ∑ a : Fin A, (optPolicy hA I.b I.mean hη s).1 a * I.mean s a
              ≤ ∑ a : Fin A, (optPolicy hA I.b I.mean hη s).1 a * 1 := by
                apply Finset.sum_le_sum
                intro a _
                exact mul_le_mul_of_nonneg_left ((I.rewardLaw s a).mean_mem_Icc).2
                  ((optPolicy hA I.b I.mean hη s).2.1 a).le
            _ = 1 := by simp [(optPolicy hA I.b I.mean hη s).2.2]
        have h2 : 0 ≤ ∑ a : Fin A, (I.b s).toProb.1 a * I.mean s a := by
          apply Finset.sum_nonneg
          intro a _
          exact mul_nonneg ((I.b s).2.1 a).le ((I.rewardLaw s a).mean_mem_Icc).1
        have hkl_nonneg : 0 ≤ η⁻¹ * klDivReal (I.b s) (optPolicy hA I.b I.mean hη s).toProb :=
          mul_nonneg (inv_pos.mpr hη).le hkl
        linarith
    _ = 1 := by simp [I.ρ.2.2]

def constRefEstimator (S A n : ℕ) : Estimator S A n where
  Seed := Unit
  instMeas := inferInstance
  seedLaw := Measure.dirac ()
  seedProb := inferInstance
  decide := fun b _ => b.toPolicy
  measurable_decide := fun _ => measurable_const

lemma expectedExcessRisk_constRefEstimator_le_one {S A n : ℕ} (hA : 1 ≤ A) (I : Instance S A)
    {η : ℝ} (hη : 0 < η) :
    expectedExcessRisk hA I hη (constRefEstimator S A n) ≤ ENNReal.ofReal 1 := by
  letI : IsProbabilityMeasure (logMeasure I n) := logMeasure_isProbability I n
  unfold expectedExcessRisk constRefEstimator
  dsimp only
  have hfs : FullSupport I.b.toPolicy := fun s a => (I.b s).2.1 a
  have hle : ∀ p : Unit × Log S A n, excessRisk hA I hη I.b.toPolicy ≤ ENNReal.ofReal 1 := by
    intro _
    unfold excessRisk
    rw [if_pos hfs]
    exact ENNReal.ofReal_le_ofReal (optObjReal_sub_ref_le_one hA I hη)
  calc ∫⁻ p, excessRisk hA I hη I.b.toPolicy ∂((Measure.dirac ()).prod (logMeasure I n))
      ≤ ∫⁻ _, ENNReal.ofReal 1 ∂((Measure.dirac ()).prod (logMeasure I n)) :=
        lintegral_mono hle
    _ = ENNReal.ofReal 1 := by rw [lintegral_const, measure_univ, mul_one]

def visitCount {S A n : ℕ} (d : Log S A n) (s : Fin S) (a : Fin A) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => (d i).1 = s ∧ (d i).2.1 = a)).card

def rewardSum {S A n : ℕ} (d : Log S A n) (s : Fin S) (a : Fin A) : ℝ :=
  ∑ i : Fin n, if (d i).1 = s ∧ (d i).2.1 = a then (d i).2.2 else 0

def laplaceMean {S A n : ℕ} (d : Log S A n) (s : Fin S) (a : Fin A) : ℝ :=
  (1 / 2 + rewardSum d s a) / ((visitCount d s a : ℝ) + 1)

lemma measurable_visitCount_real {S A n : ℕ} (s : Fin S) (a : Fin A) :
    Measurable (fun d : Log S A n => (visitCount d s a : ℝ)) := by
  have heq : (fun d : Log S A n => (visitCount d s a : ℝ)) =
      fun d => ∑ i : Fin n, if (d i).1 = s ∧ (d i).2.1 = a then (1 : ℝ) else 0 := by
    funext d
    unfold visitCount
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [heq]
  refine Finset.measurable_sum _ (fun i _ => ?_)
  have hset : MeasurableSet { d : Log S A n | (d i).1 = s ∧ (d i).2.1 = a } := by
    have hs : Measurable (fun d : Log S A n => (d i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    have ha : Measurable (fun d : Log S A n => (d i).2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
    exact (hs (measurableSet_singleton s)).inter (ha (measurableSet_singleton a))
  exact Measurable.ite hset measurable_const measurable_const

lemma measurable_rewardSum {S A n : ℕ} (s : Fin S) (a : Fin A) :
    Measurable (fun d : Log S A n => rewardSum d s a) := by
  unfold rewardSum
  refine Finset.measurable_sum _ (fun i _ => ?_)
  have hset : MeasurableSet { d : Log S A n | (d i).1 = s ∧ (d i).2.1 = a } := by
    have hs : Measurable (fun d : Log S A n => (d i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    have ha : Measurable (fun d : Log S A n => (d i).2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))
    exact (hs (measurableSet_singleton s)).inter (ha (measurableSet_singleton a))
  have hr : Measurable (fun d : Log S A n => (d i).2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i))
  exact Measurable.ite hset hr measurable_const

lemma measurable_laplaceMean {S A n : ℕ} (s : Fin S) (a : Fin A) :
    Measurable (fun d : Log S A n => laplaceMean d s a) := by
  unfold laplaceMean
  exact (measurable_const.add (measurable_rewardSum s a)).div
    ((measurable_visitCount_real s a).add measurable_const)

def pluginPolicy {S A n : ℕ} (hA : 1 ≤ A) (η C : ℝ) (hη : 0 < η) (hC : 1 < C)
    (b : PosPolicy S A) (d : Log S A n) : Policy S A :=
  fun s => (cappedOptPolicyContext hA (b s) (laplaceMean d s) hη hC).toProb

def pluginEstimator (S A n : ℕ) (hA : 1 ≤ A) (η C : ℝ) (hη : 0 < η) (hC : 1 < C) :
    Estimator S A n where
  Seed := Unit
  instMeas := inferInstance
  seedLaw := Measure.dirac ()
  seedProb := inferInstance
  decide := fun b p => pluginPolicy hA η C hη hC b p.2
  measurable_decide := fun b => by
    refine measurable_pi_lambda _ (fun s => ?_)
    refine Measurable.subtype_mk ?_
    refine measurable_pi_lambda _ (fun a => ?_)
    have hcont := (cappedOptPolicyContext_continuous hA (b s) hη hC a).measurable
    have hrHat : Measurable (fun p : Unit × Log S A n => laplaceMean p.2 s) := by
      refine measurable_pi_lambda _ (fun a' => (measurable_laplaceMean s a').comp measurable_snd)
    exact hcont.comp hrHat

lemma sampleMeasure_ae_reward_Icc {S A : ℕ} (I : Instance S A) :
    ∀ᵐ x ∂(sampleMeasure I), x.2.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  unfold sampleMeasure
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro a _
  have hm : Measurable (fun r : ℝ => (s, a, r)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hms : MeasurableSet { x : Sample S A | ¬ x.2.2 ∈ Set.Icc (0 : ℝ) 1 } :=
    (measurable_snd.comp measurable_snd) measurableSet_Icc.compl
  rw [Measure.map_apply hm hms]
  have hpre : (fun r : ℝ => (s, a, r)) ⁻¹' { x : Sample S A | ¬ x.2.2 ∈ Set.Icc (0 : ℝ) 1 } =
      (Set.Icc (0 : ℝ) 1)ᶜ := by
    ext r; simp
  rw [hpre, (I.rewardLaw s a).support, mul_zero]

lemma logMeasure_ae_reward_Icc {S A : ℕ} (I : Instance S A) (n : ℕ) :
    ∀ᵐ d ∂(logMeasure I n), ∀ i : Fin n, (d i).2.2 ∈ Set.Icc (0 : ℝ) 1 := by
  letI : IsProbabilityMeasure (sampleMeasure I) := sampleMeasure_isProbability I
  letI : IsProbabilityMeasure (logMeasure I n) := logMeasure_isProbability I n
  let good : Set (Sample S A) := { x : Sample S A | x.2.2 ∈ Set.Icc (0 : ℝ) 1 }
  have hgood_meas : MeasurableSet good := (measurable_snd.comp measurable_snd) measurableSet_Icc
  have hgood_one : sampleMeasure I good = 1 := by
    have hcompl : sampleMeasure I goodᶜ = 0 := ae_iff.mp (sampleMeasure_ae_reward_Icc I)
    have hadd := measure_add_measure_compl (μ := sampleMeasure I) hgood_meas
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  let rect : Set (Log S A n) := Set.univ.pi (fun _ : Fin n => good)
  have hrect_meas : MeasurableSet rect :=
    MeasurableSet.univ_pi (fun _ => hgood_meas)
  have hrect_one : logMeasure I n rect = 1 := by
    unfold logMeasure
    rw [Measure.pi_pi]
    simp [hgood_one]
  have hcompl_zero : logMeasure I n rectᶜ = 0 := by
    rw [measure_compl hrect_meas (measure_ne_top _ _), measure_univ, hrect_one, tsub_self]
  rw [ae_iff]
  convert hcompl_zero using 2
  ext d
  simp [rect, good]

lemma laplaceMean_mem_Icc_of_Icc {S A n : ℕ} {d : Log S A n}
    (hd : ∀ i : Fin n, (d i).2.2 ∈ Set.Icc (0 : ℝ) 1) (s : Fin S) (a : Fin A) :
    0 ≤ laplaceMean d s a ∧ laplaceMean d s a ≤ 1 := by
  unfold laplaceMean rewardSum visitCount
  have hden : 0 < ((Finset.univ.filter (fun i : Fin n => (d i).1 = s ∧ (d i).2.1 = a)).card : ℝ) + 1 := by
    positivity
  have hlo : 0 ≤ ∑ i : Fin n, if (d i).1 = s ∧ (d i).2.1 = a then (d i).2.2 else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact (hd i).1
    · exact le_rfl
  have hhi : ∑ i : Fin n, (if (d i).1 = s ∧ (d i).2.1 = a then (d i).2.2 else 0) ≤
      ((Finset.univ.filter (fun i : Fin n => (d i).1 = s ∧ (d i).2.1 = a)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · simpa using (hd i).2
    · simp
  constructor
  · exact div_nonneg (by linarith) hden.le
  · rw [div_le_one hden]
    linarith

lemma integral_sampleMeasure {S A : ℕ} (I : Instance S A) (f : Sample S A → ℝ)
    (hf_meas : StronglyMeasurable f)
    (hf_int : ∀ s a, Integrable (fun r : ℝ => f (s, a, r)) (I.rewardLaw s a).law) :
    ∫ x, f x ∂(sampleMeasure I) =
      ∑ s : Fin S, ∑ a : Fin A,
        I.ρ.1 s * (I.b s).1 a * ∫ r, f (s, a, r) ∂(I.rewardLaw s a).law := by
  have hm : ∀ (s : Fin S) (a : Fin A), Measurable (fun r : ℝ => (s, a, r)) := fun s a =>
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hint_sa : ∀ s a,
      Integrable f (ENNReal.ofReal (I.ρ.1 s * (I.b s).1 a) •
        Measure.map (fun r : ℝ => (s, a, r)) (I.rewardLaw s a).law) := by
    intro s a
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact (integrable_map_measure hf_meas.aestronglyMeasurable (hm s a).aemeasurable).mpr
      (hf_int s a)
  unfold sampleMeasure
  rw [integral_finset_sum_measure (fun s _ => integrable_finset_sum_measure.mpr (fun a _ => hint_sa s a))]
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_finset_sum_measure (fun a _ => hint_sa s a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (I.ρ.2.1 s).le ((I.b s).2.1 a).le),
    smul_eq_mul, integral_map (hm s a).aemeasurable hf_meas.aestronglyMeasurable]

lemma sampleMeasure_integral_hit {S A : ℕ} (I : Instance S A) (s : Fin S) (a : Fin A) :
    ∫ x, (if x.1 = s ∧ x.2.1 = a then (1 : ℝ) else 0) ∂(sampleMeasure I) =
      I.ρ.1 s * (I.b s).1 a := by
  have hmeas : StronglyMeasurable (fun x : Sample S A => if x.1 = s ∧ x.2.1 = a then (1 : ℝ) else 0) := by
    have hset : MeasurableSet { x : Sample S A | x.1 = s ∧ x.2.1 = a } :=
      (measurable_fst (measurableSet_singleton s)).inter
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
    exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
  rw [integral_sampleMeasure I _ hmeas (fun s' a' => by
    by_cases h : s' = s ∧ a' = a <;> simp [h])]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro s' _ hne
    apply Finset.sum_eq_zero
    intro a' _
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma sampleMeasure_integral_miss {S A : ℕ} (I : Instance S A) (s : Fin S) (a : Fin A) :
    ∫ x, (if x.1 = s ∧ x.2.1 = a then (0 : ℝ) else 1) ∂(sampleMeasure I) =
      1 - I.ρ.1 s * (I.b s).1 a := by
  letI : IsProbabilityMeasure (sampleMeasure I) := sampleMeasure_isProbability I
  have hmeas : Measurable (fun x : Sample S A => if x.1 = s ∧ x.2.1 = a then (1 : ℝ) else 0) := by
    have hset : MeasurableSet { x : Sample S A | x.1 = s ∧ x.2.1 = a } :=
      (measurable_fst (measurableSet_singleton s)).inter
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
    exact Measurable.ite hset measurable_const measurable_const
  have hint : Integrable (fun x : Sample S A => if x.1 = s ∧ x.2.1 = a then (1 : ℝ) else 0) (sampleMeasure I) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    split_ifs <;> simp
  have heq : (fun x : Sample S A => if x.1 = s ∧ x.2.1 = a then (0 : ℝ) else 1) =
      fun x => (1 : ℝ) - (if x.1 = s ∧ x.2.1 = a then (1 : ℝ) else 0) := by
    funext x; split_ifs <;> ring
  rw [heq, integral_sub (integrable_const 1) hint, integral_const, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_smul, sampleMeasure_integral_hit]

lemma sampleMeasure_integral_centered {S A : ℕ} (I : Instance S A) (s : Fin S) (a : Fin A) :
    ∫ x, (if x.1 = s ∧ x.2.1 = a then x.2.2 - I.mean s a else 0) ∂(sampleMeasure I) = 0 := by
  have hmeas : StronglyMeasurable
      (fun x : Sample S A => if x.1 = s ∧ x.2.1 = a then x.2.2 - I.mean s a else 0) := by
    have hset : MeasurableSet { x : Sample S A | x.1 = s ∧ x.2.1 = a } :=
      (measurable_fst (measurableSet_singleton s)).inter
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
    exact (Measurable.ite hset ((measurable_snd.comp measurable_snd).sub measurable_const)
      measurable_const).stronglyMeasurable
  have hint : ∀ s' a', Integrable
      (fun r : ℝ => if s' = s ∧ a' = a then r - I.mean s a else 0) (I.rewardLaw s' a').law := by
    intro s' a'
    by_cases h : s' = s ∧ a' = a
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      exact (I.rewardLaw s' a').integrable_id.sub (integrable_const _)
    · simp only [h, ite_false]
      exact integrable_const 0
  rw [integral_sampleMeasure I _ hmeas hint]
  apply Finset.sum_eq_zero
  intro s' _
  apply Finset.sum_eq_zero
  intro a' _
  by_cases h : s' = s ∧ a' = a
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ite_true]
    rw [integral_sub (I.rewardLaw s' a').integrable_id (integrable_const _),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    change I.ρ.1 s' * (I.b s').1 a' * ((I.rewardLaw s' a').mean - (I.rewardLaw s' a').mean) = 0
    ring
  · simp [h]

lemma sampleMeasure_integral_centered_sq {S A : ℕ} (I : Instance S A) (s : Fin S) (a : Fin A) :
    ∫ x, (if x.1 = s ∧ x.2.1 = a then (x.2.2 - I.mean s a) ^ 2 else 0) ∂(sampleMeasure I) =
      I.ρ.1 s * (I.b s).1 a * (I.rewardLaw s a).var := by
  have hmeas : StronglyMeasurable
      (fun x : Sample S A => if x.1 = s ∧ x.2.1 = a then (x.2.2 - I.mean s a) ^ 2 else 0) := by
    have hset : MeasurableSet { x : Sample S A | x.1 = s ∧ x.2.1 = a } :=
      (measurable_fst (measurableSet_singleton s)).inter
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
    exact (Measurable.ite hset (((measurable_snd.comp measurable_snd).sub measurable_const).pow_const 2)
      measurable_const).stronglyMeasurable
  have hint : ∀ s' a', Integrable
      (fun r : ℝ => if s' = s ∧ a' = a then (r - I.mean s a) ^ 2 else 0) (I.rewardLaw s' a').law := by
    intro s' a'
    by_cases h : s' = s ∧ a' = a
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      have h1 := (I.rewardLaw s' a').integrable_sq
      have h2 := (I.rewardLaw s' a').integrable_id.const_mul (2 * I.mean s' a')
      have h3 : Integrable (fun _ : ℝ => (I.mean s' a') ^ 2) (I.rewardLaw s' a').law := integrable_const _
      have heq : (fun r : ℝ => (r - I.mean s' a') ^ 2) =
          fun r => r ^ 2 - 2 * I.mean s' a' * r + (I.mean s' a') ^ 2 := by funext r; ring
      rw [heq]
      exact (h1.sub h2).add h3
    · simp only [h, ite_false]
      exact integrable_const 0
  rw [integral_sampleMeasure I _ hmeas hint]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single a]
    · simp only [and_self, ite_true]
      rfl
    · intro a' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro s' _ hne
    apply Finset.sum_eq_zero
    intro a' _
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma laplace_coord_mse_bound {S A : ℕ} (I : Instance S A) (n : ℕ) (s : Fin S) (a : Fin A) :
    ∫ d, (laplaceMean d s a - I.mean s a) ^ 2 ∂(logMeasure I n) ≤
      1 / (4 * ((n : ℝ) + 1) * (I.ρ.1 s * (I.b s).1 a)) := by
  letI : IsProbabilityMeasure (sampleMeasure I) := sampleMeasure_isProbability I
  letI : IsProbabilityMeasure (logMeasure I n) := logMeasure_isProbability I n
  set r := I.mean s a
  set q := I.ρ.1 s * (I.b s).1 a
  have hq0 : 0 < q := mul_pos (I.ρ.2.1 s) ((I.b s).2.1 a)
  have hq1 : q ≤ 1 := by
    have hρ1 : I.ρ.1 s ≤ 1 := by
      have hle := Finset.single_le_sum (fun s' _ => (I.ρ.2.1 s').le) (Finset.mem_univ s)
      linarith [I.ρ.2.2]
    have hb1 : (I.b s).1 a ≤ 1 := by
      have hle := Finset.single_le_sum (fun a' _ => ((I.b s).2.1 a').le) (Finset.mem_univ a)
      linarith [(I.b s).2.2]
    nlinarith [(I.ρ.2.1 s).le, ((I.b s).2.1 a).le]
  let hit : Sample S A → Prop := fun x => x.1 = s ∧ x.2.1 = a
  let indHit : Sample S A → ℝ := fun x => if hit x then 1 else 0
  let indMiss : Sample S A → ℝ := fun x => if hit x then 0 else 1
  let indCyl : Finset (Fin n) → Log S A n → ℝ := fun T d =>
    ∏ k : Fin n, if k ∈ T then indHit (d k) else indMiss (d k)
  have hindCyl_eq : ∀ T d, indCyl T d =
      if Finset.univ.filter (fun k : Fin n => hit (d k)) = T then 1 else 0 := by
    intro T d
    by_cases hT : Finset.univ.filter (fun k : Fin n => hit (d k)) = T
    · rw [if_pos hT]
      apply Finset.prod_eq_one
      intro k _
      by_cases hk : k ∈ T
      · have hhit : hit (d k) := by
          rw [← hT, Finset.mem_filter] at hk
          exact hk.2
        simp [hk, indHit, hhit]
      · have hnhit : ¬ hit (d k) := by
          intro hh
          apply hk
          rw [← hT, Finset.mem_filter]
          exact ⟨Finset.mem_univ k, hh⟩
        simp [hk, indMiss, hnhit]
    · rw [if_neg hT]
      have hex : ∃ k : Fin n, (k ∈ T ∧ ¬ hit (d k)) ∨ (k ∉ T ∧ hit (d k)) := by
        by_contra hall
        push_neg at hall
        apply hT
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hh => by_contra (fun hk => (hall k).2 hk hh),
          fun hk => (hall k).1 hk⟩
      obtain ⟨k, hk⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, indHit, h2]
      · simp [h1, indMiss, h2]
  have hpart : ∀ d : Log S A n, ∑ T : Finset (Fin n), indCyl T d = 1 := by
    intro d
    simp_rw [hindCyl_eq]
    rw [Finset.sum_ite_eq]
    simp
  have hmeas_cyl : ∀ T : Finset (Fin n), Measurable (indCyl T) := by
    intro T
    refine Finset.measurable_prod _ (fun k _ => ?_)
    have hset : MeasurableSet { d : Log S A n | hit (d k) } :=
      ((measurable_fst.comp (measurable_pi_apply k)) (measurableSet_singleton s)).inter
        (((measurable_fst.comp measurable_snd).comp (measurable_pi_apply k)) (measurableSet_singleton a))
    by_cases hk : k ∈ T
    · simp only [hk, ite_true, indHit]
      exact Measurable.ite hset measurable_const measurable_const
    · simp only [hk, ite_false, indMiss]
      exact Measurable.ite hset measurable_const measurable_const
  have hindCyl_bdd : ∀ T d, |indCyl T d| ≤ 1 := by
    intro T d
    rw [hindCyl_eq]
    split_ifs <;> norm_num
  have hprod_eval : ∀ T : Finset (Fin n),
      ∫ d, indCyl T d ∂(logMeasure I n) = q ^ T.card * (1 - q) ^ (n - T.card) := by
    intro T
    unfold logMeasure
    dsimp only [indCyl]
    rw [integral_fintype_prod_eq_prod (f := fun k x => if k ∈ T then indHit x else indMiss x)]
    have hfact : ∀ k : Fin n,
        ∫ x, (if k ∈ T then indHit x else indMiss x) ∂(sampleMeasure I) =
          if k ∈ T then q else 1 - q := by
      intro k
      by_cases hk : k ∈ T
      · simp only [hk, ite_true, indHit, hit, q]
        exact sampleMeasure_integral_hit I s a
      · simp only [hk, ite_false, indMiss, hit, q]
        exact sampleMeasure_integral_miss I s a
    simp_rw [hfact]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun k : Fin n => k ∈ T)).card = T.card := by
      have : Finset.univ.filter (fun k : Fin n => k ∈ T) = T := by ext k; simp
      rw [this]
    have h2 : (Finset.univ.filter (fun k : Fin n => k ∉ T)).card = n - T.card := by
      have hdisj : (Finset.univ.filter (fun k : Fin n => k ∈ T)).card +
          (Finset.univ.filter (fun k : Fin n => k ∉ T)).card = Fintype.card (Fin n) :=
        Finset.filter_card_add_filter_neg_card_eq_card (p := fun k : Fin n => k ∈ T)
      rw [h1, Fintype.card_fin] at hdisj
      omega
    rw [h1, h2]
  have hprod_lin : ∀ (T : Finset (Fin n)) (i : Fin n), i ∈ T →
      ∫ d, indCyl T d * ((d i).2.2 - r) ∂(logMeasure I n) = 0 := by
    intro T i hi
    have hrewrite : (fun d : Log S A n => indCyl T d * ((d i).2.2 - r)) =
        fun d => ∏ k : Fin n,
          if k = i then (if hit (d k) then (d k).2.2 - r else 0)
          else if k ∈ T then indHit (d k) else indMiss (d k) := by
      funext d
      dsimp only [indCyl]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ k ∈ Finset.univ.erase i, (if k ∈ T then indHit (d k) else indMiss (d k)) =
          ∏ k ∈ Finset.univ.erase i, (if k = i then (if hit (d k) then (d k).2.2 - r else 0)
            else if k ∈ T then indHit (d k) else indMiss (d k)) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [if_neg (Finset.ne_of_mem_erase hk)]
      rw [hrest, if_pos rfl, if_pos hi]
      simp only [indHit]
      split_ifs <;> ring
    rw [hrewrite]
    unfold logMeasure
    rw [integral_fintype_prod_eq_prod (f := fun k x =>
      if k = i then (if hit x then x.2.2 - r else 0)
      else if k ∈ T then indHit x else indMiss x)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [ite_true, hit, r]
    exact sampleMeasure_integral_centered I s a
  have hprod_cross : ∀ (T : Finset (Fin n)) (i j : Fin n), i ∈ T → j ∈ T → i ≠ j →
      ∫ d, indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r) ∂(logMeasure I n) = 0 := by
    intro T i j hi hj hne
    have hrewrite : (fun d : Log S A n => indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r)) =
        fun d => ∏ k : Fin n,
          if k = i ∨ k = j then (if hit (d k) then (d k).2.2 - r else 0)
          else if k ∈ T then indHit (d k) else indMiss (d k) := by
      funext d
      dsimp only [indCyl]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, (if k ∈ T then indHit (d k) else indMiss (d k)) =
          ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i ∨ k = j then (if hit (d k) then (d k).2.2 - r else 0)
              else if k ∈ T then indHit (d k) else indMiss (d k)) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        rw [if_neg (show ¬ (k = i ∨ k = j) by tauto)]
      rw [hrest, if_pos (Or.inl rfl), if_pos (Or.inr rfl), if_pos hi, if_pos hj]
      simp only [indHit]
      split_ifs <;> ring
    rw [hrewrite]
    unfold logMeasure
    rw [integral_fintype_prod_eq_prod (f := fun k x =>
      if k = i ∨ k = j then (if hit x then x.2.2 - r else 0)
      else if k ∈ T then indHit x else indMiss x)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [true_or, ite_true, hit, r]
    exact sampleMeasure_integral_centered I s a
  have hprod_sq : ∀ (T : Finset (Fin n)) (i : Fin n), i ∈ T →
      ∫ d, indCyl T d * ((d i).2.2 - r) * ((d i).2.2 - r) ∂(logMeasure I n) =
        q ^ T.card * (1 - q) ^ (n - T.card) * (I.rewardLaw s a).var := by
    intro T i hi
    have hrewrite : (fun d : Log S A n => indCyl T d * ((d i).2.2 - r) * ((d i).2.2 - r)) =
        fun d => ∏ k : Fin n,
          if k = i then (if hit (d k) then ((d k).2.2 - r) ^ 2 else 0)
          else if k ∈ T then indHit (d k) else indMiss (d k) := by
      funext d
      dsimp only [indCyl]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ k ∈ Finset.univ.erase i, (if k ∈ T then indHit (d k) else indMiss (d k)) =
          ∏ k ∈ Finset.univ.erase i, (if k = i then (if hit (d k) then ((d k).2.2 - r) ^ 2 else 0)
            else if k ∈ T then indHit (d k) else indMiss (d k)) := by
        apply Finset.prod_congr rfl
        intro k hk
        rw [if_neg (Finset.ne_of_mem_erase hk)]
      rw [hrest, if_pos rfl, if_pos hi]
      simp only [indHit]
      split_ifs <;> ring
    rw [hrewrite]
    unfold logMeasure
    rw [integral_fintype_prod_eq_prod (f := fun k x =>
      if k = i then (if hit x then (x.2.2 - r) ^ 2 else 0)
      else if k ∈ T then indHit x else indMiss x)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_val : ∫ x, (if i = i then (if hit x then (x.2.2 - r) ^ 2 else 0)
        else if i ∈ T then indHit x else indMiss x) ∂(sampleMeasure I) =
        q * (I.rewardLaw s a).var := by
      simp only [ite_true, hit, r, q]
      exact sampleMeasure_integral_centered_sq I s a
    rw [hi_val]
    have hrest_val : ∏ k ∈ Finset.univ.erase i,
        ∫ x, (if k = i then (if hit x then (x.2.2 - r) ^ 2 else 0)
          else if k ∈ T then indHit x else indMiss x) ∂(sampleMeasure I) =
        q ^ (T.card - 1) * (1 - q) ^ (n - T.card) := by
      have hterm : ∀ k ∈ Finset.univ.erase i,
          ∫ x, (if k = i then (if hit x then (x.2.2 - r) ^ 2 else 0)
            else if k ∈ T then indHit x else indMiss x) ∂(sampleMeasure I) =
            if k ∈ T then q else 1 - q := by
        intro k hk
        simp only [if_neg (Finset.ne_of_mem_erase hk)]
        by_cases hkt : k ∈ T
        · simp only [hkt, ite_true, indHit, hit, q]
          exact sampleMeasure_integral_hit I s a
        · simp only [hkt, ite_false, indMiss, hit, q]
          exact sampleMeasure_integral_miss I s a
      rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have h1 : ((Finset.univ.erase i).filter (fun k : Fin n => k ∈ T)).card = T.card - 1 := by
        have : (Finset.univ.erase i).filter (fun k : Fin n => k ∈ T) = T.erase i := by
          ext k; simp [and_comm]
        rw [this, Finset.card_erase_of_mem hi]
      have h2 : ((Finset.univ.erase i).filter (fun k : Fin n => k ∉ T)).card = n - T.card := by
        have hdisj : ((Finset.univ.erase i).filter (fun k : Fin n => k ∈ T)).card +
            ((Finset.univ.erase i).filter (fun k : Fin n => k ∉ T)).card =
            (Finset.univ.erase i).card :=
          Finset.filter_card_add_filter_neg_card_eq_card (p := fun k : Fin n => k ∈ T)
        have her : (Finset.univ.erase i).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
        have hTle : T.card ≤ n := by
          calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ T
            _ = n := Fintype.card_fin n
        omega
      rw [h1, h2]
    rw [hrest_val]
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hpow : q * q ^ (T.card - 1) = q ^ T.card := by
      rw [← pow_succ', Nat.sub_add_cancel hTpos]
    calc q * (I.rewardLaw s a).var * (q ^ (T.card - 1) * (1 - q) ^ (n - T.card))
        = (q * q ^ (T.card - 1)) * (1 - q) ^ (n - T.card) * (I.rewardLaw s a).var := by ring
      _ = q ^ T.card * (1 - q) ^ (n - T.card) * (I.rewardLaw s a).var := by rw [hpow]
  have hint_cyl : ∀ T : Finset (Fin n),
      Integrable (fun d : Log S A n => indCyl T d * (laplaceMean d s a - r) ^ 2) (logMeasure I n) := by
    intro T
    have hmeas : Measurable (fun d : Log S A n => indCyl T d * (laplaceMean d s a - r) ^ 2) :=
      (hmeas_cyl T).mul (((measurable_laplaceMean s a).sub measurable_const).pow_const 2)
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    filter_upwards [logMeasure_ae_reward_Icc I n] with d hd
    have hlm := laplaceMean_mem_Icc_of_Icc hd s a
    have hr : 0 ≤ r ∧ r ≤ 1 := (I.rewardLaw s a).mean_mem_Icc
    have hdiff : |(laplaceMean d s a - r) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    rw [Real.norm_eq_abs, abs_mul]
    calc |indCyl T d| * |(laplaceMean d s a - r) ^ 2| ≤ 1 * 1 :=
          mul_le_mul (hindCyl_bdd T d) hdiff (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hcyl_bound : ∀ T : Finset (Fin n),
      ∫ d, indCyl T d * (laplaceMean d s a - r) ^ 2 ∂(logMeasure I n) ≤
        q ^ T.card * (1 - q) ^ (n - T.card) / (4 * ((T.card : ℝ) + 1)) := by
    intro T
    set c : ℝ := (T.card : ℝ) + 1
    have hc : 0 < c := by positivity
    have hexpand : ∀ d : Log S A n,
        indCyl T d * (laplaceMean d s a - r) ^ 2 =
          c⁻¹ ^ 2 * ((1 / 2 - r) ^ 2 * indCyl T d +
            2 * (1 / 2 - r) * ∑ i ∈ T, indCyl T d * ((d i).2.2 - r) +
            ∑ i ∈ T, ∑ j ∈ T, indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r)) := by
      intro d
      rw [hindCyl_eq]
      by_cases hT : Finset.univ.filter (fun k : Fin n => hit (d k)) = T
      · rw [if_pos hT]
        have hvc : (visitCount d s a : ℝ) = (T.card : ℝ) := by
          unfold visitCount
          exact_mod_cast congrArg Finset.card hT
        have hrs : rewardSum d s a - (T.card : ℝ) * r = ∑ i ∈ T, ((d i).2.2 - r) := by
          unfold rewardSum
          have hsum : ∑ i : Fin n, (if hit (d i) then (d i).2.2 else 0) = ∑ i ∈ T, (d i).2.2 := by
            rw [← Finset.sum_filter, hT]
          change ∑ i : Fin n, (if hit (d i) then (d i).2.2 else 0) - (T.card : ℝ) * r = _
          rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hnum : laplaceMean d s a - r =
            ((1 / 2 - r) + ∑ i ∈ T, ((d i).2.2 - r)) / c := by
          unfold laplaceMean
          rw [hvc]
          change (1 / 2 + rewardSum d s a) / c - r = _
          rw [← hrs]
          field_simp [hc.ne']
          ring
        rw [hnum, one_mul, div_pow, div_eq_mul_inv, mul_comm, inv_pow]
        simp only [one_mul]
        congr 1
        have hsq : (∑ i ∈ T, ((d i).2.2 - r)) ^ 2 =
            ∑ i ∈ T, ∑ j ∈ T, ((d i).2.2 - r) * ((d j).2.2 - r) := by
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
        rw [← hsq]
        ring
      · rw [if_neg hT]
        simp
    have hint_base : Integrable (indCyl T) (logMeasure I n) :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hmeas_cyl T).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun d => by rw [Real.norm_eq_abs]; exact hindCyl_bdd T d))
    have hint_lin : ∀ i ∈ T,
        Integrable (fun d : Log S A n => indCyl T d * ((d i).2.2 - r)) (logMeasure I n) := by
      intro i _
      have hmeas : Measurable (fun d : Log S A n => indCyl T d * ((d i).2.2 - r)) :=
        (hmeas_cyl T).mul (((measurable_snd.comp measurable_snd).comp (measurable_pi_apply i)).sub measurable_const)
      refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
      filter_upwards [logMeasure_ae_reward_Icc I n] with d hd
      have hr : 0 ≤ r ∧ r ≤ 1 := (I.rewardLaw s a).mean_mem_Icc
      have hdi := hd i
      have hdiff : |(d i).2.2 - r| ≤ 1 := abs_le.mpr ⟨by linarith [hdi.1, hdi.2], by linarith [hdi.1, hdi.2]⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |indCyl T d| * |(d i).2.2 - r| ≤ 1 * 1 :=
            mul_le_mul (hindCyl_bdd T d) hdiff (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hint_quad : ∀ i ∈ T, ∀ j ∈ T,
        Integrable (fun d : Log S A n => indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r))
          (logMeasure I n) := by
      intro i _ j _
      have hmeas : Measurable (fun d : Log S A n => indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r)) :=
        ((hmeas_cyl T).mul (((measurable_snd.comp measurable_snd).comp (measurable_pi_apply i)).sub measurable_const)).mul
          (((measurable_snd.comp measurable_snd).comp (measurable_pi_apply j)).sub measurable_const)
      refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
      filter_upwards [logMeasure_ae_reward_Icc I n] with d hd
      have hr : 0 ≤ r ∧ r ≤ 1 := (I.rewardLaw s a).mean_mem_Icc
      have hdi := hd i
      have hdj := hd j
      have h1 : |(d i).2.2 - r| ≤ 1 := abs_le.mpr ⟨by linarith [hdi.1, hdi.2], by linarith [hdi.1, hdi.2]⟩
      have h2 : |(d j).2.2 - r| ≤ 1 := abs_le.mpr ⟨by linarith [hdj.1, hdj.2], by linarith [hdj.1, hdj.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |indCyl T d| * |(d i).2.2 - r| * |(d j).2.2 - r| ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul (hindCyl_bdd T d) h1 (abs_nonneg _) zero_le_one)
              h2 (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hbase_int : Integrable (fun d => (1 / 2 - r) ^ 2 * indCyl T d) (logMeasure I n) :=
      hint_base.const_mul _
    have hsum_lin_int : Integrable (fun d => 2 * (1 / 2 - r) * ∑ i ∈ T, indCyl T d * ((d i).2.2 - r))
        (logMeasure I n) :=
      (integrable_finset_sum T hint_lin).const_mul _
    have h12_int : Integrable (fun d => (1 / 2 - r) ^ 2 * indCyl T d +
        2 * (1 / 2 - r) * ∑ i ∈ T, indCyl T d * ((d i).2.2 - r)) (logMeasure I n) :=
      hbase_int.add hsum_lin_int
    have hsum_quad_int : Integrable (fun d => ∑ i ∈ T, ∑ j ∈ T,
        indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r)) (logMeasure I n) :=
      integrable_finset_sum T (fun i hi => integrable_finset_sum T (fun j hj => hint_quad i hi j hj))
    have heval : ∫ d, indCyl T d * (laplaceMean d s a - r) ^ 2 ∂(logMeasure I n) =
        q ^ T.card * (1 - q) ^ (n - T.card) *
          (((1 / 2 - r) ^ 2 + (T.card : ℝ) * (I.rewardLaw s a).var) / c ^ 2) := by
      rw [show (fun d => indCyl T d * (laplaceMean d s a - r) ^ 2) = _ from funext hexpand]
      rw [integral_const_mul]
      rw [integral_add h12_int hsum_quad_int,
        integral_add hbase_int hsum_lin_int,
        integral_const_mul, integral_const_mul,
        integral_finset_sum T hint_lin,
        integral_finset_sum T (fun i hi => integrable_finset_sum T (fun j hj => hint_quad i hi j hj))]
      have hlin0 : ∑ i ∈ T, ∫ d, indCyl T d * ((d i).2.2 - r) ∂(logMeasure I n) = 0 :=
        Finset.sum_eq_zero (fun i hi => hprod_lin T i hi)
      have hquad_val : ∑ i ∈ T, ∫ d, (∑ j ∈ T, indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r))
          ∂(logMeasure I n) =
          (T.card : ℝ) * (q ^ T.card * (1 - q) ^ (n - T.card) * (I.rewardLaw s a).var) := by
        calc ∑ i ∈ T, ∫ d, (∑ j ∈ T, indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r))
              ∂(logMeasure I n)
            = ∑ i ∈ T, ∑ j ∈ T, ∫ d, indCyl T d * ((d i).2.2 - r) * ((d j).2.2 - r)
                ∂(logMeasure I n) :=
              Finset.sum_congr rfl (fun i hi => integral_finset_sum T (fun j hj => hint_quad i hi j hj))
          _ = ∑ i ∈ T, q ^ T.card * (1 - q) ^ (n - T.card) * (I.rewardLaw s a).var := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_eq_single i]
              · exact hprod_sq T i hi
              · intro j hj hne; exact hprod_cross T i j hi hj hne.symm
              · intro h; exact absurd hi h
          _ = (T.card : ℝ) * (q ^ T.card * (1 - q) ^ (n - T.card) * (I.rewardLaw s a).var) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hprod_eval T, hlin0, hquad_val]
      field_simp [hc.ne']
      ring
    rw [heval]
    have hprob_nn : 0 ≤ q ^ T.card * (1 - q) ^ (n - T.card) :=
      mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (by linarith) _)
    have hmse := laplace_mse_bound (k := T.card)
      ((I.rewardLaw s a).mean_mem_Icc).1 ((I.rewardLaw s a).mean_mem_Icc).2 (I.rewardLaw s a).var_le
    calc q ^ T.card * (1 - q) ^ (n - T.card) *
          (((1 / 2 - r) ^ 2 + (T.card : ℝ) * (I.rewardLaw s a).var) / c ^ 2)
        ≤ q ^ T.card * (1 - q) ^ (n - T.card) * (1 / (4 * ((T.card : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hmse hprob_nn
      _ = q ^ T.card * (1 - q) ^ (n - T.card) / (4 * ((T.card : ℝ) + 1)) := by ring
  have htotal : (fun d : Log S A n => (laplaceMean d s a - r) ^ 2) =
      fun d => ∑ T : Finset (Fin n), indCyl T d * (laplaceMean d s a - r) ^ 2 := by
    funext d
    rw [← Finset.sum_mul, hpart d, one_mul]
  rw [htotal, integral_finset_sum Finset.univ (fun T _ => hint_cyl T)]
  have hsum_le : ∑ T : Finset (Fin n),
      ∫ d, indCyl T d * (laplaceMean d s a - r) ^ 2 ∂(logMeasure I n) ≤
      ∑ T : Finset (Fin n), q ^ T.card * (1 - q) ^ (n - T.card) / (4 * ((T.card : ℝ) + 1)) :=
    Finset.sum_le_sum (fun T _ => hcyl_bound T)
  have hgroup : ∑ T : Finset (Fin n),
      q ^ T.card * (1 - q) ^ (n - T.card) / (4 * ((T.card : ℝ) + 1)) =
      (1 / 4) * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / ((k : ℝ) + 1) := by
    have hmaps : ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))), T.card ∈ Finset.range (n + 1) := by
      intro T _
      rw [Finset.mem_range]
      have hle : T.card ≤ n := by
        calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ T
          _ = n := Fintype.card_fin n
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hfib : Finset.univ.filter (fun T : Finset (Fin n) => T.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext T
      simp [Finset.mem_powersetCard]
    rw [hfib]
    calc ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          q ^ T.card * (1 - q) ^ (n - T.card) / (4 * ((T.card : ℝ) + 1))
        = ∑ _T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          q ^ k * (1 - q) ^ (n - k) / (4 * ((k : ℝ) + 1)) := by
            apply Finset.sum_congr rfl
            intro T hT
            rw [(Finset.mem_powersetCard.mp hT).2]
      _ = ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ) *
            (q ^ k * (1 - q) ^ (n - k) / (4 * ((k : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 / 4 * ((Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / ((k : ℝ) + 1)) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk1]
  have hbin := binomial_inv_succ_expectation n hq0 hq1
  calc ∑ T : Finset (Fin n), ∫ d, indCyl T d * (laplaceMean d s a - r) ^ 2 ∂(logMeasure I n)
      ≤ (1 / 4) * ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℝ) * q ^ k * (1 - q) ^ (n - k) / ((k : ℝ) + 1) := by
        linarith [hsum_le, hgroup]
    _ ≤ (1 / 4) * (1 / (((n : ℝ) + 1) * q)) := by
        exact mul_le_mul_of_nonneg_left hbin (by norm_num)
    _ = 1 / (4 * ((n : ℝ) + 1) * q) := by
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1, hq0.ne']

lemma laplace_weighted_mse_bound {S A : ℕ} (I : Instance S A) (n : ℕ) :
    ∫ d, (∑ s : Fin S, ∑ a : Fin A,
        I.ρ.1 s * (I.b s).1 a * (I.mean s a - laplaceMean d s a) ^ 2) ∂(logMeasure I n) ≤
      (S : ℝ) * (A : ℝ) / (4 * ((n : ℝ) + 1)) := by
  letI : IsProbabilityMeasure (logMeasure I n) := logMeasure_isProbability I n
  have hint_sa : ∀ s a,
      Integrable (fun d : Log S A n =>
        I.ρ.1 s * (I.b s).1 a * (I.mean s a - laplaceMean d s a) ^ 2) (logMeasure I n) := by
    intro s a
    have hmeas : Measurable (fun d : Log S A n =>
        I.ρ.1 s * (I.b s).1 a * (I.mean s a - laplaceMean d s a) ^ 2) :=
      measurable_const.mul ((measurable_const.sub (measurable_laplaceMean s a)).pow_const 2)
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    filter_upwards [logMeasure_ae_reward_Icc I n] with d hd
    have hlm := laplaceMean_mem_Icc_of_Icc hd s a
    have hr : 0 ≤ I.mean s a ∧ I.mean s a ≤ 1 := (I.rewardLaw s a).mean_mem_Icc
    have hρ1 : I.ρ.1 s ≤ 1 := by
      have hle := Finset.single_le_sum (fun s' _ => (I.ρ.2.1 s').le) (Finset.mem_univ s)
      linarith [I.ρ.2.2]
    have hb1 : (I.b s).1 a ≤ 1 := by
      have hle := Finset.single_le_sum (fun a' _ => ((I.b s).2.1 a').le) (Finset.mem_univ a)
      linarith [(I.b s).2.2]
    have hq1 : I.ρ.1 s * (I.b s).1 a ≤ 1 := by nlinarith [(I.ρ.2.1 s).le, ((I.b s).2.1 a).le]
    have hsq1 : (I.mean s a - laplaceMean d s a) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (I.ρ.2.1 s).le ((I.b s).2.1 a).le)
      (sq_nonneg _))]
    nlinarith [mul_nonneg (I.ρ.2.1 s).le ((I.b s).2.1 a).le, sq_nonneg (I.mean s a - laplaceMean d s a)]
  rw [integral_finset_sum Finset.univ (fun s _ => integrable_finset_sum Finset.univ (fun a _ => hint_sa s a))]
  calc ∑ s : Fin S, ∫ d, (∑ a : Fin A,
          I.ρ.1 s * (I.b s).1 a * (I.mean s a - laplaceMean d s a) ^ 2) ∂(logMeasure I n)
      = ∑ s : Fin S, ∑ a : Fin A,
          I.ρ.1 s * (I.b s).1 a * ∫ d, (laplaceMean d s a - I.mean s a) ^ 2 ∂(logMeasure I n) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [integral_finset_sum Finset.univ (fun a _ => hint_sa s a)]
        apply Finset.sum_congr rfl
        intro a _
        rw [integral_const_mul]
        congr 2
        funext d
        ring
    _ ≤ ∑ _s : Fin S, ∑ _a : Fin A, (1 : ℝ) / (4 * ((n : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro s _
        apply Finset.sum_le_sum
        intro a _
        have hq : 0 < I.ρ.1 s * (I.b s).1 a := mul_pos (I.ρ.2.1 s) ((I.b s).2.1 a)
        have hle := laplace_coord_mse_bound I n s a
        calc I.ρ.1 s * (I.b s).1 a * ∫ d, (laplaceMean d s a - I.mean s a) ^ 2 ∂(logMeasure I n)
            ≤ I.ρ.1 s * (I.b s).1 a * (1 / (4 * ((n : ℝ) + 1) * (I.ρ.1 s * (I.b s).1 a))) :=
              mul_le_mul_of_nonneg_left hle hq.le
          _ = 1 / (4 * ((n : ℝ) + 1)) := by
              have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp [(I.ρ.2.1 s).ne', ((I.b s).2.1 a).ne', hn1]
    _ = (S : ℝ) * (A : ℝ) / (4 * ((n : ℝ) + 1)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma integral_sqrt_le_sqrt_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ_int : Integrable Z μ)
    (hZ_nn : ∀ x, 0 ≤ Z x) (hsqrt_int : Integrable (fun x => Real.sqrt (Z x)) μ) :
    ∫ x, Real.sqrt (Z x) ∂μ ≤ Real.sqrt (∫ x, Z x ∂μ) := by
  have hm_nn : 0 ≤ ∫ x, Z x ∂μ := integral_nonneg hZ_nn
  have hstep : ∀ t : ℝ, 0 < t →
      ∫ x, Real.sqrt (Z x) ∂μ ≤ ((∫ x, Z x ∂μ) + t) / (2 * Real.sqrt t) := by
    intro t ht
    have hpt : ∀ x, Real.sqrt (Z x) ≤ (Z x + t) / (2 * Real.sqrt t) := by
      intro x
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      rw [le_div_iff₀ (by positivity)]
      have hsq : 0 ≤ (Real.sqrt (Z x) - Real.sqrt t) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (Z x) ^ 2 = Z x := Real.sq_sqrt (hZ_nn x)
      have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      nlinarith
    have hint_rhs : Integrable (fun x => (Z x + t) / (2 * Real.sqrt t)) μ :=
      (hZ_int.add (integrable_const t)).div_const _
    calc ∫ x, Real.sqrt (Z x) ∂μ
        ≤ ∫ x, (Z x + t) / (2 * Real.sqrt t) ∂μ := integral_mono hsqrt_int hint_rhs hpt
      _ = ((∫ x, Z x ∂μ) + t) / (2 * Real.sqrt t) := by
          rw [integral_div, integral_add hZ_int (integrable_const t), integral_const,
            Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rcases eq_or_lt_of_le hm_nn with hm0 | hmpos
  · rw [← hm0, Real.sqrt_zero]
    by_contra hpos
    push_neg at hpos
    have ht : 0 < (∫ x, Real.sqrt (Z x) ∂μ) ^ 2 := sq_pos_of_pos hpos
    have hle := hstep _ ht
    rw [← hm0, zero_add, Real.sqrt_sq hpos.le] at hle
    have hsimp : (∫ x, Real.sqrt (Z x) ∂μ) ^ 2 / (2 * ∫ x, Real.sqrt (Z x) ∂μ) =
        (∫ x, Real.sqrt (Z x) ∂μ) / 2 := by
      field_simp [hpos.ne']
    linarith
  · have hle := hstep (∫ x, Z x ∂μ) hmpos
    have hsm : 0 < Real.sqrt (∫ x, Z x ∂μ) := Real.sqrt_pos.mpr hmpos
    have hsimp : ((∫ x, Z x ∂μ) + ∫ x, Z x ∂μ) / (2 * Real.sqrt (∫ x, Z x ∂μ)) =
        Real.sqrt (∫ x, Z x ∂μ) := by
      have hsq : Real.sqrt (∫ x, Z x ∂μ) ^ 2 = ∫ x, Z x ∂μ := Real.sq_sqrt hmpos.le
      field_simp [hsm.ne']
      linarith
    linarith

lemma expectedExcessRisk_plugin_le {S A n : ℕ} (hA : 1 ≤ A) (I : Instance S A)
    {η C : ℝ} (hη : 0 < η) (hC : 1 < C) (hI : InClass hA η C hη I) :
    expectedExcessRisk hA I hη (pluginEstimator S A n hA η C hη hC) ≤
      ENNReal.ofReal (min (Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))))
        (η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1)))) := by
  letI : IsProbabilityMeasure (logMeasure I n) := logMeasure_isProbability I n
  set Z : Log S A n → ℝ := fun d =>
    ∑ s : Fin S, ∑ a : Fin A, I.ρ.1 s * (I.b s).1 a * (I.mean s a - laplaceMean d s a) ^ 2
  have hZ_nn : ∀ d, 0 ≤ Z d := fun d =>
    Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun a _ =>
      mul_nonneg (mul_nonneg (I.ρ.2.1 s).le ((I.b s).2.1 a).le) (sq_nonneg _)))
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum _ (fun s _ => Finset.measurable_sum _ (fun a _ =>
      measurable_const.mul ((measurable_const.sub (measurable_laplaceMean s a)).pow_const 2)))
  have hZ_int : Integrable Z (logMeasure I n) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hZ_meas.aestronglyMeasurable ?_
    filter_upwards [logMeasure_ae_reward_Icc I n] with d hd
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn d)]
    calc Z d ≤ ∑ s : Fin S, ∑ a : Fin A, I.ρ.1 s * (I.b s).1 a * 1 := by
          apply Finset.sum_le_sum
          intro s _
          apply Finset.sum_le_sum
          intro a _
          have hlm := laplaceMean_mem_Icc_of_Icc hd s a
          have hr : 0 ≤ I.mean s a ∧ I.mean s a ≤ 1 := (I.rewardLaw s a).mean_mem_Icc
          have hsq1 : (I.mean s a - laplaceMean d s a) ^ 2 ≤ 1 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq1 (mul_nonneg (I.ρ.2.1 s).le ((I.b s).2.1 a).le)
      _ = 1 := by
          have hinner : ∀ s : Fin S, ∑ a : Fin A, I.ρ.1 s * (I.b s).1 a * 1 = I.ρ.1 s := fun s => by
            simp_rw [mul_one, ← Finset.mul_sum, (I.b s).2.2, mul_one]
          simp_rw [hinner]
          exact I.ρ.2.2
  have hsqrtZ_int : Integrable (fun d => Real.sqrt (Z d)) (logMeasure I n) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_sqrt.measurable.comp hZ_meas).aestronglyMeasurable ?_
    filter_upwards [logMeasure_ae_reward_Icc I n] with d hd
    have hZ1 : Z d ≤ 1 := by
      calc Z d ≤ ∑ s : Fin S, ∑ a : Fin A, I.ρ.1 s * (I.b s).1 a * 1 := by
            apply Finset.sum_le_sum
            intro s _
            apply Finset.sum_le_sum
            intro a _
            have hlm := laplaceMean_mem_Icc_of_Icc hd s a
            have hr : 0 ≤ I.mean s a ∧ I.mean s a ≤ 1 := (I.rewardLaw s a).mean_mem_Icc
            exact mul_le_mul_of_nonneg_left (by nlinarith)
              (mul_nonneg (I.ρ.2.1 s).le ((I.b s).2.1 a).le)
        _ = 1 := by
            have hinner : ∀ s : Fin S, ∑ a : Fin A, I.ρ.1 s * (I.b s).1 a * 1 = I.ρ.1 s := fun s => by
              simp_rw [mul_one, ← Finset.mul_sum, (I.b s).2.2, mul_one]
            simp_rw [hinner]
            exact I.ρ.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (Z d) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hZ1
      _ = 1 := Real.sqrt_one
  have hEZ : ∫ d, Z d ∂(logMeasure I n) ≤ (S : ℝ) * (A : ℝ) / (4 * ((n : ℝ) + 1)) :=
    laplace_weighted_mse_bound I n
  have hfs : ∀ d : Log S A n, FullSupport (pluginPolicy hA η C hη hC I.b d) := fun d s a =>
    (cappedOptPolicyContext hA (I.b s) (laplaceMean d s) hη hC).2.1 a
  have hgap_fast : ∀ d : Log S A n,
      optObjReal hA I hη - objJReal I.ρ I.b I.mean η (pluginPolicy hA η C hη hC I.b d) ≤
        (η * C ^ 2 / 2) * Z d := by
    intro d
    unfold optObjReal objJReal pluginPolicy
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    rw [← mul_sub, Finset.mul_sum]
    have hpf := pointwise_fast_bound hA (I.b s) (I.mean s) (laplaceMean d s) hη hC (hI s)
    calc I.ρ.1 s * (objJContextReal (I.b s) (I.mean s) η (optPolicy hA I.b I.mean hη s).toProb -
            objJContextReal (I.b s) (I.mean s) η
              (cappedOptPolicyContext hA (I.b s) (laplaceMean d s) hη hC).toProb)
        ≤ I.ρ.1 s * ((η * C ^ 2 / 2) *
            ∑ a : Fin A, (I.b s).1 a * (I.mean s a - laplaceMean d s a) ^ 2) :=
          mul_le_mul_of_nonneg_left hpf (I.ρ.2.1 s).le
      _ = ∑ a : Fin A, η * C ^ 2 / 2 * (I.ρ.1 s * (I.b s).1 a * (I.mean s a - laplaceMean d s a) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun a _ => by ring)
  have hgap_slow : ∀ d : Log S A n,
      optObjReal hA I hη - objJReal I.ρ I.b I.mean η (pluginPolicy hA η C hη hC I.b d) ≤
        Real.sqrt (2 * C) * Real.sqrt (Z d) := fun d =>
    pointwise_slow_bound hA I.ρ I.b I.mean (laplaceMean d) hη hC hI
  have hprod_eq : expectedExcessRisk hA I hη (pluginEstimator S A n hA η C hη hC) =
      ∫⁻ d, excessRisk hA I hη (pluginPolicy hA η C hη hC I.b d) ∂(logMeasure I n) := by
    unfold expectedExcessRisk pluginEstimator
    dsimp only
    have hmeas_er : Measurable (fun p : Unit × Log S A n =>
        excessRisk hA I hη (pluginPolicy hA η C hη hC I.b p.2)) :=
      (excessRisk_measurable hA I hη).comp
        ((pluginEstimator S A n hA η C hη hC).measurable_decide I.b)
    rw [lintegral_prod _ hmeas_er.aemeasurable, lintegral_dirac' _]
    exact hmeas_er.lintegral_prod_right'
  rw [hprod_eq]
  have hle_both : ∀ bound : ℝ,
      (∫⁻ d, excessRisk hA I hη (pluginPolicy hA η C hη hC I.b d) ∂(logMeasure I n) ≤
        ENNReal.ofReal (Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))))) ∧
      (∫⁻ d, excessRisk hA I hη (pluginPolicy hA η C hη hC I.b d) ∂(logMeasure I n) ≤
        ENNReal.ofReal (η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1)))) →
      ∫⁻ d, excessRisk hA I hη (pluginPolicy hA η C hη hC I.b d) ∂(logMeasure I n) ≤
        ENNReal.ofReal (min (Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))))
          (η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1)))) := by
    intro _ ⟨h1, h2⟩
    by_cases hcmp : Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))) ≤
        η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1))
    · rwa [min_eq_left hcmp]
    · rw [min_eq_right (le_of_not_ge hcmp)]; exact h2
  apply hle_both 0
  constructor
  · calc ∫⁻ d, excessRisk hA I hη (pluginPolicy hA η C hη hC I.b d) ∂(logMeasure I n)
        ≤ ∫⁻ d, ENNReal.ofReal (Real.sqrt (2 * C) * Real.sqrt (Z d)) ∂(logMeasure I n) := by
          apply lintegral_mono
          intro d
          dsimp only
          unfold excessRisk
          rw [if_pos (hfs d)]
          exact ENNReal.ofReal_le_ofReal (hgap_slow d)
      _ = ENNReal.ofReal (∫ d, Real.sqrt (2 * C) * Real.sqrt (Z d) ∂(logMeasure I n)) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal (hsqrtZ_int.const_mul _)
            (Filter.Eventually.of_forall (fun d => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ ≤ ENNReal.ofReal (Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1)))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul]
          calc Real.sqrt (2 * C) * ∫ d, Real.sqrt (Z d) ∂(logMeasure I n)
              ≤ Real.sqrt (2 * C) * Real.sqrt (∫ d, Z d ∂(logMeasure I n)) :=
                mul_le_mul_of_nonneg_left
                  (integral_sqrt_le_sqrt_integral (logMeasure I n) hZ_int hZ_nn hsqrtZ_int)
                  (Real.sqrt_nonneg _)
            _ ≤ Real.sqrt (2 * C) * Real.sqrt ((S : ℝ) * (A : ℝ) / (4 * ((n : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEZ) (Real.sqrt_nonneg _)
            _ = Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))) := by
                rw [← Real.sqrt_mul (by linarith)]
                congr 1
                have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hn1]
                ring
  · calc ∫⁻ d, excessRisk hA I hη (pluginPolicy hA η C hη hC I.b d) ∂(logMeasure I n)
        ≤ ∫⁻ d, ENNReal.ofReal ((η * C ^ 2 / 2) * Z d) ∂(logMeasure I n) := by
          apply lintegral_mono
          intro d
          dsimp only
          unfold excessRisk
          rw [if_pos (hfs d)]
          exact ENNReal.ofReal_le_ofReal (hgap_fast d)
      _ = ENNReal.ofReal (∫ d, (η * C ^ 2 / 2) * Z d ∂(logMeasure I n)) := by
          symm
          exact ofReal_integral_eq_lintegral_ofReal (hZ_int.const_mul _)
            (Filter.Eventually.of_forall (fun d => mul_nonneg (by positivity) (hZ_nn d)))
      _ ≤ ENNReal.ofReal (η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul]
          calc (η * C ^ 2 / 2) * ∫ d, Z d ∂(logMeasure I n)
              ≤ (η * C ^ 2 / 2) * ((S : ℝ) * (A : ℝ) / (4 * ((n : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hEZ (by positivity)
            _ = η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1)) := by
                have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hn1]
                ring

theorem minimax_upper_bound_enn
    (S A n : ℕ) (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (hC : 4 ≤ C) :
    minimaxRiskENN n S A (by omega) η C (by linarith) ≤
      ENNReal.ofReal (upperBoundExpr n S A η C) := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  have hC1 : 1 < C := by linarith
  have hSr : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hAr : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases hsmall : ((n : ℝ) + 1) ≤ C * (S : ℝ) * (A : ℝ) / 2
  · have hub : upperBoundExpr n S A η C = 1 := by
      unfold upperBoundExpr
      have h1 : 1 ≤ C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1)) := by
        rw [one_le_div (by positivity)]
        linarith
      have hsqrt1 : 1 ≤ Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))) := Real.sqrt_le_sqrt h1
      have hfast1 : 1 ≤ η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1)) := by
        rw [one_le_div (by positivity)]
        have hcsa : 0 < C * (S : ℝ) * (A : ℝ) := by positivity
        have hηC : 16 ≤ η * C := by nlinarith
        nlinarith
      exact min_eq_left (le_min hsqrt1 hfast1)
    rw [hub]
    refine iInf_le_of_le (constRefEstimator S A n) ?_
    refine iSup_le (fun I => iSup_le (fun _ => expectedExcessRisk_constRefEstimator_le_one hA1 I hη0))
  · push_neg at hsmall
    have hub : upperBoundExpr n S A η C =
        min (Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))))
          (η * (S : ℝ) * (A : ℝ) * C ^ 2 / (8 * ((n : ℝ) + 1))) := by
      unfold upperBoundExpr
      have h1 : C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hsqrt1 : Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1))) ≤ 1 := by
        calc Real.sqrt (C * (S : ℝ) * (A : ℝ) / (2 * ((n : ℝ) + 1)))
            ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1.le
          _ = 1 := Real.sqrt_one
      exact min_eq_right (le_trans (min_le_left _ _) hsqrt1)
    rw [hub]
    refine iInf_le_of_le (pluginEstimator S A n hA1 η C hη0 hC1) ?_
    refine iSup_le (fun I => iSup_le (fun hI => expectedExcessRisk_plugin_le hA1 I hη0 hC1 hI))

theorem minimax_upper_bound
    (S A n : ℕ) (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (hC : 4 ≤ C) :
    minimaxRisk n S A (by omega) η C (by linarith) ≤ upperBoundExpr n S A η C := by
  have hle := minimax_upper_bound_enn S A n hS hA hn η C hη hC
  have hub_nn : 0 ≤ upperBoundExpr n S A η C := by
    unfold upperBoundExpr
    refine le_min zero_le_one (le_min (Real.sqrt_nonneg _) (by positivity))
  unfold minimaxRisk
  have htop : ENNReal.ofReal (upperBoundExpr n S A η C) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (minimaxRiskENN n S A (by omega) η C (by linarith)).toReal
      ≤ (ENNReal.ofReal (upperBoundExpr n S A η C)).toReal := ENNReal.toReal_mono htop hle
    _ = upperBoundExpr n S A η C := ENNReal.toReal_ofReal hub_nn

-- Section 5A: Lower-bound hard family, exact coverage C* = C, dual monotonicity, convexity,
-- and universal Bregman value gap v(1) - v(0).

def pairCountOf (A : ℕ) : ℕ := (A - 1) / 2

def dummyCountOf (A : ℕ) : ℕ := A - 2 * pairCountOf A

def Lm (A : ℕ) : ℝ := Real.log (8 * (pairCountOf A : ℝ))

def muBar (n S A : ℕ) (C : ℝ) : ℝ :=
  2 * (n : ℝ) / (C * (S : ℝ) * (pairCountOf A : ℝ))

def KBar (n S A : ℕ) (C : ℝ) : ℝ :=
  3 * muBar n S A C + 3 * Lm A

def deltaHard (n S A : ℕ) (C : ℝ) : ℝ :=
  1 / (12 * Real.sqrt (KBar n S A C * Lm A))

def alphaHard (η C Δ : ℝ) : ℝ := C / 2 + 1 / (2 * (2 * η * Δ + C⁻¹))

def betaHard (η C Δ : ℝ) : ℝ := 1 / (η * (1 / 2 + Δ) + C⁻¹)

def pHard (η C Δ : ℝ) : ℝ := (1 - betaHard η C Δ) / (alphaHard η C Δ - betaHard η C Δ)

def signVal (b : Bool) : ℝ := if b then 1 else -1

lemma signVal_abs (b : Bool) : |signVal b| = 1 := by cases b <;> simp [signVal]

lemma signVal_le_one (b : Bool) : signVal b ≤ 1 := by cases b <;> norm_num [signVal]

lemma neg_one_le_signVal (b : Bool) : -1 ≤ signVal b := by cases b <;> norm_num [signVal]

lemma pairCountOf_pos {A : ℕ} (hA : 3 ≤ A) : 1 ≤ pairCountOf A := by
  unfold pairCountOf; omega

lemma two_mul_pairCountOf_lt {A : ℕ} (hA : 3 ≤ A) : 2 * pairCountOf A < A := by
  unfold pairCountOf; omega

lemma dummyCountOf_pos {A : ℕ} (hA : 3 ≤ A) : 1 ≤ dummyCountOf A := by
  unfold dummyCountOf pairCountOf; omega

lemma A_le_four_mul_pairCountOf {A : ℕ} (hA : 3 ≤ A) : A ≤ 4 * pairCountOf A := by
  unfold pairCountOf; omega

lemma Lm_gt_two {A : ℕ} (hA : 3 ≤ A) : 2 < Lm A := by
  unfold Lm
  have hm : (1 : ℝ) ≤ (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  have hle : Real.log 8 ≤ Real.log (8 * (pairCountOf A : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith [log_eight_gt_two]

lemma Lm_lt_log_all {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    {η C : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) :
    Lm A < Real.log (Real.exp 1 * (n : ℝ) * (S : ℝ) * (A : ℝ) * η * C) := by
  unfold Lm
  have hm_pos : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  have h8m : 8 * (pairCountOf A : ℝ) ≤ 4 * (A : ℝ) := by
    have hnat : 2 * pairCountOf A ≤ A := by unfold pairCountOf; omega
    have hreal : (2 * pairCountOf A : ℝ) ≤ (A : ℝ) := by exact_mod_cast hnat
    linarith
  have hSr : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hAr : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hprod : 4 * (A : ℝ) < Real.exp 1 * (n : ℝ) * (S : ℝ) * (A : ℝ) * η * C := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * (S : ℝ) := by nlinarith
    have h2 : (16 : ℝ) ≤ η * C := by nlinarith
    have h12 : (16 : ℝ) ≤ ((n : ℝ) * (S : ℝ)) * (η * C) := by nlinarith
    have h3 : (32 : ℝ) < Real.exp 1 * (((n : ℝ) * (S : ℝ)) * (η * C)) := by nlinarith
    have h4 : Real.exp 1 * (n : ℝ) * (S : ℝ) * (A : ℝ) * η * C =
        (Real.exp 1 * (((n : ℝ) * (S : ℝ)) * (η * C))) * (A : ℝ) := by ring
    rw [h4]
    nlinarith
  exact Real.log_lt_log (by positivity) (lt_of_le_of_lt h8m hprod)

lemma deltaHard_bounds {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    {C : ℝ} (hC : 4 ≤ C) :
    0 < deltaHard n S A C ∧ deltaHard n S A C < 1 / 4 := by
  have hLm : 2 < Lm A := Lm_gt_two hA
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hm : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmu_nn : 0 ≤ muBar n S A C := by unfold muBar; positivity
  have hKL : 12 < KBar n S A C * Lm A := by
    unfold KBar
    nlinarith
  have hsqrt_gt : 3 < Real.sqrt (KBar n S A C * Lm A) := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  unfold deltaHard
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

lemma alphaHard_bounds {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ : 0 < Δ) :
    C / 2 < alphaHard η C Δ ∧ alphaHard η C Δ < C := by
  unfold alphaHard
  have hC0 : 0 < C := by linarith
  have hden : C⁻¹ < 2 * η * Δ + C⁻¹ := by linarith [mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) (by linarith : 0 < η)) hΔ]
  have hpos : 0 < 2 * (2 * η * Δ + C⁻¹) := by positivity
  constructor
  · linarith [div_pos zero_lt_one hpos]
  · have hlt : 1 / (2 * (2 * η * Δ + C⁻¹)) < C / 2 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      have h1 : 1 < C * (2 * η * Δ + C⁻¹) := by
        have hmul := mul_lt_mul_of_pos_left hden hC0
        rwa [mul_inv_cancel₀ hC0.ne'] at hmul
      linarith
    linarith

lemma betaHard_bounds {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ : 0 < Δ) :
    0 < betaHard η C Δ ∧ betaHard η C Δ < 1 / 2 := by
  unfold betaHard
  have hC0 : 0 < C := by linarith
  have hden : 2 < η * (1 / 2 + Δ) + C⁻¹ := by
    have h1 : 0 < C⁻¹ := inv_pos.mpr hC0
    nlinarith
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

lemma pHard_bounds {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ : 0 < Δ) :
    1 / (2 * C) < pHard η C Δ ∧ pHard η C Δ < 2 / C := by
  have hα := alphaHard_bounds hη hC hΔ
  have hβ := betaHard_bounds hη hC hΔ
  have hdiff : 0 < alphaHard η C Δ - betaHard η C Δ := by linarith
  unfold pHard
  constructor
  · rw [div_lt_div_iff₀ (by linarith) hdiff]
    nlinarith
  · rw [div_lt_div_iff₀ hdiff (by linarith)]
    nlinarith

lemma pHard_mem_Ioo {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ : 0 < Δ) :
    0 < pHard η C Δ ∧ pHard η C Δ < 1 := by
  have hp := pHard_bounds hη hC hΔ
  have hC0 : 0 < C := by linarith
  constructor
  · exact lt_trans (by positivity) hp.1
  · have h2C : 2 / C < 1 := by
      rw [div_lt_one hC0]
      linarith
    exact lt_trans hp.2 h2C

lemma pHard_mix_eq_one {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ : 0 < Δ) :
    pHard η C Δ * alphaHard η C Δ + (1 - pHard η C Δ) * betaHard η C Δ = 1 := by
  have hα := alphaHard_bounds hη hC hΔ
  have hβ := betaHard_bounds hη hC hΔ
  have hne : alphaHard η C Δ - betaHard η C Δ ≠ 0 := by linarith
  unfold pHard
  field_simp [hne]
  ring

lemma card_dummyActions {A : ℕ} (hA : 3 ≤ A) :
    (Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1)).card = dummyCountOf A := by
  have hlt : 2 * pairCountOf A < A := two_mul_pairCountOf_lt hA
  have hbij : (Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1)).card =
      (Finset.univ : Finset (Fin (dummyCountOf A))).card := by
    refine Finset.card_bij
      (fun (a : Fin A) ha => (⟨a.1 - 2 * pairCountOf A, by
        have h1 : 2 * pairCountOf A ≤ a.1 := (Finset.mem_filter.mp ha).2
        unfold dummyCountOf
        omega⟩ : Fin (dummyCountOf A))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : 2 * pairCountOf A ≤ a₁.1 := (Finset.mem_filter.mp ha₁).2
      have h2 : 2 * pairCountOf A ≤ a₂.1 := (Finset.mem_filter.mp ha₂).2
      have hval : a₁.1 - 2 * pairCountOf A = a₂.1 - 2 * pairCountOf A := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro b _
      have hb : b.1 < A - 2 * pairCountOf A := b.isLt
      refine ⟨⟨2 * pairCountOf A + b.1, by omega⟩, ?_, ?_⟩
      · simp
      · apply Fin.ext; dsimp; omega
  rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma finA_sum_split {A : ℕ} (hA : 3 ≤ A) (f : Fin A → ℝ) :
    ∑ a : Fin A, f a =
      (∑ j : Fin (pairCountOf A),
        (f ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ +
         f ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩)) +
      ∑ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1), f a := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin A))
    (fun a : Fin A => a.1 < 2 * pairCountOf A) f).symm
  have hcompl : Finset.univ.filter (fun a : Fin A => ¬ a.1 < 2 * pairCountOf A) =
      Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1) := by
    ext a; simp
  rw [hpart, hcompl]
  congr 1
  have hsplit_act : ∑ a ∈ Finset.univ.filter (fun a : Fin A => a.1 < 2 * pairCountOf A), f a =
      (∑ a ∈ Finset.univ.filter (fun a : Fin A => a.1 < 2 * pairCountOf A ∧ a.1 % 2 = 0), f a) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin A => a.1 < 2 * pairCountOf A ∧ a.1 % 2 ≠ 0), f a) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun a : Fin A => a.1 < 2 * pairCountOf A)) (fun a : Fin A => a.1 % 2 = 0) f]
    congr 1 <;> (apply Finset.sum_congr _ (fun _ _ => rfl); ext a; simp)
  rw [hsplit_act, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Finset.sum_bij (fun (j : Fin (pairCountOf A)) _ =>
      (⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ : Fin A)) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ heq
      have : 2 * j₁.1 = 2 * j₂.1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro a ha
      have h1 : a.1 < 2 * pairCountOf A ∧ a.1 % 2 = 0 := (Finset.mem_filter.mp ha).2
      refine ⟨⟨a.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro _ _; rfl
  · symm
    refine Finset.sum_bij (fun (j : Fin (pairCountOf A)) _ =>
      (⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ : Fin A)) ?_ ?_ ?_ ?_
    · intro j _; simp; omega
    · intro j₁ _ j₂ _ heq
      have : 2 * j₁.1 + 1 = 2 * j₂.1 + 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro a ha
      have h1 : a.1 < 2 * pairCountOf A ∧ a.1 % 2 ≠ 0 := (Finset.mem_filter.mp ha).2
      refine ⟨⟨a.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro _ _; rfl

def rhoHard (S : ℕ) (hS : 1 ≤ S) : PosProb (Fin S) :=
  ⟨fun _ => ((S : ℝ))⁻¹,
   fun _ => inv_pos.mpr (by exact_mod_cast (show 0 < S by omega)),
   by
     simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
     have hSr : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
     exact mul_inv_cancel₀ hSr⟩

def bHardContext {A : ℕ} (hA : 3 ≤ A) {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ : 0 < Δ) :
    PosProb (Fin A) :=
  ⟨fun a =>
    if a.1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
    else (1 - pHard η C Δ) / (dummyCountOf A : ℝ),
   fun a => by
    have hp := pHard_mem_Ioo hη hC hΔ
    have hm : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
    have hd : (0 : ℝ) < (dummyCountOf A : ℝ) := by exact_mod_cast dummyCountOf_pos hA
    dsimp only
    split_ifs
    · exact div_pos hp.1 (by positivity)
    · exact div_pos (by linarith) hd,
   by
    rw [finA_sum_split hA]
    have hm_ne : (pairCountOf A : ℝ) ≠ 0 := by exact_mod_cast (show pairCountOf A ≠ 0 by have := pairCountOf_pos hA; omega)
    have hd_ne : (dummyCountOf A : ℝ) ≠ 0 := by exact_mod_cast (show dummyCountOf A ≠ 0 by have := dummyCountOf_pos hA; omega)
    have hact : ∑ j : Fin (pairCountOf A),
        ((if 2 * j.1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
            else (1 - pHard η C Δ) / (dummyCountOf A : ℝ)) +
         (if 2 * j.1 + 1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
            else (1 - pHard η C Δ) / (dummyCountOf A : ℝ))) = pHard η C Δ := by
      have hterm : ∀ j : Fin (pairCountOf A),
          (if 2 * j.1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
              else (1 - pHard η C Δ) / (dummyCountOf A : ℝ)) +
          (if 2 * j.1 + 1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
              else (1 - pHard η C Δ) / (dummyCountOf A : ℝ)) =
            pHard η C Δ / (pairCountOf A : ℝ) := by
        intro j
        rw [if_pos (by omega), if_pos (by omega)]
        ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hm_ne
    have hdum : ∑ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1),
        (if a.1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
          else (1 - pHard η C Δ) / (dummyCountOf A : ℝ)) = 1 - pHard η C Δ := by
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1),
          (if a.1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
            else (1 - pHard η C Δ) / (dummyCountOf A : ℝ)) =
            (1 - pHard η C Δ) / (dummyCountOf A : ℝ) := by
        intro a ha
        have hge : 2 * pairCountOf A ≤ a.1 := (Finset.mem_filter.mp ha).2
        rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_dummyActions hA, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hd_ne
    dsimp only
    rw [hact, hdum]
    ring⟩

def bHard (S A : ℕ) (hA : 3 ≤ A) {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ : 0 < Δ) :
    PosPolicy S A :=
  fun _ => bHardContext hA hη hC hΔ

def pairReward (A : ℕ) (Δ : ℝ) (u : Fin (pairCountOf A) → ℝ) (a : Fin A) : ℝ :=
  if h : a.1 < 2 * pairCountOf A then
    if a.1 % 2 = 0 then 1 / 2 + Δ * u ⟨a.1 / 2, by omega⟩
    else 1 / 2 - Δ * u ⟨a.1 / 2, by omega⟩
  else 0

lemma pairReward_even {A : ℕ} (hA : 3 ≤ A) (Δ : ℝ) (u : Fin (pairCountOf A) → ℝ)
    (j : Fin (pairCountOf A)) :
    pairReward A Δ u ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ = 1 / 2 + Δ * u j := by
  unfold pairReward
  dsimp only
  rw [dif_pos (by omega), if_pos (by omega)]
  have hj : (⟨(2 * j.1) / 2, by omega⟩ : Fin (pairCountOf A)) = j := Fin.ext (by dsimp; omega)
  rw [hj]

lemma pairReward_odd {A : ℕ} (hA : 3 ≤ A) (Δ : ℝ) (u : Fin (pairCountOf A) → ℝ)
    (j : Fin (pairCountOf A)) :
    pairReward A Δ u ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ = 1 / 2 - Δ * u j := by
  unfold pairReward
  dsimp only
  rw [dif_pos (by omega), if_neg (by omega)]
  have hj : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (pairCountOf A)) = j := Fin.ext (by dsimp; omega)
  rw [hj]

lemma pairReward_dummy {A : ℕ} (Δ : ℝ) (u : Fin (pairCountOf A) → ℝ)
    (a : Fin A) (ha : 2 * pairCountOf A ≤ a.1) :
    pairReward A Δ u a = 0 := by
  unfold pairReward
  rw [dif_neg (by omega)]

lemma pairReward_mem_Icc {A : ℕ} {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    {u : Fin (pairCountOf A) → ℝ} (hu : ∀ j, |u j| ≤ 1) (a : Fin A) :
    0 ≤ pairReward A Δ u a ∧ pairReward A Δ u a ≤ 1 := by
  unfold pairReward
  split_ifs with h1 h2
  · have h := abs_le.mp (hu ⟨a.1 / 2, by omega⟩)
    constructor <;> nlinarith
  · have h := abs_le.mp (hu ⟨a.1 / 2, by omega⟩)
    constructor <;> nlinarith
  · norm_num

def bernoulliLaw (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : RewardLaw where
  law := ENNReal.ofReal q • Measure.dirac (1 : ℝ) + ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ)
  prob := by
    constructor
    simp only [Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hq0 (by linarith)]
    norm_num
  support := by
    simp only [Measure.coe_add, Pi.add_apply, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp

lemma bernoulliLaw_mean {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliLaw q hq0 hq1).mean = q := by
  unfold RewardLaw.mean bernoulliLaw
  dsimp only
  have hint1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal q • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have hint0 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint1 hint0, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (by linarith)]
  simp

def hardInstance (S A : ℕ) (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : Fin S → Fin (pairCountOf A) → Bool) : Instance S A where
  ρ := rhoHard S hS
  b := bHard S A hA hη hC hΔ0
  rewardLaw := fun s a =>
    let hb := pairReward_mem_Icc hΔ0 hΔ1 (u := fun j => signVal (σ s j))
      (fun j => by rw [signVal_abs]) a
    bernoulliLaw (pairReward A Δ (fun j => signVal (σ s j)) a) hb.1 hb.2

lemma hardInstance_mean {S A : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : Fin S → Fin (pairCountOf A) → Bool) (s : Fin S) (a : Fin A) :
    (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s a =
      pairReward A Δ (fun j => signVal (σ s j)) a := by
  unfold Instance.mean hardInstance
  dsimp only
  exact bernoulliLaw_mean _ _

lemma hard_optLambda_eq {A : ℕ} (hA : 3 ≤ A) {η C Δ : ℝ}
    (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (τ : Fin (pairCountOf A) → Bool) :
    optLambda (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0)
      (pairReward A Δ (fun j => signVal (τ j))) (by linarith : 0 < η) =
      1 / 2 + Δ + (η * C)⁻¹ := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  have hC0 : 0 < C := by linarith
  set lamStar := 1 / 2 + Δ + (η * C)⁻¹
  symm
  apply optLambda_unique hA1 (bHardContext hA hη hC hΔ0)
    (pairReward A Δ (fun j => signVal (τ j))) hη0
  · intro a
    unfold pairReward
    have hinv : 0 < (η * C)⁻¹ := inv_pos.mpr (mul_pos hη0 hC0)
    simp only [lamStar]
    split_ifs with h1 h2
    · have hle := signVal_le_one (τ ⟨a.1 / 2, by omega⟩)
      nlinarith
    · have hge := neg_one_le_signVal (τ ⟨a.1 / 2, by omega⟩)
      nlinarith
    · linarith
  · unfold waterSum
    rw [finA_sum_split hA]
    have hm_ne : (pairCountOf A : ℝ) ≠ 0 := by exact_mod_cast (show pairCountOf A ≠ 0 by have := pairCountOf_pos hA; omega)
    have hd_ne : (dummyCountOf A : ℝ) ≠ 0 := by exact_mod_cast (show dummyCountOf A ≠ 0 by have := dummyCountOf_pos hA; omega)
    have hact : ∑ j : Fin (pairCountOf A),
        ((bHardContext hA hη hC hΔ0).1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ /
          (η * (lamStar - pairReward A Δ (fun j => signVal (τ j))
            ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩)) +
         (bHardContext hA hη hC hΔ0).1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ /
          (η * (lamStar - pairReward A Δ (fun j => signVal (τ j))
            ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩))) =
        pHard η C Δ * alphaHard η C Δ := by
      have hterm : ∀ j : Fin (pairCountOf A),
          (bHardContext hA hη hC hΔ0).1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ /
            (η * (lamStar - pairReward A Δ (fun j => signVal (τ j))
              ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩)) +
          (bHardContext hA hη hC hΔ0).1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ /
            (η * (lamStar - pairReward A Δ (fun j => signVal (τ j))
              ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩)) =
            pHard η C Δ * alphaHard η C Δ / (pairCountOf A : ℝ) := by
        intro j
        rw [pairReward_even hA, pairReward_odd hA]
        change (if 2 * j.1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
            else (1 - pHard η C Δ) / (dummyCountOf A : ℝ)) /
              (η * (lamStar - (1 / 2 + Δ * signVal (τ j)))) +
          (if 2 * j.1 + 1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
            else (1 - pHard η C Δ) / (dummyCountOf A : ℝ)) /
              (η * (lamStar - (1 / 2 - Δ * signVal (τ j)))) = _
        rw [if_pos (by omega), if_pos (by omega)]
        have hden2 : 2 * η * Δ + C⁻¹ ≠ 0 := by positivity
        unfold alphaHard
        cases hτ : τ j
        · simp only [signVal, Bool.false_eq_true, ite_false, lamStar]
          have h1 : η * (1 / 2 + Δ + (η * C)⁻¹ - (1 / 2 + Δ * (-1))) = 2 * η * Δ + C⁻¹ := by
            field_simp [hη0.ne', hC0.ne']; ring
          have h2 : η * (1 / 2 + Δ + (η * C)⁻¹ - (1 / 2 - Δ * (-1))) = C⁻¹ := by
            field_simp [hη0.ne', hC0.ne']; ring
          rw [h1, h2]
          field_simp [hC0.ne', hm_ne, hden2]
          ring
        · simp only [signVal, ite_true, lamStar]
          have h1 : η * (1 / 2 + Δ + (η * C)⁻¹ - (1 / 2 + Δ * 1)) = C⁻¹ := by
            field_simp [hη0.ne', hC0.ne']; ring
          have h2 : η * (1 / 2 + Δ + (η * C)⁻¹ - (1 / 2 - Δ * 1)) = 2 * η * Δ + C⁻¹ := by
            field_simp [hη0.ne', hC0.ne']; ring
          rw [h1, h2]
          field_simp [hC0.ne', hm_ne, hden2]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hm_ne
    have hdum : ∑ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1),
        (bHardContext hA hη hC hΔ0).1 a / (η * (lamStar - pairReward A Δ (fun j => signVal (τ j)) a)) =
        (1 - pHard η C Δ) * betaHard η C Δ := by
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1),
          (bHardContext hA hη hC hΔ0).1 a / (η * (lamStar - pairReward A Δ (fun j => signVal (τ j)) a)) =
            (1 - pHard η C Δ) * betaHard η C Δ / (dummyCountOf A : ℝ) := by
        intro a ha
        have hge : 2 * pairCountOf A ≤ a.1 := (Finset.mem_filter.mp ha).2
        rw [pairReward_dummy Δ _ a hge]
        change (if a.1 < 2 * pairCountOf A then pHard η C Δ / (2 * (pairCountOf A : ℝ))
            else (1 - pHard η C Δ) / (dummyCountOf A : ℝ)) / (η * (lamStar - 0)) = _
        rw [if_neg (by omega)]
        unfold betaHard
        have hden : η * (1 / 2 + Δ) + C⁻¹ ≠ 0 := by positivity
        have hmul : η * (lamStar - 0) = η * (1 / 2 + Δ) + C⁻¹ := by
          simp only [lamStar]
          field_simp [hη0.ne', hC0.ne']
          ring
        rw [hmul]
        field_simp [hd_ne, hden]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_dummyActions hA, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hd_ne
    rw [hact, hdum]
    exact pHard_mix_eq_one hη hC hΔ0

lemma hardInstance_inClass {S A : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : Fin S → Fin (pairCountOf A) → Bool) :
    InClass (by omega : 1 ≤ A) η C (by linarith : 0 < η)
      (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  have hC0 : 0 < C := by linarith
  intro s a
  have hmean : (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s =
      pairReward A Δ (fun j => signVal (σ s j)) := by
    funext a'; exact hardInstance_mean hS hA hη hC hΔ0 hΔ1 σ s a'
  change ((bHardContext hA hη hC hΔ0).1 a) /
      (η * (optLambda hA1 (bHardContext hA hη hC hΔ0)
        ((hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s) hη0 -
        (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s a)) ≤
    C * (bHardContext hA hη hC hΔ0).1 a
  rw [hmean, hard_optLambda_eq hA hη hC hΔ0 (σ s)]
  have hba : 0 < (bHardContext hA hη hC hΔ0).1 a := (bHardContext hA hη hC hΔ0).2.1 a
  have hden_ge : C⁻¹ ≤ η * (1 / 2 + Δ + (η * C)⁻¹ - pairReward A Δ (fun j => signVal (σ s j)) a) := by
    have hrmax : pairReward A Δ (fun j => signVal (σ s j)) a ≤ 1 / 2 + Δ := by
      unfold pairReward
      split_ifs with h1 h2
      · have hle := signVal_le_one (σ s ⟨a.1 / 2, by omega⟩); nlinarith
      · have hge := neg_one_le_signVal (σ s ⟨a.1 / 2, by omega⟩); nlinarith
      · linarith
    have hsub : (η * C)⁻¹ ≤ 1 / 2 + Δ + (η * C)⁻¹ - pairReward A Δ (fun j => signVal (σ s j)) a := by
      linarith
    calc C⁻¹ = η * (η * C)⁻¹ := by field_simp [hη0.ne', hC0.ne']
      _ ≤ η * (1 / 2 + Δ + (η * C)⁻¹ - pairReward A Δ (fun j => signVal (σ s j)) a) :=
        mul_le_mul_of_nonneg_left hsub hη0.le
  calc (bHardContext hA hη hC hΔ0).1 a /
        (η * (1 / 2 + Δ + (η * C)⁻¹ - pairReward A Δ (fun j => signVal (σ s j)) a))
      ≤ (bHardContext hA hη hC hΔ0).1 a / C⁻¹ :=
        div_le_div_of_nonneg_left hba.le (inv_pos.mpr hC0) hden_ge
    _ = C * (bHardContext hA hη hC hΔ0).1 a := by rw [div_inv_eq_mul, mul_comm]

lemma dualF_pairReward_symm {A : ℕ} (hA : 3 ≤ A) {η C Δ : ℝ}
    (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (u w : Fin (pairCountOf A) → ℝ) (lam : ℝ)
    (hu_lt : ∀ j, Δ * |u j| < lam - 1 / 2)
    (hw_lt : ∀ j, Δ * |w j| < lam - 1 / 2)
    (habs : ∀ j, |u j| ≤ |w j|) :
    dualF (bHardContext hA hη hC hΔ0) (pairReward A Δ u) η lam ≤
      dualF (bHardContext hA hη hC hΔ0) (pairReward A Δ w) η lam := by
  have hη0 : 0 < η := by linarith
  have hp := pHard_mem_Ioo hη hC hΔ0
  have hm : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  unfold dualF
  suffices hsum : ∑ a : Fin A, (bHardContext hA hη hC hΔ0).1 a * Real.log (η * (lam - pairReward A Δ w a)) ≤
      ∑ a : Fin A, (bHardContext hA hη hC hΔ0).1 a * Real.log (η * (lam - pairReward A Δ u a)) by
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hη0).le
    linarith
  rw [finA_sum_split hA, finA_sum_split hA]
  have hdum_eq : ∑ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1),
        (bHardContext hA hη hC hΔ0).1 a * Real.log (η * (lam - pairReward A Δ w a)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1),
        (bHardContext hA hη hC hΔ0).1 a * Real.log (η * (lam - pairReward A Δ u a)) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hge : 2 * pairCountOf A ≤ a.1 := (Finset.mem_filter.mp ha).2
    rw [pairReward_dummy Δ w a hge, pairReward_dummy Δ u a hge]
  rw [hdum_eq]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  rw [pairReward_even hA, pairReward_odd hA, pairReward_even hA, pairReward_odd hA]
  have hb1 : (bHardContext hA hη hC hΔ0).1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ =
      pHard η C Δ / (2 * (pairCountOf A : ℝ)) := by
    change (if 2 * j.1 < 2 * pairCountOf A then _ else _) = _
    rw [if_pos (by omega)]
  have hb2 : (bHardContext hA hη hC hΔ0).1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ =
      pHard η C Δ / (2 * (pairCountOf A : ℝ)) := by
    change (if 2 * j.1 + 1 < 2 * pairCountOf A then _ else _) = _
    rw [if_pos (by omega)]
  rw [hb1, hb2, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hp.1.le (by positivity))
  have hu1 : 0 < η * (lam - (1 / 2 + Δ * u j)) :=
    mul_pos hη0 (by nlinarith [le_abs_self (u j), hu_lt j])
  have hu2 : 0 < η * (lam - (1 / 2 - Δ * u j)) :=
    mul_pos hη0 (by nlinarith [neg_abs_le (u j), hu_lt j])
  have hw1 : 0 < η * (lam - (1 / 2 + Δ * w j)) :=
    mul_pos hη0 (by nlinarith [le_abs_self (w j), hw_lt j])
  have hw2 : 0 < η * (lam - (1 / 2 - Δ * w j)) :=
    mul_pos hη0 (by nlinarith [neg_abs_le (w j), hw_lt j])
  rw [← Real.log_mul hw1.ne' hw2.ne', ← Real.log_mul hu1.ne' hu2.ne']
  apply Real.log_le_log (mul_pos hw1 hw2)
  have hsq : u j ^ 2 ≤ w j ^ 2 := by
    rw [← sq_abs (u j), ← sq_abs (w j)]
    exact sq_le_sq' (by linarith [abs_nonneg (u j), habs j]) (habs j)
  have heq_w : η * (lam - (1 / 2 + Δ * w j)) * (η * (lam - (1 / 2 - Δ * w j))) =
      η ^ 2 * ((lam - 1 / 2) ^ 2 - Δ ^ 2 * w j ^ 2) := by ring
  have heq_u : η * (lam - (1 / 2 + Δ * u j)) * (η * (lam - (1 / 2 - Δ * u j))) =
      η ^ 2 * ((lam - 1 / 2) ^ 2 - Δ ^ 2 * u j ^ 2) := by ring
  rw [heq_w, heq_u]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg η)
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg Δ)

lemma valV_pairReward_mono {A : ℕ} (hA : 3 ≤ A) {η C Δ : ℝ}
    (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (u w : Fin (pairCountOf A) → ℝ) (habs : ∀ j, |u j| ≤ |w j|) :
    valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ u) (by linarith : 0 < η) ≤
      valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ w) (by linarith : 0 < η) := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  set b := bHardContext hA hη hC hΔ0
  set lam_w := optLambda hA1 b (pairReward A Δ w) hη0
  have hlam_gt : ∀ a : Fin A, pairReward A Δ w a < lam_w := optLambda_gt hA1 b (pairReward A Δ w) hη0
  have hw_lt : ∀ j : Fin (pairCountOf A), Δ * |w j| < lam_w - 1 / 2 := by
    intro j
    have he := hlam_gt ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩
    have ho := hlam_gt ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩
    rw [pairReward_even hA] at he
    rw [pairReward_odd hA] at ho
    rcases le_or_gt 0 (w j) with hw0 | hw0
    · rw [abs_of_nonneg hw0]; linarith
    · rw [abs_of_neg hw0]; linarith
  have hu_lt : ∀ j : Fin (pairCountOf A), Δ * |u j| < lam_w - 1 / 2 := fun j =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (habs j) hΔ0.le) (hw_lt j)
  have hlam0 : 0 < lam_w := by
    have hd := hlam_gt ⟨2 * pairCountOf A, two_mul_pairCountOf_lt hA⟩
    rw [pairReward_dummy Δ w _ (le_refl _)] at hd
    exact hd
  have hlam_u : ∀ a : Fin A, pairReward A Δ u a < lam_w := by
    intro a
    unfold pairReward
    split_ifs with h1 h2
    · have h := hu_lt ⟨a.1 / 2, by omega⟩
      nlinarith [le_abs_self (u ⟨a.1 / 2, by omega⟩)]
    · have h := hu_lt ⟨a.1 / 2, by omega⟩
      nlinarith [neg_abs_le (u ⟨a.1 / 2, by omega⟩)]
    · exact hlam0
  calc valV hA1 b (pairReward A Δ u) hη0
      ≤ dualF b (pairReward A Δ u) η lam_w := valV_le_dualF hA1 b (pairReward A Δ u) hη0 hlam_u
    _ ≤ dualF b (pairReward A Δ w) η lam_w :=
        dualF_pairReward_symm hA hη hC hΔ0 u w lam_w hu_lt hw_lt habs
    _ = valV hA1 b (pairReward A Δ w) hη0 := (valV_eq_dualF_opt hA1 b (pairReward A Δ w) hη0).symm

lemma valV_pairReward_sign_eq {A : ℕ} (hA : 3 ≤ A) {η C Δ : ℝ}
    (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (τ : Fin (pairCountOf A) → Bool) :
    valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0)
        (pairReward A Δ (fun j => signVal (τ j))) (by linarith : 0 < η) =
      valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0)
        (pairReward A Δ (fun _ => 1)) (by linarith : 0 < η) := by
  have habs1 : ∀ j, |signVal (τ j)| ≤ |(1 : ℝ)| := fun j => by cases τ j <;> simp [signVal]
  have habs2 : ∀ j, |(1 : ℝ)| ≤ |signVal (τ j)| := fun j => by cases τ j <;> simp [signVal]
  exact le_antisymm
    (valV_pairReward_mono hA hη hC hΔ0 _ _ habs1)
    (valV_pairReward_mono hA hη hC hΔ0 _ _ habs2)

lemma hardInstance_optObjReal {S A : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : Fin S → Fin (pairCountOf A) → Bool) :
    optObjReal (by omega : 1 ≤ A) (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) (by linarith : 0 < η) =
      valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0)
        (pairReward A Δ (fun _ => 1)) (by linarith : 0 < η) := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  unfold optObjReal objJReal
  have hterm : ∀ s : Fin S,
      (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).ρ.1 s *
        objJContextReal ((hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).b s)
          ((hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s) η
          ((optPolicy hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).b
            (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean hη0).toPolicy s) =
      (rhoHard S hS).1 s *
        valV hA1 (bHardContext hA hη hC hΔ0) (pairReward A Δ (fun _ => 1)) hη0 := by
    intro s
    have hmean : (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s =
        pairReward A Δ (fun j => signVal (σ s j)) := by
      funext a; exact hardInstance_mean hS hA hη hC hΔ0 hΔ1 σ s a
    change (rhoHard S hS).1 s *
      valV hA1 (bHardContext hA hη hC hΔ0) ((hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s) hη0 = _
    rw [hmean, valV_pairReward_sign_eq hA hη hC hΔ0 (σ s)]
  rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.sum_mul, (rhoHard S hS).2.2, one_mul]

lemma valV_pairReward_half_gap {A : ℕ} (hA : 3 ≤ A) {η C Δ : ℝ}
    (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) :
    (valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ (fun _ => 1)) (by linarith : 0 < η) -
     valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ (fun _ => 0)) (by linarith : 0 < η)) / 2 ≤
    valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ (fun _ => 1)) (by linarith : 0 < η) -
    valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ (fun _ => 1 / 2)) (by linarith : 0 < η) := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  set b := bHardContext hA hη hC hΔ0
  set πh := optPolicyContext hA1 b (pairReward A Δ (fun _ => 1 / 2)) hη0
  have hr_mid : ∀ a : Fin A,
      pairReward A Δ (fun _ => 1 / 2) a =
        (pairReward A Δ (fun _ => 0) a + pairReward A Δ (fun _ => 1) a) / 2 := by
    intro a
    unfold pairReward
    split_ifs <;> ring
  have haff : valV hA1 b (pairReward A Δ (fun _ => 1 / 2)) hη0 =
      (objJContextReal b (pairReward A Δ (fun _ => 0)) η πh.toProb +
       objJContextReal b (pairReward A Δ (fun _ => 1)) η πh.toProb) / 2 := by
    unfold valV objJContextReal
    have hsum : ∑ a : Fin A, πh.toProb.1 a * pairReward A Δ (fun _ => 1 / 2) a =
        (∑ a : Fin A, πh.toProb.1 a * pairReward A Δ (fun _ => 0) a +
         ∑ a : Fin A, πh.toProb.1 a * pairReward A Δ (fun _ => 1) a) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [hr_mid a]
      ring
    rw [hsum]
    ring
  have h0 := objJContextReal_le_valV hA1 b (pairReward A Δ (fun _ => 0)) hη0 πh.toProb πh.2.1
  have h1 := objJContextReal_le_valV hA1 b (pairReward A Δ (fun _ => 1)) hη0 πh.toProb πh.2.1
  linarith

-- Step 4: Universal lower bound on v(1) - v(0).

lemma v_gap_scalar_algebra {η C Δ p M_act : ℝ}
    (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (hp_lo : 1 / (2 * C) < p) (hp_hi : p < 2 / C) (hM : 1 / 2 < M_act) :
    (1 / 320 : ℝ) * min Δ (η * C * Δ ^ 2) ≤
      (p / (2 * η)) * (phi (M_act / (2 * (p * C / 2))) +
        phi (M_act / (2 * (p / (2 * (2 * η * Δ + C⁻¹)))))) := by
  have hη0 : 0 < η := by linarith
  have hC0 : 0 < C := by linarith
  have hp0 : 0 < p := lt_trans (by positivity) hp_lo
  have hM0 : 0 < M_act := by linarith
  set M_pos := p * C / 2
  set M_neg := p / (2 * (2 * η * Δ + C⁻¹))
  have hMpos_pos : 0 < M_pos := by positivity
  have hMneg_pos : 0 < M_neg := by positivity
  by_cases hcase : 2 * η * C * Δ ≤ 15
  · have hharm := phi_harmonic_min (x := M_act / 2) (q₁ := M_pos) (q₂ := M_neg)
      (by positivity) hMpos_pos hMneg_pos
    have harg1 : M_act / 2 / M_pos = M_act / (2 * M_pos) := by ring
    have harg2 : M_act / 2 / M_neg = M_act / (2 * M_neg) := by ring
    rw [harg1, harg2] at hharm
    set x := 2 * η * C * Δ
    have hx_nn : 0 ≤ x := by positivity
    set w := η ^ 2 * C ^ 2 * Δ ^ 2 / (1 + x)
    have hw_nn : 0 ≤ w := by positivity
    have hratio_eq : (M_pos + M_neg) ^ 2 / (4 * M_pos * M_neg) = 1 + w := by
      simp only [M_pos, M_neg, w, x]
      have hd2 : 2 * η * Δ + C⁻¹ ≠ 0 := by positivity
      have hd1 : 1 + 2 * η * C * Δ ≠ 0 := by positivity
      field_simp [hp0.ne', hC0.ne', hd2, hd1]
      ring
    rw [hratio_eq] at hharm
    have hw_le4 : w ≤ 4 := by
      simp only [w]
      rw [div_le_iff₀ (by positivity)]
      have hxsq : x ^ 2 = 4 * (η ^ 2 * C ^ 2 * Δ ^ 2) := by simp only [x]; ring
      nlinarith
    have hlog := log_one_add_ge hw_nn
    have hw_div5 : w / 5 ≤ w / (1 + w) :=
      div_le_div_of_nonneg_left hw_nn (by positivity) (by linarith)
    have hw_lb : η ^ 2 * C ^ 2 * Δ ^ 2 / 80 ≤ w / 5 := by
      simp only [w]
      rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsq : 0 ≤ η ^ 2 * C ^ 2 * Δ ^ 2 := by positivity
      have h16 : 1 + x ≤ 16 := by linarith
      nlinarith
    have hp_lo' : 1 / (4 * η * C) ≤ p / (2 * η) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := hp_lo
      rw [div_lt_iff₀ (by positivity)] at h1
      nlinarith
    have hbound : (1 / 320 : ℝ) * (η * C * Δ ^ 2) ≤
        p / (2 * η) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) := by
      calc (1 / 320 : ℝ) * (η * C * Δ ^ 2)
          = 1 / (4 * η * C) * (η ^ 2 * C ^ 2 * Δ ^ 2 / 80) := by
            field_simp [hη0.ne', hC0.ne']; ring
        _ ≤ p / (2 * η) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) :=
            mul_le_mul hp_lo' (by linarith) (by positivity) (by positivity)
    have hmin : min Δ (η * C * Δ ^ 2) ≤ η * C * Δ ^ 2 := min_le_right _ _
    linarith [mul_le_mul_of_nonneg_left hmin (show (0 : ℝ) ≤ 1 / 320 by norm_num)]
  · push_neg at hcase
    set x_neg := M_act / (2 * M_neg)
    have hx_eq : x_neg = M_act * (2 * η * Δ + C⁻¹) / p := by
      simp only [x_neg, M_neg]
      have hd2 : 2 * η * Δ + C⁻¹ ≠ 0 := by positivity
      field_simp [hp0.ne', hd2]
    have hx_ge4 : 4 ≤ x_neg := by
      rw [hx_eq, le_div_iff₀ hp0]
      have hp_hi' : p * C < 2 := by rwa [lt_div_iff₀ hC0] at hp_hi
      have h1 : 4 * p < 8 / C := by rw [lt_div_iff₀ hC0]; linarith
      have h2 : 8 / C < M_act * (2 * η * Δ + C⁻¹) := by
        have hmul : 8 < C * (M_act * (2 * η * Δ + C⁻¹)) := by
          have heq : C * (M_act * (2 * η * Δ + C⁻¹)) = M_act * (2 * η * C * Δ + 1) := by
            field_simp [hC0.ne']
          rw [heq]
          nlinarith
        rw [div_lt_iff₀ hC0]
        linarith
      linarith
    have hphi_neg := phi_ge_quarter hx_ge4
    have hphi_pos : 0 ≤ phi (M_act / (2 * M_pos)) := phi_nonneg (by positivity)
    have hbound : (1 / 320 : ℝ) * Δ ≤
        p / (2 * η) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) := by
      calc (1 / 320 : ℝ) * Δ
          ≤ M_act * Δ / 4 := by nlinarith
        _ ≤ p / (2 * η) * (x_neg / 4) := by
            rw [hx_eq]
            have heq : p / (2 * η) * (M_act * (2 * η * Δ + C⁻¹) / p / 4) =
                M_act * Δ / 4 + M_act / (8 * η * C) := by
              field_simp [hp0.ne', hη0.ne', hC0.ne']
              ring
            rw [heq]
            linarith [show (0 : ℝ) < M_act / (8 * η * C) by positivity]
        _ ≤ p / (2 * η) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hmin : min Δ (η * C * Δ ^ 2) ≤ Δ := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_left hmin (show (0 : ℝ) ≤ 1 / 320 by norm_num)]

lemma v_gap_lower_bound {A : ℕ} (hA : 3 ≤ A) {η C Δ : ℝ}
    (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) :
    (1 / 320 : ℝ) * min Δ (η * C * Δ ^ 2) ≤
      valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ (fun _ => 1)) (by linarith : 0 < η) -
      valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ (fun _ => 0)) (by linarith : 0 < η) := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  have hC0 : 0 < C := by linarith
  set b := bHardContext hA hη hC hΔ0
  set p := pHard η C Δ
  have hp_b := pHard_bounds hη hC hΔ0
  have hp_ioo := pHard_mem_Ioo hη hC hΔ0
  have hm_pos : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  have hd_pos : (0 : ℝ) < (dummyCountOf A : ℝ) := by exact_mod_cast dummyCountOf_pos hA
  set π0 := optPolicyContext hA1 b (pairReward A Δ (fun _ => 0)) hη0
  set lam0 := optLambda hA1 b (pairReward A Δ (fun _ => 0)) hη0
  have hlam0_gt : 1 / 2 < lam0 := by
    have h := optLambda_gt hA1 b (pairReward A Δ (fun _ => 0)) hη0 ⟨0, by omega⟩
    have h0 : pairReward A Δ (fun _ => 0) ⟨0, by omega⟩ = 1 / 2 := by
      unfold pairReward
      dsimp only
      have hm1 : 1 ≤ pairCountOf A := pairCountOf_pos hA
      rw [dif_pos (by omega), if_pos (by omega)]
      ring
    linarith
  set M_act := p / (η * (lam0 - 1 / 2))
  have hπ0_act : ∀ a : Fin A, a.1 < 2 * pairCountOf A → π0.1 a = M_act / (2 * (pairCountOf A : ℝ)) := by
    intro a ha
    have hr : pairReward A Δ (fun _ => 0) a = 1 / 2 := by
      unfold pairReward; rw [dif_pos ha]; split_ifs <;> ring
    have hb : b.1 a = p / (2 * (pairCountOf A : ℝ)) := by
      change (if a.1 < 2 * pairCountOf A then _ else _) = _
      rw [if_pos ha]
    change b.1 a / (η * (lam0 - pairReward A Δ (fun _ => 0) a)) = _
    rw [hr, hb]
    simp only [M_act]
    ring
  have hπ0_dum : ∀ a : Fin A, 2 * pairCountOf A ≤ a.1 →
      π0.1 a = (1 - p) / (η * lam0) / (dummyCountOf A : ℝ) := by
    intro a ha
    have hr : pairReward A Δ (fun _ => 0) a = 0 := pairReward_dummy Δ _ a ha
    have hb : b.1 a = (1 - p) / (dummyCountOf A : ℝ) := by
      change (if a.1 < 2 * pairCountOf A then _ else _) = _
      rw [if_neg (by omega)]
    change b.1 a / (η * (lam0 - pairReward A Δ (fun _ => 0) a)) = _
    rw [hr, hb]
    ring
  have hM_add : M_act + (1 - p) / (η * lam0) = 1 := by
    have hsum := π0.2.2
    rw [finA_sum_split hA] at hsum
    have h1 : ∑ j : Fin (pairCountOf A),
        (π0.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ +
         π0.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩) = M_act := by
      have ht : ∀ j : Fin (pairCountOf A),
          π0.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ +
          π0.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ =
          M_act / (pairCountOf A : ℝ) := by
        intro j
        rw [hπ0_act _ (by dsimp; omega), hπ0_act _ (by dsimp; omega)]
        ring
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hm_pos.ne'
    have h2 : ∑ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1), π0.1 a =
        (1 - p) / (η * lam0) := by
      rw [Finset.sum_congr rfl (fun a ha => hπ0_dum a (Finset.mem_filter.mp ha).2),
        Finset.sum_const, card_dummyActions hA, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hd_pos.ne'
    linarith
  have hM_gt_half : 1 / 2 < M_act := by
    have hlt : (1 - p) / (η * lam0) < 1 / 2 := by
      rw [div_lt_div_iff₀ (mul_pos hη0 (by linarith)) (by norm_num)]
      nlinarith [hp_ioo.1]
    linarith
  have hobj_eq : objJContextReal b (pairReward A Δ (fun _ => 1)) η π0.toProb =
      valV hA1 b (pairReward A Δ (fun _ => 0)) hη0 := by
    unfold valV objJContextReal
    congr 1
    simp only [PosProb.coe_toProb]
    rw [finA_sum_split hA, finA_sum_split hA]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [pairReward_even hA, pairReward_odd hA, pairReward_even hA, pairReward_odd hA,
        hπ0_act _ (by dsimp; omega), hπ0_act _ (by dsimp; omega)]
      ring
    · apply Finset.sum_congr rfl
      intro a ha
      have hge := (Finset.mem_filter.mp ha).2
      rw [pairReward_dummy Δ _ a hge, pairReward_dummy Δ _ a hge]
  have hbreg := objJContextReal_sub_eq_bregman hA1 b (pairReward A Δ (fun _ => 1)) hη0 π0.toProb π0.2.1
  rw [hobj_eq] at hbreg
  set π1 := optPolicyContext hA1 b (pairReward A Δ (fun _ => 1)) hη0
  have hlam1 : optLambda hA1 b (pairReward A Δ (fun _ => 1)) hη0 = 1 / 2 + Δ + (η * C)⁻¹ := by
    have h := hard_optLambda_eq hA hη hC hΔ0 (fun _ => true)
    have hr_eq : (fun _ : Fin (pairCountOf A) => signVal true) = fun _ => (1 : ℝ) := rfl
    rwa [hr_eq] at h
  set M_pos := p * C / 2
  set M_neg := p / (2 * (2 * η * Δ + C⁻¹))
  have hp0 : 0 < p := hp_ioo.1
  have hMpos_pos : 0 < M_pos := by positivity
  have hMneg_pos : 0 < M_neg := by positivity
  have hgap_ge : (p / (2 * η)) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) ≤
      valV hA1 b (pairReward A Δ (fun _ => 1)) hη0 - valV hA1 b (pairReward A Δ (fun _ => 0)) hη0 := by
    unfold valV
    change objJContextReal b (pairReward A Δ (fun _ => 1)) η π1.toProb -
      valV hA1 b (pairReward A Δ (fun _ => 0)) hη0 ≥ _
    rw [hbreg, finA_sum_split hA]
    have hdum_nn : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1),
        b.1 a * phi (π0.toProb.1 a / π1.1 a) := by
      apply Finset.sum_nonneg
      intro a _
      exact mul_nonneg (b.2.1 a).le (phi_nonneg (div_pos (π0.2.1 a) (π1.2.1 a)))
    have hact_eq : ∑ j : Fin (pairCountOf A),
        (b.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ *
            phi (π0.toProb.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ /
              π1.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩) +
         b.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ *
            phi (π0.toProb.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ /
              π1.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩)) =
        (p / 2) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) := by
      have ht : ∀ j : Fin (pairCountOf A),
          b.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ *
            phi (π0.toProb.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ /
              π1.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩) +
          b.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ *
            phi (π0.toProb.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ /
              π1.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩) =
          (p / (2 * (pairCountOf A : ℝ))) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) := by
        intro j
        have hb1 : b.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ =
            p / (2 * (pairCountOf A : ℝ)) := by
          change (if 2 * j.1 < 2 * pairCountOf A then _ else _) = _; rw [if_pos (by omega)]
        have hb2 : b.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ =
            p / (2 * (pairCountOf A : ℝ)) := by
          change (if 2 * j.1 + 1 < 2 * pairCountOf A then _ else _) = _; rw [if_pos (by omega)]
        have hπ1_e : π1.1 ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩ =
            M_pos / (pairCountOf A : ℝ) := by
          change b.1 _ / (η * (optLambda hA1 b (pairReward A Δ (fun _ => 1)) hη0 -
            pairReward A Δ (fun _ => 1) _)) = _
          rw [hb1, hlam1, pairReward_even hA]
          simp only [M_pos]
          field_simp [hη0.ne', hC0.ne', hm_pos.ne']
          ring
        have hπ1_o : π1.1 ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩ =
            M_neg / (pairCountOf A : ℝ) := by
          change b.1 _ / (η * (optLambda hA1 b (pairReward A Δ (fun _ => 1)) hη0 -
            pairReward A Δ (fun _ => 1) _)) = _
          rw [hb2, hlam1, pairReward_odd hA]
          simp only [M_neg]
          have hd2 : 2 * η * Δ + C⁻¹ ≠ 0 := by positivity
          have hmul : η * (1 / 2 + Δ + (η * C)⁻¹ - (1 / 2 - Δ * 1)) = 2 * η * Δ + C⁻¹ := by
            field_simp [hη0.ne', hC0.ne']; ring
          rw [hmul]
          field_simp [hm_pos.ne', hd2]
        simp only [PosProb.coe_toProb]
        rw [hb1, hb2, hπ0_act _ (by dsimp; omega), hπ0_act _ (by dsimp; omega), hπ1_e, hπ1_o]
        have hr1 : M_act / (2 * (pairCountOf A : ℝ)) / (M_pos / (pairCountOf A : ℝ)) =
            M_act / (2 * M_pos) := by
          field_simp [hm_pos.ne', hMpos_pos.ne']
        have hr2 : M_act / (2 * (pairCountOf A : ℝ)) / (M_neg / (pairCountOf A : ℝ)) =
            M_act / (2 * M_neg) := by
          field_simp [hm_pos.ne', hMneg_pos.ne']
        rw [hr1, hr2]
        ring
      simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']
    rw [hact_eq]
    have hle : η⁻¹ * ((p / 2) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg)))) ≤
        η⁻¹ * ((p / 2) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) +
          ∑ a ∈ Finset.univ.filter (fun a : Fin A => 2 * pairCountOf A ≤ a.1),
            b.1 a * phi (π0.toProb.1 a / π1.1 a)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hη0).le
    have heq : p / (2 * η) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg))) =
        η⁻¹ * ((p / 2) * (phi (M_act / (2 * M_pos)) + phi (M_act / (2 * M_neg)))) := by ring
    linarith
  exact le_trans (v_gap_scalar_algebra hη hC hΔ0 hp_b.1 hp_b.2 hM_gt_half) hgap_ge

-- Section 5B: Finite discrete log space, zero-integrability ENNReal Bayes reduction,
-- exact tanh posterior, Chernoff/Hoeffding concentration, and Theorem 2.

abbrev DiscSample (S A : ℕ) := Fin S × Fin A × Bool

abbrev DiscLog (S A n : ℕ) := Fin n → DiscSample S A

abbrev SignMat (S A : ℕ) := Fin S → Fin (pairCountOf A) → Bool

def embedSample {S A : ℕ} (x : DiscSample S A) : Sample S A :=
  (x.1, x.2.1, if x.2.2 then (1 : ℝ) else 0)

def embedLog {S A n : ℕ} (d : DiscLog S A n) : Log S A n :=
  fun i => embedSample (d i)

def condRewardProb {S A : ℕ} (Δ : ℝ) (σ : SignMat S A) (s : Fin S) (a : Fin A) (r : Bool) : ℝ :=
  if r then pairReward A Δ (fun j => signVal (σ s j)) a
  else 1 - pairReward A Δ (fun j => signVal (σ s j)) a

def discSampleProb {S A : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (σ : SignMat S A) (x : DiscSample S A) : ℝ :=
  (rhoHard S hS).1 x.1 * (bHardContext hA hη hC hΔ0).1 x.2.1 * condRewardProb Δ σ x.1 x.2.1 x.2.2

def discLogProb {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (σ : SignMat S A) (d : DiscLog S A n) : ℝ :=
  ∏ i : Fin n, discSampleProb hS hA hη hC hΔ0 σ (d i)

def priorWeight (S A : ℕ) : ℝ := (Fintype.card (SignMat S A) : ℝ)⁻¹

def marginalLogProb {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (d : DiscLog S A n) : ℝ :=
  ∑ σ : SignMat S A, priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d

def posteriorSign {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ)
    (d : DiscLog S A n) (s : Fin S) (j : Fin (pairCountOf A)) : ℝ :=
  (∑ σ : SignMat S A, priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * signVal (σ s j)) /
    marginalLogProb hS hA hη hC hΔ0 d

lemma priorWeight_pos (S A : ℕ) : 0 < priorWeight S A := by
  unfold priorWeight
  haveI : Nonempty (SignMat S A) := ⟨fun _ _ => false⟩
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

lemma sum_priorWeight (S A : ℕ) : ∑ _σ : SignMat S A, priorWeight S A = 1 := by
  unfold priorWeight
  haveI : Nonempty (SignMat S A) := ⟨fun _ _ => false⟩
  have hne : (Fintype.card (SignMat S A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hne]

lemma condRewardProb_nonneg {S A : ℕ} {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : SignMat S A) (s : Fin S) (a : Fin A) (r : Bool) :
    0 ≤ condRewardProb Δ σ s a r := by
  have hb := pairReward_mem_Icc hΔ0 hΔ1 (u := fun j => signVal (σ s j))
    (fun j => by rw [signVal_abs]) a
  unfold condRewardProb
  cases r
  · simp only [Bool.false_eq_true, ite_false]; linarith
  · simp only [ite_true]; exact hb.1

lemma discSampleProb_nonneg {S A : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : SignMat S A) (x : DiscSample S A) :
    0 ≤ discSampleProb hS hA hη hC hΔ0 σ x := by
  unfold discSampleProb
  exact mul_nonneg (mul_nonneg ((rhoHard S hS).2.1 x.1).le ((bHardContext hA hη hC hΔ0).2.1 x.2.1).le)
    (condRewardProb_nonneg hΔ0 hΔ1 σ x.1 x.2.1 x.2.2)

lemma discLogProb_nonneg {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : SignMat S A) (d : DiscLog S A n) :
    0 ≤ discLogProb hS hA hη hC hΔ0 σ d :=
  Finset.prod_nonneg (fun i _ => discSampleProb_nonneg hS hA hη hC hΔ0 hΔ1 σ (d i))

lemma marginalLogProb_nonneg {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (d : DiscLog S A n) :
    0 ≤ marginalLogProb hS hA hη hC hΔ0 d :=
  Finset.sum_nonneg (fun σ _ => mul_nonneg (priorWeight_pos S A).le
    (discLogProb_nonneg hS hA hη hC hΔ0 hΔ1 σ d))

lemma abs_posteriorSign_le_one {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (d : DiscLog S A n) (s : Fin S) (j : Fin (pairCountOf A)) :
    |posteriorSign hS hA hη hC hΔ0 d s j| ≤ 1 := by
  unfold posteriorSign
  have hm_nn := marginalLogProb_nonneg hS hA hη hC hΔ0 hΔ1 d
  rcases eq_or_lt_of_le hm_nn with hm0 | hmpos
  · rw [← hm0, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos hmpos, div_le_one hmpos]
    calc |∑ σ : SignMat S A, priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * signVal (σ s j)|
        ≤ ∑ σ : SignMat S A, |priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * signVal (σ s j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = marginalLogProb hS hA hη hC hΔ0 d := by
          unfold marginalLogProb
          apply Finset.sum_congr rfl
          intro σ _
          have hnn := mul_nonneg (priorWeight_pos S A).le
            (discLogProb_nonneg hS hA hη hC hΔ0 hΔ1 σ d)
          rw [abs_mul, abs_of_nonneg hnn, signVal_abs, mul_one]

lemma sum_discSampleProb {S A : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (σ : SignMat S A) :
    ∑ x : DiscSample S A, discSampleProb hS hA hη hC hΔ0 σ x = 1 := by
  unfold discSampleProb condRewardProb
  rw [Fintype.sum_prod_type]
  have h1 : ∀ s : Fin S, ∑ p : Fin A × Bool,
      (rhoHard S hS).1 s * (bHardContext hA hη hC hΔ0).1 p.1 *
        (if p.2 then pairReward A Δ (fun j => signVal (σ s j)) p.1
         else 1 - pairReward A Δ (fun j => signVal (σ s j)) p.1) = (rhoHard S hS).1 s := by
    intro s
    rw [Fintype.sum_prod_type]
    have h2 : ∀ a : Fin A, ∑ r : Bool,
        (rhoHard S hS).1 s * (bHardContext hA hη hC hΔ0).1 a *
          (if r then pairReward A Δ (fun j => signVal (σ s j)) a
           else 1 - pairReward A Δ (fun j => signVal (σ s j)) a) =
        (rhoHard S hS).1 s * (bHardContext hA hη hC hΔ0).1 a := by
      intro a
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    simp_rw [h2, ← Finset.mul_sum, (bHardContext hA hη hC hΔ0).2.2, mul_one]
  simp_rw [h1]
  exact (rhoHard S hS).2.2

lemma sum_discLogProb {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (σ : SignMat S A) :
    ∑ d : DiscLog S A n, discLogProb hS hA hη hC hΔ0 σ d = 1 := by
  unfold discLogProb
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : DiscSample S A) => discSampleProb hS hA hη hC hΔ0 σ x)]
  simp [sum_discSampleProb hS hA hη hC hΔ0 σ]

lemma sampleMeasure_hardInstance_eq {S A : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : SignMat S A) :
    sampleMeasure (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) =
      ∑ x : DiscSample S A,
        ENNReal.ofReal (discSampleProb hS hA hη hC hΔ0 σ x) • Measure.dirac (embedSample x) := by
  unfold sampleMeasure hardInstance bernoulliLaw
  dsimp only
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  have hm : Measurable (fun r : ℝ => (s, a, r)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac hm, Measure.map_dirac hm, smul_add, smul_smul, smul_smul]
  have hrb := mul_nonneg ((rhoHard S hS).2.1 s).le ((bHardContext hA hη hC hΔ0).2.1 a).le
  have hq := pairReward_mem_Icc hΔ0 hΔ1 (u := fun j => signVal (σ s j))
    (fun j => by rw [signVal_abs]) a
  dsimp only [bHard]
  rw [← ENNReal.ofReal_mul hrb, ← ENNReal.ofReal_mul hrb]
  rfl

lemma logMeasure_hardInstance_eq {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (σ : SignMat S A) :
    logMeasure (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) n =
      ∑ d : DiscLog S A n,
        ENNReal.ofReal (discLogProb hS hA hη hC hΔ0 σ d) • Measure.dirac (embedLog d) := by
  letI : IsProbabilityMeasure (sampleMeasure (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ)) :=
    sampleMeasure_isProbability _
  unfold logMeasure
  apply Measure.pi_eq
  intro t ht
  have hrect : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hrect]
  have hterm : ∀ d : DiscLog S A n,
      ENNReal.ofReal (discLogProb hS hA hη hC hΔ0 σ d) *
        (Set.univ.pi t).indicator 1 (embedLog d) =
      ∏ i : Fin n,
        ENNReal.ofReal (discSampleProb hS hA hη hC hΔ0 σ (d i)) *
          (t i).indicator 1 (embedSample (d i)) := by
    intro d
    unfold discLogProb
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => discSampleProb_nonneg hS hA hη hC hΔ0 hΔ1 σ (d i)),
      Finset.prod_mul_distrib]
    congr 1
    by_cases hmem : embedLog d ∈ Set.univ.pi t
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      symm
      apply Finset.prod_eq_one
      intro i _
      have hi : embedSample (d i) ∈ t i := hmem i (Set.mem_univ i)
      rw [Set.indicator_of_mem hi, Pi.one_apply]
    · rw [Set.indicator_of_notMem hmem]
      have hex : ∃ i : Fin n, embedSample (d i) ∉ t i := by
        by_contra hall
        push_neg at hall
        exact hmem (fun i _ => hall i)
      obtain ⟨i, hi⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Set.indicator_of_notMem hi]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : DiscSample S A) =>
    ENNReal.ofReal (discSampleProb hS hA hη hC hΔ0 σ x) * (t i).indicator 1 (embedSample x))]
  apply Finset.prod_congr rfl
  intro i _
  rw [sampleMeasure_hardInstance_eq hS hA hη hC hΔ0 hΔ1 σ]
  simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (ht i)]

-- Step 2: Zero-integrability Bayes reduction on the finite log space.

lemma bayes_reduction_lower_bound {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (E : Estimator S A n) :
    ENNReal.ofReal (∑ d : DiscLog S A n, marginalLogProb hS hA hη hC hΔ0 d *
      (valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0) (pairReward A Δ (fun _ => 1)) (by linarith : 0 < η) -
        (S : ℝ)⁻¹ * ∑ s : Fin S,
          valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ0)
            (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) (by linarith : 0 < η))) ≤
      worstCaseRisk n S A (by omega : 1 ≤ A) η C (by linarith : 0 < η) E := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  letI := E.instMeas
  letI := E.seedProb
  set b := bHardContext hA hη hC hΔ0
  set v1 := valV hA1 b (pairReward A Δ (fun _ => 1)) hη0
  have hgap_nn : ∀ d : DiscLog S A n,
      0 ≤ marginalLogProb hS hA hη hC hΔ0 d *
        (v1 - (S : ℝ)⁻¹ * ∑ s : Fin S, valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0) := by
    intro d
    apply mul_nonneg (marginalLogProb_nonneg hS hA hη hC hΔ0 hΔ1 d)
    have hle : (S : ℝ)⁻¹ * ∑ s : Fin S, valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0 ≤ v1 := by
      have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
      calc (S : ℝ)⁻¹ * ∑ s : Fin S, valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0
          ≤ (S : ℝ)⁻¹ * ∑ _s : Fin S, v1 := by
            apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hSr).le
            apply Finset.sum_le_sum
            intro s _
            exact valV_pairReward_mono hA hη hC hΔ0 _ _
              (fun j => by rw [abs_one]; exact abs_posteriorSign_le_one hS hA hη hC hΔ0 hΔ1 d s j)
        _ = v1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hSr.ne']
    linarith
  have hprior_le : ∑ σ : SignMat S A,
      ENNReal.ofReal (priorWeight S A) *
        expectedExcessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 E ≤
      worstCaseRisk n S A hA1 η C hη0 E := by
    calc ∑ σ : SignMat S A, ENNReal.ofReal (priorWeight S A) *
            expectedExcessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 E
        ≤ ∑ _σ : SignMat S A, ENNReal.ofReal (priorWeight S A) * worstCaseRisk n S A hA1 η C hη0 E := by
          apply Finset.sum_le_sum
          intro σ _
          apply mul_le_mul_left'
          unfold worstCaseRisk
          exact le_iSup_of_le (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ)
            (le_iSup_of_le (hardInstance_inClass hS hA hη hC hΔ0 hΔ1 σ) le_rfl)
      _ = (∑ _σ : SignMat S A, ENNReal.ofReal (priorWeight S A)) * worstCaseRisk n S A hA1 η C hη0 E := by
          rw [Finset.sum_mul]
      _ = worstCaseRisk n S A hA1 η C hη0 E := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (priorWeight_pos S A).le),
            sum_priorWeight, ENNReal.ofReal_one, one_mul]
  have hexp_eq : ∀ σ : SignMat S A,
      expectedExcessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 E =
        ∫⁻ u, (∑ d : DiscLog S A n, ENNReal.ofReal (discLogProb hS hA hη hC hΔ0 σ d) *
          excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
            (E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d))) ∂E.seedLaw := by
    intro σ
    letI : IsProbabilityMeasure (logMeasure (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) n) :=
      logMeasure_isProbability _ n
    unfold expectedExcessRisk
    have hmeas : Measurable (fun p : E.Seed × Log S A n =>
        excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
          (E.decide (bHard S A hA hη hC hΔ0) p)) :=
      (excessRisk_measurable hA1 _ hη0).comp (E.measurable_decide _)
    change ∫⁻ p, excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
        (E.decide (bHard S A hA hη hC hΔ0) p)
        ∂(E.seedLaw.prod (logMeasure (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) n)) = _
    rw [lintegral_prod _ hmeas.aemeasurable]
    congr 1; funext u
    rw [logMeasure_hardInstance_eq hS hA hη hC hΔ0 hΔ1 σ, lintegral_finset_sum_measure]
    apply Finset.sum_congr rfl
    intro d _
    have hmu : Measurable (fun L : Log S A n =>
        excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
          (E.decide (bHard S A hA hη hC hΔ0) (u, L))) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_smul_measure, lintegral_dirac' _ hmu, smul_eq_mul]
  have hmeas_term : ∀ (σ : SignMat S A) (d : DiscLog S A n),
      Measurable (fun u : E.Seed =>
        ENNReal.ofReal (discLogProb hS hA hη hC hΔ0 σ d) *
          excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
            (E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d))) := by
    intro σ d
    exact measurable_const.mul ((excessRisk_measurable hA1 _ hη0).comp
      ((E.measurable_decide _).comp (measurable_id.prodMk measurable_const)))
  have hswap : ∑ σ : SignMat S A,
      ENNReal.ofReal (priorWeight S A) *
        expectedExcessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 E =
      ∫⁻ u, ∑ d : DiscLog S A n, ∑ σ : SignMat S A,
        ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d) *
          excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
            (E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d)) ∂E.seedLaw := by
    simp_rw [hexp_eq]
    have hmul_in : ∀ σ : SignMat S A,
        ENNReal.ofReal (priorWeight S A) *
          ∫⁻ u, (∑ d : DiscLog S A n, ENNReal.ofReal (discLogProb hS hA hη hC hΔ0 σ d) *
            excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
              (E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d))) ∂E.seedLaw =
        ∫⁻ u, (∑ d : DiscLog S A n,
          ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d) *
            excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
              (E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d))) ∂E.seedLaw := by
      intro σ
      rw [← lintegral_const_mul _ (Finset.measurable_sum _ (fun d _ => hmeas_term σ d))]
      congr 1; funext u
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [ENNReal.ofReal_mul (priorWeight_pos S A).le, mul_assoc]
    simp_rw [hmul_in]
    rw [← lintegral_finset_sum Finset.univ (f := fun σ u => ∑ d : DiscLog S A n,
      ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d) *
        excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
          (E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d))) (fun σ _ =>
      Finset.measurable_sum _ (fun d _ => measurable_const.mul ((excessRisk_measurable hA1 _ hη0).comp
        ((E.measurable_decide _).comp (measurable_id.prodMk measurable_const)))))]
    congr 1; funext u
    exact Finset.sum_comm
  have hpointwise : ∀ (u : E.Seed) (d : DiscLog S A n),
      ENNReal.ofReal (marginalLogProb hS hA hη hC hΔ0 d *
        (v1 - (S : ℝ)⁻¹ * ∑ s : Fin S,
          valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0)) ≤
      ∑ σ : SignMat S A,
        ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d) *
          excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
            (E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d)) := by
    intro u d
    set π := E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d)
    have hm_nn := marginalLogProb_nonneg hS hA hη hC hΔ0 hΔ1 d
    rcases eq_or_lt_of_le hm_nn with hm0 | hmpos
    · rw [← hm0, zero_mul, ENNReal.ofReal_zero]; exact zero_le _
    · by_cases hfs : FullSupport π
      · have hterm_eq : ∀ σ : SignMat S A,
            ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d) *
              excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 π =
            ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
              (v1 - objJReal (rhoHard S hS) (bHard S A hA hη hC hΔ0)
                (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean η π)) := by
          intro σ
          unfold excessRisk
          rw [if_pos hfs, hardInstance_optObjReal hS hA hη hC hΔ0 hΔ1 σ,
            ENNReal.ofReal_mul (mul_nonneg (priorWeight_pos S A).le
              (discLogProb_nonneg hS hA hη hC hΔ0 hΔ1 σ d))]
          rfl
        simp_rw [hterm_eq]
        have hnn_term : ∀ σ : SignMat S A,
            0 ≤ priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
              (v1 - objJReal (rhoHard S hS) (bHard S A hA hη hC hΔ0)
                (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean η π) := by
          intro σ
          apply mul_nonneg (mul_nonneg (priorWeight_pos S A).le
            (discLogProb_nonneg hS hA hη hC hΔ0 hΔ1 σ d))
          have hopt := hardInstance_optObjReal hS hA hη hC hΔ0 hΔ1 σ
          have hle := objJ_le_opt hA1 (rhoHard S hS) (bHard S A hA hη hC hΔ0)
            (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean hη0 π
          have hopt_fs : FullSupport (optPolicy hA1 (bHard S A hA hη hC hΔ0)
              (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean hη0).toPolicy :=
            fun s a => (optPolicy hA1 _ _ hη0 s).2.1 a
          unfold objJ at hle
          rw [if_pos hfs, if_pos hopt_fs, EReal.coe_le_coe_iff] at hle
          change objJReal (rhoHard S hS) (bHard S A hA hη hC hΔ0)
            (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean η π ≤
            optObjReal hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 at hle
          linarith
        rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => hnn_term σ)]
        apply ENNReal.ofReal_le_ofReal
        have hlin : ∑ σ : SignMat S A,
            priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
              (v1 - objJReal (rhoHard S hS) (bHard S A hA hη hC hΔ0)
                (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean η π) =
            marginalLogProb hS hA hη hC hΔ0 d *
              (v1 - objJReal (rhoHard S hS) (bHard S A hA hη hC hΔ0)
                (fun s => pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) η π) := by
          have hpost_mean : ∀ s a,
              ∑ σ : SignMat S A, priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s a =
              marginalLogProb hS hA hη hC hΔ0 d *
                pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s) a := by
            intro s a
            simp_rw [hardInstance_mean hS hA hη hC hΔ0 hΔ1]
            unfold pairReward
            split_ifs with h1 h2
            · simp_rw [mul_add, Finset.sum_add_distrib]
              have hpart1 : ∑ σ : SignMat S A,
                  priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * (1 / 2) =
                  marginalLogProb hS hA hη hC hΔ0 d * (1 / 2) := by
                rw [← Finset.sum_mul]; rfl
              have hpart2 : ∑ σ : SignMat S A,
                  priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                    (Δ * signVal (σ s ⟨a.1 / 2, by omega⟩)) =
                  marginalLogProb hS hA hη hC hΔ0 d *
                    (Δ * posteriorSign hS hA hη hC hΔ0 d s ⟨a.1 / 2, by omega⟩) := by
                unfold posteriorSign
                have hpull : ∑ σ : SignMat S A,
                    priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                      (Δ * signVal (σ s ⟨a.1 / 2, by omega⟩)) =
                    Δ * ∑ σ : SignMat S A,
                      priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                        signVal (σ s ⟨a.1 / 2, by omega⟩) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun σ _ => by ring)
                rw [hpull]
                field_simp [hmpos.ne']
              rw [hpart1, hpart2]
            · simp_rw [mul_sub, Finset.sum_sub_distrib]
              have hpart1 : ∑ σ : SignMat S A,
                  priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * (1 / 2) =
                  marginalLogProb hS hA hη hC hΔ0 d * (1 / 2) := by
                rw [← Finset.sum_mul]; rfl
              have hpart2 : ∑ σ : SignMat S A,
                  priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                    (Δ * signVal (σ s ⟨a.1 / 2, by omega⟩)) =
                  marginalLogProb hS hA hη hC hΔ0 d *
                    (Δ * posteriorSign hS hA hη hC hΔ0 d s ⟨a.1 / 2, by omega⟩) := by
                unfold posteriorSign
                have hpull : ∑ σ : SignMat S A,
                    priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                      (Δ * signVal (σ s ⟨a.1 / 2, by omega⟩)) =
                    Δ * ∑ σ : SignMat S A,
                      priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                        signVal (σ s ⟨a.1 / 2, by omega⟩) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun σ _ => by ring)
                rw [hpull]
                field_simp [hmpos.ne']
              rw [hpart1, hpart2]
            · simp
          have hobj_avg : ∑ σ : SignMat S A,
              priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                objJReal (rhoHard S hS) (bHard S A hA hη hC hΔ0)
                  (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean η π =
              marginalLogProb hS hA hη hC hΔ0 d *
                objJReal (rhoHard S hS) (bHard S A hA hη hC hΔ0)
                  (fun s => pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) η π := by
            unfold objJReal objJContextReal
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s _
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            congr 1
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro a _
              have hpull : ∑ σ : SignMat S A,
                  priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                    ((rhoHard S hS).1 s * ((π s).1 a * (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s a)) =
                  (rhoHard S hS).1 s * (π s).1 a *
                    ∑ σ : SignMat S A, priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d *
                      (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ).mean s a := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun σ _ => by ring)
              rw [hpull, hpost_mean s a]
              ring
            · rw [← Finset.sum_mul]; rfl
          simp_rw [mul_sub, Finset.sum_sub_distrib, hobj_avg]
          rw [← Finset.sum_mul]
          rfl
        rw [hlin]
        apply mul_le_mul_of_nonneg_left _ hmpos.le
        have hobj_le : objJReal (rhoHard S hS) (bHard S A hA hη hC hΔ0)
            (fun s => pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) η π ≤
            (S : ℝ)⁻¹ * ∑ s : Fin S, valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0 := by
          unfold objJReal
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro s _
          have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
          exact mul_le_mul_of_nonneg_left
            (objJContextReal_le_valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0
              (π s) (hfs s)) (inv_pos.mpr hSr).le
        linarith
      · have hex : ∃ σ₀ : SignMat S A, 0 < priorWeight S A * discLogProb hS hA hη hC hΔ0 σ₀ d := by
          by_contra hall
          push_neg at hall
          have hle0 : marginalLogProb hS hA hη hC hΔ0 d ≤ 0 :=
            Finset.sum_nonpos (fun σ _ => hall σ)
          linarith
        obtain ⟨σ₀, hσ₀⟩ := hex
        have hterm_top : ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ₀ d) *
            excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ₀) hη0 π = ⊤ := by
          rw [excessRisk_eq_top_of_not_fullSupport hA1 _ hη0 hfs,
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr hσ₀).ne']
        have hsum_top : ∑ σ : SignMat S A,
            ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d) *
              excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 π = ⊤ := by
          have hle := Finset.single_le_sum (f := fun σ : SignMat S A =>
            ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d) *
              excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 π)
            (fun _ _ => zero_le _) (Finset.mem_univ σ₀)
          dsimp only at hle
          rw [hterm_top] at hle
          exact top_unique hle
        rw [hsum_top]
        exact le_top
  calc ENNReal.ofReal (∑ d : DiscLog S A n, marginalLogProb hS hA hη hC hΔ0 d *
          (v1 - (S : ℝ)⁻¹ * ∑ s : Fin S,
            valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0))
      = ∑ d : DiscLog S A n, ENNReal.ofReal (marginalLogProb hS hA hη hC hΔ0 d *
          (v1 - (S : ℝ)⁻¹ * ∑ s : Fin S,
            valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0)) :=
        ENNReal.ofReal_sum_of_nonneg (fun d _ => hgap_nn d)
    _ = ∫⁻ _u, (∑ d : DiscLog S A n, ENNReal.ofReal (marginalLogProb hS hA hη hC hΔ0 d *
          (v1 - (S : ℝ)⁻¹ * ∑ s : Fin S,
            valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ0 d s)) hη0))) ∂E.seedLaw := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ u, ∑ d : DiscLog S A n, ∑ σ : SignMat S A,
          ENNReal.ofReal (priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d) *
            excessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0
              (E.decide (bHard S A hA hη hC hΔ0) (u, embedLog d)) ∂E.seedLaw := by
        apply lintegral_mono
        intro u
        exact Finset.sum_le_sum (fun d _ => hpointwise u d)
    _ = ∑ σ : SignMat S A, ENNReal.ofReal (priorWeight S A) *
          expectedExcessRisk hA1 (hardInstance S A hS hA hη hC hΔ0 hΔ1 σ) hη0 E := hswap.symm
    _ ≤ worstCaseRisk n S A hA1 η C hη0 E := hprior_le

-- Step 5: Exact tanh posterior formula and finite-sum Chernoff & Hoeffding concentration.

def hitPair {S A : ℕ} (s : Fin S) (j : Fin (pairCountOf A)) (x : DiscSample S A) : Prop :=
  x.1 = s ∧ (x.2.1.1 = 2 * j.1 ∨ x.2.1.1 = 2 * j.1 + 1)

def hitPos {S A : ℕ} (s : Fin S) (j : Fin (pairCountOf A)) (x : DiscSample S A) : Prop :=
  x.1 = s ∧ ((x.2.1.1 = 2 * j.1 ∧ x.2.2 = true) ∨ (x.2.1.1 = 2 * j.1 + 1 ∧ x.2.2 = false))

def hitNeg {S A : ℕ} (s : Fin S) (j : Fin (pairCountOf A)) (x : DiscSample S A) : Prop :=
  x.1 = s ∧ ((x.2.1.1 = 2 * j.1 ∧ x.2.2 = false) ∨ (x.2.1.1 = 2 * j.1 + 1 ∧ x.2.2 = true))

def pairCnt {S A n : ℕ} (d : DiscLog S A n) (s : Fin S) (j : Fin (pairCountOf A)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => hitPair s j (d i))).card

def posCnt {S A n : ℕ} (d : DiscLog S A n) (s : Fin S) (j : Fin (pairCountOf A)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => hitPos s j (d i))).card

def negCnt {S A n : ℕ} (d : DiscLog S A n) (s : Fin S) (j : Fin (pairCountOf A)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => hitNeg s j (d i))).card

def signedExc {S A n : ℕ} (d : DiscLog S A n) (s : Fin S) (j : Fin (pairCountOf A)) : ℝ :=
  (posCnt d s j : ℝ) - (negCnt d s j : ℝ)

lemma signedExc_eq_sum {S A n : ℕ} (d : DiscLog S A n) (s : Fin S) (j : Fin (pairCountOf A)) :
    signedExc d s j = ∑ i : Fin n,
      if hitPos s j (d i) then (1 : ℝ) else if hitNeg s j (d i) then -1 else 0 := by
  unfold signedExc posCnt negCnt
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hdisj : ¬ (hitPos s j (d i) ∧ hitNeg s j (d i)) := by
    unfold hitPos hitNeg; rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
      first | (rw [hb] at hb'; exact Bool.noConfusion hb') | omega
  by_cases hp : hitPos s j (d i)
  · have hn : ¬ hitNeg s j (d i) := fun h => hdisj ⟨hp, h⟩
    simp [hp, hn]
  · by_cases hn : hitNeg s j (d i)
    · simp [hp, hn]
    · simp [hp, hn]

lemma abs_posteriorSign_le {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A)
    {η C Δ : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (d : DiscLog S A n) (s : Fin S) (j : Fin (pairCountOf A)) :
    |posteriorSign hS hA hη hC hΔ0 d s j| ≤ 3 * Δ * |signedExc d s j| := by
  have hm_nn := marginalLogProb_nonneg hS hA hη hC hΔ0 hΔ1 d
  rcases eq_or_lt_of_le hm_nn with hm0 | hmpos
  · unfold posteriorSign
    rw [← hm0, div_zero, abs_zero]
    positivity
  set W_t := (1 / 2 + Δ) ^ posCnt d s j * (1 / 2 - Δ) ^ negCnt d s j
  set W_f := (1 / 2 - Δ) ^ posCnt d s j * (1 / 2 + Δ) ^ negCnt d s j
  have hWt_pos : 0 < W_t := by
    have h1 : 0 < 1 / 2 + Δ := by linarith
    have h2 : 0 < 1 / 2 - Δ := by linarith
    positivity
  have hWf_pos : 0 < W_f := by
    have h1 : 0 < 1 / 2 + Δ := by linarith
    have h2 : 0 < 1 / 2 - Δ := by linarith
    positivity
  have hWt_prod : W_t = ∏ i : Fin n,
      if hitPos s j (d i) then 1 / 2 + Δ else if hitNeg s j (d i) then 1 / 2 - Δ else 1 := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => hitPos s j (d i)))
        (Finset.univ.filter (fun i : Fin n => hitNeg s j (d i))) := by
      rw [Finset.disjoint_filter]
      intro i _ hp hn
      unfold hitPos at hp
      unfold hitNeg at hn
      rcases hp.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hn.2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        first | (rw [hb] at hb'; exact Bool.noConfusion hb') | omega
    have heq : ∏ i : Fin n,
        (if hitPos s j (d i) then 1 / 2 + Δ else if hitNeg s j (d i) then 1 / 2 - Δ else 1) =
        (∏ i : Fin n, if hitPos s j (d i) then 1 / 2 + Δ else 1) *
        (∏ i : Fin n, if hitNeg s j (d i) then 1 / 2 - Δ else 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hp : hitPos s j (d i)
      · have hn : ¬ hitNeg s j (d i) := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp [hp, hn]
      · by_cases hn : hitNeg s j (d i) <;> simp [hp, hn]
    rw [heq, Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const_one,
      mul_one, mul_one, Finset.prod_const, Finset.prod_const]
    rfl
  have hWf_prod : W_f = ∏ i : Fin n,
      if hitPos s j (d i) then 1 / 2 - Δ else if hitNeg s j (d i) then 1 / 2 + Δ else 1 := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => hitPos s j (d i)))
        (Finset.univ.filter (fun i : Fin n => hitNeg s j (d i))) := by
      rw [Finset.disjoint_filter]
      intro i _ hp hn
      unfold hitPos at hp
      unfold hitNeg at hn
      rcases hp.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hn.2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        first | (rw [hb] at hb'; exact Bool.noConfusion hb') | omega
    have heq : ∏ i : Fin n,
        (if hitPos s j (d i) then 1 / 2 - Δ else if hitNeg s j (d i) then 1 / 2 + Δ else 1) =
        (∏ i : Fin n, if hitPos s j (d i) then 1 / 2 - Δ else 1) *
        (∏ i : Fin n, if hitNeg s j (d i) then 1 / 2 + Δ else 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hp : hitPos s j (d i)
      · have hn : ¬ hitNeg s j (d i) := fun h =>
          Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp [hp, hn]
      · by_cases hn : hitNeg s j (d i) <;> simp [hp, hn]
    rw [heq, Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const_one,
      mul_one, mul_one, Finset.prod_const, Finset.prod_const]
    rfl
  let flipTrue : SignMat S A → SignMat S A := fun σ s' j' =>
    if s' = s ∧ j' = j then true else σ s' j'
  have hcross_σ : ∀ σ : SignMat S A, σ s j = false →
      discLogProb hS hA hη hC hΔ0 (flipTrue σ) d * W_f =
        discLogProb hS hA hη hC hΔ0 σ d * W_t := by
    intro σ hσf
    unfold discLogProb
    rw [hWf_prod, hWt_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold discSampleProb condRewardProb
    set x := d i
    by_cases hs : x.1 = s
    · by_cases ha_e : x.2.1.1 = 2 * j.1
      · have hlt : x.2.1.1 < 2 * pairCountOf A := by omega
        have heven : x.2.1.1 % 2 = 0 := by omega
        have hdiv : (⟨x.2.1.1 / 2, by omega⟩ : Fin (pairCountOf A)) = j := Fin.ext (by dsimp; omega)
        have hr1 : pairReward A Δ (fun j' => signVal (flipTrue σ x.1 j')) x.2.1 = 1 / 2 + Δ := by
          unfold pairReward; rw [dif_pos hlt, if_pos heven, hdiv, hs]
          simp [flipTrue, signVal]
        have hr2 : pairReward A Δ (fun j' => signVal (σ x.1 j')) x.2.1 = 1 / 2 - Δ := by
          unfold pairReward; rw [dif_pos hlt, if_pos heven, hdiv, hs]
          simp [signVal, hσf]; ring
        cases hxb : x.2.2
        · have hnp : ¬ hitPos s j x := by unfold hitPos; simp [hs, ha_e, hxb]
          have hnn : hitNeg s j x := by unfold hitNeg; exact ⟨hs, Or.inl ⟨ha_e, hxb⟩⟩
          simp only [hr1, hr2, hnp, hnn, Bool.false_eq_true, ite_false, ite_true]
          ring
        · have hpp : hitPos s j x := by unfold hitPos; exact ⟨hs, Or.inl ⟨ha_e, hxb⟩⟩
          simp only [hr1, hr2, hpp, ite_true]
          ring
      · by_cases ha_o : x.2.1.1 = 2 * j.1 + 1
        · have hlt : x.2.1.1 < 2 * pairCountOf A := by omega
          have hodd : ¬ x.2.1.1 % 2 = 0 := by omega
          have hdiv : (⟨x.2.1.1 / 2, by omega⟩ : Fin (pairCountOf A)) = j := Fin.ext (by dsimp; omega)
          have hr1 : pairReward A Δ (fun j' => signVal (flipTrue σ x.1 j')) x.2.1 = 1 / 2 - Δ := by
            unfold pairReward; rw [dif_pos hlt, if_neg hodd, hdiv, hs]
            simp [flipTrue, signVal]
          have hr2 : pairReward A Δ (fun j' => signVal (σ x.1 j')) x.2.1 = 1 / 2 + Δ := by
            unfold pairReward; rw [dif_pos hlt, if_neg hodd, hdiv, hs]
            simp [signVal, hσf]
          cases hxb : x.2.2
          · have hpp : hitPos s j x := by unfold hitPos; exact ⟨hs, Or.inr ⟨ha_o, hxb⟩⟩
            simp only [hr1, hr2, hpp, Bool.false_eq_true, ite_false, ite_true]
            ring
          · have hnp : ¬ hitPos s j x := by unfold hitPos; simp [hs, ha_o, hxb]
            have hnn : hitNeg s j x := by unfold hitNeg; exact ⟨hs, Or.inr ⟨ha_o, hxb⟩⟩
            simp only [hr1, hr2, hnp, hnn, ite_false, ite_true]
            ring
        · have hnp : ¬ hitPos s j x := by unfold hitPos; simp [ha_e, ha_o]
          have hnn : ¬ hitNeg s j x := by unfold hitNeg; simp [ha_e, ha_o]
          have hreq : pairReward A Δ (fun j' => signVal (flipTrue σ x.1 j')) x.2.1 =
              pairReward A Δ (fun j' => signVal (σ x.1 j')) x.2.1 := by
            unfold pairReward
            split_ifs with hlt hmod
            · have hjne : (⟨x.2.1.1 / 2, by omega⟩ : Fin (pairCountOf A)) ≠ j := by
                intro heq; have := congrArg Fin.val heq; dsimp at this; omega
              simp [flipTrue, hjne]
            · have hjne : (⟨x.2.1.1 / 2, by omega⟩ : Fin (pairCountOf A)) ≠ j := by
                intro heq; have := congrArg Fin.val heq; dsimp at this; omega
              simp [flipTrue, hjne]
            · rfl
          simp only [hreq, hnp, hnn, ite_false]
    · have hnp : ¬ hitPos s j x := by unfold hitPos; simp [hs]
      have hnn : ¬ hitNeg s j x := by unfold hitNeg; simp [hs]
      have hreq : pairReward A Δ (fun j' => signVal (flipTrue σ x.1 j')) x.2.1 =
          pairReward A Δ (fun j' => signVal (σ x.1 j')) x.2.1 := by
        have hfn : (fun j' => signVal (flipTrue σ x.1 j')) = fun j' => signVal (σ x.1 j') := by
          funext j'; simp [flipTrue, hs]
        rw [hfn]
      simp only [hreq, hnp, hnn, ite_false]
  set P_t := ∑ σ ∈ Finset.univ.filter (fun σ : SignMat S A => σ s j = true),
      priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d
  set P_f := ∑ σ ∈ Finset.univ.filter (fun σ : SignMat S A => σ s j = false),
      priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d
  have hP_sum : P_t + P_f = marginalLogProb hS hA hη hC hΔ0 d := by
    unfold marginalLogProb
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SignMat S A))
      (fun σ : SignMat S A => σ s j = true)
      (fun σ => priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d)
    have hneg : Finset.univ.filter (fun σ : SignMat S A => ¬ σ s j = true) =
        Finset.univ.filter (fun σ : SignMat S A => σ s j = false) := by
      ext σ; simp
    rw [hneg] at this
    exact this
  have hP_diff : P_t - P_f =
      ∑ σ : SignMat S A, priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * signVal (σ s j) := by
    have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (SignMat S A))
      (fun σ : SignMat S A => σ s j = true)
      (fun σ => priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * signVal (σ s j))).symm
    have hneg : Finset.univ.filter (fun σ : SignMat S A => ¬ σ s j = true) =
        Finset.univ.filter (fun σ : SignMat S A => σ s j = false) := by
      ext σ; simp
    rw [hneg] at this
    have ht : ∑ σ ∈ Finset.univ.filter (fun σ : SignMat S A => σ s j = true),
        priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * signVal (σ s j) = P_t := by
      apply Finset.sum_congr rfl
      intro σ hσ
      have h := (Finset.mem_filter.mp hσ).2
      simp [signVal, h]
    have hf : ∑ σ ∈ Finset.univ.filter (fun σ : SignMat S A => σ s j = false),
        priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * signVal (σ s j) = -P_f := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro σ hσ
      have h := (Finset.mem_filter.mp hσ).2
      simp [signVal, h]
    linarith
  have hP_cross : P_t * W_f = P_f * W_t := by
    have hPt_bij : P_t = ∑ σ ∈ Finset.univ.filter (fun σ : SignMat S A => σ s j = false),
        priorWeight S A * discLogProb hS hA hη hC hΔ0 (flipTrue σ) d := by
      symm
      refine Finset.sum_bij (fun σ _ => flipTrue σ) ?_ ?_ ?_ ?_
      · intro σ _; simp [flipTrue]
      · intro σ₁ h₁ σ₂ h₂ heq
        have h1f := (Finset.mem_filter.mp h₁).2
        have h2f := (Finset.mem_filter.mp h₂).2
        funext s' j'
        by_cases h : s' = s ∧ j' = j
        · rcases h with ⟨rfl, rfl⟩; rw [h1f, h2f]
        · have := congrFun (congrFun heq s') j'
          simp only [flipTrue, if_neg h] at this
          exact this
      · intro σ hσ
        have hσt := (Finset.mem_filter.mp hσ).2
        refine ⟨fun s' j' => if s' = s ∧ j' = j then false else σ s' j', ?_, ?_⟩
        · simp
        · funext s' j'
          by_cases h : s' = s ∧ j' = j
          · rcases h with ⟨rfl, rfl⟩; simp [flipTrue, hσt]
          · simp only [flipTrue, if_neg h]
      · intro _ _; rfl
    rw [hPt_bij, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ hσ
    have hσf := (Finset.mem_filter.mp hσ).2
    calc priorWeight S A * discLogProb hS hA hη hC hΔ0 (flipTrue σ) d * W_f
        = priorWeight S A * (discLogProb hS hA hη hC hΔ0 (flipTrue σ) d * W_f) := by ring
      _ = priorWeight S A * (discLogProb hS hA hη hC hΔ0 σ d * W_t) := by rw [hcross_σ σ hσf]
      _ = priorWeight S A * discLogProb hS hA hη hC hΔ0 σ d * W_t := by ring
  have hpost_eq : posteriorSign hS hA hη hC hΔ0 d s j = (W_t - W_f) / (W_t + W_f) := by
    unfold posteriorSign
    rw [← hP_diff, ← hP_sum]
    rw [div_eq_div_iff (by linarith) (by linarith)]
    linarith [hP_cross]
  set x := (1 / 2 : ℝ) * Real.log ((1 + 2 * Δ) / (1 - 2 * Δ)) * signedExc d s j
  have htanh_eq : (W_t - W_f) / (W_t + W_f) = tanh x := by
    set u := (1 + 2 * Δ) / (1 - 2 * Δ)
    have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
    have hu_eq : u = (1 / 2 + Δ) / (1 / 2 - Δ) := by
      simp only [u]; field_simp [show (1 - 2 * Δ) ≠ 0 by linarith, show (1 / 2 - Δ) ≠ 0 by linarith]
    have hexp2x : Real.exp (2 * x) = W_t / W_f := by
      have h2x : 2 * x = (posCnt d s j : ℝ) * Real.log u - (negCnt d s j : ℝ) * Real.log u := by
        simp only [x, u, signedExc]; ring
      rw [h2x, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hu_pos, hu_eq,
        div_pow, div_pow]
      simp only [W_t, W_f]
      have h1 : 1 / 2 + Δ ≠ 0 := by linarith
      have h2 : 1 / 2 - Δ ≠ 0 := by linarith
      field_simp [pow_ne_zero _ h1, pow_ne_zero _ h2]
    unfold tanh
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hscale : (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) =
        (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
      have h2e : Real.exp (2 * x) = Real.exp x * Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      rw [h2e, hinv]
      have hd1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
      have hd2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
      field_simp [hexp_pos.ne', hd1, hd2]
    rw [hscale, hexp2x]
    field_simp [hWf_pos.ne', show W_t + W_f ≠ 0 by linarith, show W_t / W_f + 1 ≠ 0 by positivity]
  rw [hpost_eq, htanh_eq]
  have h1 := abs_tanh_le_abs x
  have h2 : 0 ≤ (1 / 2 : ℝ) * Real.log ((1 + 2 * Δ) / (1 - 2 * Δ)) := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    linarith
  have h3 := half_log_ratio_le hΔ0 hΔ1
  have habs_x : |x| = ((1 / 2 : ℝ) * Real.log ((1 + 2 * Δ) / (1 - 2 * Δ))) * |signedExc d s j| := by
    simp only [x, abs_mul, abs_of_nonneg h2]
  rw [habs_x] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))

-- Binomial Chernoff bound on pairCnt d s j.

lemma chernoff_pairCnt_bound {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    {η C : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C)
    (σ : SignMat S A) (s : Fin S) (j : Fin (pairCountOf A)) :
    ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n => KBar n S A C < (pairCnt d s j : ℝ)),
      discLogProb hS hA hη hC (deltaHard_bounds hS hA hn hC).1 σ d ≤ 1 / (8 * (pairCountOf A : ℝ)) := by
  set Δ := deltaHard n S A C
  have hΔ := deltaHard_bounds hS hA hn hC
  have hΔ1 : Δ ≤ 1 / 4 := hΔ.2.le
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hm : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  set q := pHard η C Δ / ((S : ℝ) * (pairCountOf A : ℝ))
  have hsingle_mgf : ∑ x : DiscSample S A,
      discSampleProb hS hA hη hC hΔ.1 σ x * (if hitPair s j x then (2 : ℝ) else 1) = 1 + q := by
    have hsplit : ∑ x : DiscSample S A,
        discSampleProb hS hA hη hC hΔ.1 σ x * (if hitPair s j x then (2 : ℝ) else 1) =
        (∑ x : DiscSample S A, discSampleProb hS hA hη hC hΔ.1 σ x) +
        ∑ x : DiscSample S A, if hitPair s j x then discSampleProb hS hA hη hC hΔ.1 σ x else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    rw [hsplit, sum_discSampleProb hS hA hη hC hΔ.1 σ]
    congr 1
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Fintype.sum_prod_type]
      set a0 : Fin A := ⟨2 * j.1, by have := two_mul_pairCountOf_lt hA; omega⟩
      set a1 : Fin A := ⟨2 * j.1 + 1, by have := two_mul_pairCountOf_lt hA; omega⟩
      have ha_ne : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
      have hterm : ∀ a : Fin A, (∑ r : Bool,
          if hitPair s j (s, a, r) then discSampleProb hS hA hη hC hΔ.1 σ (s, a, r) else 0) =
          if a = a0 ∨ a = a1 then (S : ℝ)⁻¹ * (pHard η C Δ / (2 * (pairCountOf A : ℝ))) else 0 := by
        intro a
        by_cases ha : a = a0 ∨ a = a1
        · rw [if_pos ha, Fintype.sum_bool]
          have hh : ∀ r : Bool, hitPair s j (s, a, r) := fun _ => by
            unfold hitPair; refine ⟨rfl, ?_⟩
            rcases ha with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          simp only [hh, ite_true]
          unfold discSampleProb condRewardProb
          have hb_eq : (bHardContext hA hη hC hΔ.1).1 a = pHard η C Δ / (2 * (pairCountOf A : ℝ)) := by
            change (if a.1 < 2 * pairCountOf A then _ else _) = _
            rw [if_pos (by rcases ha with rfl | rfl <;> dsimp [a0, a1] <;> omega)]
          have hρ_eq : (rhoHard S hS).1 s = (S : ℝ)⁻¹ := rfl
          simp only [hb_eq, hρ_eq, ite_true, Bool.false_eq_true, ite_false]
          ring
        · rw [if_neg ha]
          apply Finset.sum_eq_zero
          intro r _
          have hnh : ¬ hitPair s j (s, a, r) := by
            unfold hitPair
            rintro ⟨_, h1 | h2⟩
            · exact ha (Or.inl (Fin.ext h1))
            · exact ha (Or.inr (Fin.ext h2))
          rw [if_neg hnh]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun a : Fin A => a = a0 ∨ a = a1) = {a0, a1} := by
        ext a; simp
      rw [hfilt, Finset.sum_pair ha_ne]
      simp only [q]
      field_simp [hSr.ne', hm.ne']
      ring
    · intro s' _ hne
      apply Finset.sum_eq_zero
      intro p _
      have hnh : ¬ hitPair s j (s', p) := fun h => hne h.1
      rw [if_neg hnh]
    · intro h; exact absurd (Finset.mem_univ s) h
  have hmgf : ∑ d : DiscLog S A n, discLogProb hS hA hη hC hΔ.1 σ d * (2 : ℝ) ^ pairCnt d s j =
      (1 + q) ^ n := by
    have hpow_eq : ∀ d : DiscLog S A n,
        (2 : ℝ) ^ pairCnt d s j = ∏ i : Fin n, if hitPair s j (d i) then (2 : ℝ) else 1 := by
      intro d
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    simp_rw [hpow_eq]
    unfold discLogProb
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : DiscSample S A) =>
      discSampleProb hS hA hη hC hΔ.1 σ x * (if hitPair s j x then (2 : ℝ) else 1))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsingle_mgf]
  have hq_le : (n : ℝ) * q ≤ muBar n S A C := by
    simp only [q, muBar]
    have hp := (pHard_bounds hη hC hΔ.1).2
    have hC0 : 0 < C := by linarith
    have h1 : pHard η C Δ / ((S : ℝ) * (pairCountOf A : ℝ)) ≤
        (2 / C) / ((S : ℝ) * (pairCountOf A : ℝ)) :=
      div_le_div_of_nonneg_right hp.le (by positivity)
    have h2 : (n : ℝ) * ((2 / C) / ((S : ℝ) * (pairCountOf A : ℝ))) =
        2 * (n : ℝ) / (C * (S : ℝ) * (pairCountOf A : ℝ)) := by
      field_simp [hC0.ne', hSr.ne', hm.ne']
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmgf_le : (1 + q) ^ n ≤ Real.exp (muBar n S A C) := by
    have h1 : 1 + q ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
    have hq_nn : 0 ≤ q := div_nonneg (pHard_mem_Ioo hη hC hΔ.1).1.le (by positivity)
    calc (1 + q) ^ n ≤ (Real.exp q) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = Real.exp ((n : ℝ) * q) := (Real.exp_nat_mul q n).symm
      _ ≤ Real.exp (muBar n S A C) := Real.exp_le_exp.mpr hq_le
  have hmarkov : Real.exp (Real.log 2 * KBar n S A C) *
      ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n => KBar n S A C < (pairCnt d s j : ℝ)),
        discLogProb hS hA hη hC hΔ.1 σ d ≤ Real.exp (muBar n S A C) := by
    rw [Finset.mul_sum]
    calc ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n => KBar n S A C < (pairCnt d s j : ℝ)),
            Real.exp (Real.log 2 * KBar n S A C) * discLogProb hS hA hη hC hΔ.1 σ d
        ≤ ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n => KBar n S A C < (pairCnt d s j : ℝ)),
            discLogProb hS hA hη hC hΔ.1 σ d * (2 : ℝ) ^ pairCnt d s j := by
          apply Finset.sum_le_sum
          intro d hd
          have hgt : KBar n S A C < (pairCnt d s j : ℝ) := (Finset.mem_filter.mp hd).2
          have hexp_le : Real.exp (Real.log 2 * KBar n S A C) ≤ (2 : ℝ) ^ pairCnt d s j := by
            have h2p : (2 : ℝ) ^ pairCnt d s j = Real.exp (Real.log 2 * (pairCnt d s j : ℝ)) := by
              rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
            rw [h2p]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le (Real.log_nonneg (by norm_num)))
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hexp_le (discLogProb_nonneg hS hA hη hC hΔ.1 hΔ1 σ d)
      _ ≤ ∑ d : DiscLog S A n, discLogProb hS hA hη hC hΔ.1 σ d * (2 : ℝ) ^ pairCnt d s j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d _ _ => ?_)
          exact mul_nonneg (discLogProb_nonneg hS hA hη hC hΔ.1 hΔ1 σ d) (by positivity)
      _ = (1 + q) ^ n := hmgf
      _ ≤ Real.exp (muBar n S A C) := hmgf_le
  have hlog2 : (2 : ℝ) < 3 * Real.log 2 := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
    linarith [log_eight_gt_two]
  have hexp_diff : muBar n S A C - Real.log 2 * KBar n S A C ≤ -(Lm A) := by
    unfold KBar
    have hmu_nn : 0 ≤ muBar n S A C := by unfold muBar; positivity
    have hLm_pos : 0 < Lm A := lt_trans (by norm_num) (Lm_gt_two hA)
    nlinarith
  have hdiv : ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n => KBar n S A C < (pairCnt d s j : ℝ)),
      discLogProb hS hA hη hC hΔ.1 σ d ≤ Real.exp (muBar n S A C - Real.log 2 * KBar n S A C) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmarkov
  calc ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n => KBar n S A C < (pairCnt d s j : ℝ)),
        discLogProb hS hA hη hC hΔ.1 σ d
      ≤ Real.exp (-(Lm A)) := le_trans hdiv (Real.exp_le_exp.mpr hexp_diff)
    _ = 1 / (8 * (pairCountOf A : ℝ)) := by
        unfold Lm
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]

-- Conditional Hoeffding bound on signedExc d s j.

lemma hoeffding_signedExc_bound {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    {η C : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C)
    (σ : SignMat S A) (s : Fin S) (j : Fin (pairCountOf A)) :
    let Δ := deltaHard n S A C
    have hΔ := deltaHard_bounds hS hA hn hC
    ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n =>
        Real.sqrt (2 * (pairCnt d s j : ℝ) * Lm A) <
          |signedExc d s j - 2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ)|),
      discLogProb hS hA hη hC hΔ.1 σ d ≤ 1 / (4 * (pairCountOf A : ℝ)) := by
  intro Δ hΔ
  have hΔ1 : Δ ≤ 1 / 4 := hΔ.2.le
  have hm : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  have hLm_pos : 0 < Lm A := lt_trans (by norm_num) (Lm_gt_two hA)
  let zipLog : (Fin n → Fin S × Fin A) × (Fin n → Bool) → DiscLog S A n :=
    fun p i => ((p.1 i).1, (p.1 i).2, p.2 i)
  let saProb : (Fin n → Fin S × Fin A) → ℝ := fun sa =>
    ∏ i : Fin n, (rhoHard S hS).1 (sa i).1 * (bHardContext hA hη hC hΔ.1).1 (sa i).2
  let rbProb : (Fin n → Fin S × Fin A) → (Fin n → Bool) → ℝ := fun sa rb =>
    ∏ i : Fin n, condRewardProb Δ σ (sa i).1 (sa i).2 (rb i)
  have hsaProb_nn : ∀ sa, 0 ≤ saProb sa := fun sa =>
    Finset.prod_nonneg (fun i _ => mul_nonneg ((rhoHard S hS).2.1 _).le
      ((bHardContext hA hη hC hΔ.1).2.1 _).le)
  have hrbProb_nn : ∀ sa rb, 0 ≤ rbProb sa rb := fun sa rb =>
    Finset.prod_nonneg (fun i _ => condRewardProb_nonneg hΔ.1 hΔ1 σ _ _ _)
  have hsaProb_sum : ∑ sa : Fin n → Fin S × Fin A, saProb sa = 1 := by
    simp only [saProb]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Fin S × Fin A) =>
      (rhoHard S hS).1 x.1 * (bHardContext hA hη hC hΔ.1).1 x.2)]
    have h1 : ∑ x : Fin S × Fin A, (rhoHard S hS).1 x.1 * (bHardContext hA hη hC hΔ.1).1 x.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (bHardContext hA hη hC hΔ.1).2.2, mul_one]
      exact (rhoHard S hS).2.2
    simp [h1]
  have hfac : ∀ sa rb, discLogProb hS hA hη hC hΔ.1 σ (zipLog (sa, rb)) =
      saProb sa * rbProb sa rb := by
    intro sa rb
    unfold discLogProb discSampleProb
    simp only [zipLog, saProb, rbProb]
    rw [← Finset.prod_mul_distrib]
  have hcond_tail : ∀ sa : Fin n → Fin S × Fin A,
      ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
          Real.sqrt (2 * (pairCnt (zipLog (sa, rb)) s j : ℝ) * Lm A) <
            |signedExc (zipLog (sa, rb)) s j -
              2 * signVal (σ s j) * Δ * (pairCnt (zipLog (sa, rb)) s j : ℝ)|),
        rbProb sa rb ≤ 1 / (4 * (pairCountOf A : ℝ)) := by
    intro sa
    let isPairSA : Fin S × Fin A → Prop := fun x =>
      x.1 = s ∧ (x.2.1 = 2 * j.1 ∨ x.2.1 = 2 * j.1 + 1)
    set k := (Finset.univ.filter (fun i : Fin n => isPairSA (sa i))).card
    have hpc_eq : ∀ rb, pairCnt (zipLog (sa, rb)) s j = k := fun rb => by
      unfold pairCnt
      congr 1
      ext i
      simp [zipLog, hitPair, isPairSA]
    simp_rw [hpc_eq]
    by_cases hk0 : k = 0
    · have hempty : Finset.univ.filter (fun rb : Fin n → Bool =>
          Real.sqrt (2 * (k : ℝ) * Lm A) <
            |signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)|) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro rb _
        have hnone : ∀ i : Fin n, ¬ isPairSA (sa i) := by
          intro i hi
          have hpos : 0 < k := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          omega
        have hY0 : signedExc (zipLog (sa, rb)) s j = 0 := by
          rw [signedExc_eq_sum]
          apply Finset.sum_eq_zero
          intro i _
          have hnp : ¬ hitPos s j (zipLog (sa, rb) i) := fun h => by
            apply hnone i; refine ⟨h.1, ?_⟩
            rcases h.2 with ⟨ha, _⟩ | ⟨ha, _⟩
            · exact Or.inl ha
            · exact Or.inr ha
          have hnn : ¬ hitNeg s j (zipLog (sa, rb) i) := fun h => by
            apply hnone i; refine ⟨h.1, ?_⟩
            rcases h.2 with ⟨ha, _⟩ | ⟨ha, _⟩
            · exact Or.inl ha
            · exact Or.inr ha
          simp [hnp, hnn]
        rw [hk0, hY0]
        simp
      rw [hempty, Finset.sum_empty]
      positivity
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
      have hmgf_cond : ∀ t : ℝ,
          ∑ rb : Fin n → Bool, rbProb sa rb *
            Real.exp (t * (signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))) ≤
          Real.exp ((k : ℝ) * t ^ 2 / 2) := by
        intro t
        have hstep_sum : ∀ rb : Fin n → Bool,
            signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ) =
            ∑ i : Fin n, if isPairSA (sa i) then
              (if hitPos s j (zipLog (sa, rb) i) then (1 : ℝ) else -1) - 2 * signVal (σ s j) * Δ
              else 0 := by
          intro rb
          rw [signedExc_eq_sum]
          have hk_sum : 2 * signVal (σ s j) * Δ * (k : ℝ) =
              ∑ i : Fin n, if isPairSA (sa i) then 2 * signVal (σ s j) * Δ else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hk_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hp : isPairSA (sa i)
          · simp only [hp, ite_true]
            by_cases hpos : hitPos s j (zipLog (sa, rb) i)
            · simp only [hpos, ite_true]
            · have hneg : hitNeg s j (zipLog (sa, rb) i) := by
                unfold hitNeg; refine ⟨hp.1, ?_⟩
                rcases hp.2 with he | ho
                · cases hrb : rb i
                  · exact Or.inl ⟨he, hrb⟩
                  · exact False.elim (hpos ⟨hp.1, Or.inl ⟨he, hrb⟩⟩)
                · cases hrb : rb i
                  · exact False.elim (hpos ⟨hp.1, Or.inr ⟨ho, hrb⟩⟩)
                  · exact Or.inr ⟨ho, hrb⟩
              simp only [hpos, hneg, ite_false, ite_true]
          · simp only [hp, ite_false]
            have hnp : ¬ hitPos s j (zipLog (sa, rb) i) := fun h => by
              apply hp; refine ⟨h.1, ?_⟩; rcases h.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact Or.inl ha; exact Or.inr ha]
            have hnn : ¬ hitNeg s j (zipLog (sa, rb) i) := fun h => by
              apply hp; refine ⟨h.1, ?_⟩; rcases h.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> [exact Or.inl ha; exact Or.inr ha]
            simp [hnp, hnn]
        have hprod_term : ∀ rb : Fin n → Bool,
            rbProb sa rb *
              Real.exp (t * (signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))) =
            ∏ i : Fin n, condRewardProb Δ σ (sa i).1 (sa i).2 (rb i) *
              (if isPairSA (sa i) then
                Real.exp (t * ((if hitPos s j ((sa i).1, (sa i).2, rb i) then (1 : ℝ) else -1) -
                  2 * signVal (σ s j) * Δ))
               else 1) := by
          intro rb
          rw [hstep_sum rb, Finset.mul_sum, Real.exp_sum]
          simp only [rbProb, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          by_cases hp : isPairSA (sa i)
          · simp only [hp, ite_true, zipLog]
          · simp only [hp, ite_false, mul_zero, Real.exp_zero]
        simp_rw [hprod_term]
        rw [← Fintype.prod_sum (fun (i : Fin n) (r : Bool) =>
          condRewardProb Δ σ (sa i).1 (sa i).2 r *
            (if isPairSA (sa i) then
              Real.exp (t * ((if hitPos s j ((sa i).1, (sa i).2, r) then (1 : ℝ) else -1) -
                2 * signVal (σ s j) * Δ))
             else 1))]
        have hfactor_le : ∀ i : Fin n,
            ∑ r : Bool, condRewardProb Δ σ (sa i).1 (sa i).2 r *
              (if isPairSA (sa i) then
                Real.exp (t * ((if hitPos s j ((sa i).1, (sa i).2, r) then (1 : ℝ) else -1) -
                  2 * signVal (σ s j) * Δ))
               else 1) ≤
            if isPairSA (sa i) then Real.exp (t ^ 2 / 2) else 1 := by
          intro i
          by_cases hp : isPairSA (sa i)
          · rw [if_pos hp, Fintype.sum_bool]
            simp only [hp, ite_true]
            set peff := 1 / 2 + signVal (σ s j) * Δ
            have hpeff0 : 0 ≤ peff := by
              have := neg_one_le_signVal (σ s j); simp only [peff]; nlinarith [hΔ.1, hΔ1]
            have hpeff1 : peff ≤ 1 := by
              have := signVal_le_one (σ s j); simp only [peff]; nlinarith [hΔ.1, hΔ1]
            have hmgf1 := hoeffding_bernoulli_mgf (p := peff) (t := t) hpeff0 hpeff1
            have h2p : 2 * peff - 1 = 2 * signVal (σ s j) * Δ := by simp only [peff]; ring
            rw [h2p] at hmgf1
            have hs_eq : (sa i).1 = s := hp.1
            rcases hp.2 with he | ho
            · have hlt : (sa i).2.1 < 2 * pairCountOf A := by omega
              have hmod : (sa i).2.1 % 2 = 0 := by omega
              have hdiv : (⟨(sa i).2.1 / 2, by omega⟩ : Fin (pairCountOf A)) = j := Fin.ext (by dsimp; omega)
              have hr_val : pairReward A Δ (fun j' => signVal (σ (sa i).1 j')) (sa i).2 = peff := by
                unfold pairReward; rw [dif_pos hlt, if_pos hmod, hdiv, hs_eq]
                simp only [peff]; ring
              have hpt : hitPos s j ((sa i).1, (sa i).2, true) := ⟨hs_eq, Or.inl ⟨he, rfl⟩⟩
              have hpf : ¬ hitPos s j ((sa i).1, (sa i).2, false) := by unfold hitPos; simp [hs_eq, he]
              unfold condRewardProb
              simp only [hr_val, hpt, hpf, ite_true, Bool.false_eq_true, ite_false]
              exact hmgf1
            · have hlt : (sa i).2.1 < 2 * pairCountOf A := by omega
              have hmod : ¬ (sa i).2.1 % 2 = 0 := by omega
              have hdiv : (⟨(sa i).2.1 / 2, by omega⟩ : Fin (pairCountOf A)) = j := Fin.ext (by dsimp; omega)
              have hr_val : pairReward A Δ (fun j' => signVal (σ (sa i).1 j')) (sa i).2 = 1 - peff := by
                unfold pairReward; rw [dif_pos hlt, if_neg hmod, hdiv, hs_eq]
                simp only [peff]; ring
              have hpf : hitPos s j ((sa i).1, (sa i).2, false) := ⟨hs_eq, Or.inr ⟨ho, rfl⟩⟩
              have hpt : ¬ hitPos s j ((sa i).1, (sa i).2, true) := by unfold hitPos; simp [hs_eq, ho]
              unfold condRewardProb
              simp only [hr_val, hpt, hpf, ite_true, Bool.false_eq_true, ite_false]
              have h1m : 1 - (1 - peff) = peff := by ring
              rw [h1m, add_comm]
              exact hmgf1
          · rw [if_neg hp, Fintype.sum_bool]
            unfold condRewardProb
            simp only [hp, ite_false, ite_true, Bool.false_eq_true, mul_one]
            linarith
        have hfactor_nn : ∀ i : Fin n,
            0 ≤ ∑ r : Bool, condRewardProb Δ σ (sa i).1 (sa i).2 r *
              (if isPairSA (sa i) then
                Real.exp (t * ((if hitPos s j ((sa i).1, (sa i).2, r) then (1 : ℝ) else -1) -
                  2 * signVal (σ s j) * Δ))
               else 1) := fun i =>
          Finset.sum_nonneg (fun r _ => mul_nonneg (condRewardProb_nonneg hΔ.1 hΔ1 σ _ _ r)
            (by split_ifs <;> positivity))
        calc ∏ i : Fin n, ∑ r : Bool, condRewardProb Δ σ (sa i).1 (sa i).2 r *
                (if isPairSA (sa i) then
                  Real.exp (t * ((if hitPos s j ((sa i).1, (sa i).2, r) then (1 : ℝ) else -1) -
                    2 * signVal (σ s j) * Δ))
                 else 1)
            ≤ ∏ i : Fin n, if isPairSA (sa i) then Real.exp (t ^ 2 / 2) else 1 :=
              Finset.prod_le_prod (fun i _ => hfactor_nn i) (fun i _ => hfactor_le i)
          _ = Real.exp ((k : ℝ) * t ^ 2 / 2) := by
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
                ← Real.exp_nat_mul]
              congr 1; ring
      set thresh := Real.sqrt (2 * (k : ℝ) * Lm A)
      set t0 := Real.sqrt (2 * Lm A / (k : ℝ))
      have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr (by positivity)
      have hkt0 : (k : ℝ) * t0 ^ 2 / 2 - t0 * thresh = -(Lm A) := by
        have h1 : t0 ^ 2 = 2 * Lm A / (k : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : t0 * thresh = 2 * Lm A := by
          simp only [t0, thresh]
          rw [← Real.sqrt_mul (by positivity)]
          have heq : 2 * Lm A / (k : ℝ) * (2 * (k : ℝ) * Lm A) = (2 * Lm A) ^ 2 := by
            field_simp [hk_pos.ne']
          rw [heq, Real.sqrt_sq (by linarith)]
        rw [h1, h2]
        field_simp [hk_pos.ne']
        ring
      have htail_pos : ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
            thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)),
          rbProb sa rb ≤ 1 / (8 * (pairCountOf A : ℝ)) := by
        have hm1 : Real.exp (t0 * thresh) *
            ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
              thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)),
              rbProb sa rb ≤ Real.exp ((k : ℝ) * t0 ^ 2 / 2) := by
          rw [Finset.mul_sum]
          calc _ ≤ ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
                  thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)),
                  rbProb sa rb * Real.exp (t0 * (signedExc (zipLog (sa, rb)) s j -
                    2 * signVal (σ s j) * Δ * (k : ℝ))) := by
                apply Finset.sum_le_sum
                intro rb hrb
                have hgt := (Finset.mem_filter.mp hrb).2
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgt.le ht0_pos.le))
                  (hrbProb_nn sa rb)
            _ ≤ ∑ rb : Fin n → Bool, rbProb sa rb * Real.exp (t0 * (signedExc (zipLog (sa, rb)) s j -
                  2 * signVal (σ s j) * Δ * (k : ℝ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun rb _ _ => mul_nonneg (hrbProb_nn sa rb) (Real.exp_pos _).le)
            _ ≤ Real.exp ((k : ℝ) * t0 ^ 2 / 2) := hmgf_cond t0
        calc ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
                thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)),
              rbProb sa rb
            ≤ Real.exp ((k : ℝ) * t0 ^ 2 / 2 - t0 * thresh) := by
              rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hm1
          _ = Real.exp (-(Lm A)) := by rw [hkt0]
          _ = 1 / (8 * (pairCountOf A : ℝ)) := by
              unfold Lm; rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
      have htail_neg : ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
            thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))),
          rbProb sa rb ≤ 1 / (8 * (pairCountOf A : ℝ)) := by
        have hm1 : Real.exp (t0 * thresh) *
            ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
              thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))),
              rbProb sa rb ≤ Real.exp ((k : ℝ) * (-t0) ^ 2 / 2) := by
          rw [Finset.mul_sum]
          calc _ ≤ ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
                  thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))),
                  rbProb sa rb * Real.exp ((-t0) * (signedExc (zipLog (sa, rb)) s j -
                    2 * signVal (σ s j) * Δ * (k : ℝ))) := by
                apply Finset.sum_le_sum
                intro rb hrb
                have hgt := (Finset.mem_filter.mp hrb).2
                rw [mul_comm]
                have hexp_le : t0 * thresh ≤
                    (-t0) * (signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)) := by
                  have := mul_le_mul_of_nonneg_left hgt.le ht0_pos.le
                  linarith
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (hrbProb_nn sa rb)
            _ ≤ ∑ rb : Fin n → Bool, rbProb sa rb * Real.exp ((-t0) * (signedExc (zipLog (sa, rb)) s j -
                  2 * signVal (σ s j) * Δ * (k : ℝ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun rb _ _ => mul_nonneg (hrbProb_nn sa rb) (Real.exp_pos _).le)
            _ ≤ Real.exp ((k : ℝ) * (-t0) ^ 2 / 2) := hmgf_cond (-t0)
        rw [neg_sq] at hm1
        calc ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
                thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))),
              rbProb sa rb
            ≤ Real.exp ((k : ℝ) * t0 ^ 2 / 2 - t0 * thresh) := by
              rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hm1
          _ = Real.exp (-(Lm A)) := by rw [hkt0]
          _ = 1 / (8 * (pairCountOf A : ℝ)) := by
              unfold Lm; rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
      have hsub : Finset.univ.filter (fun rb : Fin n → Bool =>
            thresh < |signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)|) ⊆
          (Finset.univ.filter (fun rb : Fin n → Bool =>
            thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))) ∪
          (Finset.univ.filter (fun rb : Fin n → Bool =>
            thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)))) := by
        intro rb hrb
        have hlt := (Finset.mem_filter.mp hrb).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases lt_abs.mp hlt with h1 | h2
        · exact Or.inl ⟨Finset.mem_univ rb, h1⟩
        · exact Or.inr ⟨Finset.mem_univ rb, h2⟩
      calc ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
              thresh < |signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)|),
            rbProb sa rb
          ≤ ∑ rb ∈ (Finset.univ.filter (fun rb : Fin n → Bool =>
              thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))) ∪
            (Finset.univ.filter (fun rb : Fin n → Bool =>
              thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)))),
            rbProb sa rb :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun rb _ _ => hrbProb_nn sa rb)
        _ ≤ (∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
              thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)),
              rbProb sa rb) +
            (∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
              thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))),
              rbProb sa rb) := by
            have hu := Finset.sum_union_inter
              (s₁ := Finset.univ.filter (fun rb : Fin n → Bool =>
                thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)))
              (s₂ := Finset.univ.filter (fun rb : Fin n → Bool =>
                thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))))
              (f := rbProb sa)
            have hi : 0 ≤ ∑ rb ∈ (Finset.univ.filter (fun rb : Fin n → Bool =>
                thresh < signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ))) ∩
              (Finset.univ.filter (fun rb : Fin n → Bool =>
                thresh < -(signedExc (zipLog (sa, rb)) s j - 2 * signVal (σ s j) * Δ * (k : ℝ)))),
              rbProb sa rb := Finset.sum_nonneg (fun rb _ => hrbProb_nn sa rb)
            linarith
        _ ≤ 1 / (8 * (pairCountOf A : ℝ)) + 1 / (8 * (pairCountOf A : ℝ)) :=
            add_le_add htail_pos htail_neg
        _ = 1 / (4 * (pairCountOf A : ℝ)) := by field_simp [hm.ne']; ring
  -- Reindex sum over DiscLog S A n via zipLog
  have hsum_eq : ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n =>
        Real.sqrt (2 * (pairCnt d s j : ℝ) * Lm A) <
          |signedExc d s j - 2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ)|),
        discLogProb hS hA hη hC hΔ.1 σ d =
      ∑ sa : Fin n → Fin S × Fin A, saProb sa *
        ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
          Real.sqrt (2 * (pairCnt (zipLog (sa, rb)) s j : ℝ) * Lm A) <
            |signedExc (zipLog (sa, rb)) s j -
              2 * signVal (σ s j) * Δ * (pairCnt (zipLog (sa, rb)) s j : ℝ)|),
          rbProb sa rb := by
    let P : DiscLog S A n → Prop := fun d =>
      Real.sqrt (2 * (pairCnt d s j : ℝ) * Lm A) <
        |signedExc d s j - 2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ)|
    have h1 : ∑ d ∈ Finset.univ.filter P, discLogProb hS hA hη hC hΔ.1 σ d =
        ∑ d : DiscLog S A n, if P d then discLogProb hS hA hη hC hΔ.1 σ d else 0 := by
      rw [Finset.sum_filter]
    have h2 : ∑ sa : Fin n → Fin S × Fin A, saProb sa *
          ∑ rb ∈ Finset.univ.filter (fun rb => P (zipLog (sa, rb))), rbProb sa rb =
        ∑ p : (Fin n → Fin S × Fin A) × (Fin n → Bool),
          if P (zipLog p) then discLogProb hS hA hη hC hΔ.1 σ (zipLog p) else 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro sa _
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro rb _
      split_ifs
      · exact (hfac sa rb).symm
      · rw [mul_zero]
    rw [h1, h2]
    symm
    refine Fintype.sum_equiv
      { toFun := zipLog
        invFun := fun d => (fun i => ((d i).1, (d i).2.1), fun i => (d i).2.2)
        left_inv := fun p => by cases p; rfl
        right_inv := fun d => by funext i; simp only [zipLog] } _ _ (fun _ => rfl)
  rw [hsum_eq]
  calc ∑ sa : Fin n → Fin S × Fin A, saProb sa *
          ∑ rb ∈ Finset.univ.filter (fun rb : Fin n → Bool =>
            Real.sqrt (2 * (pairCnt (zipLog (sa, rb)) s j : ℝ) * Lm A) <
              |signedExc (zipLog (sa, rb)) s j -
                2 * signVal (σ s j) * Δ * (pairCnt (zipLog (sa, rb)) s j : ℝ)|),
            rbProb sa rb
      ≤ ∑ sa : Fin n → Fin S × Fin A, saProb sa * (1 / (4 * (pairCountOf A : ℝ))) :=
        Finset.sum_le_sum (fun sa _ => mul_le_mul_of_nonneg_left (hcond_tail sa) (hsaProb_nn sa))
    _ = 1 / (4 * (pairCountOf A : ℝ)) := by rw [← Finset.sum_mul, hsaProb_sum, one_mul]

lemma good_posterior_prob_ge {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    {η C : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) (s : Fin S) :
    (5 / 8 : ℝ) ≤
      ∑ d ∈ Finset.univ.filter (fun d : DiscLog S A n =>
        ∀ j : Fin (pairCountOf A), |posteriorSign hS hA hη hC (deltaHard_bounds hS hA hn hC).1 d s j| ≤ 1 / 2),
        marginalLogProb hS hA hη hC (deltaHard_bounds hS hA hn hC).1 d := by
  set Δ := deltaHard n S A C
  have hΔ := deltaHard_bounds hS hA hn hC
  have hΔ1 : Δ ≤ 1 / 4 := hΔ.2.le
  have hm : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  have hLm2 : 2 < Lm A := Lm_gt_two hA
  have hKB_pos : 0 < KBar n S A C := by
    unfold KBar muBar
    have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
    have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hmu : 0 ≤ 2 * (n : ℝ) / (C * (S : ℝ) * (pairCountOf A : ℝ)) := by positivity
    linarith
  set goodSet := Finset.univ.filter (fun d : DiscLog S A n =>
    ∀ j : Fin (pairCountOf A), |posteriorSign hS hA hη hC hΔ.1 d s j| ≤ 1 / 2)
  have hper_σ : ∀ σ : SignMat S A,
      (5 / 8 : ℝ) ≤ ∑ d ∈ goodSet, discLogProb hS hA hη hC hΔ.1 σ d := by
    intro σ
    let badC : Fin (pairCountOf A) → Finset (DiscLog S A n) := fun j =>
      Finset.univ.filter (fun d => KBar n S A C < (pairCnt d s j : ℝ))
    let badH : Fin (pairCountOf A) → Finset (DiscLog S A n) := fun j =>
      Finset.univ.filter (fun d =>
        Real.sqrt (2 * (pairCnt d s j : ℝ) * Lm A) <
          |signedExc d s j - 2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ)|)
    set badAll := (Finset.univ.biUnion badC) ∪ (Finset.univ.biUnion badH)
    have hunion_le : ∀ (U V : Finset (DiscLog S A n)),
        ∑ d ∈ U ∪ V, discLogProb hS hA hη hC hΔ.1 σ d ≤
          (∑ d ∈ U, discLogProb hS hA hη hC hΔ.1 σ d) + ∑ d ∈ V, discLogProb hS hA hη hC hΔ.1 σ d := by
      intro U V
      have h := Finset.sum_union_inter (s₁ := U) (s₂ := V)
        (f := fun d => discLogProb hS hA hη hC hΔ.1 σ d)
      have hinter : 0 ≤ ∑ d ∈ U ∩ V, discLogProb hS hA hη hC hΔ.1 σ d :=
        Finset.sum_nonneg (fun d _ => discLogProb_nonneg hS hA hη hC hΔ.1 hΔ1 σ d)
      linarith
    have hbiUnion_le : ∀ (ι : Finset (Fin (pairCountOf A)))
        (F : Fin (pairCountOf A) → Finset (DiscLog S A n)),
        ∑ d ∈ ι.biUnion F, discLogProb hS hA hη hC hΔ.1 σ d ≤
          ∑ j ∈ ι, ∑ d ∈ F j, discLogProb hS hA hη hC hΔ.1 σ d := by
      intro ι F
      induction ι using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact le_trans (hunion_le (F a) (t.biUnion F)) (add_le_add_left ih _)
    have hbad_le : ∑ d ∈ badAll, discLogProb hS hA hη hC hΔ.1 σ d ≤ 3 / 8 := by
      have h1 : ∑ d ∈ Finset.univ.biUnion badC, discLogProb hS hA hη hC hΔ.1 σ d ≤ 1 / 8 := by
        calc ∑ d ∈ Finset.univ.biUnion badC, discLogProb hS hA hη hC hΔ.1 σ d
            ≤ ∑ j : Fin (pairCountOf A), ∑ d ∈ badC j, discLogProb hS hA hη hC hΔ.1 σ d :=
              hbiUnion_le Finset.univ badC
          _ ≤ ∑ _j : Fin (pairCountOf A), (1 / (8 * (pairCountOf A : ℝ))) :=
              Finset.sum_le_sum (fun j _ => chernoff_pairCnt_bound hS hA hn hη hC σ s j)
          _ = 1 / 8 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm.ne']
      have h2 : ∑ d ∈ Finset.univ.biUnion badH, discLogProb hS hA hη hC hΔ.1 σ d ≤ 1 / 4 := by
        calc ∑ d ∈ Finset.univ.biUnion badH, discLogProb hS hA hη hC hΔ.1 σ d
            ≤ ∑ j : Fin (pairCountOf A), ∑ d ∈ badH j, discLogProb hS hA hη hC hΔ.1 σ d :=
              hbiUnion_le Finset.univ badH
          _ ≤ ∑ _j : Fin (pairCountOf A), (1 / (4 * (pairCountOf A : ℝ))) :=
              Finset.sum_le_sum (fun j _ => hoeffding_signedExc_bound hS hA hn hη hC σ s j)
          _ = 1 / 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm.ne']
      calc ∑ d ∈ badAll, discLogProb hS hA hη hC hΔ.1 σ d
          ≤ (∑ d ∈ Finset.univ.biUnion badC, discLogProb hS hA hη hC hΔ.1 σ d) +
            (∑ d ∈ Finset.univ.biUnion badH, discLogProb hS hA hη hC hΔ.1 σ d) :=
            hunion_le _ _
        _ ≤ 1 / 8 + 1 / 4 := add_le_add h1 h2
        _ = 3 / 8 := by norm_num
    have hcompl_sub : badAllᶜ ⊆ goodSet := by
      intro d hd
      rw [Finset.mem_compl] at hd
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ d, fun j => ?_⟩
      have hnotC : ¬ KBar n S A C < (pairCnt d s j : ℝ) := by
        intro hgt; apply hd
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ d, hgt⟩⟩)
      have hnotH : ¬ Real.sqrt (2 * (pairCnt d s j : ℝ) * Lm A) <
          |signedExc d s j - 2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ)| := by
        intro hgt; apply hd
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ d, hgt⟩⟩)
      push_neg at hnotC hnotH
      have hY_le : |signedExc d s j| ≤ 2 * Δ * KBar n S A C + Real.sqrt (2 * KBar n S A C * Lm A) := by
        have htri : |signedExc d s j| ≤
            |signedExc d s j - 2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ)| +
            |2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ)| := by
          have := abs_add_le (signedExc d s j - 2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ))
            (2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ))
          simpa using this
        have hmean_abs : |2 * signVal (σ s j) * Δ * (pairCnt d s j : ℝ)| ≤ 2 * Δ * KBar n S A C := by
          rw [abs_mul, abs_mul, abs_mul, signVal_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hΔ.1, abs_of_nonneg (Nat.cast_nonneg _)]
          nlinarith [hΔ.1]
        have hsqrt_le : Real.sqrt (2 * (pairCnt d s j : ℝ) * Lm A) ≤
            Real.sqrt (2 * KBar n S A C * Lm A) :=
          Real.sqrt_le_sqrt (by nlinarith)
        linarith
      have hpost_le := abs_posteriorSign_le hS hA hη hC hΔ.1 hΔ1 d s j
      have hKL_pos : 0 < KBar n S A C * Lm A := by positivity
      have hsqKL : Real.sqrt (KBar n S A C * Lm A) ^ 2 = KBar n S A C * Lm A := Real.sq_sqrt hKL_pos.le
      have hsqrt_prod : Real.sqrt (2 * KBar n S A C * Lm A) =
          Real.sqrt 2 * Real.sqrt (KBar n S A C * Lm A) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      have hterm1 : 3 * Δ * (2 * Δ * KBar n S A C) = 1 / (24 * Lm A) := by
        simp only [Δ, deltaHard]
        have hsq_ne : Real.sqrt (KBar n S A C * Lm A) ≠ 0 := (Real.sqrt_pos.mpr hKL_pos).ne'
        field_simp [hsq_ne, hLm2.ne', hKB_pos.ne']
        rw [hsqKL]; ring
      have hterm2 : 3 * Δ * Real.sqrt (2 * KBar n S A C * Lm A) = Real.sqrt 2 / 4 := by
        simp only [Δ, deltaHard]
        rw [hsqrt_prod]
        have hsq_ne : Real.sqrt (KBar n S A C * Lm A) ≠ 0 := (Real.sqrt_pos.mpr hKL_pos).ne'
        field_simp [hsq_ne]; ring
      have h1_lt : 1 / (24 * Lm A) < 1 / 48 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
        have h94 : (3 / 2 : ℝ) = Real.sqrt (9 / 4) := by
          rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h94]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hΔ0 : 0 < Δ := hΔ.1
      calc |posteriorSign hS hA hη hC hΔ.1 d s j|
          ≤ 3 * Δ * |signedExc d s j| := hpost_le
        _ ≤ 3 * Δ * (2 * Δ * KBar n S A C + Real.sqrt (2 * KBar n S A C * Lm A)) :=
            mul_le_mul_of_nonneg_left hY_le (by positivity)
        _ = 1 / (24 * Lm A) + Real.sqrt 2 / 4 := by rw [mul_add, hterm1, hterm2]
        _ ≤ 1 / 2 := by linarith
    have hcompl_sum : ∑ d ∈ badAllᶜ, discLogProb hS hA hη hC hΔ.1 σ d =
        1 - ∑ d ∈ badAll, discLogProb hS hA hη hC hΔ.1 σ d := by
      have hadd := Finset.sum_compl_add_sum badAll (fun d => discLogProb hS hA hη hC hΔ.1 σ d)
      rw [sum_discLogProb hS hA hη hC hΔ.1 σ] at hadd
      linarith
    have hsub_le : ∑ d ∈ badAllᶜ, discLogProb hS hA hη hC hΔ.1 σ d ≤
        ∑ d ∈ goodSet, discLogProb hS hA hη hC hΔ.1 σ d :=
      Finset.sum_le_sum_of_subset_of_nonneg hcompl_sub
        (fun d _ _ => discLogProb_nonneg hS hA hη hC hΔ.1 hΔ1 σ d)
    linarith
  unfold marginalLogProb
  rw [Finset.sum_comm]
  calc (5 / 8 : ℝ) = ∑ _σ : SignMat S A, priorWeight S A * (5 / 8) := by
        rw [← Finset.sum_mul, sum_priorWeight, one_mul]
    _ ≤ ∑ σ : SignMat S A, priorWeight S A * ∑ d ∈ goodSet, discLogProb hS hA hη hC hΔ.1 σ d :=
        Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hper_σ σ) (priorWeight_pos S A).le)
    _ = ∑ σ : SignMat S A, ∑ d ∈ goodSet, priorWeight S A * discLogProb hS hA hη hC hΔ.1 σ d :=
        Finset.sum_congr rfl (fun σ _ => Finset.mul_sum _ _ _)

-- Step 6: Algebraic assembly and Theorem 2 (Uniform Bayes-posterior lower bound).

lemma KBar_mul_Lm_le {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    {C : ℝ} (hC : 4 ≤ C) :
    KBar n S A C * Lm A ≤ 15 * (Lm A) ^ 2 * max 1 ((n : ℝ) / (C * (S : ℝ) * (A : ℝ))) := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hAr : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
  have h4m : (A : ℝ) ≤ 4 * (pairCountOf A : ℝ) := by exact_mod_cast A_le_four_mul_pairCountOf hA
  have hLm2 : 2 < Lm A := Lm_gt_two hA
  have hC0 : 0 < C := by linarith
  have h1 : 3 * muBar n S A C * Lm A ≤ 12 * (Lm A) ^ 2 * ((n : ℝ) / (C * (S : ℝ) * (A : ℝ))) := by
    unfold muBar
    have hdiv_le : 2 * (n : ℝ) / (C * (S : ℝ) * (pairCountOf A : ℝ)) ≤
        8 * (n : ℝ) / (C * (S : ℝ) * (A : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac : 0 < (n : ℝ) * C * (S : ℝ) := by positivity
      nlinarith
    have hmul : 3 * (2 * (n : ℝ) / (C * (S : ℝ) * (pairCountOf A : ℝ))) * Lm A ≤
        24 * Lm A * ((n : ℝ) / (C * (S : ℝ) * (A : ℝ))) := by
      have heq : 3 * (8 * (n : ℝ) / (C * (S : ℝ) * (A : ℝ))) * Lm A =
          24 * Lm A * ((n : ℝ) / (C * (S : ℝ) * (A : ℝ))) := by ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) (by linarith)
    have hLm_sq : 24 * Lm A ≤ 12 * (Lm A) ^ 2 := by nlinarith
    have hrat_nn : 0 ≤ (n : ℝ) / (C * (S : ℝ) * (A : ℝ)) := by positivity
    exact le_trans hmul (mul_le_mul_of_nonneg_right hLm_sq hrat_nn)
  set mx := max 1 ((n : ℝ) / (C * (S : ℝ) * (A : ℝ)))
  have hmx1 : 1 ≤ mx := le_max_left _ _
  have hmx2 : (n : ℝ) / (C * (S : ℝ) * (A : ℝ)) ≤ mx := le_max_right _ _
  unfold KBar
  have hLm_sq_nn : 0 ≤ (Lm A) ^ 2 := sq_nonneg _
  nlinarith

lemma min_delta_ge_M {S A n : ℕ} (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    {η C : ℝ} (hη : 4 ≤ η) (hC : 4 ≤ C) :
    (1 / (2160 * (Lm A) ^ 2)) * M n S A η C ≤
      min (deltaHard n S A C) (η * C * (deltaHard n S A C) ^ 2) := by
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hAr : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLm2 : 2 < Lm A := Lm_gt_two hA
  have hη0 : 0 < η := by linarith
  have hC0 : 0 < C := by linarith
  have hKL_le := KBar_mul_Lm_le hS hA hn hC
  have hKL_pos : 0 < KBar n S A C * Lm A := by
    unfold KBar muBar
    have hm : (0 : ℝ) < (pairCountOf A : ℝ) := by exact_mod_cast pairCountOf_pos hA
    have hmu : 0 ≤ 2 * (n : ℝ) / (C * (S : ℝ) * (pairCountOf A : ℝ)) := by positivity
    nlinarith
  set mx := max 1 ((n : ℝ) / (C * (S : ℝ) * (A : ℝ)))
  have hmx_pos : 0 < mx := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinv_mx : mx⁻¹ = min 1 (C * (S : ℝ) * (A : ℝ) / (n : ℝ)) := by
    simp only [mx]
    rcases le_total 1 ((n : ℝ) / (C * (S : ℝ) * (A : ℝ))) with h | h
    · rw [max_eq_right h]
      have h1 : C * (S : ℝ) * (A : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hnr]; rw [one_le_div (by positivity)] at h; exact h
      rw [min_eq_right h1, inv_div]
    · rw [max_eq_left h, inv_one]
      have h1 : 1 ≤ C * (S : ℝ) * (A : ℝ) / (n : ℝ) := by
        rw [one_le_div hnr]; rw [div_le_one (by positivity)] at h; exact h
      rw [min_eq_left h1]
  apply le_min
  · -- First branch: (1 / (2160 * L_m^2)) * M ≤ deltaHard
    have hsqrt_le : Real.sqrt (KBar n S A C * Lm A) ≤ 4 * Lm A * Real.sqrt mx := by
      calc Real.sqrt (KBar n S A C * Lm A)
          ≤ Real.sqrt (15 * (Lm A) ^ 2 * mx) := Real.sqrt_le_sqrt hKL_le
        _ ≤ Real.sqrt (16 * (Lm A) ^ 2 * mx) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Lm A)])
        _ = Real.sqrt ((4 * Lm A) ^ 2 * mx) := by congr 1; ring
        _ = 4 * Lm A * Real.sqrt mx := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hdelta_ge : 1 / (48 * Lm A) * Real.sqrt mx⁻¹ ≤ deltaHard n S A C := by
      unfold deltaHard
      rw [Real.sqrt_inv]
      have hden : 12 * Real.sqrt (KBar n S A C * Lm A) ≤ 48 * Lm A * Real.sqrt mx := by linarith
      have heq : 1 / (48 * Lm A) * (Real.sqrt mx)⁻¹ = 1 / (48 * Lm A * Real.sqrt mx) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    have hM_le : M n S A η C ≤ Real.sqrt mx⁻¹ := by
      rw [hinv_mx]
      unfold M
      rcases le_total 1 (C * (S : ℝ) * (A : ℝ) / (n : ℝ)) with h | h
      · rw [min_eq_left h, Real.sqrt_one]; exact min_le_left _ _
      · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hcoef : 1 / (2160 * (Lm A) ^ 2) ≤ 1 / (48 * Lm A) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      nlinarith
    calc (1 / (2160 * (Lm A) ^ 2)) * M n S A η C
        ≤ (1 / (48 * Lm A)) * Real.sqrt mx⁻¹ :=
          mul_le_mul hcoef hM_le (by unfold M; exact le_min zero_le_one (le_min (Real.sqrt_nonneg _) (by positivity))) (by positivity)
      _ ≤ deltaHard n S A C := hdelta_ge
  · -- Second branch: (1 / (2160 * L_m^2)) * M ≤ η * C * deltaHard^2
    have hdelta_sq : (deltaHard n S A C) ^ 2 = 1 / (144 * (KBar n S A C * Lm A)) := by
      unfold deltaHard
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hKL_pos.le]
      ring
    have hge : η * C / (2160 * (Lm A) ^ 2) * mx⁻¹ ≤ η * C * (deltaHard n S A C) ^ 2 := by
      rw [hdelta_sq]
      have hden : 144 * (KBar n S A C * Lm A) ≤ 2160 * (Lm A) ^ 2 * mx := by linarith
      have hdiv : 1 / (2160 * (Lm A) ^ 2 * mx) ≤ 1 / (144 * (KBar n S A C * Lm A)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hden
      calc η * C / (2160 * (Lm A) ^ 2) * mx⁻¹
          = η * C * (1 / (2160 * (Lm A) ^ 2 * mx)) := by ring
        _ ≤ η * C * (1 / (144 * (KBar n S A C * Lm A))) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
    have hM_le : M n S A η C ≤ η * C * mx⁻¹ := by
      rw [hinv_mx]
      unfold M
      rcases le_total 1 (C * (S : ℝ) * (A : ℝ) / (n : ℝ)) with h | h
      · rw [min_eq_left h, mul_one]
        have h16 : (1 : ℝ) ≤ η * C := by nlinarith
        exact le_trans (min_le_left _ _) h16
      · rw [min_eq_right h]
        have heq : η * C * (C * (S : ℝ) * (A : ℝ) / (n : ℝ)) =
            η * (S : ℝ) * (A : ℝ) * C ^ 2 / (n : ℝ) := by ring
        rw [heq]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
    calc (1 / (2160 * (Lm A) ^ 2)) * M n S A η C
        ≤ (1 / (2160 * (Lm A) ^ 2)) * (η * C * mx⁻¹) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = η * C / (2160 * (Lm A) ^ 2) * mx⁻¹ := by ring
      _ ≤ η * C * (deltaHard n S A C) ^ 2 := hge

theorem minimax_lower_bound_enn
    (S A n : ℕ) (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (hC : 4 ≤ C) :
    ENNReal.ofReal ((1 / (2211840 * (Lm A) ^ 2)) * M n S A η C) ≤
      minimaxRiskENN n S A (by omega) η C (by linarith) := by
  have hA1 : 1 ≤ A := by omega
  have hη0 : 0 < η := by linarith
  have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  set Δ := deltaHard n S A C
  have hΔ := deltaHard_bounds hS hA hn hC
  have hΔ1 : Δ ≤ 1 / 4 := hΔ.2.le
  set b := bHardContext hA hη hC hΔ.1
  set v1 := valV hA1 b (pairReward A Δ (fun _ => 1)) hη0
  set v0 := valV hA1 b (pairReward A Δ (fun _ => 0)) hη0
  set vh := valV hA1 b (pairReward A Δ (fun _ => 1 / 2)) hη0
  have hv_gap : (1 / 320 : ℝ) * min Δ (η * C * Δ ^ 2) ≤ v1 - v0 :=
    v_gap_lower_bound hA hη hC hΔ.1
  have hv_half : (v1 - v0) / 2 ≤ v1 - vh := valV_pairReward_half_gap hA hη hC hΔ.1
  have hmin_ge : (1 / (2160 * (Lm A) ^ 2)) * M n S A η C ≤ min Δ (η * C * Δ ^ 2) :=
    min_delta_ge_M hS hA hn hη hC
  have hM_nn : 0 ≤ M n S A η C := by
    unfold M; exact le_min zero_le_one (le_min (Real.sqrt_nonneg _) (by positivity))
  have hv_nn : 0 ≤ v1 - v0 := le_trans (mul_nonneg (by norm_num) (le_trans (by positivity) hmin_ge)) hv_gap
  have havg_ge : (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C ≤
      ∑ d : DiscLog S A n, marginalLogProb hS hA hη hC hΔ.1 d *
        (v1 - (S : ℝ)⁻¹ * ∑ s : Fin S,
          valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) := by
    have hrearrange : ∑ d : DiscLog S A n, marginalLogProb hS hA hη hC hΔ.1 d *
          (v1 - (S : ℝ)⁻¹ * ∑ s : Fin S,
            valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) =
        (S : ℝ)⁻¹ * ∑ s : Fin S, ∑ d : DiscLog S A n,
          marginalLogProb hS hA hη hC hΔ.1 d *
            (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) := by
      have hv1_eq : v1 = (S : ℝ)⁻¹ * ∑ _s : Fin S, v1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hSr.ne']
      calc ∑ d : DiscLog S A n, marginalLogProb hS hA hη hC hΔ.1 d *
              (v1 - (S : ℝ)⁻¹ * ∑ s : Fin S,
                valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0)
          = ∑ d : DiscLog S A n, ∑ s : Fin S,
              (S : ℝ)⁻¹ * (marginalLogProb hS hA hη hC hΔ.1 d *
                (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0)) := by
            apply Finset.sum_congr rfl
            intro d _
            have h1 : v1 - (S : ℝ)⁻¹ * ∑ s : Fin S,
                  valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0 =
                (S : ℝ)⁻¹ * ∑ s : Fin S,
                  (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) := by
              rw [Finset.sum_sub_distrib, mul_sub, ← hv1_eq]
            rw [h1, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _; ring
        _ = ∑ s : Fin S, ∑ d : DiscLog S A n,
              (S : ℝ)⁻¹ * (marginalLogProb hS hA hη hC hΔ.1 d *
                (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0)) :=
            Finset.sum_comm
        _ = (S : ℝ)⁻¹ * ∑ s : Fin S, ∑ d : DiscLog S A n,
              marginalLogProb hS hA hη hC hΔ.1 d *
                (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) := by
            simp_rw [← Finset.mul_sum]
    rw [hrearrange]
    have hper_s : ∀ s : Fin S,
        (5 / 16 : ℝ) * (v1 - v0) ≤ ∑ d : DiscLog S A n,
          marginalLogProb hS hA hη hC hΔ.1 d *
            (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) := by
      intro s
      set goodSet := Finset.univ.filter (fun d : DiscLog S A n =>
        ∀ j : Fin (pairCountOf A), |posteriorSign hS hA hη hC hΔ.1 d s j| ≤ 1 / 2)
      have hterm_nn : ∀ d : DiscLog S A n,
          0 ≤ marginalLogProb hS hA hη hC hΔ.1 d *
            (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) := by
        intro d
        apply mul_nonneg (marginalLogProb_nonneg hS hA hη hC hΔ.1 hΔ1 d)
        have hle := valV_pairReward_mono hA hη hC hΔ.1
          (posteriorSign hS hA hη hC hΔ.1 d s) (fun _ => 1)
          (fun j => by rw [abs_one]; exact abs_posteriorSign_le_one hS hA hη hC hΔ.1 hΔ1 d s j)
        linarith
      have hgood_ge := good_posterior_prob_ge hS hA hn hη hC s
      calc (5 / 16 : ℝ) * (v1 - v0)
          = (5 / 8 : ℝ) * ((v1 - v0) / 2) := by ring
        _ ≤ (∑ d ∈ goodSet, marginalLogProb hS hA hη hC hΔ.1 d) * (v1 - vh) :=
            mul_le_mul hgood_ge hv_half (by linarith)
              (Finset.sum_nonneg (fun d _ => marginalLogProb_nonneg hS hA hη hC hΔ.1 hΔ1 d))
        _ = ∑ d ∈ goodSet, marginalLogProb hS hA hη hC hΔ.1 d * (v1 - vh) := Finset.sum_mul _ _ _
        _ ≤ ∑ d ∈ goodSet, marginalLogProb hS hA hη hC hΔ.1 d *
              (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) := by
            apply Finset.sum_le_sum
            intro d hd
            apply mul_le_mul_of_nonneg_left _ (marginalLogProb_nonneg hS hA hη hC hΔ.1 hΔ1 d)
            have hle_half := valV_pairReward_mono hA hη hC hΔ.1
              (posteriorSign hS hA hη hC hΔ.1 d s) (fun _ => 1 / 2)
              (fun j => by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact (Finset.mem_filter.mp hd).2 j)
            linarith
        _ ≤ ∑ d : DiscLog S A n, marginalLogProb hS hA hη hC hΔ.1 d *
              (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d _ _ => hterm_nn d)
    have hconst : (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C ≤ (5 / 16 : ℝ) * (v1 - v0) := by
      calc (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C
          = (5 / 16 : ℝ) * ((1 / 320 : ℝ) * ((1 / (2160 * (Lm A) ^ 2)) * M n S A η C)) := by ring
        _ ≤ (5 / 16 : ℝ) * ((1 / 320 : ℝ) * min Δ (η * C * Δ ^ 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_ge (by norm_num)) (by norm_num)
        _ ≤ (5 / 16 : ℝ) * (v1 - v0) := mul_le_mul_of_nonneg_left hv_gap (by norm_num)
    calc (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C
        ≤ (5 / 16 : ℝ) * (v1 - v0) := hconst
      _ = (S : ℝ)⁻¹ * ∑ _s : Fin S, ((5 / 16 : ℝ) * (v1 - v0)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hSr.ne']
      _ ≤ (S : ℝ)⁻¹ * ∑ s : Fin S, ∑ d : DiscLog S A n,
            marginalLogProb hS hA hη hC hΔ.1 d *
              (v1 - valV hA1 b (pairReward A Δ (posteriorSign hS hA hη hC hΔ.1 d s)) hη0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hper_s s)) (inv_pos.mpr hSr).le
  refine le_iInf (fun E => ?_)
  exact le_trans (ENNReal.ofReal_le_ofReal havg_ge)
    (bayes_reduction_lower_bound hS hA hη hC hΔ.1 hΔ1 E)

theorem minimax_lower_bound
    (S A n : ℕ) (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (hC : 4 ≤ C) :
    (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C ≤
      minimaxRisk n S A (by omega) η C (by linarith) := by
  have hlo := minimax_lower_bound_enn S A n hS hA hn η C hη hC
  have hhi := minimax_upper_bound_enn S A n hS hA hn η C hη hC
  have hne_top : minimaxRiskENN n S A (by omega) η C (by linarith) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hnn : 0 ≤ (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C := by
    have hM_nn : 0 ≤ M n S A η C := by
      unfold M; exact le_min zero_le_one (le_min (Real.sqrt_nonneg _) (by positivity))
    positivity
  unfold minimaxRisk
  calc (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C
      = (ENNReal.ofReal ((1 / (2211840 * (Lm A) ^ 2)) * M n S A η C)).toReal :=
        (ENNReal.toReal_ofReal hnn).symm
    _ ≤ (minimaxRiskENN n S A (by omega) η C (by linarith)).toReal :=
        ENNReal.toReal_mono hne_top hlo

theorem minimax_sharp_order
    (S A n : ℕ) (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (hC : 4 ≤ C) :
    (1 / (2211840 * (Real.log (Real.exp 1 * (n : ℝ) * (S : ℝ) * (A : ℝ) * η * C)) ^ 2)) *
        M n S A η C ≤
      minimaxRisk n S A (by omega) η C (by linarith) ∧
    (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C ≤
      minimaxRisk n S A (by omega) η C (by linarith) ∧
    minimaxRisk n S A (by omega) η C (by linarith) ≤ upperBoundExpr n S A η C ∧
    upperBoundExpr n S A η C ≤ M n S A η C := by
  have hlo := minimax_lower_bound S A n hS hA hn η C hη hC
  have hhi := minimax_upper_bound S A n hS hA hn η C hη hC
  have hleM := upperBoundExpr_le_M n S A η C hS hA hn hη hC
  have hLm2 := Lm_gt_two hA
  have hLm_lt := Lm_lt_log_all hS hA hn hη hC
  have hM_nn : 0 ≤ M n S A η C := by
    unfold M; exact le_min zero_le_one (le_min (Real.sqrt_nonneg _) (by positivity))
  have hlog_le : (1 / (2211840 * (Real.log (Real.exp 1 * (n : ℝ) * (S : ℝ) * (A : ℝ) * η * C)) ^ 2)) ≤
      1 / (2211840 * (Lm A) ^ 2) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have hsq : (Lm A) ^ 2 ≤ (Real.log (Real.exp 1 * (n : ℝ) * (S : ℝ) * (A : ℝ) * η * C)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hLm_lt.le 2
    linarith
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hlog_le hM_nn) hlo, hlo, hhi, hleM⟩

end

end FrontierRL.ForwardKL500

namespace FrontierRL.ForwardKL500.Certificate

open scoped BigOperators

noncomputable section

-- Section 6: Public certificate targets for FRL-500 v1.

def forwardKLDuality : Prop :=
  ∀ (A : ℕ) (hA : 1 ≤ A) (b : PosProb (Fin A)) (r : Fin A → ℝ) (η : ℝ) (hη : 0 < η),
    (∃! lam : ℝ, (∀ a, r a < lam) ∧ waterSum b r η lam = 1) ∧
    (∀ π : Prob (Fin A), (∀ a, 0 < π.1 a) →
      objJContextReal b r η (optPolicyContext hA b r hη).toProb - objJContextReal b r η π =
        η⁻¹ * ∑ a : Fin A, b.1 a * phi (π.1 a / (optPolicyContext hA b r hη).1 a)) ∧
    (∀ lam : ℝ, (∀ a, r a < lam) → valV hA b r hη ≤ dualF b r η lam) ∧
    valV hA b r hη = dualF b r η (optLambda hA b r hη)

theorem checkedForwardKLDuality : forwardKLDuality :=
  fun _ hA b r _ hη =>
    ⟨existsUnique_optLambda hA b r hη,
     fun π hπ => objJContextReal_sub_eq_bregman hA b r hη π hπ,
     fun _ hlam => valV_le_dualF hA b r hη hlam,
     valV_eq_dualF_opt hA b r hη⟩

def minimaxUpperBound : Prop :=
  ∀ (S A n : ℕ) (_ : 1 ≤ S) (hA : 3 ≤ A) (_ : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (_ : 4 ≤ C),
      minimaxRisk n S A (by omega) η C (by linarith) ≤ upperBoundExpr n S A η C ∧
      upperBoundExpr n S A η C ≤ M n S A η C

theorem checkedMinimaxUpperBound : minimaxUpperBound :=
  fun S A n hS hA hn η C hη hC =>
    ⟨minimax_upper_bound S A n hS hA hn η C hη hC,
     upperBoundExpr_le_M n S A η C hS hA hn hη hC⟩

def hardInstanceAdmissibleAndGap : Prop :=
  ∀ (S A n : ℕ) (hS : 1 ≤ S) (hA : 3 ≤ A) (hn : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (hC : 4 ≤ C),
    let Δ := deltaHard n S A C
    have hΔ := deltaHard_bounds hS hA hn hC
    (∀ σ : SignMat S A,
      InClass (by omega : 1 ≤ A) η C (by linarith : 0 < η)
        (hardInstance S A hS hA hη hC hΔ.1 hΔ.2.le σ)) ∧
    (1 / 320 : ℝ) * min Δ (η * C * Δ ^ 2) ≤
      valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ.1)
        (pairReward A Δ (fun _ => 1)) (by linarith : 0 < η) -
      valV (by omega : 1 ≤ A) (bHardContext hA hη hC hΔ.1)
        (pairReward A Δ (fun _ => 0)) (by linarith : 0 < η)

theorem checkedHardInstanceAdmissibleAndGap : hardInstanceAdmissibleAndGap :=
  fun _ _ _ hS hA hn _ _ hη hC =>
    let hΔ := deltaHard_bounds hS hA hn hC
    ⟨fun σ => hardInstance_inClass hS hA hη hC hΔ.1 hΔ.2.le σ,
     v_gap_lower_bound hA hη hC hΔ.1⟩

def minimaxLowerBound : Prop :=
  ∀ (S A n : ℕ) (_ : 1 ≤ S) (hA : 3 ≤ A) (_ : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (_ : 4 ≤ C),
      (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C ≤
        minimaxRisk n S A (by omega) η C (by linarith) ∧
      Lm A < Real.log (Real.exp 1 * (n : ℝ) * (S : ℝ) * (A : ℝ) * η * C)

theorem checkedMinimaxLowerBound : minimaxLowerBound :=
  fun S A n hS hA hn η C hη hC =>
    ⟨minimax_lower_bound S A n hS hA hn η C hη hC,
     Lm_lt_log_all hS hA hn hη hC⟩

def sharpMinimaxRate : Prop :=
  ∀ (S A n : ℕ) (_ : 1 ≤ S) (hA : 3 ≤ A) (_ : 1 ≤ n)
    (η C : ℝ) (hη : 4 ≤ η) (_ : 4 ≤ C),
      (1 / (2211840 * (Real.log (Real.exp 1 * (n : ℝ) * (S : ℝ) * (A : ℝ) * η * C)) ^ 2)) *
          M n S A η C ≤
        minimaxRisk n S A (by omega) η C (by linarith) ∧
      (1 / (2211840 * (Lm A) ^ 2)) * M n S A η C ≤
        minimaxRisk n S A (by omega) η C (by linarith) ∧
      minimaxRisk n S A (by omega) η C (by linarith) ≤ upperBoundExpr n S A η C ∧
      upperBoundExpr n S A η C ≤ M n S A η C

theorem checkedSharpMinimaxRate : sharpMinimaxRate :=
  fun S A n hS hA hn η C hη hC =>
    minimax_sharp_order S A n hS hA hn η C hη hC

end

end FrontierRL.ForwardKL500.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.ForwardKL500.Certificate.forwardKLDuality := FrontierRL.ForwardKL500.Certificate.checkedForwardKLDuality
#print axioms FrontierRL.ForwardKL500.Certificate.checkedForwardKLDuality
example : FrontierRL.ForwardKL500.Certificate.minimaxUpperBound := FrontierRL.ForwardKL500.Certificate.checkedMinimaxUpperBound
#print axioms FrontierRL.ForwardKL500.Certificate.checkedMinimaxUpperBound
example : FrontierRL.ForwardKL500.Certificate.hardInstanceAdmissibleAndGap := FrontierRL.ForwardKL500.Certificate.checkedHardInstanceAdmissibleAndGap
#print axioms FrontierRL.ForwardKL500.Certificate.checkedHardInstanceAdmissibleAndGap
example : FrontierRL.ForwardKL500.Certificate.minimaxLowerBound := FrontierRL.ForwardKL500.Certificate.checkedMinimaxLowerBound
#print axioms FrontierRL.ForwardKL500.Certificate.checkedMinimaxLowerBound
example : FrontierRL.ForwardKL500.Certificate.sharpMinimaxRate := FrontierRL.ForwardKL500.Certificate.checkedSharpMinimaxRate
#print axioms FrontierRL.ForwardKL500.Certificate.checkedSharpMinimaxRate

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.AdaptiveSelection593

open MeasureTheory Finset

noncomputable section

-- Section 1: Elementary KL Definitions and Lemma 1

-- Matches the piecewise definition on [0, ∞) × [0, ∞) since 0 * _ = 0, _ / 0 = 0, log 0 = 0.
def phi (a b : ℝ) : ℝ :=
  a * Real.log (a / b)

def kl (a b : ℝ) : ℝ :=
  phi a b + phi (1 - a) (1 - b)

lemma phi_zero_left (b : ℝ) : phi 0 b = 0 := by
  simp [phi]

lemma phi_zero_right (a : ℝ) : phi a 0 = 0 := by
  simp [phi]

lemma phi_self (a : ℝ) : phi a a = 0 := by
  by_cases ha : a = 0
  · simp [phi, ha]
  · simp [phi, div_self ha]

lemma kl_self (b : ℝ) : kl b b = 0 := by
  simp [kl, phi_self]

lemma kl_zero_zero : kl 0 0 = 0 :=
  kl_self 0

lemma kl_one_one : kl 1 1 = 0 :=
  kl_self 1

lemma measurable_phi {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun u => phi (a u) (b u)) :=
  ha.mul ((ha.div hb).log)

lemma measurable_kl {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun u => kl (a u) (b u)) :=
  (measurable_phi ha hb).add (measurable_phi (measurable_const.sub ha) (measurable_const.sub hb))

-- Lemma 1(1): Variational / log-sum step from log x ≤ x - 1.
lemma phi_variational {a b aBar bBar : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (habs : b = 0 → a = 0)
    (haBar : 0 < aBar) (hbBar : 0 < bBar) :
    a * Real.log (aBar / bBar) - (aBar / bBar) * b + a ≤ phi a b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [phi_zero_left, zero_mul, zero_sub, add_zero]
    have hnonneg : 0 ≤ (aBar / bBar) * b := by positivity
    linarith
  · have hb_ne : b ≠ 0 := fun h => ne_of_gt ha_pos (habs h)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb_ne)
    have hx_pos : 0 < (aBar * b) / (bBar * a) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hx_pos
    have hlog_eq : Real.log ((aBar * b) / (bBar * a)) =
        Real.log (aBar / bBar) - Real.log (a / b) := by
      have h1 : (aBar * b) / (bBar * a) = (aBar / bBar) / (a / b) := by
        field_simp
      rw [h1, Real.log_div (by positivity) (by positivity)]
    rw [hlog_eq] at hlog
    have hmul : a * (Real.log (aBar / bBar) - Real.log (a / b)) ≤
        a * ((aBar * b) / (bBar * a) - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt ha_pos)
    have hrhs : a * ((aBar * b) / (bBar * a) - 1) = (aBar / bBar) * b - a := by
      field_simp
    rw [hrhs] at hmul
    unfold phi
    linarith

-- Lemma 1(2): Nonnegativity of binary KL divergence.
lemma kl_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (habs0 : b = 0 → a = 0) (habs1 : b = 1 → a = 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ kl a b := by
  have h1 := phi_variational ha0 hb0 habs0 one_pos one_pos
  have h2 := phi_variational (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
    (fun h => by
      have hb_eq : b = 1 := by linarith
      rw [habs1 hb_eq, sub_self])
    one_pos one_pos
  simp only [div_one, Real.log_one, mul_zero, zero_sub, one_mul] at h1 h2
  unfold kl
  linarith

lemma kl_nonneg_of_mem_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ kl a b :=
  kl_nonneg ha0 ha1 (fun h => absurd h (ne_of_gt hb0)) (fun h => absurd h (ne_of_lt hb1))
    (le_of_lt hb0) (le_of_lt hb1)

-- Lemma 1(3): Uniform lower bound phi(a, b) ≥ -1 on [0, 1] × [0, 1].
lemma phi_ge_neg_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (habs : b = 0 → a = 0) :
    -1 ≤ phi a b := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simp [phi]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm fun h => ne_of_gt ha_pos (habs h))
    have hlogb : Real.log b ≤ 0 := Real.log_nonpos (le_of_lt hb_pos) hb1
    have hinv : Real.log (1 / a) ≤ 1 / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [one_div, Real.log_inv] at hinv
    have hmul : a * (-Real.log a) ≤ a * (a⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hinv (le_of_lt ha_pos)
    have hrhs : a * (a⁻¹ - 1) = 1 - a := by
      field_simp
    rw [hrhs] at hmul
    have hloga : a - 1 ≤ a * Real.log a := by linarith
    have hphi : phi a b = a * Real.log a - a * Real.log b := by
      unfold phi
      rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos)]
      ring
    have hmulb : a * Real.log b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha_pos) hlogb
    linarith

-- Lemma 1(4): Elementary chi-squared upper bound on binary KL divergence.
lemma kl_le_chi_sq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    kl a b ≤ (a - b) ^ 2 / (b * (1 - b)) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hphi1 : phi a b ≤ a * (a / b - 1) := by
    rcases ha0.eq_or_lt with rfl | ha_pos
    · simp [phi]
    · unfold phi
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (le_of_lt ha_pos)
  have hphi2 : phi (1 - a) (1 - b) ≤ (1 - a) * ((1 - a) / (1 - b) - 1) := by
    rcases (sub_nonneg.mpr ha1).eq_or_lt with h1a | h1a_pos
    · rw [← h1a]; simp [phi]
    · unfold phi
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (le_of_lt h1a_pos)
  have halg : a * (a / b - 1) + (1 - a) * ((1 - a) / (1 - b) - 1) =
      (a - b) ^ 2 / (b * (1 - b)) := by
    field_simp
    ring
  unfold kl
  linarith

lemma kl_le_chi_sq_of_gt_half {a b q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb_half : 1 / 2 < b) (hbq : b < q) (hq1 : q < 1) :
    kl a b ≤ (a - b) ^ 2 / (q * (1 - q)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have h1 : kl a b ≤ (a - b) ^ 2 / (b * (1 - b)) := kl_le_chi_sq ha0 ha1 hb0 hb1
  have hden_pos : 0 < q * (1 - q) := by nlinarith
  have hden_le : q * (1 - q) ≤ b * (1 - b) := by
    have hdiff : b * (1 - b) - q * (1 - q) = (q - b) * (q + b - 1) := by ring
    nlinarith
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  exact le_trans h1 (div_le_div_of_nonneg_left hsq hden_pos hden_le)

-- Lemma 1(5): Monotonicity of kl in the upper-left quadrant.
lemma kl_mono_left {r' p p' : ℝ}
    (hr'0 : 0 < r') (hr'p : r' ≤ p) (hp1 : p < 1) (hpp' : p ≤ p') (hp'1 : p' ≤ 1) :
    kl p r' ≤ kl p' r' := by
  have hp0 : 0 < p := lt_of_lt_of_le hr'0 hr'p
  have hr'1 : r' < 1 := lt_of_le_of_lt hr'p hp1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1r' : 0 < 1 - r' := sub_pos.mpr hr'1
  have hp'0 : 0 < p' := lt_of_lt_of_le hp0 hpp'
  have hbreg : kl p' r' - kl p r' =
      kl p' p + (p' - p) * Real.log ((p * (1 - r')) / (r' * (1 - p))) := by
    have hlog_ratio : Real.log ((p * (1 - r')) / (r' * (1 - p))) =
        Real.log (p / r') - Real.log ((1 - p) / (1 - r')) := by
      have hEq : (p * (1 - r')) / (r' * (1 - p)) = (p / r') / ((1 - p) / (1 - r')) := by
        field_simp
      rw [hEq, Real.log_div (by positivity) (by positivity)]
    rw [hlog_ratio]
    have hlog_p' : Real.log (p' / r') = Real.log (p' / p) + Real.log (p / r') := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    rcases hp'1.eq_or_lt with rfl | hp'1_lt
    · unfold kl phi
      simp only [sub_self, zero_mul, add_zero, one_mul]
      rw [hlog_p']
      ring
    · have h1p' : 0 < 1 - p' := sub_pos.mpr hp'1_lt
      have hlog_1p' : Real.log ((1 - p') / (1 - r')) =
          Real.log ((1 - p') / (1 - p)) + Real.log ((1 - p) / (1 - r')) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      unfold kl phi
      rw [hlog_p', hlog_1p']
      ring
  have hkl_nn : 0 ≤ kl p' p := kl_nonneg_of_mem_Ioo (le_of_lt hp'0) hp'1 hp0 hp1
  have hratio_ge : 1 ≤ (p * (1 - r')) / (r' * (1 - p)) := by
    rw [one_le_div (by positivity)]
    nlinarith
  have hlog_nn : 0 ≤ Real.log ((p * (1 - r')) / (r' * (1 - p))) :=
    Real.log_nonneg hratio_ge
  have hterm_nn : 0 ≤ (p' - p) * Real.log ((p * (1 - r')) / (r' * (1 - p))) :=
    mul_nonneg (sub_nonneg.mpr hpp') hlog_nn
  linarith

lemma kl_mono_right {r' r p : ℝ}
    (hr'0 : 0 < r') (hr'r : r' ≤ r) (hrp : r ≤ p) (hp1 : p < 1) :
    kl p r ≤ kl p r' := by
  have hr0 : 0 < r := lt_of_lt_of_le hr'0 hr'r
  have hp0 : 0 < p := lt_of_lt_of_le hr0 hrp
  have hr1 : r < 1 := lt_of_le_of_lt hrp hp1
  have hr'1 : r' < 1 := lt_of_le_of_lt hr'r hr1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r' : 0 < 1 - r' := sub_pos.mpr hr'1
  have hdiff : kl p r' - kl p r =
      p * Real.log (r / r') + (1 - p) * Real.log ((1 - r) / (1 - r')) := by
    unfold kl phi
    rw [Real.log_div (ne_of_gt hp0) (ne_of_gt hr'0),
        Real.log_div (ne_of_gt hp0) (ne_of_gt hr0),
        Real.log_div (ne_of_gt h1p) (ne_of_gt h1r'),
        Real.log_div (ne_of_gt h1p) (ne_of_gt h1r),
        Real.log_div (ne_of_gt hr0) (ne_of_gt hr'0),
        Real.log_div (ne_of_gt h1r) (ne_of_gt h1r')]
    ring
  have h1 : (r - r') / r ≤ Real.log (r / r') := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hr'0 hr0)
    have hinv : Real.log (r / r') = -Real.log (r' / r) := by
      rw [Real.log_div (ne_of_gt hr0) (ne_of_gt hr'0),
          Real.log_div (ne_of_gt hr'0) (ne_of_gt hr0)]
      ring
    rw [hinv]
    have halg : (r - r') / r = 1 - r' / r := by field_simp
    linarith
  have h2 : -((r - r') / (1 - r)) ≤ Real.log ((1 - r) / (1 - r')) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos h1r' h1r)
    have hinv : Real.log ((1 - r) / (1 - r')) = -Real.log ((1 - r') / (1 - r)) := by
      rw [Real.log_div (ne_of_gt h1r) (ne_of_gt h1r'),
          Real.log_div (ne_of_gt h1r') (ne_of_gt h1r)]
      ring
    rw [hinv]
    have halg : -((r - r') / (1 - r)) = 1 - (1 - r') / (1 - r) := by field_simp; ring
    linarith
  have hcomb : p * ((r - r') / r) + (1 - p) * (-((r - r') / (1 - r))) =
      ((r - r') * (p - r)) / (r * (1 - r)) := by
    field_simp
    ring
  have hnn : 0 ≤ ((r - r') * (p - r)) / (r * (1 - r)) := by
    have hnum : 0 ≤ (r - r') * (p - r) := mul_nonneg (sub_nonneg.mpr hr'r) (sub_nonneg.mpr hrp)
    have hden : 0 < r * (1 - r) := mul_pos hr0 h1r
    exact div_nonneg hnum (le_of_lt hden)
  have hstep1 : p * ((r - r') / r) ≤ p * Real.log (r / r') :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)
  have hstep2 : (1 - p) * (-((r - r') / (1 - r))) ≤ (1 - p) * Real.log ((1 - r) / (1 - r')) :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt h1p)
  linarith

lemma kl_mono_upper_left {r' r p p' : ℝ}
    (hr'0 : 0 < r') (hr'r : r' ≤ r) (hrp : r ≤ p) (hpp' : p ≤ p') (hp1 : p < 1) (hp'1 : p' ≤ 1) :
    kl p r ≤ kl p' r' :=
  le_trans (kl_mono_right hr'0 hr'r hrp hp1) (kl_mono_left hr'0 (le_trans hr'r hrp) hp1 hpp' hp'1)

-- Lemma 1(6): Explicit lower bound on kl(1 - ε || ε / K).
lemma kl_one_sub_eps_lower {ε : ℝ} {K : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) (hK : 2 ≤ K) :
    (1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2 ≤ kl (1 - ε) (ε / (K : ℝ)) ∧
    (15 / 16 : ℝ) * Real.log ((K : ℝ) / ε) - Real.log 2 ≤
      (1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2 := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  set a : ℝ := 1 - ε
  set b : ℝ := ε / (K : ℝ)
  have ha0 : 0 < a := by simp only [a]; linarith
  have ha1 : a < 1 := by simp only [a]; linarith
  have hb0 : 0 < b := div_pos hε0 hK_pos
  have hb1 : b < 1 := by
    simp only [b]
    rw [div_lt_one hK_pos]
    linarith
  have h1a : 0 < 1 - a := by simp only [a]; linarith
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have hkl_expand : kl a b =
      a * Real.log (1 / b) + (a * Real.log a + (1 - a) * Real.log (1 - a)) -
      (1 - a) * Real.log (1 - b) := by
    unfold kl phi
    rw [Real.log_div (ne_of_gt ha0) (ne_of_gt hb0),
        Real.log_div (ne_of_gt h1a) (ne_of_gt h1b),
        one_div, Real.log_inv]
    ring
  have hlog1b_neg : Real.log (1 - b) ≤ 0 := Real.log_nonpos (le_of_lt h1b) (by linarith)
  have hterm3 : 0 ≤ -((1 - a) * Real.log (1 - b)) := by
    have : (1 - a) * Real.log (1 - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1a) hlog1b_neg
    linarith
  have hentropy : -Real.log 2 ≤ a * Real.log a + (1 - a) * Real.log (1 - a) := by
    have hhalf := kl_nonneg_of_mem_Ioo (le_of_lt ha0) (le_of_lt ha1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hhalf_eq : kl a (1 / 2) = a * Real.log a + (1 - a) * Real.log (1 - a) + Real.log 2 := by
      unfold kl phi
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, Real.log_div (ne_of_gt ha0) (by norm_num),
          Real.log_div (ne_of_gt h1a) (by norm_num),
          one_div, Real.log_inv]
      ring
    linarith
  have hinv_b : 1 / b = (K : ℝ) / ε := by
    simp only [b]
    field_simp
  have hpart1 : (1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2 ≤ kl (1 - ε) (ε / (K : ℝ)) := by
    change a * Real.log ((K : ℝ) / ε) - Real.log 2 ≤ kl a b
    rw [hkl_expand, hinv_b]
    linarith
  have hratio_gt_one : 1 ≤ (K : ℝ) / ε := by
    rw [one_le_div hε0]
    linarith
  have hlog_nn : 0 ≤ Real.log ((K : ℝ) / ε) := Real.log_nonneg hratio_gt_one
  have hpart2 : (15 / 16 : ℝ) * Real.log ((K : ℝ) / ε) - Real.log 2 ≤
      (1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2 := by
    have hcoef : (15 / 16 : ℝ) ≤ 1 - ε := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hlog_nn
    linarith
  exact ⟨hpart1, hpart2⟩

-- Section 2: Lemma 2 (Finite Binary DPI and Integral Jensen for kl)

-- Lemma 2(1): Finite Binary Data Processing Inequality.
lemma finite_binary_dpi {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : α → ℝ}
    (hP_pos : ∀ x, 0 < P x) (hQ_pos : ∀ x, 0 < Q x)
    (hP_sum : ∑ x : α, P x = 1) (hQ_sum : ∑ x : α, Q x = 1)
    (E : Finset α) :
    kl (∑ x ∈ E, P x) (∑ x ∈ E, Q x) ≤ ∑ x : α, P x * Real.log (P x / Q x) := by
  have hKL_nn : 0 ≤ ∑ x : α, P x * Real.log (P x / Q x) := by
    have hpt : ∀ x : α, P x - Q x ≤ P x * Real.log (P x / Q x) := by
      intro x
      have h := phi_variational (le_of_lt (hP_pos x)) (le_of_lt (hQ_pos x))
        (fun hQ0 => absurd hQ0 (ne_of_gt (hQ_pos x))) one_pos one_pos
      simp only [div_one, Real.log_one, mul_zero, zero_sub, one_mul, phi] at h
      linarith
    calc (0 : ℝ) = (∑ x : α, P x) - (∑ x : α, Q x) := by rw [hP_sum, hQ_sum, sub_self]
      _ = ∑ x : α, (P x - Q x) := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ x : α, P x * Real.log (P x / Q x) := Finset.sum_le_sum (fun x _ => hpt x)
  by_cases hE_empty : E = ∅
  · subst hE_empty
    simp only [Finset.sum_empty, kl_zero_zero]
    exact hKL_nn
  · by_cases hE_univ : E = Finset.univ
    · subst hE_univ
      rw [hP_sum, hQ_sum, kl_one_one]
      exact hKL_nn
    · set a : ℝ := ∑ x ∈ E, P x
      set b : ℝ := ∑ x ∈ E, Q x
      have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_empty
      have hEc_ne : Eᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hc
        apply hE_univ
        have hcomp := congrArg (·ᶜ) hc
        simpa using hcomp
      have ha_pos : 0 < a := Finset.sum_pos (fun x _ => hP_pos x) hE_ne
      have hb_pos : 0 < b := Finset.sum_pos (fun x _ => hQ_pos x) hE_ne
      have h1a_eq : 1 - a = ∑ x ∈ Eᶜ, P x := by
        have hsplit := Finset.sum_add_sum_compl E P
        rw [hP_sum] at hsplit
        linarith
      have h1b_eq : 1 - b = ∑ x ∈ Eᶜ, Q x := by
        have hsplit := Finset.sum_add_sum_compl E Q
        rw [hQ_sum] at hsplit
        linarith
      have h1a_pos : 0 < 1 - a := by
        rw [h1a_eq]
        exact Finset.sum_pos (fun x _ => hP_pos x) hEc_ne
      have h1b_pos : 0 < 1 - b := by
        rw [h1b_eq]
        exact Finset.sum_pos (fun x _ => hQ_pos x) hEc_ne
      have hE_bound : phi a b ≤ ∑ x ∈ E, P x * Real.log (P x / Q x) := by
        have hsum : ∑ x ∈ E, (P x * Real.log (a / b) - (a / b) * Q x + P x) ≤
            ∑ x ∈ E, phi (P x) (Q x) := by
          apply Finset.sum_le_sum
          intro x _
          exact phi_variational (le_of_lt (hP_pos x)) (le_of_lt (hQ_pos x))
            (fun hQ0 => absurd hQ0 (ne_of_gt (hQ_pos x))) ha_pos hb_pos
        have hlhs : ∑ x ∈ E, (P x * Real.log (a / b) - (a / b) * Q x + P x) = phi a b := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          change a * Real.log (a / b) - (a / b) * b + a = a * Real.log (a / b)
          have hcancel : (a / b) * b = a := div_mul_cancel₀ a (ne_of_gt hb_pos)
          linarith
        rw [hlhs] at hsum
        exact hsum
      have hEc_bound : phi (1 - a) (1 - b) ≤ ∑ x ∈ Eᶜ, P x * Real.log (P x / Q x) := by
        have hsum : ∑ x ∈ Eᶜ, (P x * Real.log ((1 - a) / (1 - b)) -
              ((1 - a) / (1 - b)) * Q x + P x) ≤
            ∑ x ∈ Eᶜ, phi (P x) (Q x) := by
          apply Finset.sum_le_sum
          intro x _
          exact phi_variational (le_of_lt (hP_pos x)) (le_of_lt (hQ_pos x))
            (fun hQ0 => absurd hQ0 (ne_of_gt (hQ_pos x))) h1a_pos h1b_pos
        have hlhs : ∑ x ∈ Eᶜ, (P x * Real.log ((1 - a) / (1 - b)) -
              ((1 - a) / (1 - b)) * Q x + P x) = phi (1 - a) (1 - b) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [← h1a_eq, ← h1b_eq]
          unfold phi
          have hcancel : ((1 - a) / (1 - b)) * (1 - b) = 1 - a :=
            div_mul_cancel₀ (1 - a) (ne_of_gt h1b_pos)
          linarith
        rw [hlhs] at hsum
        exact hsum
      have hsplit_kl : (∑ x ∈ E, P x * Real.log (P x / Q x)) +
          (∑ x ∈ Eᶜ, P x * Real.log (P x / Q x)) =
          ∑ x : α, P x * Real.log (P x / Q x) :=
        Finset.sum_add_sum_compl E (fun x => P x * Real.log (P x / Q x))
      unfold kl
      linarith

-- Helper: a bounded measurable real function on a probability space is integrable.
lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} {c₁ c₂ : ℝ}
    (hf : Measurable f) (hbound : ∀ u, c₁ ≤ f u ∧ f u ≤ c₂) :
    Integrable f ν := by
  refine Integrable.of_bound hf.aestronglyMeasurable (max |c₁| |c₂|) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs]
  rcases hbound u with ⟨h1, h2⟩
  rw [abs_le]
  constructor
  · have : -|c₁| ≤ c₁ := neg_abs_le c₁
    have : |c₁| ≤ max |c₁| |c₂| := le_max_left _ _
    linarith
  · have : c₂ ≤ |c₂| := le_abs_self c₂
    have : |c₂| ≤ max |c₁| |c₂| := le_max_right _ _
    linarith

-- Lemma 2(2): Variational Integral Jensen Inequality for kl.
lemma kl_integral_jensen {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {a b : Ω → ℝ} {R : ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_mem : ∀ u, 0 ≤ a u ∧ a u ≤ 1)
    (hb_mem : ∀ u, 0 ≤ b u ∧ b u ≤ 1)
    (habs0 : ∀ u, b u = 0 → a u = 0)
    (habs1 : ∀ u, b u = 1 → a u = 1)
    (hkl_le : ∀ u, kl (a u) (b u) ≤ R)
    (haBar_pos : 0 < ∫ u, a u ∂ν)
    (hbBar_pos : 0 < ∫ u, b u ∂ν)
    (hbBar_lt : ∫ u, b u ∂ν < 1) :
    kl (∫ u, a u ∂ν) (∫ u, b u ∂ν) ≤ ∫ u, kl (a u) (b u) ∂ν ∧
    ∫ u, kl (a u) (b u) ∂ν ≤ R := by
  set aBar : ℝ := ∫ u, a u ∂ν
  set bBar : ℝ := ∫ u, b u ∂ν
  have ha_int : Integrable a ν := integrable_of_mem_Icc ha_meas ha_mem
  have hb_int : Integrable b ν := integrable_of_mem_Icc hb_meas hb_mem
  have hphi1_lb : ∀ u, -1 ≤ phi (a u) (b u) := fun u =>
    phi_ge_neg_one (ha_mem u).1 (ha_mem u).2 (hb_mem u).1 (hb_mem u).2 (habs0 u)
  have hphi2_lb : ∀ u, -1 ≤ phi (1 - a u) (1 - b u) := fun u =>
    phi_ge_neg_one (sub_nonneg.mpr (ha_mem u).2) (by linarith [(ha_mem u).1])
      (sub_nonneg.mpr (hb_mem u).2) (by linarith [(hb_mem u).1])
      (fun h => by
        have hbu : b u = 1 := by linarith
        rw [habs1 u hbu, sub_self])
  have hphi1_int : Integrable (fun u => phi (a u) (b u)) ν :=
    integrable_of_mem_Icc (c₁ := -1) (c₂ := R + 1) (measurable_phi ha_meas hb_meas) (fun u =>
      ⟨hphi1_lb u, by have h := hkl_le u; have h2 := hphi2_lb u; unfold kl at h; linarith⟩)
  have hphi2_int : Integrable (fun u => phi (1 - a u) (1 - b u)) ν :=
    integrable_of_mem_Icc (c₁ := -1) (c₂ := R + 1)
      (measurable_phi (measurable_const.sub ha_meas) (measurable_const.sub hb_meas))
      (fun u => ⟨hphi2_lb u, by have h := hkl_le u; have h1 := hphi1_lb u; unfold kl at h; linarith⟩)
  have hkl_int : Integrable (fun u => kl (a u) (b u)) ν := hphi1_int.add hphi2_int
  have hpart1 : phi aBar bBar ≤ ∫ u, phi (a u) (b u) ∂ν := by
    have hpt : ∀ u, a u * Real.log (aBar / bBar) - (aBar / bBar) * b u + a u ≤
        phi (a u) (b u) := fun u =>
      phi_variational (ha_mem u).1 (hb_mem u).1 (habs0 u) haBar_pos hbBar_pos
    have hsub_int : Integrable (fun u => a u * Real.log (aBar / bBar) - (aBar / bBar) * b u) ν :=
      (ha_int.mul_const (Real.log (aBar / bBar))).sub (hb_int.const_mul (aBar / bBar))
    have hlhs_int : Integrable (fun u =>
        a u * Real.log (aBar / bBar) - (aBar / bBar) * b u + a u) ν :=
      hsub_int.add ha_int
    have hint := MeasureTheory.integral_mono hlhs_int hphi1_int hpt
    have hlhs_val : ∫ u, (a u * Real.log (aBar / bBar) - (aBar / bBar) * b u + a u) ∂ν =
        phi aBar bBar := by
      rw [MeasureTheory.integral_add hsub_int ha_int,
          MeasureTheory.integral_sub (ha_int.mul_const (Real.log (aBar / bBar)))
            (hb_int.const_mul (aBar / bBar)),
          MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
      change aBar * Real.log (aBar / bBar) - (aBar / bBar) * bBar + aBar = aBar * Real.log (aBar / bBar)
      have hcancel : (aBar / bBar) * bBar = aBar := div_mul_cancel₀ aBar (ne_of_gt hbBar_pos)
      linarith
    linarith
  have haBar_le : aBar ≤ 1 := by
    have h1 : ∫ u, a u ∂ν ≤ ∫ _u, (1 : ℝ) ∂ν :=
      MeasureTheory.integral_mono ha_int (integrable_const (1 : ℝ)) (fun u => (ha_mem u).2)
    simpa [aBar] using h1
  have hpart2 : phi (1 - aBar) (1 - bBar) ≤ ∫ u, phi (1 - a u) (1 - b u) ∂ν := by
    rcases haBar_le.eq_or_lt with haBar_eq | haBar_lt
    · have hzero : ∫ u, (1 - a u) ∂ν = 0 := by
        rw [MeasureTheory.integral_sub (integrable_const (1 : ℝ)) ha_int]
        simp [aBar, haBar_eq]
      have hae : (fun u => 1 - a u) =ᵐ[ν] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun u => sub_nonneg.mpr (ha_mem u).2)
          ((integrable_const (1 : ℝ)).sub ha_int)).mp hzero
      have hphi_ae : (fun u => phi (1 - a u) (1 - b u)) =ᵐ[ν] (fun _ => (0 : ℝ)) := by
        filter_upwards [hae] with u hu
        have h0 : 1 - a u = 0 := hu
        rw [h0, phi_zero_left]
      rw [MeasureTheory.integral_congr_ae hphi_ae, MeasureTheory.integral_zero,
          haBar_eq, sub_self, phi_zero_left]
    · have h1aBar_pos : 0 < 1 - aBar := sub_pos.mpr haBar_lt
      have h1bBar_pos : 0 < 1 - bBar := sub_pos.mpr hbBar_lt
      have h1a_int : Integrable (fun u => 1 - a u) ν := (integrable_const (1 : ℝ)).sub ha_int
      have h1b_int : Integrable (fun u => 1 - b u) ν := (integrable_const (1 : ℝ)).sub hb_int
      have hpt : ∀ u, (1 - a u) * Real.log ((1 - aBar) / (1 - bBar)) -
          ((1 - aBar) / (1 - bBar)) * (1 - b u) + (1 - a u) ≤ phi (1 - a u) (1 - b u) := by
        intro u
        refine phi_variational (sub_nonneg.mpr (ha_mem u).2) (sub_nonneg.mpr (hb_mem u).2) ?_
          h1aBar_pos h1bBar_pos
        intro h
        have hbu : b u = 1 := by linarith
        rw [habs1 u hbu, sub_self]
      have hsub_int : Integrable (fun u =>
          (1 - a u) * Real.log ((1 - aBar) / (1 - bBar)) -
          ((1 - aBar) / (1 - bBar)) * (1 - b u)) ν :=
        (h1a_int.mul_const (Real.log ((1 - aBar) / (1 - bBar)))).sub
          (h1b_int.const_mul ((1 - aBar) / (1 - bBar)))
      have hlhs_int : Integrable (fun u =>
          (1 - a u) * Real.log ((1 - aBar) / (1 - bBar)) -
          ((1 - aBar) / (1 - bBar)) * (1 - b u) + (1 - a u)) ν :=
        hsub_int.add h1a_int
      have hint := MeasureTheory.integral_mono hlhs_int hphi2_int hpt
      have h1a_val : ∫ u, (1 - a u) ∂ν = 1 - aBar := by
        rw [MeasureTheory.integral_sub (integrable_const (1 : ℝ)) ha_int]
        simp [aBar]
      have h1b_val : ∫ u, (1 - b u) ∂ν = 1 - bBar := by
        rw [MeasureTheory.integral_sub (integrable_const (1 : ℝ)) hb_int]
        simp [bBar]
      have hlhs_val : ∫ u, ((1 - a u) * Real.log ((1 - aBar) / (1 - bBar)) -
          ((1 - aBar) / (1 - bBar)) * (1 - b u) + (1 - a u)) ∂ν =
          phi (1 - aBar) (1 - bBar) := by
        rw [MeasureTheory.integral_add hsub_int h1a_int,
            MeasureTheory.integral_sub (h1a_int.mul_const (Real.log ((1 - aBar) / (1 - bBar))))
              (h1b_int.const_mul ((1 - aBar) / (1 - bBar))),
            MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
            h1a_val, h1b_val]
        unfold phi
        have hcancel : ((1 - aBar) / (1 - bBar)) * (1 - bBar) = 1 - aBar :=
          div_mul_cancel₀ (1 - aBar) (ne_of_gt h1bBar_pos)
        linarith
      linarith
  have hjensen : kl aBar bBar ≤ ∫ u, kl (a u) (b u) ∂ν := by
    have hadd : ∫ u, kl (a u) (b u) ∂ν =
        (∫ u, phi (a u) (b u) ∂ν) + ∫ u, phi (1 - a u) (1 - b u) ∂ν :=
      MeasureTheory.integral_add hphi1_int hphi2_int
    rw [hadd]
    unfold kl
    linarith
  have hupper : ∫ u, kl (a u) (b u) ∂ν ≤ R := by
    have h1 := MeasureTheory.integral_mono hkl_int (integrable_const R) hkl_le
    simpa using h1
  exact ⟨hjensen, hupper⟩

-- Section 3: Lemma 3 (Algebraic Telescoping Sum-of-Squares Bound)

-- Lemma 3(1): Cubic ramp step inequality.
lemma cubic_ramp_step (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    3 * lam * max 0 a ^ 2 ≤ max 0 (a + lam / 2) ^ 3 - max 0 (a - lam / 2) ^ 3 := by
  by_cases ha0 : a ≤ 0
  · rw [max_eq_left ha0]
    have h1 : max 0 (a - lam / 2) ≤ max 0 (a + lam / 2) := max_le_max_left 0 (by linarith)
    have h0 : 0 ≤ max 0 (a - lam / 2) := le_max_left _ _
    have hpow : max 0 (a - lam / 2) ^ 3 ≤ max 0 (a + lam / 2) ^ 3 :=
      pow_le_pow_left₀ h0 h1 3
    linarith
  · push_neg at ha0
    rw [max_eq_right (le_of_lt ha0)]
    have hplus : 0 ≤ a + lam / 2 := by linarith
    rw [max_eq_right hplus]
    by_cases ha_half : a ≤ lam / 2
    · have hminus : a - lam / 2 ≤ 0 := by linarith
      rw [max_eq_left hminus]
      have hcube : -((lam / 2) ^ 3) ≤ (a - lam / 2) ^ 3 := by
        have hp : (-(a - lam / 2)) ^ 3 ≤ (lam / 2) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        have hid : (-(a - lam / 2)) ^ 3 = -((a - lam / 2) ^ 3) := by ring
        linarith
      have hdiff : (a + lam / 2) ^ 3 - 3 * lam * a ^ 2 = (a - lam / 2) ^ 3 + lam ^ 3 / 4 := by ring
      have hlam3 : 0 < lam ^ 3 := pow_pos hlam 3
      linarith
    · push_neg at ha_half
      have hminus : 0 ≤ a - lam / 2 := by linarith
      rw [max_eq_right hminus]
      have hid : (a + lam / 2) ^ 3 - (a - lam / 2) ^ 3 - 3 * lam * a ^ 2 = lam ^ 3 / 4 := by ring
      have hpos : 0 < lam ^ 3 / 4 := by positivity
      linarith

lemma sum_range_sub_rev (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

-- Lemma 3(2): Telescoping sum-of-squares upper bound.
lemma telescoping_sum_sq_bound {Δ lam η : ℝ} (L : ℕ)
    (hΔ : 0 < Δ) (hlam : 0 < lam)
    (hη_Δ : η ≤ Δ / 8) (hη_lam : η ≤ lam / 2) :
    ∑ k ∈ Finset.range (L + 1), max 0 (Δ - (k : ℝ) * lam + η) ^ 2 ≤
      (Δ / (3 * lam) + 81 / 64) * Δ ^ 2 := by
  have hsplit : ∑ k ∈ Finset.range (L + 1), max 0 (Δ - (k : ℝ) * lam + η) ^ 2 =
      max 0 (Δ + η) ^ 2 +
      ∑ k ∈ Finset.range L, max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam + η) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have hk0 : max 0 (Δ + η) ^ 2 ≤ (81 / 64 : ℝ) * Δ ^ 2 := by
    have hle : max 0 (Δ + η) ≤ (9 / 8 : ℝ) * Δ := by
      apply max_le
      · linarith
      · linarith
    have hnn : 0 ≤ max 0 (Δ + η) := le_max_left _ _
    nlinarith
  have htail_3lam : 3 * lam * ∑ k ∈ Finset.range L, max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam + η) ^ 2 ≤
      Δ ^ 3 := by
    rw [Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range L,
        3 * lam * max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam + η) ^ 2 ≤
        max 0 (Δ - (k : ℝ) * lam) ^ 3 - max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam) ^ 3 := by
      intro k _
      set ak : ℝ := Δ - ((k : ℝ) + 1 / 2) * lam
      have harg_le : Δ - ((k + 1 : ℕ) : ℝ) * lam + η ≤ ak := by
        simp only [ak, Nat.cast_add, Nat.cast_one]
        linarith
      have hmax_le : max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam + η) ≤ max 0 ak :=
        max_le_max_left 0 harg_le
      have hsq_le : max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam + η) ^ 2 ≤ max 0 ak ^ 2 := by
        have hnn : 0 ≤ max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam + η) := le_max_left _ _
        nlinarith
      have h1 : 3 * lam * max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam + η) ^ 2 ≤
          3 * lam * max 0 ak ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by linarith)
      have h2 := cubic_ramp_step ak hlam
      have hplus : ak + lam / 2 = Δ - (k : ℝ) * lam := by
        simp only [ak]
        ring
      have hminus : ak - lam / 2 = Δ - ((k + 1 : ℕ) : ℝ) * lam := by
        simp only [ak, Nat.cast_add, Nat.cast_one]
        ring
      rw [hplus, hminus] at h2
      exact le_trans h1 h2
    have hsum_le := Finset.sum_le_sum hstep
    have htelescope : ∑ k ∈ Finset.range L,
        (max 0 (Δ - (k : ℝ) * lam) ^ 3 - max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam) ^ 3) =
        max 0 (Δ - (0 : ℕ) * lam) ^ 3 - max 0 (Δ - (L : ℝ) * lam) ^ 3 :=
      sum_range_sub_rev (fun k => max 0 (Δ - (k : ℝ) * lam) ^ 3) L
    rw [htelescope] at hsum_le
    have h0 : max 0 (Δ - (0 : ℕ) * lam) ^ 3 = Δ ^ 3 := by
      simp [max_eq_right (le_of_lt hΔ)]
    have hlast_nn : 0 ≤ max 0 (Δ - (L : ℝ) * lam) ^ 3 := by
      have : 0 ≤ max 0 (Δ - (L : ℝ) * lam) := le_max_left _ _
      positivity
    linarith
  have htail : ∑ k ∈ Finset.range L, max 0 (Δ - ((k + 1 : ℕ) : ℝ) * lam + η) ^ 2 ≤
      (Δ / (3 * lam)) * Δ ^ 2 := by
    have h3lam : 0 < 3 * lam := by linarith
    have hdiv := (le_div_iff₀' h3lam).mpr htail_3lam
    have halg : Δ ^ 3 / (3 * lam) = (Δ / (3 * lam)) * Δ ^ 2 := by ring
    linarith
  linarith

end

open scoped Classical

noncomputable section

-- Section 4: Predictable Bernoulli Distributions on Finite Outcome Vectors

abbrev OutcomeVec (N : ℕ) := Fin N → Bool

def prefixVec {N : ℕ} (y : OutcomeVec N) (m : ℕ) (hm : m ≤ N) : OutcomeVec m :=
  fun i => y ⟨i.1, lt_of_lt_of_le i.2 hm⟩

lemma prefixVec_prefixVec {N m k : ℕ} (y : OutcomeVec N) (hm : m ≤ N) (hk : k ≤ m) :
    prefixVec (prefixVec y m hm) k hk = prefixVec y k (le_trans hk hm) := by
  ext i
  rfl

def splitLastEquiv (N : ℕ) : OutcomeVec (N + 1) ≃ OutcomeVec N × Bool where
  toFun y := (fun i => y i.castSucc, y (Fin.last N))
  invFun p := Fin.snoc p.1 p.2
  left_inv y := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv p := by
    rcases p with ⟨y, b⟩
    ext i
    · simp
    · simp

lemma prefixVec_snoc_castSucc {N : ℕ} (y : OutcomeVec N) (b : Bool) (t : Fin N) :
    prefixVec (Fin.snoc y b : OutcomeVec (N + 1)) (t.castSucc : Fin (N + 1)).1
      (Nat.le_of_lt t.castSucc.2) =
      prefixVec y t.1 (Nat.le_of_lt t.2) := by
  ext i
  have hi : i.1 < N := lt_trans i.2 t.2
  simp [prefixVec, Fin.snoc, hi]

lemma prefixVec_snoc_last {N : ℕ} (y : OutcomeVec N) (b : Bool) :
    prefixVec (Fin.snoc y b : OutcomeVec (N + 1)) (Fin.last N).1 (Nat.le_succ N) = y := by
  ext i
  simp [prefixVec, Fin.snoc]

def bernWeight (b : Bool) (p : ℝ) : ℝ :=
  if b then p else 1 - p

lemma sum_bernWeight (p : ℝ) : ∑ b : Bool, bernWeight b p = 1 := by
  simp [bernWeight]

lemma bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernWeight b p := by
  cases b <;> simp [bernWeight] <;> linarith

lemma bernWeight_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < bernWeight b p := by
  cases b <;> simp [bernWeight] <;> linarith

lemma sum_bernWeight_log_ratio (p q : ℝ) :
    ∑ b : Bool, bernWeight b p * Real.log (bernWeight b p / bernWeight b q) = kl p q := by
  simp [bernWeight, kl, phi]

abbrev PredKernel (N : ℕ) := ∀ (t : Fin N), OutcomeVec t.1 → ℝ

def initKernel {N : ℕ} (q : PredKernel (N + 1)) : PredKernel N :=
  fun t pre => q t.castSucc pre

def lastKernel {N : ℕ} (q : PredKernel (N + 1)) : OutcomeVec N → ℝ :=
  fun y => q (Fin.last N) y

def seqWeight {N : ℕ} (q : PredKernel N) (y : OutcomeVec N) : ℝ :=
  ∏ t : Fin N, bernWeight (y t) (q t (prefixVec y t.1 (Nat.le_of_lt t.2)))

lemma seqWeight_zero (q : PredKernel 0) (y : OutcomeVec 0) :
    seqWeight q y = 1 := by
  simp [seqWeight]

lemma seqWeight_snoc {N : ℕ} (q : PredKernel (N + 1)) (y : OutcomeVec N) (b : Bool) :
    seqWeight q (Fin.snoc y b) = seqWeight (initKernel q) y * bernWeight b (lastKernel q y) := by
  unfold seqWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    simp only [initKernel, Fin.snoc_castSucc]
    rw [prefixVec_snoc_castSucc]
  · simp only [lastKernel, Fin.snoc_last]
    rw [prefixVec_snoc_last]

lemma seqWeight_nonneg {N : ℕ} {q : PredKernel N}
    (hq : ∀ t pre, 0 ≤ q t pre ∧ q t pre ≤ 1) (y : OutcomeVec N) :
    0 ≤ seqWeight q y := by
  apply Finset.prod_nonneg
  intro t _
  exact bernWeight_nonneg (hq t _).1 (hq t _).2 (y t)

lemma seqWeight_pos {N : ℕ} {q : PredKernel N}
    (hq : ∀ t pre, 0 < q t pre ∧ q t pre < 1) (y : OutcomeVec N) :
    0 < seqWeight q y := by
  apply Finset.prod_pos
  intro t _
  exact bernWeight_pos (hq t _).1 (hq t _).2 (y t)

lemma sum_outcomeVec_succ {N : ℕ} (f : OutcomeVec (N + 1) → ℝ) :
    ∑ y : OutcomeVec (N + 1), f y =
      ∑ y : OutcomeVec N, ∑ b : Bool, f (Fin.snoc y b) := by
  rw [← (splitLastEquiv N).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

lemma univ_outcomeVec_zero :
    (Finset.univ : Finset (OutcomeVec 0)) = {Fin.elim0} := by
  ext y
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  ext i
  exact Fin.elim0 i

lemma sum_seqWeight_eq_one {N : ℕ} (q : PredKernel N) :
    ∑ y : OutcomeVec N, seqWeight q y = 1 := by
  induction N with
  | zero =>
    rw [univ_outcomeVec_zero, Finset.sum_singleton, seqWeight_zero]
  | succ n ih =>
    rw [sum_outcomeVec_succ]
    simp_rw [seqWeight_snoc, ← Finset.mul_sum, sum_bernWeight, mul_one]
    exact ih (initKernel q)

-- Exact finite KL chain rule on OutcomeVec N.
lemma kl_seqWeight_eq_sum {N : ℕ} {p q : PredKernel N}
    (hp : ∀ t pre, 0 < p t pre ∧ p t pre < 1)
    (hq : ∀ t pre, 0 < q t pre ∧ q t pre < 1) :
    ∑ y : OutcomeVec N, seqWeight p y * Real.log (seqWeight p y / seqWeight q y) =
      ∑ y : OutcomeVec N, seqWeight p y *
        ∑ t : Fin N, kl (p t (prefixVec y t.1 (Nat.le_of_lt t.2)))
          (q t (prefixVec y t.1 (Nat.le_of_lt t.2))) := by
  induction N with
  | zero =>
    rw [univ_outcomeVec_zero, Finset.sum_singleton, Finset.sum_singleton,
        seqWeight_zero, seqWeight_zero]
    simp
  | succ n ih =>
    have hp_init : ∀ t pre, 0 < initKernel p t pre ∧ initKernel p t pre < 1 :=
      fun t pre => hp t.castSucc pre
    have hq_init : ∀ t pre, 0 < initKernel q t pre ∧ initKernel q t pre < 1 :=
      fun t pre => hq t.castSucc pre
    rw [sum_outcomeVec_succ, sum_outcomeVec_succ]
    have hterm_lhs : ∀ y : OutcomeVec n,
        ∑ b : Bool, seqWeight p (Fin.snoc y b) *
          Real.log (seqWeight p (Fin.snoc y b) / seqWeight q (Fin.snoc y b)) =
        seqWeight (initKernel p) y *
          Real.log (seqWeight (initKernel p) y / seqWeight (initKernel q) y) +
        seqWeight (initKernel p) y * kl (lastKernel p y) (lastKernel q y) := by
      intro y
      have hpy : 0 < seqWeight (initKernel p) y := seqWeight_pos hp_init y
      have hqy : 0 < seqWeight (initKernel q) y := seqWeight_pos hq_init y
      have hpl := hp (Fin.last n) y
      have hql := hq (Fin.last n) y
      have hlog_split : ∀ b : Bool,
          seqWeight p (Fin.snoc y b) *
            Real.log (seqWeight p (Fin.snoc y b) / seqWeight q (Fin.snoc y b)) =
          bernWeight b (lastKernel p y) *
            (seqWeight (initKernel p) y *
              Real.log (seqWeight (initKernel p) y / seqWeight (initKernel q) y)) +
          seqWeight (initKernel p) y *
            (bernWeight b (lastKernel p y) *
              Real.log (bernWeight b (lastKernel p y) / bernWeight b (lastKernel q y))) := by
        intro b
        rw [seqWeight_snoc, seqWeight_snoc]
        have hbp : 0 < bernWeight b (lastKernel p y) := bernWeight_pos hpl.1 hpl.2 b
        have hbq : 0 < bernWeight b (lastKernel q y) := bernWeight_pos hql.1 hql.2 b
        have hdiv : (seqWeight (initKernel p) y * bernWeight b (lastKernel p y)) /
            (seqWeight (initKernel q) y * bernWeight b (lastKernel q y)) =
            (seqWeight (initKernel p) y / seqWeight (initKernel q) y) *
            (bernWeight b (lastKernel p y) / bernWeight b (lastKernel q y)) := by
          field_simp
        rw [hdiv, Real.log_mul (by positivity) (by positivity)]
        ring
      simp_rw [hlog_split]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_bernWeight, one_mul,
          ← Finset.mul_sum, sum_bernWeight_log_ratio (lastKernel p y) (lastKernel q y)]
    have hterm_rhs : ∀ y : OutcomeVec n,
        ∑ b : Bool, seqWeight p (Fin.snoc y b) *
          ∑ t : Fin (n + 1),
            kl (p t (prefixVec (Fin.snoc y b) t.1 (Nat.le_of_lt t.2)))
              (q t (prefixVec (Fin.snoc y b) t.1 (Nat.le_of_lt t.2))) =
        seqWeight (initKernel p) y *
          ∑ t : Fin n, kl (initKernel p t (prefixVec y t.1 (Nat.le_of_lt t.2)))
            (initKernel q t (prefixVec y t.1 (Nat.le_of_lt t.2))) +
        seqWeight (initKernel p) y * kl (lastKernel p y) (lastKernel q y) := by
      intro y
      have hinner : ∀ b : Bool,
          ∑ t : Fin (n + 1),
            kl (p t (prefixVec (Fin.snoc y b) t.1 (Nat.le_of_lt t.2)))
              (q t (prefixVec (Fin.snoc y b) t.1 (Nat.le_of_lt t.2))) =
          (∑ t : Fin n, kl (initKernel p t (prefixVec y t.1 (Nat.le_of_lt t.2)))
            (initKernel q t (prefixVec y t.1 (Nat.le_of_lt t.2)))) +
          kl (lastKernel p y) (lastKernel q y) := by
        intro b
        rw [Fin.sum_univ_castSucc]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          simp only [initKernel]
          rw [prefixVec_snoc_castSucc]
        · simp only [lastKernel]
          rw [prefixVec_snoc_last]
      simp_rw [hinner, seqWeight_snoc, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_bernWeight, one_mul]
      ring
    simp_rw [hterm_lhs, hterm_rhs]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih hp_init hq_init]

-- Stopping-time padding invariance on OutcomeVec N.
abbrev StopFamily (N : ℕ) := ∀ (n : ℕ), n ≤ N → OutcomeVec n → Bool

def initStopFamily {N : ℕ} (stop : StopFamily (N + 1)) : StopFamily N :=
  fun n hn pre => stop n (Nat.le_succ_of_le hn) pre

def contPrefix {N : ℕ} (stop : StopFamily N) (t : Fin N) (pre : OutcomeVec t.1) : Bool :=
  decide (∀ (m : ℕ) (hm : m ≤ t.1),
    stop m (le_trans hm (Nat.le_of_lt t.2)) (prefixVec pre m hm) = false)

lemma contPrefix_eq_true_iff {N : ℕ} (stop : StopFamily N) (t : Fin N) (pre : OutcomeVec t.1) :
    contPrefix stop t pre = true ↔
      ∀ (m : ℕ) (hm : m ≤ t.1),
        stop m (le_trans hm (Nat.le_of_lt t.2)) (prefixVec pre m hm) = false := by
  simp [contPrefix]

lemma contPrefix_castSucc {N : ℕ} (stop : StopFamily (N + 1)) (t : Fin N) (pre : OutcomeVec t.1) :
    contPrefix stop t.castSucc pre = contPrefix (initStopFamily stop) t pre := by
  simp [contPrefix, initStopFamily]

def StoppedDetermined {N : ℕ} (stop : StopFamily N) (f : OutcomeVec N → ℝ) : Prop :=
  ∀ y₁ y₂ : OutcomeVec N,
    (∀ t : Fin N, contPrefix stop t (prefixVec y₁ t.1 (Nat.le_of_lt t.2)) = true → y₁ t = y₂ t) →
    f y₁ = f y₂

lemma sum_seqWeight_stopped_eq {N : ℕ} {stop : StopFamily N}
    {p₁ p₂ : PredKernel N} {f : OutcomeVec N → ℝ}
    (hagree : ∀ (t : Fin N) (pre : OutcomeVec t.1),
      contPrefix stop t pre = true → p₁ t pre = p₂ t pre)
    (hdet : StoppedDetermined stop f) :
    ∑ y : OutcomeVec N, seqWeight p₁ y * f y =
      ∑ y : OutcomeVec N, seqWeight p₂ y * f y := by
  induction N with
  | zero =>
    apply Finset.sum_congr rfl
    intro y _
    rw [seqWeight_zero, seqWeight_zero]
  | succ n ih =>
    rw [sum_outcomeVec_succ, sum_outcomeVec_succ]
    set g₁ : OutcomeVec n → ℝ :=
      fun y => ∑ b : Bool, bernWeight b (lastKernel p₁ y) * f (Fin.snoc y b)
    set g₂ : OutcomeVec n → ℝ :=
      fun y => ∑ b : Bool, bernWeight b (lastKernel p₂ y) * f (Fin.snoc y b)
    have hsnoc_eq_of_false : ∀ (y : OutcomeVec n),
        contPrefix stop (Fin.last n) y = false →
        f (Fin.snoc y true) = f (Fin.snoc y false) := by
      intro y hfalse
      apply hdet
      intro t ht
      refine Fin.lastCases ?_ ?_ t ht
      · intro hlast
        rw [prefixVec_snoc_last y true] at hlast
        rw [hfalse] at hlast
        cases hlast
      · intro j _
        simp
    have hg_eq : ∀ y : OutcomeVec n, g₁ y = g₂ y := by
      intro y
      cases hcont : contPrefix stop (Fin.last n) y
      · have hfeq := hsnoc_eq_of_false y hcont
        have hconst : ∀ b : Bool, f (Fin.snoc y b) = f (Fin.snoc y false) := by
          intro b; cases b
          · rfl
          · exact hfeq
        simp only [g₁, g₂, hconst, ← Finset.sum_mul, sum_bernWeight, one_mul]
      · have hp_eq : lastKernel p₁ y = lastKernel p₂ y := hagree (Fin.last n) y hcont
        simp only [g₁, g₂, hp_eq]
    have hg_const_of_false : ∀ y : OutcomeVec n,
        contPrefix stop (Fin.last n) y = false → g₁ y = f (Fin.snoc y false) := by
      intro y hcont
      have hfeq := hsnoc_eq_of_false y hcont
      have hconst : ∀ b : Bool, f (Fin.snoc y b) = f (Fin.snoc y false) := by
        intro b; cases b
        · rfl
        · exact hfeq
      simp only [g₁, hconst, ← Finset.sum_mul, sum_bernWeight, one_mul]
    have hg_det : StoppedDetermined (initStopFamily stop) g₁ := by
      intro y₁ y₂ hy
      cases hcont1 : contPrefix stop (Fin.last n) y₁
      · have hnot : ¬ ∀ (m : ℕ) (hm : m ≤ n),
            stop m (Nat.le_succ_of_le hm) (prefixVec y₁ m hm) = false := by
          intro hall
          have ht : contPrefix stop (Fin.last n) y₁ = true := by
            rw [contPrefix_eq_true_iff]
            intro m hm
            exact hall m hm
          rw [hcont1] at ht
          cases ht
        push_neg at hnot
        have hex : ∃ m : ℕ, ∃ hm : m ≤ n,
            stop m (Nat.le_succ_of_le hm) (prefixVec y₁ m hm) = true := by
          rcases hnot with ⟨m, hm, hne⟩
          exact ⟨m, hm, Bool.eq_true_of_not_eq_false hne⟩
        let m₀ : ℕ := Nat.find hex
        have hm₀_spec : ∃ hm : m₀ ≤ n,
            stop m₀ (Nat.le_succ_of_le hm) (prefixVec y₁ m₀ hm) = true := Nat.find_spec hex
        rcases hm₀_spec with ⟨hm₀_le, hm₀_stop⟩
        have hpre_eq : prefixVec y₁ m₀ hm₀_le = prefixVec y₂ m₀ hm₀_le := by
          ext i
          have hi_lt : i.1 < n := lt_of_lt_of_le i.2 hm₀_le
          have hcont_i : contPrefix (initStopFamily stop) ⟨i.1, hi_lt⟩
              (prefixVec y₁ i.1 (Nat.le_of_lt hi_lt)) = true := by
            rw [contPrefix_eq_true_iff]
            intro m hm
            have hm_lt : m < m₀ := lt_of_le_of_lt hm i.2
            have hmin := Nat.find_min hex hm_lt
            push_neg at hmin
            have hfalse := hmin (le_trans hm (Nat.le_of_lt hi_lt))
            have hfalse' : stop m (Nat.le_succ_of_le (le_trans hm (Nat.le_of_lt hi_lt)))
                (prefixVec y₁ m (le_trans hm (Nat.le_of_lt hi_lt))) = false :=
              Bool.eq_false_iff.mpr hfalse
            simpa [initStopFamily, prefixVec_prefixVec] using hfalse'
          exact hy ⟨i.1, hi_lt⟩ hcont_i
        have hcont2 : contPrefix stop (Fin.last n) y₂ = false := by
          cases h2 : contPrefix stop (Fin.last n) y₂
          · rfl
          · exfalso
            rw [contPrefix_eq_true_iff] at h2
            have h2m := h2 m₀ hm₀_le
            rw [← hpre_eq] at h2m
            rw [hm₀_stop] at h2m
            cases h2m
        rw [hg_const_of_false y₁ hcont1, hg_const_of_false y₂ hcont2]
        apply hdet
        intro t ht
        refine Fin.lastCases ?_ ?_ t ht
        · intro hlast
          rw [prefixVec_snoc_last y₁ false, hcont1] at hlast
          cases hlast
        · intro j hj
          rw [prefixVec_snoc_castSucc y₁ false j, contPrefix_castSucc] at hj
          simpa using hy j hj
      · have hy_all : y₁ = y₂ := by
          ext t
          apply hy t
          rw [contPrefix_eq_true_iff] at hcont1 ⊢
          intro m hm
          have h1 := hcont1 m (le_trans hm (Nat.le_of_lt t.2))
          simpa [initStopFamily, prefixVec_prefixVec] using h1
        rw [hy_all]
    have hlhs : ∑ y : OutcomeVec n, ∑ b : Bool,
        seqWeight p₁ (Fin.snoc y b) * f (Fin.snoc y b) =
        ∑ y : OutcomeVec n, seqWeight (initKernel p₁) y * g₁ y := by
      apply Finset.sum_congr rfl
      intro y _
      simp_rw [seqWeight_snoc, mul_assoc, ← Finset.mul_sum]
      rfl
    have hrhs : ∑ y : OutcomeVec n, ∑ b : Bool,
        seqWeight p₂ (Fin.snoc y b) * f (Fin.snoc y b) =
        ∑ y : OutcomeVec n, seqWeight (initKernel p₂) y * g₁ y := by
      apply Finset.sum_congr rfl
      intro y _
      simp_rw [seqWeight_snoc, mul_assoc, ← Finset.mul_sum]
      change seqWeight (initKernel p₂) y * g₂ y = seqWeight (initKernel p₂) y * g₁ y
      rw [hg_eq y]
    rw [hlhs, hrhs]
    refine ih (p₁ := initKernel p₁) (p₂ := initKernel p₂) (stop := initStopFamily stop) ?_ hg_det
    intro t pre ht
    exact hagree t.castSucc pre (by rw [contPrefix_castSucc]; exact ht)

-- Section 5: Sequential Selection Model, Partitions, Persistence, and Adaptive Rules

abbrev Record (K : ℕ) := Fin K × Bool

abbrev History (K n : ℕ) := Fin n → Record K

def emptyHistory (K : ℕ) : History K 0 :=
  Fin.elim0

def prefixHistory {K n : ℕ} (h : History K n) (m : ℕ) (hm : m ≤ n) : History K m :=
  fun i => h ⟨i.1, lt_of_lt_of_le i.2 hm⟩

def playCount {K n : ℕ} (h : History K n) (j : Fin K) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => (h t).1 = j)).card

lemma playCount_empty (K : ℕ) (j : Fin K) :
    playCount (emptyHistory K) j = 0 := by
  simp [playCount]

lemma playCount_le {K n : ℕ} (h : History K n) (j : Fin K) :
    playCount h j ≤ n := by
  calc playCount h j
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

lemma playCount_snoc {K n : ℕ} (h : History K n) (a : Fin K) (y : Bool) (j : Fin K) :
    playCount (Fin.snoc h (a, y) : History K (n + 1)) j =
      playCount h j + if a = j then 1 else 0 := by
  unfold playCount
  have hcard : ∀ (P : Fin (n + 1) → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter (fun t : Fin n => P t.castSucc)).card +
        if P (Fin.last n) then 1 else 0 := by
    intro P _
    simp_rw [Finset.card_filter]
    rw [Fin.sum_univ_castSucc]
  rw [hcard]
  congr 1
  · congr 1
    ext t
    simp
  · simp

lemma playCount_prefix_mono {K n m₁ m₂ : ℕ} (h : History K n)
    (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) (j : Fin K) :
    playCount (prefixHistory h m₁ (le_trans hm₁ hm₂)) j ≤
      playCount (prefixHistory h m₂ hm₂) j := by
  unfold playCount
  let emb : Fin m₁ ↪ Fin m₂ :=
    ⟨fun t => ⟨t.1, lt_of_lt_of_le t.2 hm₁⟩, by
      intro a b hab
      dsimp only at hab
      exact Fin.ext (Fin.mk.inj hab)⟩
  have hsub : (Finset.univ.filter (fun t : Fin m₁ =>
      (prefixHistory h m₁ (le_trans hm₁ hm₂) t).1 = j)).map emb ⊆
      Finset.univ.filter (fun t : Fin m₂ => (prefixHistory h m₂ hm₂ t).1 = j) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixHistory, emb,
      Function.Embedding.coeFn_mk] at ht ⊢
    exact ht
  calc (Finset.univ.filter (fun t : Fin m₁ =>
        (prefixHistory h m₁ (le_trans hm₁ hm₂) t).1 = j)).card
      = ((Finset.univ.filter (fun t : Fin m₁ =>
          (prefixHistory h m₁ (le_trans hm₁ hm₂) t).1 = j)).map emb).card :=
        (Finset.card_map emb).symm
    _ ≤ (Finset.univ.filter (fun t : Fin m₂ => (prefixHistory h m₂ hm₂ t).1 = j)).card :=
        Finset.card_le_card hsub

lemma playCount_prefix_lt_of_eq {K n m₁ m₂ : ℕ} (h : History K n)
    (hm₁ : m₁ < m₂) (hm₂ : m₂ ≤ n) (j : Fin K)
    (hact : (h ⟨m₁, lt_of_lt_of_le hm₁ hm₂⟩).1 = j) :
    playCount (prefixHistory h m₁ (le_trans (le_of_lt hm₁) hm₂)) j <
      playCount (prefixHistory h m₂ hm₂) j := by
  have hm1_le : m₁ + 1 ≤ m₂ := Nat.succ_le_of_lt hm₁
  have hstep : prefixHistory h (m₁ + 1) (le_trans hm1_le hm₂) =
      Fin.snoc (prefixHistory h m₁ (le_trans (le_of_lt hm₁) hm₂))
        (h ⟨m₁, lt_of_lt_of_le hm₁ hm₂⟩) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [prefixHistory]
    · intro t
      simp [prefixHistory]
  have h1 : playCount (prefixHistory h m₁ (le_trans (le_of_lt hm₁) hm₂)) j + 1 =
      playCount (prefixHistory h (m₁ + 1) (le_trans hm1_le hm₂)) j := by
    rw [hstep, playCount_snoc, if_pos hact]
  have h2 := playCount_prefix_mono h hm1_le hm₂ j
  omega

-- Partition G of Fin K strategies and largest group size K_max.
structure StrategyPartition (K : ℕ) where
  blocks : Finset (Finset (Fin K))
  nonempty_mem : ∀ g ∈ blocks, g.Nonempty
  pairwise_disjoint : (blocks : Set (Finset (Fin K))).PairwiseDisjoint id
  biUnion_eq_univ : blocks.biUnion id = Finset.univ

def sameGroup {K : ℕ} (G : StrategyPartition K) (i j : Fin K) : Prop :=
  ∃ g ∈ G.blocks, i ∈ g ∧ j ∈ g

lemma sameGroup_refl {K : ℕ} (G : StrategyPartition K) (i : Fin K) :
    sameGroup G i i := by
  have hi : i ∈ G.blocks.biUnion id := by
    rw [G.biUnion_eq_univ]
    exact Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hi with ⟨g, hg, hig⟩
  exact ⟨g, hg, hig, hig⟩

def maxGroupSize {K : ℕ} (G : StrategyPartition K) : ℕ :=
  G.blocks.sup Finset.card

-- Environment kernel on public records Record K = Fin K × Bool.
structure Environment (K : ℕ) where
  winProb : ∀ (n : ℕ), History K n → Fin K → ℝ
  winProb_mem : ∀ n h j, 0 ≤ winProb n h j ∧ winProb n h j ≤ 1

-- Persistent environment matching question.json verbatim.
def IsPersistent {K : ℕ} (E : Environment K) (q : ℝ) : Prop :=
  ∀ (n : ℕ) (h : History K n) (t k : ℕ) (htk : t + k ≤ n) (j : Fin K),
    (∀ m : Fin k, (h ⟨t + m.1, by omega⟩).1 = j) →
    ∀ (r s : ℕ) (_hrs : r < s) (_hsk : s ≤ k),
      E.winProb (t + r) (prefixHistory h (t + r) (by omega)) j < q →
      E.winProb (t + s) (prefixHistory h (t + s) (by omega)) j ≤ q

-- Success class matching question.json verbatim.
def InSuccessClass {K : ℕ} (E : Environment K) (q Δ lam : ℝ) (G : StrategyPartition K) : Prop :=
  IsPersistent E q ∧
  (∃ j : Fin K, q + Δ ≤ E.winProb 0 (emptyHistory K) j) ∧
  (∀ (n : ℕ) (h : History K n) (a : Fin K) (y : Bool) (j : Fin K),
    (sameGroup G a j → E.winProb n h j - E.winProb (n + 1) (Fin.snoc h (a, y)) j ≤ lam) ∧
    (¬ sameGroup G a j → E.winProb n h j ≤ E.winProb (n + 1) (Fin.snoc h (a, y)) j))

-- Discrete measurability into finite/countable target spaces without auxiliary MeasurableSpace instances.
def MeasurableDiscrete {Ω α : Type*} [MeasurableSpace Ω] (g : Ω → α) : Prop :=
  ∀ a : α, MeasurableSet {u : Ω | g u = a}

lemma measurableDiscrete_const {Ω α : Type*} [MeasurableSpace Ω] (a : α) :
    MeasurableDiscrete (fun _ : Ω => a) := by
  intro b
  by_cases h : a = b
  · subst h
    simp [MeasurableSet.univ]
  · have heq : {u : Ω | a = b} = ∅ := by
      ext u
      simp [h]
    rw [heq]
    exact MeasurableSet.empty

lemma measurableDiscrete_of_measurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {g : Ω → α} (hg : Measurable g) :
    MeasurableDiscrete g := by
  intro a
  exact hg (measurableSet_singleton a)

lemma measurableDiscrete_prodMk {Ω α β : Type*} [MeasurableSpace Ω]
    {g₁ : Ω → α} {g₂ : Ω → β}
    (h₁ : MeasurableDiscrete g₁) (h₂ : MeasurableDiscrete g₂) :
    MeasurableDiscrete (fun u => (g₁ u, g₂ u)) := by
  intro p
  have heq : {u : Ω | (g₁ u, g₂ u) = p} = {u : Ω | g₁ u = p.1} ∩ {u : Ω | g₂ u = p.2} := by
    ext u
    simp [Prod.ext_iff]
  rw [heq]
  exact (h₁ p.1).inter (h₂ p.2)

lemma measurableDiscrete_comp {Ω α β : Type*} [MeasurableSpace Ω] [Countable α]
    {g : Ω → α} (hg : MeasurableDiscrete g) (f : α → β) :
    MeasurableDiscrete (fun u => f (g u)) := by
  intro b
  have heq : {u : Ω | f (g u) = b} =
      ⋃ a : α, if f a = b then {u : Ω | g u = a} else ∅ := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hu
      exact ⟨g u, by simp [hu]⟩
    · rintro ⟨a, ha⟩
      by_cases hfa : f a = b
      · rw [if_pos hfa] at ha
        simp only [Set.mem_setOf_eq] at ha
        rw [ha, hfa]
      · rw [if_neg hfa] at ha
        exact False.elim ha
  rw [heq]
  refine MeasurableSet.iUnion (fun a => ?_)
  split_ifs
  · exact hg a
  · exact MeasurableSet.empty

lemma measurableDiscrete_apply {Ω α β : Type*} [MeasurableSpace Ω] [Countable α]
    {g : Ω → α} {F : Ω → α → β}
    (hg : MeasurableDiscrete g) (hF : ∀ a : α, MeasurableDiscrete (fun u => F u a)) :
    MeasurableDiscrete (fun u => F u (g u)) := by
  intro b
  have heq : {u : Ω | F u (g u) = b} =
      ⋃ a : α, {u : Ω | g u = a} ∩ {u : Ω | F u a = b} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hu
      exact ⟨g u, rfl, hu⟩
    · rintro ⟨a, ha, hFu⟩
      rwa [ha]
  rw [heq]
  exact MeasurableSet.iUnion (fun a => (hg a).inter (hF a b))

lemma measurable_of_measurableDiscrete_comp {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Countable α] {g : Ω → α} (hg : MeasurableDiscrete g) (f : α → β) :
    Measurable (fun u => f (g u)) := by
  intro s _
  have heq : (fun u => f (g u)) ⁻¹' s =
      ⋃ a : α, if f a ∈ s then {u : Ω | g u = a} else ∅ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hu
      exact ⟨g u, by simp [hu]⟩
    · rintro ⟨a, ha⟩
      by_cases hfa : f a ∈ s
      · rw [if_pos hfa] at ha
        simp only [Set.mem_setOf_eq] at ha
        rw [ha]
        exact hfa
      · rw [if_neg hfa] at ha
        exact False.elim ha
  rw [heq]
  refine MeasurableSet.iUnion (fun a => ?_)
  split_ifs
  · exact hg a
  · exact MeasurableSet.empty

-- Adaptive randomized rule with arbitrary private seed probability space (Seed, ν).
structure AdaptiveRule.{u} (K N : ℕ) where
  Seed : Type u
  instMeas : MeasurableSpace Seed
  seedLaw : Measure Seed
  instProb : IsProbabilityMeasure seedLaw
  stopAt : ∀ (n : ℕ), n ≤ N → Seed → History K n → Bool
  stopAt_top : ∀ u h, stopAt N le_rfl u h = true
  stopAt_measurable : ∀ (n : ℕ) (hn : n ≤ N) (h : History K n),
    @Measurable Seed Bool instMeas _ (fun u => stopAt n hn u h)
  selectAt : ∀ (n : ℕ), n < N → Seed → History K n → Fin K
  selectAt_measurable : ∀ (n : ℕ) (hn : n < N) (h : History K n),
    @Measurable Seed (Fin K) instMeas _ (fun u => selectAt n hn u h)
  recommendAt : ∀ (n : ℕ), n ≤ N → Seed → History K n → Option (Fin K)
  recommendAt_measurable : ∀ (n : ℕ) (hn : n ≤ N) (h : History K n),
    @MeasurableDiscrete Seed (Option (Fin K)) instMeas (fun u => recommendAt n hn u h)

-- Execution of an adaptive rule on outcome prefixes and full outcome vectors.
def histPrefix {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) :
    ∀ (m : ℕ), m ≤ N → OutcomeVec m → History K m
  | 0, _, _ => emptyHistory K
  | m + 1, hm, pre =>
    let h_prev := histPrefix π u m (Nat.le_of_succ_le hm) (fun i => pre i.castSucc)
    Fin.snoc h_prev (π.selectAt m hm u h_prev, pre (Fin.last m))

def histExec {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N)
    (m : ℕ) (hm : m ≤ N) : History K m :=
  histPrefix π u m hm (prefixVec y m hm)

def actionPrefix {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed)
    (t : Fin N) (pre : OutcomeVec t.1) : Fin K :=
  π.selectAt t.1 t.2 u (histPrefix π u t.1 (Nat.le_of_lt t.2) pre)

def actionAt {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N) (t : Fin N) :
    Fin K :=
  actionPrefix π u t (prefixVec y t.1 (Nat.le_of_lt t.2))

lemma histExec_succ {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N)
    (m : ℕ) (hm : m + 1 ≤ N) :
    histExec π u y (m + 1) hm =
      Fin.snoc (histExec π u y m (Nat.le_of_succ_le hm))
        (actionAt π u y ⟨m, hm⟩, y ⟨m, hm⟩) := by
  rfl

lemma prefixHistory_histExec {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N)
    (m₁ m₂ : ℕ) (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ N) :
    prefixHistory (histExec π u y m₂ hm₂) m₁ h12 = histExec π u y m₁ (le_trans h12 hm₂) := by
  induction m₂ with
  | zero =>
    have hm₁ : m₁ = 0 := Nat.le_zero.mp h12
    subst hm₁
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · funext i
      rfl
    · have hle : m₁ ≤ k := Nat.le_of_lt_succ hlt
      have hpre : prefixHistory (histExec π u y (k + 1) hm₂) m₁ h12 =
          prefixHistory (histExec π u y k (Nat.le_of_succ_le hm₂)) m₁ hle := by
        funext i
        rw [histExec_succ]
        have hi : i.1 < k := lt_of_lt_of_le i.2 hle
        simp [prefixHistory, Fin.snoc, hi]
      rw [hpre]
      exact ih hle (Nat.le_of_succ_le hm₂)

lemma histExec_apply_action {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N)
    (m : ℕ) (hm : m ≤ N) (t : Fin m) :
    (histExec π u y m hm t).1 = actionAt π u y ⟨t.1, lt_of_lt_of_le t.2 hm⟩ := by
  have h1 := prefixHistory_histExec π u y (t.1 + 1) m t.2 hm
  have h2 : (histExec π u y m hm t).1 =
      (prefixHistory (histExec π u y m hm) (t.1 + 1) t.2 (Fin.last t.1)).1 := by
    simp [prefixHistory]
  rw [h2, h1, histExec_succ]
  simp

def stopFamily {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) : StopFamily N :=
  fun n hn pre => π.stopAt n hn u (histPrefix π u n hn pre)

def contAt {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed)
    (t : Fin N) (pre : OutcomeVec t.1) : Bool :=
  contPrefix (stopFamily π u) t pre

def tau {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N) : ℕ :=
  (Finset.univ.filter (fun t : Fin N =>
    contAt π u t (prefixVec y t.1 (Nat.le_of_lt t.2)) = true)).card

lemma tau_le {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N) :
    tau π u y ≤ N := by
  calc tau π u y
      ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = N := by simp

lemma finset_downward_closed_mem_iff {N : ℕ} (S : Finset (Fin N))
    (hdown : ∀ t₁ t₂ : Fin N, t₁.1 ≤ t₂.1 → t₂ ∈ S → t₁ ∈ S) :
    ∀ t : Fin N, t ∈ S ↔ t.1 < S.card := by
  intro t
  constructor
  · intro ht
    have hsub : Finset.univ.filter (fun s : Fin N => s.1 ≤ t.1) ⊆ S := by
      intro s hs
      exact hdown s t (Finset.mem_filter.mp hs).2 ht
    have hcard : (Finset.univ.filter (fun s : Fin N => s.1 ≤ t.1)).card = t.1 + 1 := by
      have hbij : (Finset.univ.filter (fun s : Fin N => s.1 ≤ t.1)).card =
          (Finset.range (t.1 + 1)).card := by
        refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
        · intro s hs
          have hle := (Finset.mem_filter.mp hs).2
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro k hk
          have hk' : k ≤ t.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          refine ⟨⟨k, lt_of_le_of_lt hk' t.2⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hk'
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun s : Fin N => s.1 < t.1) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      exact hnot (hdown t s (Nat.le_of_not_lt hge) hs)
    have hcard : (Finset.univ.filter (fun s : Fin N => s.1 < t.1)).card = t.1 := by
      have hbij : (Finset.univ.filter (fun s : Fin N => s.1 < t.1)).card =
          (Finset.range t.1).card := by
        refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
        · intro s hs
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro k hk
          have hk' : k < t.1 := Finset.mem_range.mp hk
          refine ⟨⟨k, lt_trans hk' t.2⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hk'
      rw [hbij, Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega

lemma contAt_eq_true_iff_lt_tau {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N)
    (t : Fin N) :
    contAt π u t (prefixVec y t.1 (Nat.le_of_lt t.2)) = true ↔ t.1 < tau π u y := by
  let S : Finset (Fin N) :=
    Finset.univ.filter (fun s : Fin N =>
      contAt π u s (prefixVec y s.1 (Nat.le_of_lt s.2)) = true)
  have hdown : ∀ t₁ t₂ : Fin N, t₁.1 ≤ t₂.1 → t₂ ∈ S → t₁ ∈ S := by
    intro t₁ t₂ h12 ht₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, contAt, contPrefix_eq_true_iff]
      at ht₂ ⊢
    intro m hm
    have h2 := ht₂ m (le_trans hm h12)
    simpa [prefixVec_prefixVec] using h2
  have hmem := finset_downward_closed_mem_iff S hdown t
  simpa [S, tau] using hmem

lemma stopAt_lt_tau {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N)
    (m : ℕ) (hm : m < tau π u y) :
    π.stopAt m (le_trans (le_of_lt hm) (tau_le π u y)) u
      (histExec π u y m (le_trans (le_of_lt hm) (tau_le π u y))) = false := by
  have hmN : m < N := lt_of_lt_of_le hm (tau_le π u y)
  have hcont : contAt π u ⟨m, hmN⟩ (prefixVec y m (Nat.le_of_lt hmN)) = true :=
    (contAt_eq_true_iff_lt_tau π u y ⟨m, hmN⟩).mpr hm
  rw [contAt, contPrefix_eq_true_iff] at hcont
  simpa [stopFamily, histExec, prefixVec_prefixVec] using hcont m le_rfl

lemma stopAt_tau {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N) :
    π.stopAt (tau π u y) (tau_le π u y) u (histExec π u y (tau π u y) (tau_le π u y)) = true := by
  rcases (tau_le π u y).eq_or_lt with hEq | hLt
  · generalize_proofs hle
    revert hle
    rw [hEq]
    intro _
    exact π.stopAt_top u _
  · have hnot : ¬ contPrefix (stopFamily π u) ⟨tau π u y, hLt⟩
        (prefixVec y (tau π u y) (Nat.le_of_lt hLt)) = true := by
      intro htrue
      have h := (contAt_eq_true_iff_lt_tau π u y ⟨tau π u y, hLt⟩).mp htrue
      exact Nat.lt_irrefl _ h
    rw [contPrefix_eq_true_iff] at hnot
    push_neg at hnot
    rcases hnot with ⟨m, hm_le, hm_ne⟩
    rcases hm_le.eq_or_lt with rfl | hm_lt
    · have htrue := Bool.eq_true_of_not_eq_false hm_ne
      simpa [stopFamily, histExec, prefixVec_prefixVec] using htrue
    · exfalso
      have hfalse := stopAt_lt_tau π u y m hm_lt
      exact hm_ne (by simpa [stopFamily, histExec, prefixVec_prefixVec] using hfalse)

def stopHistory {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N) :
    History K (tau π u y) :=
  histExec π u y (tau π u y) (tau_le π u y)

def recAt {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N) : Option (Fin K) :=
  π.recommendAt (tau π u y) (tau_le π u y) u (stopHistory π u y)

-- Stopped-determinedness of tau and recAt.
lemma tau_and_recAt_eq_of_prefix_agree {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed)
    {y₁ y₂ : OutcomeVec N}
    (hagree : ∀ t : Fin N, contAt π u t (prefixVec y₁ t.1 (Nat.le_of_lt t.2)) = true → y₁ t = y₂ t) :
    tau π u y₁ = tau π u y₂ ∧ recAt π u y₁ = recAt π u y₂ := by
  have hpre_tau : prefixVec y₁ (tau π u y₁) (tau_le π u y₁) =
      prefixVec y₂ (tau π u y₁) (tau_le π u y₁) := by
    ext i
    have hiN : i.1 < N := lt_of_lt_of_le i.2 (tau_le π u y₁)
    have hcont : contAt π u ⟨i.1, hiN⟩ (prefixVec y₁ i.1 (Nat.le_of_lt hiN)) = true :=
      (contAt_eq_true_iff_lt_tau π u y₁ ⟨i.1, hiN⟩).mpr i.2
    exact hagree ⟨i.1, hiN⟩ hcont
  have htau_eq : tau π u y₁ = tau π u y₂ := by
    have hcont_iff : ∀ t : Fin N,
        contAt π u t (prefixVec y₂ t.1 (Nat.le_of_lt t.2)) = true ↔ t.1 < tau π u y₁ := by
      intro t
      constructor
      · intro h2
        by_contra hge
        have hle : tau π u y₁ ≤ t.1 := Nat.le_of_not_lt hge
        rw [contAt, contPrefix_eq_true_iff] at h2
        have h2m := h2 (tau π u y₁) hle
        have hpre_eq : prefixVec (prefixVec y₂ t.1 (Nat.le_of_lt t.2)) (tau π u y₁) hle =
            prefixVec y₁ (tau π u y₁) (tau_le π u y₁) := by
          rw [prefixVec_prefixVec, hpre_tau]
        rw [hpre_eq] at h2m
        have hstop := stopAt_tau π u y₁
        change stopFamily π u (tau π u y₁) (tau_le π u y₁)
          (prefixVec y₁ (tau π u y₁) (tau_le π u y₁)) = true at hstop
        rw [hstop] at h2m
        cases h2m
      · intro ht_lt
        rw [contAt, contPrefix_eq_true_iff]
        intro m hm
        have hm_lt : m < tau π u y₁ := lt_of_le_of_lt hm ht_lt
        have hpre_eq : prefixVec (prefixVec y₂ t.1 (Nat.le_of_lt t.2)) m hm =
            prefixVec y₁ m (le_trans (le_of_lt hm_lt) (tau_le π u y₁)) := by
          ext i
          have hi_lt : i.1 < tau π u y₁ := lt_of_lt_of_le i.2 (le_of_lt hm_lt)
          have h := congrFun hpre_tau ⟨i.1, hi_lt⟩
          simpa [prefixVec] using h.symm
        rw [hpre_eq]
        exact stopAt_lt_tau π u y₁ m hm_lt
    unfold tau
    have hfilter : Finset.univ.filter (fun t : Fin N =>
        contAt π u t (prefixVec y₂ t.1 (Nat.le_of_lt t.2)) = true) =
        Finset.univ.filter (fun t : Fin N =>
          contAt π u t (prefixVec y₁ t.1 (Nat.le_of_lt t.2)) = true) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcont_iff,
        contAt_eq_true_iff_lt_tau]
    rw [hfilter]
  refine ⟨htau_eq, ?_⟩
  unfold recAt stopHistory histExec
  have hgen : ∀ (n₁ n₂ : ℕ) (hn₁ : n₁ ≤ N) (hn₂ : n₂ ≤ N) (heq : n₁ = n₂)
      (hpre : prefixVec y₁ n₁ hn₁ = prefixVec y₂ n₁ hn₁),
      π.recommendAt n₁ hn₁ u (histPrefix π u n₁ hn₁ (prefixVec y₁ n₁ hn₁)) =
      π.recommendAt n₂ hn₂ u (histPrefix π u n₂ hn₂ (prefixVec y₂ n₂ hn₂)) := by
    intro n₁ n₂ hn₁ hn₂ heq hpre
    subst heq
    rw [hpre]
  exact hgen (tau π u y₁) (tau π u y₂) (tau_le π u y₁) (tau_le π u y₂) htau_eq hpre_tau

lemma stoppedDetermined_recAt_indicator {K N : ℕ} (π : AdaptiveRule K N) (u : π.Seed) (i : Fin K) :
    StoppedDetermined (stopFamily π u) (fun y => if recAt π u y = some i then (1 : ℝ) else 0) := by
  intro y₁ y₂ hagree
  have h := (tau_and_recAt_eq_of_prefix_agree π u hagree).2
  dsimp only
  rw [h]

-- Environment kernels, path weights, events, and probabilities.
def envKernel {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N) (u : π.Seed) : PredKernel N :=
  fun t pre => E.winProb t.1 (histPrefix π u t.1 (Nat.le_of_lt t.2) pre) (actionPrefix π u t pre)

def paddedKernel {K N : ℕ} (p₀ : ℝ) (E : Environment K) (π : AdaptiveRule K N) (u : π.Seed) :
    PredKernel N :=
  fun t pre => if contAt π u t pre = true then envKernel E π u t pre else p₀

def pathWeight {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N) (u : π.Seed)
    (y : OutcomeVec N) : ℝ :=
  seqWeight (envKernel E π u) y

def paddedWeight {K N : ℕ} (p₀ : ℝ) (E : Environment K) (π : AdaptiveRule K N) (u : π.Seed)
    (y : OutcomeVec N) : ℝ :=
  seqWeight (paddedKernel p₀ E π u) y

lemma pathWeight_nonneg {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N) (u : π.Seed)
    (y : OutcomeVec N) :
    0 ≤ pathWeight E π u y :=
  seqWeight_nonneg (fun t _ => E.winProb_mem t.1 _ _) y

lemma sum_pathWeight_eq_one {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N) (u : π.Seed) :
    ∑ y : OutcomeVec N, pathWeight E π u y = 1 :=
  sum_seqWeight_eq_one (envKernel E π u)

lemma sum_paddedWeight_eq_one {K N : ℕ} (p₀ : ℝ) (E : Environment K)
    (π : AdaptiveRule K N) (u : π.Seed) :
    ∑ y : OutcomeVec N, paddedWeight p₀ E π u y = 1 :=
  sum_seqWeight_eq_one (paddedKernel p₀ E π u)

lemma sum_pathWeight_rec_eq_padded {K N : ℕ} (p₀ : ℝ) (E : Environment K)
    (π : AdaptiveRule K N) (u : π.Seed) (i : Fin K) :
    (∑ y : OutcomeVec N, if recAt π u y = some i then pathWeight E π u y else 0) =
      ∑ y : OutcomeVec N, if recAt π u y = some i then paddedWeight p₀ E π u y else 0 := by
  have h1 : (∑ y : OutcomeVec N, if recAt π u y = some i then pathWeight E π u y else 0) =
      ∑ y : OutcomeVec N, pathWeight E π u y * (if recAt π u y = some i then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  have h2 : (∑ y : OutcomeVec N, if recAt π u y = some i then paddedWeight p₀ E π u y else 0) =
      ∑ y : OutcomeVec N, paddedWeight p₀ E π u y * (if recAt π u y = some i then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  rw [h1, h2]
  refine sum_seqWeight_stopped_eq (stop := stopFamily π u) ?_
    (stoppedDetermined_recAt_indicator π u i)
  intro t pre hcont
  simp [paddedKernel, contAt, hcont]

-- Validity failure event and success event at stopping time τ.
def badRecEvent {K N : ℕ} (E : Environment K) (q : ℝ) (π : AdaptiveRule K N)
    (u : π.Seed) (y : OutcomeVec N) : Prop :=
  ∃ j : Fin K, recAt π u y = some j ∧ E.winProb (tau π u y) (stopHistory π u y) j < q

def goodRecEvent {K N : ℕ} (E : Environment K) (q : ℝ) (π : AdaptiveRule K N)
    (u : π.Seed) (y : OutcomeVec N) : Prop :=
  ∃ j : Fin K, recAt π u y = some j ∧ q ≤ E.winProb (tau π u y) (stopHistory π u y) j

def badRecCond {K N : ℕ} (E : Environment K) (q : ℝ) (π : AdaptiveRule K N) (u : π.Seed) : ℝ :=
  ∑ y : OutcomeVec N, if badRecEvent E q π u y then pathWeight E π u y else 0

def goodRecCond {K N : ℕ} (E : Environment K) (q : ℝ) (π : AdaptiveRule K N) (u : π.Seed) : ℝ :=
  ∑ y : OutcomeVec N, if goodRecEvent E q π u y then pathWeight E π u y else 0

def recCond {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N) (j : Fin K) (u : π.Seed) : ℝ :=
  ∑ y : OutcomeVec N, if recAt π u y = some j then pathWeight E π u y else 0

def badRecProb {K N : ℕ} (E : Environment K) (q : ℝ) (π : AdaptiveRule K N) : ℝ :=
  letI := π.instMeas
  ∫ u, badRecCond E q π u ∂π.seedLaw

def goodRecProb {K N : ℕ} (E : Environment K) (q : ℝ) (π : AdaptiveRule K N) : ℝ :=
  letI := π.instMeas
  ∫ u, goodRecCond E q π u ∂π.seedLaw

def recProb {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N) (j : Fin K) : ℝ :=
  letI := π.instMeas
  ∫ u, recCond E π j u ∂π.seedLaw

-- Measurability of execution and conditional probabilities in the private seed u.
lemma measurableDiscrete_histPrefix {K N : ℕ} (π : AdaptiveRule K N) :
    ∀ (m : ℕ) (hm : m ≤ N) (pre : OutcomeVec m),
      @MeasurableDiscrete π.Seed (History K m) π.instMeas (fun u => histPrefix π u m hm pre) := by
  letI := π.instMeas
  intro m
  induction m with
  | zero =>
    intro _ _
    exact measurableDiscrete_const (emptyHistory K)
  | succ k ih =>
    intro hm pre
    have hprev := ih (Nat.le_of_succ_le hm) (fun i => pre i.castSucc)
    have hact : MeasurableDiscrete (fun u => π.selectAt k hm u
        (histPrefix π u k (Nat.le_of_succ_le hm) (fun i => pre i.castSucc))) :=
      measurableDiscrete_apply hprev (fun h =>
        measurableDiscrete_of_measurable (π.selectAt_measurable k hm h))
    have hpair := measurableDiscrete_prodMk hprev hact
    exact measurableDiscrete_comp hpair
      (fun p : History K k × Fin K => (Fin.snoc p.1 (p.2, pre (Fin.last k)) : History K (k + 1)))

lemma measurableDiscrete_actionPrefix {K N : ℕ} (π : AdaptiveRule K N)
    (t : Fin N) (pre : OutcomeVec t.1) :
    @MeasurableDiscrete π.Seed (Fin K) π.instMeas (fun u => actionPrefix π u t pre) := by
  letI := π.instMeas
  unfold actionPrefix
  exact measurableDiscrete_apply
    (measurableDiscrete_histPrefix π t.1 (Nat.le_of_lt t.2) pre)
    (fun h => measurableDiscrete_of_measurable (π.selectAt_measurable t.1 t.2 h))

lemma measurableDiscrete_stopFamily {K N : ℕ} (π : AdaptiveRule K N)
    (n : ℕ) (hn : n ≤ N) (pre : OutcomeVec n) :
    @MeasurableDiscrete π.Seed Bool π.instMeas (fun u => stopFamily π u n hn pre) := by
  letI := π.instMeas
  unfold stopFamily
  exact measurableDiscrete_apply
    (measurableDiscrete_histPrefix π n hn pre)
    (fun h => measurableDiscrete_of_measurable (π.stopAt_measurable n hn h))

lemma measurableDiscrete_contAt {K N : ℕ} (π : AdaptiveRule K N)
    (t : Fin N) (pre : OutcomeVec t.1) :
    @MeasurableDiscrete π.Seed Bool π.instMeas (fun u => contAt π u t pre) := by
  letI := π.instMeas
  have htrue : MeasurableSet {u : π.Seed | contAt π u t pre = true} := by
    have heq : {u : π.Seed | contAt π u t pre = true} =
        ⋂ m : Fin (t.1 + 1),
          {u : π.Seed | stopFamily π u m.1 (le_trans (Nat.le_of_lt_succ m.2) (Nat.le_of_lt t.2))
            (prefixVec pre m.1 (Nat.le_of_lt_succ m.2)) = false} := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_iInter, contAt, contPrefix_eq_true_iff]
      constructor
      · intro h m
        exact h m.1 (Nat.le_of_lt_succ m.2)
      · intro h m hm
        exact h ⟨m, Nat.lt_succ_of_le hm⟩
    rw [heq]
    exact MeasurableSet.iInter (fun m =>
      measurableDiscrete_stopFamily π m.1 (le_trans (Nat.le_of_lt_succ m.2) (Nat.le_of_lt t.2))
        (prefixVec pre m.1 (Nat.le_of_lt_succ m.2)) false)
  intro b
  cases b
  · have hfalse : {u : π.Seed | contAt π u t pre = false} =
        ({u : π.Seed | contAt π u t pre = true})ᶜ := by
      ext u
      simp
    rw [hfalse]
    exact htrue.compl
  · exact htrue

lemma measurableDiscrete_tau_fin {K N : ℕ} (π : AdaptiveRule K N) (y : OutcomeVec N) :
    @MeasurableDiscrete π.Seed (Fin (N + 1)) π.instMeas
      (fun u => ⟨tau π u y, Nat.lt_succ_of_le (tau_le π u y)⟩) := by
  letI := π.instMeas
  have hvec : MeasurableDiscrete (fun u =>
      (fun t : Fin N => contAt π u t (prefixVec y t.1 (Nat.le_of_lt t.2)))) := by
    intro v
    have heq : {u : π.Seed | (fun t : Fin N => contAt π u t (prefixVec y t.1 (Nat.le_of_lt t.2))) = v} =
        ⋂ t : Fin N, {u : π.Seed | contAt π u t (prefixVec y t.1 (Nat.le_of_lt t.2)) = v t} := by
      ext u
      simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter (fun t =>
      measurableDiscrete_contAt π t (prefixVec y t.1 (Nat.le_of_lt t.2)) (v t))
  exact measurableDiscrete_comp hvec
    (fun v : Fin N → Bool =>
      (⟨(Finset.univ.filter (fun t : Fin N => v t = true)).card,
       Nat.lt_succ_of_le (by
         calc (Finset.univ.filter (fun t : Fin N => v t = true)).card
             ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.filter_subset _ _)
           _ = N := by simp)⟩ : Fin (N + 1)))

lemma measurableDiscrete_recAt {K N : ℕ} (π : AdaptiveRule K N) (y : OutcomeVec N) :
    @MeasurableDiscrete π.Seed (Option (Fin K)) π.instMeas (fun u => recAt π u y) := by
  letI := π.instMeas
  have hrec_n : ∀ (n : Fin (N + 1)),
      MeasurableDiscrete (fun u => π.recommendAt n.1 (Nat.le_of_lt_succ n.2) u
        (histExec π u y n.1 (Nat.le_of_lt_succ n.2))) := by
    intro n
    exact measurableDiscrete_apply
      (measurableDiscrete_histPrefix π n.1 (Nat.le_of_lt_succ n.2)
        (prefixVec y n.1 (Nat.le_of_lt_succ n.2)))
      (fun h => π.recommendAt_measurable n.1 (Nat.le_of_lt_succ n.2) h)
  have h := measurableDiscrete_apply (measurableDiscrete_tau_fin π y) hrec_n
  exact h

lemma measurable_pathWeight {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N)
    (y : OutcomeVec N) :
    @Measurable π.Seed ℝ π.instMeas _ (fun u => pathWeight E π u y) := by
  letI := π.instMeas
  unfold pathWeight seqWeight envKernel
  refine Finset.measurable_prod Finset.univ (fun t _ => ?_)
  have hpair := measurableDiscrete_prodMk
    (measurableDiscrete_histPrefix π t.1 (Nat.le_of_lt t.2) (prefixVec y t.1 (Nat.le_of_lt t.2)))
    (measurableDiscrete_actionPrefix π t (prefixVec y t.1 (Nat.le_of_lt t.2)))
  exact measurable_of_measurableDiscrete_comp hpair
    (fun p : History K t.1 × Fin K => bernWeight (y t) (E.winProb t.1 p.1 p.2))

lemma measurable_recCond {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N) (j : Fin K) :
    @Measurable π.Seed ℝ π.instMeas _ (fun u => recCond E π j u) := by
  letI := π.instMeas
  unfold recCond
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  have hind : Measurable (fun u => if recAt π u y = some j then (1 : ℝ) else 0) :=
    measurable_of_measurableDiscrete_comp (measurableDiscrete_recAt π y)
      (fun o : Option (Fin K) => if o = some j then (1 : ℝ) else 0)
  have heq : (fun u => if recAt π u y = some j then pathWeight E π u y else 0) =
      fun u => (if recAt π u y = some j then (1 : ℝ) else 0) * pathWeight E π u y := by
    ext u
    split_ifs <;> ring
  rw [heq]
  exact hind.mul (measurable_pathWeight E π y)

lemma recCond_mem_Icc {K N : ℕ} (E : Environment K) (π : AdaptiveRule K N)
    (j : Fin K) (u : π.Seed) :
    0 ≤ recCond E π j u ∧ recCond E π j u ≤ 1 := by
  unfold recCond
  constructor
  · apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact pathWeight_nonneg E π u y
    · exact le_rfl
  · calc ∑ y : OutcomeVec N, (if recAt π u y = some j then pathWeight E π u y else 0)
        ≤ ∑ y : OutcomeVec N, pathWeight E π u y := by
          apply Finset.sum_le_sum
          intro y _
          split_ifs
          · exact le_rfl
          · exact pathWeight_nonneg E π u y
      _ = 1 := sum_pathWeight_eq_one E π u

lemma measurable_badRecCond {K N : ℕ} (E : Environment K) (q : ℝ) (π : AdaptiveRule K N) :
    @Measurable π.Seed ℝ π.instMeas _ (fun u => badRecCond E q π u) := by
  letI := π.instMeas
  unfold badRecCond
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  have hfn : ∀ n : Fin (N + 1),
      MeasurableDiscrete (fun u =>
        if ∃ j : Fin K,
          π.recommendAt n.1 (Nat.le_of_lt_succ n.2) u
            (histExec π u y n.1 (Nat.le_of_lt_succ n.2)) = some j ∧
          E.winProb n.1 (histExec π u y n.1 (Nat.le_of_lt_succ n.2)) j < q
        then true else false) := by
    intro n
    have hhist := measurableDiscrete_histPrefix π n.1 (Nat.le_of_lt_succ n.2)
      (prefixVec y n.1 (Nat.le_of_lt_succ n.2))
    have hrec := measurableDiscrete_apply hhist
      (fun h => π.recommendAt_measurable n.1 (Nat.le_of_lt_succ n.2) h)
    exact measurableDiscrete_comp (measurableDiscrete_prodMk hhist hrec)
      (fun p : History K n.1 × Option (Fin K) =>
        if ∃ j : Fin K, p.2 = some j ∧ E.winProb n.1 p.1 j < q then true else false)
  have hevent_disc := measurableDiscrete_apply (measurableDiscrete_tau_fin π y) hfn
  have hind : Measurable (fun u => if badRecEvent E q π u y then (1 : ℝ) else 0) := by
    have h := measurable_of_measurableDiscrete_comp hevent_disc
      (fun b : Bool => if b = true then (1 : ℝ) else 0)
    convert h using 1
    ext u
    by_cases hE : badRecEvent E q π u y <;> simp [badRecEvent, recAt, stopHistory] at hE ⊢
  have heq : (fun u => if badRecEvent E q π u y then pathWeight E π u y else 0) =
      fun u => (if badRecEvent E q π u y then (1 : ℝ) else 0) * pathWeight E π u y := by
    ext u
    split_ifs <;> ring
  rw [heq]
  exact hind.mul (measurable_pathWeight E π y)

lemma measurable_goodRecCond {K N : ℕ} (E : Environment K) (q : ℝ) (π : AdaptiveRule K N) :
    @Measurable π.Seed ℝ π.instMeas _ (fun u => goodRecCond E q π u) := by
  letI := π.instMeas
  unfold goodRecCond
  refine Finset.measurable_sum Finset.univ (fun y _ => ?_)
  have hfn : ∀ n : Fin (N + 1),
      MeasurableDiscrete (fun u =>
        if ∃ j : Fin K,
          π.recommendAt n.1 (Nat.le_of_lt_succ n.2) u
            (histExec π u y n.1 (Nat.le_of_lt_succ n.2)) = some j ∧
          q ≤ E.winProb n.1 (histExec π u y n.1 (Nat.le_of_lt_succ n.2)) j
        then true else false) := by
    intro n
    have hhist := measurableDiscrete_histPrefix π n.1 (Nat.le_of_lt_succ n.2)
      (prefixVec y n.1 (Nat.le_of_lt_succ n.2))
    have hrec := measurableDiscrete_apply hhist
      (fun h => π.recommendAt_measurable n.1 (Nat.le_of_lt_succ n.2) h)
    exact measurableDiscrete_comp (measurableDiscrete_prodMk hhist hrec)
      (fun p : History K n.1 × Option (Fin K) =>
        if ∃ j : Fin K, p.2 = some j ∧ q ≤ E.winProb n.1 p.1 j then true else false)
  have hevent_disc := measurableDiscrete_apply (measurableDiscrete_tau_fin π y) hfn
  have hind : Measurable (fun u => if goodRecEvent E q π u y then (1 : ℝ) else 0) := by
    have h := measurable_of_measurableDiscrete_comp hevent_disc
      (fun b : Bool => if b = true then (1 : ℝ) else 0)
    convert h using 1
    ext u
    by_cases hE : goodRecEvent E q π u y <;> simp [goodRecEvent, recAt, stopHistory] at hE ⊢
  have heq : (fun u => if goodRecEvent E q π u y then pathWeight E π u y else 0) =
      fun u => (if goodRecEvent E q π u y then (1 : ℝ) else 0) * pathWeight E π u y := by
    ext u
    split_ifs <;> ring
  rw [heq]
  exact hind.mul (measurable_pathWeight E π y)

lemma badRecCond_mem_Icc {K N : ℕ} (E : Environment K) (q : ℝ)
    (π : AdaptiveRule K N) (u : π.Seed) :
    0 ≤ badRecCond E q π u ∧ badRecCond E q π u ≤ 1 := by
  unfold badRecCond
  constructor
  · apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact pathWeight_nonneg E π u y
    · exact le_rfl
  · calc ∑ y : OutcomeVec N, (if badRecEvent E q π u y then pathWeight E π u y else 0)
        ≤ ∑ y : OutcomeVec N, pathWeight E π u y := by
          apply Finset.sum_le_sum
          intro y _
          split_ifs
          · exact le_rfl
          · exact pathWeight_nonneg E π u y
      _ = 1 := sum_pathWeight_eq_one E π u

lemma goodRecCond_mem_Icc {K N : ℕ} (E : Environment K) (q : ℝ)
    (π : AdaptiveRule K N) (u : π.Seed) :
    0 ≤ goodRecCond E q π u ∧ goodRecCond E q π u ≤ 1 := by
  unfold goodRecCond
  constructor
  · apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact pathWeight_nonneg E π u y
    · exact le_rfl
  · calc ∑ y : OutcomeVec N, (if goodRecEvent E q π u y then pathWeight E π u y else 0)
        ≤ ∑ y : OutcomeVec N, pathWeight E π u y := by
          apply Finset.sum_le_sum
          intro y _
          split_ifs
          · exact le_rfl
          · exact pathWeight_nonneg E π u y
      _ = 1 := sum_pathWeight_eq_one E π u

-- Section 6: Problem Parameters, Counterexample Family, and Lemma 4

def Bval (q Δ : ℝ) : ℝ :=
  q * (1 - q) / Δ ^ 2

def Mval (b ε q Δ : ℝ) : ℝ :=
  Real.logb b (1 / ε) + Real.logb b (Real.logb b (Bval q Δ))

lemma Bval_gt_64 {q Δ : ℝ} (hq₁ : 1 / 2 < q) (hq₂ : q < 1)
    (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) :
    64 < Bval q Δ := by
  unfold Bval
  have h1q : 0 < 1 - q := by linarith
  have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ₁
  have hΔ2_le : Δ ^ 2 ≤ ((1 - q) / 8) ^ 2 := by nlinarith
  have h64 : 64 * Δ ^ 2 ≤ (1 - q) ^ 2 := by linarith [show 64 * ((1 - q) / 8) ^ 2 = (1 - q) ^ 2 by ring]
  have hlt : (1 - q) ^ 2 < q * (1 - q) := by nlinarith
  rw [lt_div_iff₀ hΔ2_pos]
  linarith

lemma Bval_pos {q Δ : ℝ} (hq₁ : 1 / 2 < q) (hq₂ : q < 1)
    (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) :
    0 < Bval q Δ := by
  linarith [Bval_gt_64 hq₁ hq₂ hΔ₁ hΔ₂]

lemma logb_Bval_pos {b q Δ : ℝ} (hb : 1 < b) (hq₁ : 1 / 2 < q) (hq₂ : q < 1)
    (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) :
    0 < Real.logb b (Bval q Δ) := by
  have hB : 1 < Bval q Δ := by linarith [Bval_gt_64 hq₁ hq₂ hΔ₁ hΔ₂]
  exact Real.logb_pos hb hB

-- Offset η and baseline win probability p₀ for the counterexample family.
def etaVal (q Δ lam : ℝ) : ℝ :=
  min ((q - 1 / 2) / 2) (min (Δ / 8) (lam / 2))

def p0Val (q Δ lam : ℝ) : ℝ :=
  q - etaVal q Δ lam

lemma etaVal_pos {q Δ lam : ℝ} (hq₁ : 1 / 2 < q) (hΔ₁ : 0 < Δ) (hlam : 0 < lam) :
    0 < etaVal q Δ lam := by
  unfold etaVal
  exact lt_min (by linarith) (lt_min (by linarith) (by linarith))

lemma etaVal_le_q {q Δ lam : ℝ} : etaVal q Δ lam ≤ (q - 1 / 2) / 2 :=
  min_le_left _ _

lemma etaVal_le_Delta {q Δ lam : ℝ} : etaVal q Δ lam ≤ Δ / 8 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma etaVal_le_lam {q Δ lam : ℝ} : etaVal q Δ lam ≤ lam / 2 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

lemma p0Val_gt_half {q Δ lam : ℝ} (hq₁ : 1 / 2 < q) :
    1 / 2 < p0Val q Δ lam := by
  unfold p0Val
  have h := etaVal_le_q (q := q) (Δ := Δ) (lam := lam)
  linarith

lemma p0Val_lt_q {q Δ lam : ℝ} (hq₁ : 1 / 2 < q) (hΔ₁ : 0 < Δ) (hlam : 0 < lam) :
    p0Val q Δ lam < q := by
  unfold p0Val
  linarith [etaVal_pos hq₁ hΔ₁ hlam]

lemma q_add_Delta_lt_one {q Δ : ℝ} (hq₂ : q < 1) (hΔ₂ : Δ ≤ (1 - q) / 8) :
    q + Δ < 1 := by
  linarith

-- Null environment E_0: every strategy has constant win probability p₀ < q.
def nullEnv (K : ℕ) (q Δ lam : ℝ)
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam) :
    Environment K where
  winProb := fun _ _ _ => p0Val q Δ lam
  winProb_mem := fun _ _ _ => by
    have h1 := p0Val_gt_half (Δ := Δ) (lam := lam) hq₁
    have h2 := p0Val_lt_q hq₁ hΔ₁ hlam
    have h3 := q_add_Delta_lt_one hq₂ hΔ₂
    constructor <;> linarith

-- Single-good-strategy environment E_i: strategy i starts at q + Δ and degrades by λ per play.
def altEnv (K : ℕ) (q Δ lam : ℝ)
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) :
    Environment K where
  winProb := fun _ h j =>
    if j = i then max (p0Val q Δ lam) (q + Δ - lam * (playCount h i : ℝ))
    else p0Val q Δ lam
  winProb_mem := fun _ h j => by
    have h1 := p0Val_gt_half (Δ := Δ) (lam := lam) hq₁
    have h2 := p0Val_lt_q hq₁ hΔ₁ hlam
    have h3 := q_add_Delta_lt_one hq₂ hΔ₂
    have hcnt : (0 : ℝ) ≤ (playCount h i : ℝ) := Nat.cast_nonneg _
    have hmul : 0 ≤ lam * (playCount h i : ℝ) := mul_nonneg (le_of_lt hlam) hcnt
    split_ifs
    · constructor
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact max_le (by linarith) (by linarith)
    · constructor <;> linarith

-- Lemma 4(1): All counterexample win probabilities lie in [p₀, q + Δ] ⊂ (1/2, 1).
lemma nullEnv_winProb_bounds {K : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (n : ℕ) (h : History K n) (j : Fin K) :
    p0Val q Δ lam ≤ (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam).winProb n h j ∧
    (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam).winProb n h j ≤ q + Δ := by
  simp only [nullEnv]
  have hlt := p0Val_lt_q hq₁ hΔ₁ hlam
  exact ⟨le_rfl, by linarith⟩

lemma altEnv_winProb_bounds {K : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (n : ℕ) (h : History K n) (j : Fin K) :
    p0Val q Δ lam ≤ (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i).winProb n h j ∧
    (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i).winProb n h j ≤ q + Δ := by
  simp only [altEnv]
  have hlt := p0Val_lt_q hq₁ hΔ₁ hlam
  have hmul : 0 ≤ lam * (playCount h i : ℝ) := mul_nonneg (le_of_lt hlam) (Nat.cast_nonneg _)
  split_ifs
  · exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
  · exact ⟨le_rfl, by linarith⟩

-- Lemma 4(2): The null environment E_0 is persistent.
lemma nullEnv_isPersistent {K : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam) :
    IsPersistent (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) q := by
  intro n h t k htk j _ r s hrs hsk _
  simp only [nullEnv]
  exact le_of_lt (p0Val_lt_q hq₁ hΔ₁ hlam)

-- Lemma 4(3): Each E_i is persistent and belongs to the success class for EVERY partition G.
lemma altEnv_isPersistent {K : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) :
    IsPersistent (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) q := by
  intro n h t k htk j _ r s hrs hsk hlt
  simp only [altEnv] at hlt ⊢
  split_ifs at hlt ⊢
  · have hcnt : playCount (prefixHistory h (t + r) (by omega)) i ≤
        playCount (prefixHistory h (t + s) (by omega)) i :=
      playCount_prefix_mono h (by omega) (by omega) i
    have hcnt_r : (playCount (prefixHistory h (t + r) (by omega)) i : ℝ) ≤
        (playCount (prefixHistory h (t + s) (by omega)) i : ℝ) := by
      exact_mod_cast hcnt
    have hmono : max (p0Val q Δ lam)
          (q + Δ - lam * (playCount (prefixHistory h (t + s) (by omega)) i : ℝ)) ≤
        max (p0Val q Δ lam)
          (q + Δ - lam * (playCount (prefixHistory h (t + r) (by omega)) i : ℝ)) := by
      apply max_le_max_left
      nlinarith
    linarith
  · exact le_of_lt (p0Val_lt_q hq₁ hΔ₁ hlam)

lemma max_sub_max_sub_le {p₀ x lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ max p₀ x - max p₀ (x - lam) ∧ max p₀ x - max p₀ (x - lam) ≤ lam := by
  constructor
  · have h : max p₀ (x - lam) ≤ max p₀ x := max_le_max_left p₀ (by linarith)
    linarith
  · have h1 : p₀ ≤ max p₀ (x - lam) + lam := by
      have : p₀ ≤ max p₀ (x - lam) := le_max_left _ _
      linarith
    have h2 : x ≤ max p₀ (x - lam) + lam := by
      have : x - lam ≤ max p₀ (x - lam) := le_max_right _ _
      linarith
    have h3 : max p₀ x ≤ max p₀ (x - lam) + lam := max_le h1 h2
    linarith

lemma altEnv_inSuccessClass {K : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (G : StrategyPartition K) (i : Fin K) :
    InSuccessClass (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) q Δ lam G := by
  refine ⟨altEnv_isPersistent hq₁ hq₂ hΔ₁ hΔ₂ hlam i, ?_, ?_⟩
  · refine ⟨i, ?_⟩
    simp only [altEnv, ite_true, playCount_empty, Nat.cast_zero, mul_zero, sub_zero]
    exact le_max_right _ _
  · intro n h a y j
    simp only [altEnv]
    split_ifs with hji
    · subst hji
      rw [playCount_snoc]
      by_cases hai : a = j
      · subst hai
        simp only [ite_true, Nat.cast_add, Nat.cast_one]
        have heq : q + Δ - lam * ((playCount h a : ℝ) + 1) =
            (q + Δ - lam * (playCount h a : ℝ)) - lam := by ring
        rw [heq]
        have hstep := max_sub_max_sub_le (p₀ := p0Val q Δ lam)
          (x := q + Δ - lam * (playCount h a : ℝ)) (le_of_lt hlam)
        exact ⟨fun _ => hstep.2, fun hns => absurd (sameGroup_refl G a) hns⟩
      · simp only [if_neg hai, add_zero]
        exact ⟨fun _ => by linarith, fun _ => le_rfl⟩
    · exact ⟨fun _ => by linarith, fun _ => le_rfl⟩

-- Explicit partition of Fin K with largest group size equal to K_max (for 1 ≤ K_max ≤ K).
def exactMaxGroupPartition {K K_max : ℕ} (h1 : 1 ≤ K_max) (h2 : K_max ≤ K) :
    StrategyPartition K where
  blocks :=
    insert (Finset.univ.filter (fun j : Fin K => j.1 < K_max))
      ((Finset.univ.filter (fun j : Fin K => K_max ≤ j.1)).image (fun j => ({j} : Finset (Fin K))))
  nonempty_mem := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hmem
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
      exact Finset.singleton_nonempty j
  pairwise_disjoint := by
    intro g₁ hg₁ g₂ hg₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hg₁ hg₂
    rcases hg₁ with rfl | ⟨j₁, hj₁, rfl⟩
    · rcases hg₂ with rfl | ⟨j₂, hj₂, rfl⟩
      · exact absurd rfl hne
      · change Disjoint (Finset.univ.filter (fun j : Fin K => j.1 < K_max)) {j₂}
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    · rcases hg₂ with rfl | ⟨j₂, hj₂, rfl⟩
      · change Disjoint {j₁} (Finset.univ.filter (fun j : Fin K => j.1 < K_max))
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · change Disjoint ({j₁} : Finset (Fin K)) {j₂}
        rw [Finset.disjoint_singleton]
        intro hEq
        exact hne (by rw [hEq])
  biUnion_eq_univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, id_eq, iff_true]
    by_cases hj : j.1 < K_max
    · exact ⟨Finset.univ.filter (fun x : Fin K => x.1 < K_max), Or.inl rfl,
        by simp [hj]⟩
    · exact ⟨{j}, Or.inr ⟨j, by omega, rfl⟩, Finset.mem_singleton_self j⟩

lemma maxGroupSize_exactMaxGroupPartition {K K_max : ℕ} (h1 : 1 ≤ K_max) (h2 : K_max ≤ K) :
    maxGroupSize (exactMaxGroupPartition h1 h2) = K_max := by
  have hbig_card : (Finset.univ.filter (fun j : Fin K => j.1 < K_max)).card = K_max := by
    have hbij : (Finset.univ.filter (fun j : Fin K => j.1 < K_max)).card =
        (Finset.range K_max).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro a _ b _ hab
        exact Fin.ext hab
      · intro k hk
        have hk' : k < K_max := Finset.mem_range.mp hk
        refine ⟨⟨k, lt_of_lt_of_le hk' h2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk'
    rw [hbij, Finset.card_range]
  apply le_antisymm
  · unfold maxGroupSize
    rw [Finset.sup_le_iff]
    intro g hg
    simp only [exactMaxGroupPartition, Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with rfl | ⟨j, _, rfl⟩
    · rw [hbig_card]
    · simp only [Finset.card_singleton]
      exact h1
  · unfold maxGroupSize
    have hmem : Finset.univ.filter (fun j : Fin K => j.1 < K_max) ∈
        (exactMaxGroupPartition h1 h2).blocks :=
      Finset.mem_insert_self _ _
    have hle := Finset.le_sup (f := Finset.card) hmem
    rwa [hbig_card] at hle

lemma maxGroupSize_spec {K : ℕ} (hK : 1 ≤ K) (G : StrategyPartition K) :
    (∀ g ∈ G.blocks, g.card ≤ maxGroupSize G) ∧
    (∃ g ∈ G.blocks, g.card = maxGroupSize G) := by
  have hne : G.blocks.Nonempty := by
    have h0 : (⟨0, by omega⟩ : Fin K) ∈ G.blocks.biUnion id := by
      rw [G.biUnion_eq_univ]
      exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp h0 with ⟨g, hg, _⟩
    exact ⟨g, hg⟩
  constructor
  · intro g hg
    exact Finset.le_sup (f := Finset.card) hg
  · rcases Finset.exists_mem_eq_sup G.blocks hne Finset.card with ⟨g, hg, hEq⟩
    exact ⟨g, hg, hEq.symm⟩

-- Section 7: Lemma 5 (KL Upper Bound for Any Adaptive Rule)

lemma envKernel_nullEnv_eq {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (π : AdaptiveRule K N) (u : π.Seed) (t : Fin N) (pre : OutcomeVec t.1) :
    envKernel (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π u t pre = p0Val q Δ lam := by
  rfl

lemma paddedKernel_altEnv_mem_Ioo {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (π : AdaptiveRule K N) (u : π.Seed) (t : Fin N) (pre : OutcomeVec t.1) :
    0 < paddedKernel (p0Val q Δ lam) (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π u t pre ∧
    paddedKernel (p0Val q Δ lam) (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π u t pre < 1 := by
  have hp0_lo := p0Val_gt_half (Δ := Δ) (lam := lam) hq₁
  have hp0_hi := p0Val_lt_q hq₁ hΔ₁ hlam
  have hqd := q_add_Delta_lt_one hq₂ hΔ₂
  unfold paddedKernel envKernel
  split_ifs
  · have hb := altEnv_winProb_bounds hq₁ hq₂ hΔ₁ hΔ₂ hlam i t.1
      (histPrefix π u t.1 (Nat.le_of_lt t.2) pre) (actionPrefix π u t pre)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

lemma envKernel_nullEnv_mem_Ioo {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (π : AdaptiveRule K N) (u : π.Seed) (t : Fin N) (pre : OutcomeVec t.1) :
    0 < envKernel (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π u t pre ∧
    envKernel (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π u t pre < 1 := by
  rw [envKernel_nullEnv_eq]
  have hp0_lo := p0Val_gt_half (Δ := Δ) (lam := lam) hq₁
  have hp0_hi := p0Val_lt_q hq₁ hΔ₁ hlam
  exact ⟨by linarith, by linarith⟩

lemma recCond_abs_cont {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (π : AdaptiveRule K N) (u : π.Seed) :
    (recCond (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i u = 0 →
      recCond (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i u = 0) ∧
    (recCond (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i u = 1 →
      recCond (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i u = 1) := by
  let E0 := nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam
  let Ei := altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i
  have hE0_pos : ∀ y : OutcomeVec N, 0 < pathWeight E0 π u y := fun y =>
    seqWeight_pos (envKernel_nullEnv_mem_Ioo hq₁ hq₂ hΔ₁ hΔ₂ hlam π u) y
  constructor
  · intro h0
    have hnone : ∀ y : OutcomeVec N, recAt π u y ≠ some i := by
      intro y hy
      have hle : pathWeight E0 π u y ≤ recCond E0 π i u := by
        unfold recCond
        have hterm : (if recAt π u y = some i then pathWeight E0 π u y else 0) =
            pathWeight E0 π u y := by simp [hy]
        rw [← hterm]
        exact Finset.single_le_sum (f := fun z => if recAt π u z = some i then pathWeight E0 π u z else 0)
          (fun z _ => by
            dsimp only
            split_ifs
            · exact le_of_lt (hE0_pos z)
            · exact le_rfl) (Finset.mem_univ y)
      linarith [hE0_pos y]
    unfold recCond
    apply Finset.sum_eq_zero
    intro y _
    simp [hnone y]
  · intro h1
    have hall : ∀ y : OutcomeVec N, recAt π u y = some i := by
      intro y
      by_contra hne
      have hcomp_sum : (∑ z : OutcomeVec N, if recAt π u z ≠ some i then pathWeight E0 π u z else 0) = 0 := by
        have htot : (∑ z : OutcomeVec N, if recAt π u z = some i then pathWeight E0 π u z else 0) +
            (∑ z : OutcomeVec N, if recAt π u z ≠ some i then pathWeight E0 π u z else 0) =
            ∑ z : OutcomeVec N, pathWeight E0 π u z := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro z _
          by_cases hz : recAt π u z = some i <;> simp [hz]
        rw [sum_pathWeight_eq_one E0 π u] at htot
        change recCond E0 π i u + _ = 1 at htot
        linarith
      have hle : pathWeight E0 π u y ≤
          ∑ z : OutcomeVec N, if recAt π u z ≠ some i then pathWeight E0 π u z else 0 := by
        have hterm : (if recAt π u y ≠ some i then pathWeight E0 π u y else 0) =
            pathWeight E0 π u y := by simp [hne]
        rw [← hterm]
        exact Finset.single_le_sum (f := fun z => if recAt π u z ≠ some i then pathWeight E0 π u z else 0)
          (fun z _ => by
            dsimp only
            split_ifs
            · exact le_of_lt (hE0_pos z)
            · exact le_rfl) (Finset.mem_univ y)
      linarith [hE0_pos y]
    unfold recCond
    have hsimp : (∑ y : OutcomeVec N, if recAt π u y = some i then pathWeight Ei π u y else 0) =
        ∑ y : OutcomeVec N, pathWeight Ei π u y := by
      apply Finset.sum_congr rfl
      intro y _
      simp [hall y]
    rw [hsimp, sum_pathWeight_eq_one Ei π u]

-- Lemma 5(1): Zero null probability implies zero alternative probability.
lemma recProb_alt_eq_zero_of_null_eq_zero {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (π : AdaptiveRule K N)
    (h0 : recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i = 0) :
    recProb (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i = 0 := by
  letI := π.instMeas
  letI := π.instProb
  let E0 := nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam
  let Ei := altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i
  have hE0_int : Integrable (recCond E0 π i) π.seedLaw :=
    integrable_of_mem_Icc (measurable_recCond E0 π i) (recCond_mem_Icc E0 π i)
  have hae0 : recCond E0 π i =ᵐ[π.seedLaw] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun u => (recCond_mem_Icc E0 π i u).1) hE0_int).mp h0
  have haei : recCond Ei π i =ᵐ[π.seedLaw] (fun _ => (0 : ℝ)) := by
    filter_upwards [hae0] with u hu
    exact (recCond_abs_cont hq₁ hq₂ hΔ₁ hΔ₂ hlam i π u).1 hu
  unfold recProb
  rw [MeasureTheory.integral_congr_ae haei, MeasureTheory.integral_zero]

-- Pointwise trajectory KL sum bound for Lemma 5(2).
lemma traj_kl_sum_le {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (π : AdaptiveRule K N) (u : π.Seed) (y : OutcomeVec N) :
    ∑ t : Fin N,
        kl (paddedKernel (p0Val q Δ lam) (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π u t
              (prefixVec y t.1 (Nat.le_of_lt t.2)))
           (envKernel (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π u t
              (prefixVec y t.1 (Nat.le_of_lt t.2))) ≤
      (1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64) := by
  set p₀ : ℝ := p0Val q Δ lam
  set η : ℝ := etaVal q Δ lam
  have hp0_half : 1 / 2 < p₀ := p0Val_gt_half hq₁
  have hp0_lt_q : p₀ < q := p0Val_lt_q hq₁ hΔ₁ hlam
  have hqd : q + Δ < 1 := q_add_Delta_lt_one hq₂ hΔ₂
  let Ei := altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i
  let S : Finset (Fin N) :=
    Finset.univ.filter (fun t : Fin N =>
      contAt π u t (prefixVec y t.1 (Nat.le_of_lt t.2)) = true ∧ actionAt π u y t = i)
  let g : ℕ → ℝ := fun k => kl (max p₀ (q + Δ - lam * (k : ℝ))) p₀
  let f : Fin N → ℕ := fun t => playCount (histExec π u y t.1 (Nat.le_of_lt t.2)) i
  have hsum_S :
      ∑ t : Fin N,
        kl (paddedKernel p₀ Ei π u t (prefixVec y t.1 (Nat.le_of_lt t.2)))
           (envKernel (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π u t
              (prefixVec y t.1 (Nat.le_of_lt t.2))) =
      ∑ t ∈ S, g (f t) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · apply Finset.sum_congr rfl
      intro t ht
      have hmem := (Finset.mem_filter.mp ht).2
      rw [envKernel_nullEnv_eq]
      simp only [paddedKernel, envKernel, hmem.1, if_true]
      change kl (Ei.winProb t.1 (histExec π u y t.1 (Nat.le_of_lt t.2)) (actionAt π u y t)) p₀ =
        g (f t)
      simp only [Ei, altEnv, hmem.2, if_true, g, f, p₀]
    · intro t _ htS
      rw [envKernel_nullEnv_eq]
      by_cases hcont : contAt π u t (prefixVec y t.1 (Nat.le_of_lt t.2)) = true
      · have hact : actionAt π u y t ≠ i := by
          intro hEq
          exact htS (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hcont, hEq⟩)
        simp only [paddedKernel, envKernel, hcont, if_true]
        change kl (Ei.winProb t.1 (histExec π u y t.1 (Nat.le_of_lt t.2)) (actionAt π u y t)) p₀ = 0
        simp only [Ei, altEnv, hact, if_false, p₀, kl_self]
      · simp only [paddedKernel, if_neg hcont, p₀, kl_self]
  have hf_inj : Set.InjOn f (S : Set (Fin N)) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    by_contra hne
    rcases lt_or_gt_of_ne (fun hval => hne (Fin.ext hval)) with hlt | hgt
    · have hact : (histExec π u y t₂.1 (Nat.le_of_lt t₂.2) ⟨t₁.1, hlt⟩).1 = i := by
        rw [histExec_apply_action]
        exact h1.2
      have hlt_cnt := playCount_prefix_lt_of_eq (histExec π u y t₂.1 (Nat.le_of_lt t₂.2))
        hlt le_rfl i hact
      rw [prefixHistory_histExec, prefixHistory_histExec] at hlt_cnt
      exact Nat.ne_of_lt hlt_cnt hfeq
    · have hact : (histExec π u y t₁.1 (Nat.le_of_lt t₁.2) ⟨t₂.1, hgt⟩).1 = i := by
        rw [histExec_apply_action]
        exact h2.2
      have hlt_cnt := playCount_prefix_lt_of_eq (histExec π u y t₁.1 (Nat.le_of_lt t₁.2))
        hgt le_rfl i hact
      rw [prefixHistory_histExec, prefixHistory_histExec] at hlt_cnt
      exact Nat.ne_of_lt hlt_cnt hfeq.symm
  have himage_sub : S.image f ⊆ Finset.range (N + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨t, _, rfl⟩
    rw [Finset.mem_range]
    have hle : f t ≤ t.1 := playCount_le (histExec π u y t.1 (Nat.le_of_lt t.2)) i
    omega
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    have hmul : 0 ≤ lam * (k : ℝ) := mul_nonneg (le_of_lt hlam) (Nat.cast_nonneg k)
    refine kl_nonneg_of_mem_Ioo ?_ ?_ (by linarith) (by linarith)
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact max_le (by linarith) (by linarith)
  have hsum_range : ∑ t ∈ S, g (f t) ≤ ∑ k ∈ Finset.range (N + 1), g k := by
    rw [← Finset.sum_image (fun a ha b hb hab => hf_inj ha hb hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg himage_sub (fun k _ _ => hg_nonneg k)
  have hchi_sq : ∑ k ∈ Finset.range (N + 1), g k ≤
      (1 / (q * (1 - q))) * ∑ k ∈ Finset.range (N + 1), max 0 (Δ - (k : ℝ) * lam + η) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hmul : 0 ≤ lam * (k : ℝ) := mul_nonneg (le_of_lt hlam) (Nat.cast_nonneg k)
    have ha0 : 0 ≤ max p₀ (q + Δ - lam * (k : ℝ)) := le_trans (by linarith) (le_max_left _ _)
    have ha1 : max p₀ (q + Δ - lam * (k : ℝ)) ≤ 1 := max_le (by linarith) (by linarith)
    have hkl := kl_le_chi_sq_of_gt_half ha0 ha1 hp0_half hp0_lt_q hq₂
    have hsub : max p₀ (q + Δ - lam * (k : ℝ)) - p₀ = max 0 (Δ - (k : ℝ) * lam + η) := by
      have hp0_def : p₀ = q - η := rfl
      rw [← max_sub_sub_right]
      simp only [sub_self]
      congr 1
      rw [hp0_def]
      ring
    rw [hsub] at hkl
    have hdiv : max 0 (Δ - (k : ℝ) * lam + η) ^ 2 / (q * (1 - q)) =
        (1 / (q * (1 - q))) * max 0 (Δ - (k : ℝ) * lam + η) ^ 2 := by ring
    linarith
  have htelesc := telescoping_sum_sq_bound N hΔ₁ hlam
    (etaVal_le_Delta (q := q) (Δ := Δ) (lam := lam))
    (etaVal_le_lam (q := q) (Δ := Δ) (lam := lam))
  have hq1q_pos : 0 < q * (1 - q) := by nlinarith
  have hfinal_mul : (1 / (q * (1 - q))) * ∑ k ∈ Finset.range (N + 1), max 0 (Δ - (k : ℝ) * lam + η) ^ 2 ≤
      (1 / (q * (1 - q))) * ((Δ / (3 * lam) + 81 / 64) * Δ ^ 2) :=
    mul_le_mul_of_nonneg_left htelesc (by positivity)
  have hB_id : (1 / (q * (1 - q))) * ((Δ / (3 * lam) + 81 / 64) * Δ ^ 2) =
      (1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64) := by
    unfold Bval
    have hΔ2_ne : Δ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hΔ₁)
    have hq1q_ne : q * (1 - q) ≠ 0 := ne_of_gt hq1q_pos
    field_simp
  linarith

-- Fixed-seed KL bound for Lemma 5(2).
lemma kl_recCond_le {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (π : AdaptiveRule K N) (u : π.Seed) :
    kl (recCond (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i u)
       (recCond (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i u) ≤
      (1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64) := by
  let E0 := nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam
  let Ei := altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i
  let p₀ := p0Val q Δ lam
  let P : OutcomeVec N → ℝ := paddedWeight p₀ Ei π u
  let Q : OutcomeVec N → ℝ := pathWeight E0 π u
  have hP_pos : ∀ y, 0 < P y := fun y =>
    seqWeight_pos (paddedKernel_altEnv_mem_Ioo hq₁ hq₂ hΔ₁ hΔ₂ hlam i π u) y
  have hQ_pos : ∀ y, 0 < Q y := fun y =>
    seqWeight_pos (envKernel_nullEnv_mem_Ioo hq₁ hq₂ hΔ₁ hΔ₂ hlam π u) y
  have hP_sum : ∑ y : OutcomeVec N, P y = 1 := sum_paddedWeight_eq_one p₀ Ei π u
  have hQ_sum : ∑ y : OutcomeVec N, Q y = 1 := sum_pathWeight_eq_one E0 π u
  let E : Finset (OutcomeVec N) := Finset.univ.filter (fun y => recAt π u y = some i)
  have hdpi := finite_binary_dpi hP_pos hQ_pos hP_sum hQ_sum E
  have hP_E : ∑ y ∈ E, P y = recCond Ei π i u := by
    unfold recCond
    rw [sum_pathWeight_rec_eq_padded p₀ Ei π u i]
    simp only [E, Finset.sum_filter, P]
  have hQ_E : ∑ y ∈ E, Q y = recCond E0 π i u := by
    unfold recCond
    simp only [E, Finset.sum_filter, Q]
  rw [hP_E, hQ_E] at hdpi
  have hchain := kl_seqWeight_eq_sum
    (paddedKernel_altEnv_mem_Ioo hq₁ hq₂ hΔ₁ hΔ₂ hlam i π u)
    (envKernel_nullEnv_mem_Ioo hq₁ hq₂ hΔ₁ hΔ₂ hlam π u)
  set R : ℝ := (1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64)
  have hKL_le : ∑ y : OutcomeVec N, P y * Real.log (P y / Q y) ≤ R := by
    change ∑ y : OutcomeVec N,
        seqWeight (paddedKernel p₀ Ei π u) y *
          Real.log (seqWeight (paddedKernel p₀ Ei π u) y / seqWeight (envKernel E0 π u) y) ≤ R
    rw [hchain]
    calc ∑ y : OutcomeVec N,
          seqWeight (paddedKernel p₀ Ei π u) y *
            ∑ t : Fin N,
              kl (paddedKernel p₀ Ei π u t (prefixVec y t.1 (Nat.le_of_lt t.2)))
                 (envKernel E0 π u t (prefixVec y t.1 (Nat.le_of_lt t.2)))
        ≤ ∑ y : OutcomeVec N, seqWeight (paddedKernel p₀ Ei π u) y * R := by
          apply Finset.sum_le_sum
          intro y _
          exact mul_le_mul_of_nonneg_left
            (traj_kl_sum_le hq₁ hq₂ hΔ₁ hΔ₂ hlam i π u y)
            (le_of_lt (hP_pos y))
      _ = (∑ y : OutcomeVec N, P y) * R := by rw [← Finset.sum_mul]; rfl
      _ = R := by rw [hP_sum, one_mul]
  exact le_trans hdpi hKL_le

-- Lemma 5(2): Unconditional KL upper bound for any randomized adaptive rule.
lemma kl_recProb_le {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (π : AdaptiveRule K N)
    (ha_pos : 0 < recProb (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i)
    (hb_pos : 0 < recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i)
    (hb_lt : recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i < 1) :
    kl (recProb (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i)
       (recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i) ≤
      (1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64) := by
  letI := π.instMeas
  letI := π.instProb
  let E0 := nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam
  let Ei := altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i
  have hjensen := kl_integral_jensen
    (ν := π.seedLaw)
    (a := recCond Ei π i) (b := recCond E0 π i)
    (R := (1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64))
    (measurable_recCond Ei π i)
    (measurable_recCond E0 π i)
    (recCond_mem_Icc Ei π i)
    (recCond_mem_Icc E0 π i)
    (fun u => (recCond_abs_cont hq₁ hq₂ hΔ₁ hΔ₂ hlam i π u).1)
    (fun u => (recCond_abs_cont hq₁ hq₂ hΔ₁ hΔ₂ hlam i π u).2)
    (fun u => kl_recCond_le hq₁ hq₂ hΔ₁ hΔ₂ hlam i π u)
    ha_pos hb_pos hb_lt
  exact le_trans hjensen.1 hjensen.2

-- Section 8: Theorem 1 (Unconditional Deterioration Lower Bound)

lemma badRecProb_nullEnv_eq_sum_recProb {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (π : AdaptiveRule K N) :
    badRecProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) q π =
      ∑ i : Fin K, recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i := by
  letI := π.instMeas
  letI := π.instProb
  let E0 := nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam
  have hcond : ∀ u : π.Seed, badRecCond E0 q π u = ∑ i : Fin K, recCond E0 π i u := by
    intro u
    unfold badRecCond recCond
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    cases hrec : recAt π u y with
    | none =>
      have hnot : ¬ badRecEvent E0 q π u y := by
        rintro ⟨j, hj, _⟩
        rw [hrec] at hj
        cases hj
      simp [hnot]
    | some j₀ =>
      have hbad : badRecEvent E0 q π u y := by
        refine ⟨j₀, hrec, ?_⟩
        exact p0Val_lt_q hq₁ hΔ₁ hlam
      rw [if_pos hbad]
      symm
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro i _ hne
        simp [hne.symm]
      · intro hnotmem
        exact absurd (Finset.mem_univ j₀) hnotmem
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin K)), Integrable (recCond E0 π i) π.seedLaw :=
    fun i _ => integrable_of_mem_Icc (measurable_recCond E0 π i) (recCond_mem_Icc E0 π i)
  change ∫ u, badRecCond E0 q π u ∂π.seedLaw = ∑ i : Fin K, ∫ u, recCond E0 π i u ∂π.seedLaw
  simp_rw [hcond]
  exact MeasureTheory.integral_finset_sum Finset.univ hint

lemma goodRecProb_altEnv_le_recProb {K N : ℕ} {q Δ lam : ℝ}
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (π : AdaptiveRule K N) :
    goodRecProb (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) q π ≤
      recProb (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i := by
  letI := π.instMeas
  letI := π.instProb
  let Ei := altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i
  have hpt : ∀ u : π.Seed, goodRecCond Ei q π u ≤ recCond Ei π i u := by
    intro u
    unfold goodRecCond recCond
    apply Finset.sum_le_sum
    intro y _
    by_cases hg : goodRecEvent Ei q π u y
    · rcases hg with ⟨j, hrec, hwin⟩
      have hji : j = i := by
        by_contra hne
        have hp : Ei.winProb (tau π u y) (stopHistory π u y) j = p0Val q Δ lam := by
          simp [Ei, altEnv, hne]
        linarith [p0Val_lt_q hq₁ hΔ₁ hlam]
      subst hji
      simp [goodRecEvent, hrec, hwin]
    · rw [if_neg hg]
      split_ifs
      · exact pathWeight_nonneg Ei π u y
      · exact le_rfl
  exact MeasureTheory.integral_mono
    (integrable_of_mem_Icc (measurable_goodRecCond Ei q π) (goodRecCond_mem_Icc Ei q π))
    (integrable_of_mem_Icc (measurable_recCond Ei π i) (recCond_mem_Icc Ei π i))
    hpt

lemma exists_le_div_of_sum_le {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ} {ε : ℝ}
    (hsum : ∑ i : Fin K, f i ≤ ε) :
    ∃ i : Fin K, f i ≤ ε / (K : ℝ) := by
  by_contra hnot
  push_neg at hnot
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlt : ∑ _i : Fin K, (ε / (K : ℝ)) < ∑ i : Fin K, f i := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    · intro i _
      exact hnot i
  have hconst : ∑ _i : Fin K, (ε / (K : ℝ)) = ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ ε (ne_of_gt hK_pos)
  linarith

-- Theorem 1: Unconditional deterioration lower bound for any valid & successful adaptive rule.
theorem theorem1_deterioration_lower_bound.{u} {K N : ℕ} {q ε Δ lam : ℝ}
    (hK : 2 ≤ K) (hq₁ : 1 / 2 < q) (hq₂ : q < 1)
    (hε₁ : 0 < ε) (hε₂ : ε ≤ 1 / 16)
    (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8)
    (hlam : 0 < lam)
    (G : StrategyPartition K)
    (π : AdaptiveRule.{u} K N)
    (hvalid : ∀ E : Environment K, IsPersistent E q → badRecProb E q π ≤ ε)
    (hsucc : ∀ E : Environment K, InSuccessClass E q Δ lam G → 1 - ε ≤ goodRecProb E q π) :
    3 * Bval q Δ * kl (1 - ε) (ε / (K : ℝ)) - 243 / 64 ≤ Δ / lam ∧
    3 * Bval q Δ * ((1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2) - 4 ≤
      3 * Bval q Δ * kl (1 - ε) (ε / (K : ℝ)) - 243 / 64 ∧
    (45 / 16 : ℝ) * Bval q Δ * Real.log ((K : ℝ) / ε) - 3 * Bval q Δ * Real.log 2 - 4 ≤
      3 * Bval q Δ * ((1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2) - 4 := by
  let E0 := nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam
  have hsum_le : ∑ i : Fin K, recProb E0 π i ≤ ε := by
    rw [← badRecProb_nullEnv_eq_sum_recProb hq₁ hq₂ hΔ₁ hΔ₂ hlam π]
    exact hvalid E0 (nullEnv_isPersistent hq₁ hq₂ hΔ₁ hΔ₂ hlam)
  rcases exists_le_div_of_sum_le (by omega : 0 < K) hsum_le with ⟨iStar, hiStar_null⟩
  let Ei := altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam iStar
  have hiStar_alt : 1 - ε ≤ recProb Ei π iStar := by
    have h1 : 1 - ε ≤ goodRecProb Ei q π :=
      hsucc Ei (altEnv_inSuccessClass hq₁ hq₂ hΔ₁ hΔ₂ hlam G iStar)
    exact le_trans h1 (goodRecProb_altEnv_le_recProb hq₁ hq₂ hΔ₁ hΔ₂ hlam iStar π)
  have hiStar_alt_pos : 0 < recProb Ei π iStar := by linarith
  have hiStar_alt_le_one : recProb Ei π iStar ≤ 1 := by
    letI := π.instMeas
    letI := π.instProb
    have hle := MeasureTheory.integral_mono
      (integrable_of_mem_Icc (measurable_recCond Ei π iStar) (recCond_mem_Icc Ei π iStar))
      (integrable_const (μ := π.seedLaw) (1 : ℝ))
      (fun u => (recCond_mem_Icc Ei π iStar u).2)
    simpa [recProb] using hle
  have hiStar_null_nonneg : 0 ≤ recProb E0 π iStar := by
    letI := π.instMeas
    letI := π.instProb
    exact MeasureTheory.integral_nonneg (fun u => (recCond_mem_Icc E0 π iStar u).1)
  have hiStar_null_pos : 0 < recProb E0 π iStar := by
    rcases hiStar_null_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      have halt0 := recProb_alt_eq_zero_of_null_eq_zero hq₁ hq₂ hΔ₁ hΔ₂ hlam iStar π h0.symm
      linarith
    · exact hpos
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hepsK_le : ε / (K : ℝ) ≤ 1 - ε := by
    have h1 : ε / (K : ℝ) ≤ ε / 2 := div_le_div_of_nonneg_left (le_of_lt hε₁) (by norm_num) hK_real
    linarith
  have hiStar_null_lt_one : recProb E0 π iStar < 1 := by linarith
  have hmono : kl (1 - ε) (ε / (K : ℝ)) ≤ kl (recProb Ei π iStar) (recProb E0 π iStar) :=
    kl_mono_upper_left hiStar_null_pos hiStar_null hepsK_le hiStar_alt
      (by linarith) hiStar_alt_le_one
  have hkl_ub := kl_recProb_le hq₁ hq₂ hΔ₁ hΔ₂ hlam iStar π
    hiStar_alt_pos hiStar_null_pos hiStar_null_lt_one
  have hkl_chain : kl (1 - ε) (ε / (K : ℝ)) ≤ (1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64) :=
    le_trans hmono hkl_ub
  have hB_pos : 0 < Bval q Δ := Bval_pos hq₁ hq₂ hΔ₁ hΔ₂
  have h3B_pos : 0 < 3 * Bval q Δ := by linarith
  have hmul : 3 * Bval q Δ * kl (1 - ε) (ε / (K : ℝ)) ≤
      3 * Bval q Δ * ((1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64)) :=
    mul_le_mul_of_nonneg_left hkl_chain (le_of_lt h3B_pos)
  have hrhs_simp : 3 * Bval q Δ * ((1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64)) =
      Δ / lam + 243 / 64 := by
    have hB_ne : Bval q Δ ≠ 0 := ne_of_gt hB_pos
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    field_simp
    ring
  have hpart1 : 3 * Bval q Δ * kl (1 - ε) (ε / (K : ℝ)) - 243 / 64 ≤ Δ / lam := by
    linarith
  have hkl_lb := kl_one_sub_eps_lower hε₁ hε₂ hK
  have hpart2 : 3 * Bval q Δ * ((1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2) - 4 ≤
      3 * Bval q Δ * kl (1 - ε) (ε / (K : ℝ)) - 243 / 64 := by
    have h1 := mul_le_mul_of_nonneg_left hkl_lb.1 (le_of_lt h3B_pos)
    linarith
  have hpart3 : (45 / 16 : ℝ) * Bval q Δ * Real.log ((K : ℝ) / ε) - 3 * Bval q Δ * Real.log 2 - 4 ≤
      3 * Bval q Δ * ((1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2) - 4 := by
    have h1 := mul_le_mul_of_nonneg_left hkl_lb.2 (le_of_lt h3B_pos)
    have hring : 3 * Bval q Δ * ((15 / 16 : ℝ) * Real.log ((K : ℝ) / ε) - Real.log 2) - 4 =
        (45 / 16 : ℝ) * Bval q Δ * Real.log ((K : ℝ) / ε) - 3 * Bval q Δ * Real.log 2 - 4 := by
      ring
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

theorem theorem1_explicit_lower_bound.{u} {K N : ℕ} {q ε Δ lam : ℝ}
    (hK : 2 ≤ K) (hq₁ : 1 / 2 < q) (hq₂ : q < 1)
    (hε₁ : 0 < ε) (hε₂ : ε ≤ 1 / 16)
    (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8)
    (hlam : 0 < lam)
    (G : StrategyPartition K)
    (π : AdaptiveRule.{u} K N)
    (hvalid : ∀ E : Environment K, IsPersistent E q → badRecProb E q π ≤ ε)
    (hsucc : ∀ E : Environment K, InSuccessClass E q Δ lam G → 1 - ε ≤ goodRecProb E q π) :
    (45 / 16 : ℝ) * Bval q Δ * Real.log ((K : ℝ) / ε) - 3 * Bval q Δ * Real.log 2 - 4 ≤
      Δ / lam := by
  rcases theorem1_deterioration_lower_bound hK hq₁ hq₂ hε₁ hε₂ hΔ₁ hΔ₂ hlam G π hvalid hsucc
    with ⟨h1, h2, h3⟩
  linarith

-- Section 9: Theorem 2 (Negative Resolution of FRL-593)

-- Exact FRL-593 guarantee specification for a universal constant C and rule family (base b > 1).
def SatisfiesFRL593.{u} (b : ℝ) (C : ℝ)
    (rule : ∀ (K N : ℕ), 2 ≤ K → 1 ≤ N →
      ∀ (q ε : ℝ), 1 / 2 < q → q < 1 → 0 < ε → ε ≤ 1 / 16 →
      AdaptiveRule.{u} K N) : Prop :=
  ∀ (K N : ℕ) (hK : 2 ≤ K) (hN : 1 ≤ N)
    (q ε : ℝ) (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hε₁ : 0 < ε) (hε₂ : ε ≤ 1 / 16),
    let π := rule K N hK hN q ε hq₁ hq₂ hε₁ hε₂
    (∀ E : Environment K, IsPersistent E q → badRecProb E q π ≤ ε) ∧
    (∀ (Δ lam : ℝ) (G : StrategyPartition K),
      0 < Δ → Δ ≤ (1 - q) / 8 → 0 ≤ lam →
      C * Bval q Δ * ((K : ℝ) * Mval b ε q Δ + 1 / ε) ≤ (N : ℝ) →
      (lam = 0 ∨ C * Bval q Δ * ((maxGroupSize G : ℝ) * Mval b ε q Δ + 1 / ε) ≤ Δ / lam) →
      ∀ E : Environment K, InSuccessClass E q Δ lam G → 1 - ε ≤ goodRecProb E q π)

-- Theorem 2 (General Obstruction): for every C ∈ ℝ, base b > 1, valid (q, ε, Δ), and K_max ≥ 1,
-- explicit (K, N, λ, G) with maxGroupSize G = K_max satisfy both screening inequalities yet admit
-- no valid and successful adaptive rule.
theorem theorem2_general_obstruction.{u} (C b q ε Δ : ℝ) (K_max : ℕ)
    (hb : 1 < b) (hq₁ : 1 / 2 < q) (hq₂ : q < 1)
    (hε₁ : 0 < ε) (hε₂ : ε ≤ 1 / 16)
    (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8)
    (hKmax : 1 ≤ K_max) :
    ∃ (K N : ℕ) (lam : ℝ) (G : StrategyPartition K),
      max 2 K_max ≤ K ∧
      1 ≤ N ∧
      0 < lam ∧
      maxGroupSize G = K_max ∧
      C * Bval q Δ * ((K : ℝ) * Mval b ε q Δ + 1 / ε) ≤ (N : ℝ) ∧
      C * Bval q Δ * ((maxGroupSize G : ℝ) * Mval b ε q Δ + 1 / ε) ≤ Δ / lam ∧
      ¬ ∃ π : AdaptiveRule.{u} K N,
        (∀ E : Environment K, IsPersistent E q → badRecProb E q π ≤ ε) ∧
        (∀ E : Environment K, InSuccessClass E q Δ lam G → 1 - ε ≤ goodRecProb E q π) := by
  have _ := logb_Bval_pos hb hq₁ hq₂ hΔ₁ hΔ₂
  set B : ℝ := Bval q Δ
  set M : ℝ := Mval b ε q Δ
  have hB64 : 64 < B := Bval_gt_64 hq₁ hq₂ hΔ₁ hΔ₂
  have hB_pos : 0 < B := by linarith
  set D : ℝ := max 1 (C * ((K_max : ℝ) * M + 1 / ε))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := by linarith
  have hD_ge : C * ((K_max : ℝ) * M + 1 / ε) ≤ D := le_max_right _ _
  set lam : ℝ := Δ / (D * B)
  have hlam_pos : 0 < lam := div_pos hΔ₁ (mul_pos hD_pos hB_pos)
  set K : ℕ := max (max 2 K_max) (Nat.ceil (Real.exp ((16 / 45 : ℝ) * (D + 3 * Real.log 2 + 1))))
  have hK_ge_max : max 2 K_max ≤ K := le_max_left _ _
  have hK2 : 2 ≤ K := le_trans (le_max_left _ _) hK_ge_max
  have hK_ge_Kmax : K_max ≤ K := le_trans (le_max_right _ _) hK_ge_max
  let G : StrategyPartition K := exactMaxGroupPartition hKmax hK_ge_Kmax
  have hG_max : maxGroupSize G = K_max := maxGroupSize_exactMaxGroupPartition hKmax hK_ge_Kmax
  set N : ℕ := max 1 (Nat.ceil (C * B * ((K : ℝ) * M + 1 / ε)))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_ge : C * B * ((K : ℝ) * M + 1 / ε) ≤ (N : ℝ) := by
    have h1 : C * B * ((K : ℝ) * M + 1 / ε) ≤ (Nat.ceil (C * B * ((K : ℝ) * M + 1 / ε)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (C * B * ((K : ℝ) * M + 1 / ε)) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (C * B * ((K : ℝ) * M + 1 / ε)))
    exact le_trans h1 h2
  have hDelta_div_lam : Δ / lam = D * B := by
    simp only [lam]
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ₁
    have hDB_ne : D * B ≠ 0 := ne_of_gt (mul_pos hD_pos hB_pos)
    field_simp
  have hlam_cond : C * B * ((maxGroupSize G : ℝ) * M + 1 / ε) ≤ Δ / lam := by
    rw [hDelta_div_lam, hG_max]
    have hmul := mul_le_mul_of_nonneg_right hD_ge (le_of_lt hB_pos)
    linarith
  refine ⟨K, N, lam, G, hK_ge_max, hN1, hlam_pos, hG_max, hN_ge, hlam_cond, ?_⟩
  rintro ⟨π, hvalid, hsucc⟩
  have hlb := theorem1_explicit_lower_bound hK2 hq₁ hq₂ hε₁ hε₂ hΔ₁ hΔ₂ hlam_pos G π hvalid hsucc
  rw [hDelta_div_lam] at hlb
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    linarith
  have hexp_le_K : Real.exp ((16 / 45 : ℝ) * (D + 3 * Real.log 2 + 1)) ≤ (K : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp ((16 / 45 : ℝ) * (D + 3 * Real.log 2 + 1)))
    have h2 : (Nat.ceil (Real.exp ((16 / 45 : ℝ) * (D + 3 * Real.log 2 + 1))) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right (max 2 K_max)
        (Nat.ceil (Real.exp ((16 / 45 : ℝ) * (D + 3 * Real.log 2 + 1))))
    exact le_trans h1 h2
  have hlogK : (16 / 45 : ℝ) * (D + 3 * Real.log 2 + 1) ≤ Real.log (K : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le_K
    rwa [Real.log_exp] at h
  have hK_lt_div : (K : ℝ) < (K : ℝ) / ε := by
    rw [lt_div_iff₀ hε₁]
    nlinarith
  have hlog_strict : (16 / 45 : ℝ) * (D + 3 * Real.log 2 + 1) < Real.log ((K : ℝ) / ε) :=
    lt_of_le_of_lt hlogK (Real.log_lt_log hK_real_pos hK_lt_div)
  have hmul_B : B * (D + 3 * Real.log 2 + 1) < (45 / 16 : ℝ) * B * Real.log ((K : ℝ) / ε) := by
    have h1 : D + 3 * Real.log 2 + 1 < (45 / 16 : ℝ) * Real.log ((K : ℝ) / ε) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hB_pos
    linarith
  have h4_lt : (4 : ℝ) < B / 16 := by linarith
  linarith

-- Theorem 2 (Main Disproof): No universal constant C and family of adaptive rules satisfy FRL-593
-- for any fixed logarithm base b > 1.
theorem theorem2_main_disproof.{u} (b : ℝ) (hb : 1 < b) :
    ¬ ∃ (C : ℝ)
      (rule : ∀ (K N : ℕ), 2 ≤ K → 1 ≤ N →
        ∀ (q ε : ℝ), 1 / 2 < q → q < 1 → 0 < ε → ε ≤ 1 / 16 →
        AdaptiveRule.{u} K N),
      SatisfiesFRL593.{u} b C rule := by
  rintro ⟨C, rule, hsat⟩
  rcases theorem2_general_obstruction.{u} C b (3 / 4) (1 / 16) (1 / 32) 1
    hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
    with ⟨K, N, lam, G, hKmax, hN1, hlam_pos, _, hN_cond, hlam_cond, hno⟩
  have hK2 : 2 ≤ K := le_trans (le_max_left _ _) hKmax
  have hinst := hsat K N hK2 hN1 (3 / 4) (1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine hno ⟨rule K N hK2 hN1 (3 / 4) (1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hinst.1,
    hinst.2 (1 / 32) lam G (by norm_num) (by norm_num) (le_of_lt hlam_pos)
      hN_cond (Or.inr hlam_cond)⟩

-- Specialization to the default natural logarithm base b = e and concrete instance
-- (q = 3/4, ε = 1/16, Δ = 1/32, K_max = 1, B = 192).
lemma concrete_B_eq_192 : Bval (3 / 4) (1 / 32) = 192 := by
  unfold Bval
  norm_num

lemma concrete_M_natural_eq :
    Mval (Real.exp 1) (1 / 16) (3 / 4) (1 / 32) = Real.log 16 + Real.log (Real.log 192) := by
  unfold Mval
  rw [concrete_B_eq_192]
  simp only [Real.logb, Real.log_exp, div_one]
  norm_num

lemma concrete_M_natural_pos :
    0 < Mval (Real.exp 1) (1 / 16) (3 / 4) (1 / 32) := by
  rw [concrete_M_natural_eq]
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog64 : (3 : ℝ) ≤ Real.log 64 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.log_pow]
    norm_num
    linarith
  have h1_lt_log192 : 1 < Real.log 192 := by
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 64) (by norm_num : (64 : ℝ) < 192)
    linarith
  have hloglog : 0 < Real.log (Real.log 192) := Real.log_pos h1_lt_log192
  linarith

theorem theorem2_main_disproof_natural.{u} :
    ¬ ∃ (C : ℝ)
      (rule : ∀ (K N : ℕ), 2 ≤ K → 1 ≤ N →
        ∀ (q ε : ℝ), 1 / 2 < q → q < 1 → 0 < ε → ε ≤ 1 / 16 →
        AdaptiveRule.{u} K N),
      SatisfiesFRL593.{u} (Real.exp 1) C rule :=
  theorem2_main_disproof.{u} (Real.exp 1) (Real.one_lt_exp_iff.mpr one_pos)

end

namespace Certificate

open MeasureTheory Finset

noncomputable section

-- Target 1: Lemmas 1, 2, and 3 (Elementary KL inequalities, DPI, Integral Jensen, Cubic Telescoping)
def analyticLemmas.{u} : Prop :=
  (∀ (a b aBar bBar : ℝ), 0 ≤ a → 0 ≤ b → (b = 0 → a = 0) → 0 < aBar → 0 < bBar →
    a * Real.log (aBar / bBar) - (aBar / bBar) * b + a ≤ phi a b) ∧
  (∀ (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 < b → b < 1 → 0 ≤ kl a b ∧ kl b b = 0) ∧
  (∀ (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (b = 0 → a = 0) → -1 ≤ phi a b) ∧
  (∀ (a b q : ℝ), 0 ≤ a → a ≤ 1 → 1 / 2 < b → b < q → q < 1 →
    kl a b ≤ (a - b) ^ 2 / (b * (1 - b)) ∧ kl a b ≤ (a - b) ^ 2 / (q * (1 - q))) ∧
  (∀ (r' r p p' : ℝ), 0 < r' → r' ≤ r → r ≤ p → p ≤ p' → p < 1 → p' ≤ 1 →
    kl p r ≤ kl p' r') ∧
  (∀ (ε : ℝ) (K : ℕ), 0 < ε → ε ≤ 1 / 16 → 2 ≤ K →
    (1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2 ≤ kl (1 - ε) (ε / (K : ℝ)) ∧
    (15 / 16 : ℝ) * Real.log ((K : ℝ) / ε) - Real.log 2 ≤
      (1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2) ∧
  (∀ (α : Type u) [Fintype α] [DecidableEq α] (P Q : α → ℝ) (E : Finset α),
    (∀ x, 0 < P x) → (∀ x, 0 < Q x) →
    (∑ x : α, P x = 1) → (∑ x : α, Q x = 1) →
    kl (∑ x ∈ E, P x) (∑ x ∈ E, Q x) ≤ ∑ x : α, P x * Real.log (P x / Q x)) ∧
  (∀ (Ω : Type u) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a b : Ω → ℝ) (R : ℝ),
    Measurable a → Measurable b →
    (∀ u, 0 ≤ a u ∧ a u ≤ 1) → (∀ u, 0 ≤ b u ∧ b u ≤ 1) →
    (∀ u, b u = 0 → a u = 0) → (∀ u, b u = 1 → a u = 1) →
    (∀ u, kl (a u) (b u) ≤ R) →
    0 < ∫ u, a u ∂ν → 0 < ∫ u, b u ∂ν → ∫ u, b u ∂ν < 1 →
    kl (∫ u, a u ∂ν) (∫ u, b u ∂ν) ≤ ∫ u, kl (a u) (b u) ∂ν ∧
    ∫ u, kl (a u) (b u) ∂ν ≤ R) ∧
  (∀ (a lam : ℝ), 0 < lam →
    3 * lam * max 0 a ^ 2 ≤ max 0 (a + lam / 2) ^ 3 - max 0 (a - lam / 2) ^ 3) ∧
  (∀ (Δ lam η : ℝ) (L : ℕ), 0 < Δ → 0 < lam → η ≤ Δ / 8 → η ≤ lam / 2 →
    ∑ k ∈ Finset.range (L + 1), max 0 (Δ - (k : ℝ) * lam + η) ^ 2 ≤
      (Δ / (3 * lam) + 81 / 64) * Δ ^ 2)

theorem checkedAnalyticLemmas.{u} : analyticLemmas.{u} :=
  ⟨fun _ _ _ _ ha hb habs haBar hbBar => phi_variational ha hb habs haBar hbBar,
   fun _ b ha0 ha1 hb0 hb1 => ⟨kl_nonneg_of_mem_Ioo ha0 ha1 hb0 hb1, kl_self b⟩,
   fun _ _ ha0 ha1 hb0 hb1 habs => phi_ge_neg_one ha0 ha1 hb0 hb1 habs,
   fun _ _ _ ha0 ha1 hb_half hbq hq1 =>
     ⟨kl_le_chi_sq ha0 ha1 (by linarith) (by linarith),
      kl_le_chi_sq_of_gt_half ha0 ha1 hb_half hbq hq1⟩,
   fun _ _ _ _ hr'0 hr'r hrp hpp' hp1 hp'1 => kl_mono_upper_left hr'0 hr'r hrp hpp' hp1 hp'1,
   fun _ _ hε0 hε1 hK => kl_one_sub_eps_lower hε0 hε1 hK,
   fun _ _ _ _ _ E hP hQ hPs hQs => finite_binary_dpi hP hQ hPs hQs E,
   fun _ _ _ _ _ _ _ ha hb haM hbM h0 h1 hR haP hbP hbL =>
     kl_integral_jensen ha hb haM hbM h0 h1 hR haP hbP hbL,
   fun a _ hlam => cubic_ramp_step a hlam,
   fun _ _ _ L hΔ hlam hηΔ hηlam => telescoping_sum_sq_bound L hΔ hlam hηΔ hηlam⟩

-- Target 2: Lemma 4 (Counterexample Family Class Membership and Exact-K_max Partition)
def counterexampleFamily : Prop :=
  (∀ (b q Δ : ℝ), 1 < b → 1 / 2 < q → q < 1 → 0 < Δ → Δ ≤ (1 - q) / 8 →
    64 < Bval q Δ ∧ 0 < Real.logb b (Bval q Δ)) ∧
  (∀ (K : ℕ) (q Δ lam : ℝ)
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam),
    IsPersistent (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) q ∧
    (∀ (n : ℕ) (h : History K n) (j : Fin K),
      p0Val q Δ lam ≤ (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam).winProb n h j ∧
      (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam).winProb n h j ≤ q + Δ) ∧
    (∀ (G : StrategyPartition K) (i : Fin K),
      InSuccessClass (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) q Δ lam G ∧
      (∀ (n : ℕ) (h : History K n) (j : Fin K),
        p0Val q Δ lam ≤ (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i).winProb n h j ∧
        (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i).winProb n h j ≤ q + Δ))) ∧
  (∀ (K K_max : ℕ) (h1 : 1 ≤ K_max) (h2 : K_max ≤ K),
    maxGroupSize (exactMaxGroupPartition h1 h2) = K_max ∧
    (∀ g ∈ (exactMaxGroupPartition h1 h2).blocks, g.card ≤ K_max) ∧
    (∃ g ∈ (exactMaxGroupPartition h1 h2).blocks, g.card = K_max))

theorem checkedCounterexampleFamily : counterexampleFamily := by
  refine ⟨fun _ _ _ hb hq₁ hq₂ hΔ₁ hΔ₂ =>
      ⟨Bval_gt_64 hq₁ hq₂ hΔ₁ hΔ₂, logb_Bval_pos hb hq₁ hq₂ hΔ₁ hΔ₂⟩,
    fun K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam =>
      ⟨nullEnv_isPersistent hq₁ hq₂ hΔ₁ hΔ₂ hlam,
       fun n h j => nullEnv_winProb_bounds hq₁ hq₂ hΔ₁ hΔ₂ hlam n h j,
       fun G i =>
         ⟨altEnv_inSuccessClass hq₁ hq₂ hΔ₁ hΔ₂ hlam G i,
          fun n h j => altEnv_winProb_bounds hq₁ hq₂ hΔ₁ hΔ₂ hlam i n h j⟩⟩,
    fun K K_max h1 h2 => ?_⟩
  have hmax := maxGroupSize_exactMaxGroupPartition h1 h2
  have hspec := maxGroupSize_spec (le_trans h1 h2) (exactMaxGroupPartition h1 h2)
  rw [hmax] at hspec
  exact ⟨hmax, hspec.1, hspec.2⟩

-- Target 3: Lemma 5 (Finite Chain Rule, Stopping Invariance, and Adaptive Rule KL Upper Bound)
def adaptiveKLBound.{u} : Prop :=
  (∀ (N : ℕ) (p q : PredKernel N),
    (∀ t pre, 0 < p t pre ∧ p t pre < 1) →
    (∀ t pre, 0 < q t pre ∧ q t pre < 1) →
    ∑ y : OutcomeVec N, seqWeight p y * Real.log (seqWeight p y / seqWeight q y) =
      ∑ y : OutcomeVec N, seqWeight p y *
        ∑ t : Fin N, kl (p t (prefixVec y t.1 (Nat.le_of_lt t.2)))
          (q t (prefixVec y t.1 (Nat.le_of_lt t.2)))) ∧
  (∀ (K N : ℕ) (q Δ lam : ℝ)
    (hq₁ : 1 / 2 < q) (hq₂ : q < 1) (hΔ₁ : 0 < Δ) (hΔ₂ : Δ ≤ (1 - q) / 8) (hlam : 0 < lam)
    (i : Fin K) (π : AdaptiveRule.{u} K N),
    (recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i = 0 →
      recProb (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i = 0) ∧
    (0 < recProb (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i →
      0 < recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i →
      recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i < 1 →
      kl (recProb (altEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam i) π i)
         (recProb (nullEnv K q Δ lam hq₁ hq₂ hΔ₁ hΔ₂ hlam) π i) ≤
        (1 / Bval q Δ) * (Δ / (3 * lam) + 81 / 64)))

theorem checkedAdaptiveKLBound.{u} : adaptiveKLBound.{u} :=
  ⟨fun _ _ _ hp hq => kl_seqWeight_eq_sum hp hq,
   fun _ _ _ _ _ hq₁ hq₂ hΔ₁ hΔ₂ hlam i π =>
     ⟨fun h0 => recProb_alt_eq_zero_of_null_eq_zero hq₁ hq₂ hΔ₁ hΔ₂ hlam i π h0,
      fun ha hb hb1 => kl_recProb_le hq₁ hq₂ hΔ₁ hΔ₂ hlam i π ha hb hb1⟩⟩

-- Target 4: Theorem 1 (Unconditional Deterioration Lower Bound)
def deteriorationLowerBound.{u} : Prop :=
  ∀ (K N : ℕ) (_hK : 2 ≤ K) (_hN : 1 ≤ N)
    (q ε Δ lam : ℝ)
    (_hq₁ : 1 / 2 < q) (_hq₂ : q < 1)
    (_hε₁ : 0 < ε) (_hε₂ : ε ≤ 1 / 16)
    (_hΔ₁ : 0 < Δ) (_hΔ₂ : Δ ≤ (1 - q) / 8)
    (_hlam : 0 < lam)
    (G : StrategyPartition K)
    (π : AdaptiveRule.{u} K N),
    (∀ E : Environment K, IsPersistent E q → badRecProb E q π ≤ ε) →
    (∀ E : Environment K, InSuccessClass E q Δ lam G → 1 - ε ≤ goodRecProb E q π) →
    3 * Bval q Δ * kl (1 - ε) (ε / (K : ℝ)) - 243 / 64 ≤ Δ / lam ∧
    3 * Bval q Δ * ((1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2) - 4 ≤
      3 * Bval q Δ * kl (1 - ε) (ε / (K : ℝ)) - 243 / 64 ∧
    (45 / 16 : ℝ) * Bval q Δ * Real.log ((K : ℝ) / ε) - 3 * Bval q Δ * Real.log 2 - 4 ≤
      3 * Bval q Δ * ((1 - ε) * Real.log ((K : ℝ) / ε) - Real.log 2) - 4

theorem checkedDeteriorationLowerBound.{u} : deteriorationLowerBound.{u} :=
  fun _ _ hK _ _ _ _ _ hq₁ hq₂ hε₁ hε₂ hΔ₁ hΔ₂ hlam G π hvalid hsucc =>
    theorem1_deterioration_lower_bound hK hq₁ hq₂ hε₁ hε₂ hΔ₁ hΔ₂ hlam G π hvalid hsucc

-- Target 5: Theorem 2 (General Constructive Obstruction & Concrete Specialization)
def generalParameterObstruction.{u} : Prop :=
  (∀ (C b q ε Δ : ℝ) (K_max : ℕ),
    1 < b → 1 / 2 < q → q < 1 → 0 < ε → ε ≤ 1 / 16 →
    0 < Δ → Δ ≤ (1 - q) / 8 → 1 ≤ K_max →
    ∃ (K N : ℕ) (lam : ℝ) (G : StrategyPartition K),
      max 2 K_max ≤ K ∧
      1 ≤ N ∧
      0 < lam ∧
      maxGroupSize G = K_max ∧
      C * Bval q Δ * ((K : ℝ) * Mval b ε q Δ + 1 / ε) ≤ (N : ℝ) ∧
      C * Bval q Δ * ((maxGroupSize G : ℝ) * Mval b ε q Δ + 1 / ε) ≤ Δ / lam ∧
      ¬ ∃ π : AdaptiveRule.{u} K N,
        (∀ E : Environment K, IsPersistent E q → badRecProb E q π ≤ ε) ∧
        (∀ E : Environment K, InSuccessClass E q Δ lam G → 1 - ε ≤ goodRecProb E q π)) ∧
  (Bval (3 / 4) (1 / 32) = 192 ∧
   Mval (Real.exp 1) (1 / 16) (3 / 4) (1 / 32) = Real.log 16 + Real.log (Real.log 192) ∧
   0 < Mval (Real.exp 1) (1 / 16) (3 / 4) (1 / 32))

theorem checkedGeneralParameterObstruction.{u} : generalParameterObstruction.{u} :=
  ⟨fun C b q ε Δ K_max hb hq₁ hq₂ hε₁ hε₂ hΔ₁ hΔ₂ hKmax =>
      theorem2_general_obstruction.{u} C b q ε Δ K_max hb hq₁ hq₂ hε₁ hε₂ hΔ₁ hΔ₂ hKmax,
   ⟨concrete_B_eq_192, concrete_M_natural_eq, concrete_M_natural_pos⟩⟩

-- Target 6: Theorem 2 (Headline Negative Resolution of FRL-593)
def mainDisproof.{u} : Prop :=
  (∀ b : ℝ, 1 < b →
    ¬ ∃ (C : ℝ)
      (rule : ∀ (K N : ℕ), 2 ≤ K → 1 ≤ N →
        ∀ (q ε : ℝ), 1 / 2 < q → q < 1 → 0 < ε → ε ≤ 1 / 16 →
        AdaptiveRule.{u} K N),
      SatisfiesFRL593.{u} b C rule) ∧
  (¬ ∃ (C : ℝ)
    (rule : ∀ (K N : ℕ), 2 ≤ K → 1 ≤ N →
      ∀ (q ε : ℝ), 1 / 2 < q → q < 1 → 0 < ε → ε ≤ 1 / 16 →
      AdaptiveRule.{u} K N),
    SatisfiesFRL593.{u} (Real.exp 1) C rule)

theorem checkedMainDisproof.{u} : mainDisproof.{u} :=
  ⟨fun b hb => theorem2_main_disproof.{u} b hb, theorem2_main_disproof_natural.{u}⟩

end

end Certificate

end FrontierRL.AdaptiveSelection593

-- Public target comparisons and axiom reports.
example : FrontierRL.AdaptiveSelection593.Certificate.analyticLemmas := FrontierRL.AdaptiveSelection593.Certificate.checkedAnalyticLemmas
#print axioms FrontierRL.AdaptiveSelection593.Certificate.checkedAnalyticLemmas
example : FrontierRL.AdaptiveSelection593.Certificate.counterexampleFamily := FrontierRL.AdaptiveSelection593.Certificate.checkedCounterexampleFamily
#print axioms FrontierRL.AdaptiveSelection593.Certificate.checkedCounterexampleFamily
example : FrontierRL.AdaptiveSelection593.Certificate.adaptiveKLBound := FrontierRL.AdaptiveSelection593.Certificate.checkedAdaptiveKLBound
#print axioms FrontierRL.AdaptiveSelection593.Certificate.checkedAdaptiveKLBound
example : FrontierRL.AdaptiveSelection593.Certificate.deteriorationLowerBound := FrontierRL.AdaptiveSelection593.Certificate.checkedDeteriorationLowerBound
#print axioms FrontierRL.AdaptiveSelection593.Certificate.checkedDeteriorationLowerBound
example : FrontierRL.AdaptiveSelection593.Certificate.generalParameterObstruction := FrontierRL.AdaptiveSelection593.Certificate.checkedGeneralParameterObstruction
#print axioms FrontierRL.AdaptiveSelection593.Certificate.checkedGeneralParameterObstruction
example : FrontierRL.AdaptiveSelection593.Certificate.mainDisproof := FrontierRL.AdaptiveSelection593.Certificate.checkedMainDisproof
#print axioms FrontierRL.AdaptiveSelection593.Certificate.checkedMainDisproof

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# Critic-free relative updates

Finite scalar projections of the pair estimator and bias formulas, the
gradient tracking potential, tests for hidden regions and the information
budget, and finite-group convergence and clipping calculations. Probabilistic
and smoothness hypotheses enter through the explicit statement interfaces.
-/

open Finset Filter Topology

namespace Relative

noncomputable section

abbrev Seq := ℕ → ℝ

def avg {ι : Type} (s : Finset ι) (p f : ι → ℝ) := ∑ i ∈ s, p i * f i

lemma sum_div {ι : Type} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i)/c = ∑ i ∈ s, f i/c := by
  simp only [div_eq_mul_inv, sum_mul]

def paired (r₁ r₂ z₁ z₂ : ℝ) := (r₁-r₂)*(z₁-z₂)/2

def pair_mean_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p r z : ι → ℝ), (∑ i ∈ s, p i) = 1 →
    avg s p (fun i => avg s p (fun j => paired (r i) (r j) (z i) (z j))) =
    avg s p (fun i => r i*z i) - avg s p r * avg s p z

theorem pair_mean : pair_mean_stmt := by
  intro ι s p r z hp
  have inner (i : ι) : avg s p (fun j => paired (r i) (r j) (z i) (z j)) =
      (r i*z i - r i*avg s p z - z i*avg s p r + avg s p (fun j => r j*z j))/2 := by
    unfold avg paired
    simp only [← mul_div_assoc]
    rw [← sum_div]
    have ha : ∀ j, p j * ((r i - r j) * (z i - z j)) =
        p j * (r i*z i) - r i*(p j*z j) - z i*(p j*r j) + p j*(r j*z j) := by
      intro j
      ring
    simp_rw [ha]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul,
        ← mul_sum, ← mul_sum, hp, one_mul]
  simp_rw [inner]
  change (∑ i ∈ s, p i * ((r i*z i - r i*avg s p z - z i*avg s p r +
      avg s p (fun j => r j*z j))/2)) = _
  simp only [← mul_div_assoc, mul_add, mul_sub, ← mul_assoc]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_mul, ← sum_mul, hp, one_mul]
  simp only [avg, ← mul_assoc]
  ring

def paired_correction_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p q r v : ι → ℝ), (∑ i ∈ s, p i) = 1 →
    (∀ i ∈ s, 0 < p i) → avg s q v = 0 →
    let z := fun i => q i / p i * v i
    avg s p (fun i => avg s p (fun j => paired (r i) (r j) (z i) (z j))) =
    avg s q (fun i => r i * v i)

theorem paired_correction : paired_correction_stmt := by
  intro ι s p q r v hp hpos hz z
  rw [pair_mean s p r z hp]
  have h : avg s p z = avg s q v := by
    apply sum_congr rfl
    intro i hi
    have := (hpos i hi).ne'
    dsimp [z]
    field_simp
  rw [h, hz, mul_zero, sub_zero]
  apply sum_congr rfl
  intro i hi
  have := (hpos i hi).ne'
  dsimp [z]
  field_simp

def likelihood_mgf_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (p q t : ι → ℝ) (r : ℝ),
    (∑ i ∈ s, q i) = 1 →
    (∀ i ∈ s, p i * Real.exp (t i - r^2/2) ≤ q i) →
    avg s p (fun i => Real.exp (t i)) ≤ Real.exp (r^2/2)

theorem likelihood_mgf : likelihood_mgf_stmt := by
  intro ι s p q t r hq hl
  calc
    _ ≤ ∑ i ∈ s, q i * Real.exp (r^2/2) := by
      apply sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_right (hl i hi) (Real.exp_pos (r^2/2)).le
      rwa [mul_assoc, ← Real.exp_add, sub_add_cancel] at h
    _ = _ := by rw [← sum_mul, hq, one_mul]

def zero_bias_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (q f z : ι → ℝ),
    (∀ i ∈ s, 0 < q i) →
    ((∀ r : ι → ℝ, (∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) →
       avg s q (fun i => r i * (f i - avg s q f)) = avg s q (fun i => r i*z i)) ↔
     ∀ i ∈ s, f i = z i + avg s q f)

theorem zero_bias : zero_bias_stmt := by
  intro ι s q f z hq
  classical
  constructor
  · intro h i hi
    have h' := h (fun j => if i = j then 1 else 0) (by
      intro j _
      dsimp only
      split <;> norm_num)
    simp [avg, ite_mul, mul_ite, hi] at h'
    have he := h'.resolve_right (hq i hi).ne'
    unfold avg
    linarith
  · intro h r _
    apply sum_congr rfl
    intro i hi
    simp [h i hi]

def sharp_bias_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (b : ι → ℝ), (∑ i ∈ s, b i) = 0 →
    (∀ r : ι → ℝ, (∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) →
        |∑ i ∈ s, r i * b i| ≤ (∑ i ∈ s, |b i|)/2) ∧
    ∃ r : ι → ℝ, (∀ i, r i = 0 ∨ r i = 1) ∧
        (∑ i ∈ s, r i * b i) = (∑ i ∈ s, |b i|)/2

theorem sharp_bias : sharp_bias_stmt := by
  intro ι s b hb
  constructor
  · intro r hr
    have h : (∑ i ∈ s, (2*r i-1)*b i) = 2*∑ i ∈ s, r i*b i := by
      simp only [sub_mul, one_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hb, sub_zero]
    have ht := abs_sum_le_sum_abs (fun i => (2*r i-1)*b i) s
    rw [h, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)] at ht
    have ha : (∑ i ∈ s, |(2*r i-1)*b i|) ≤ ∑ i ∈ s, |b i| := by
      apply sum_le_sum
      intro i hi
      obtain ⟨l,u⟩ := hr i hi
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith
  · refine ⟨fun i => if 0 ≤ b i then 1 else 0, ?_, ?_⟩
    · intro i
      dsimp only
      split <;> simp
    · have h : 2 * (∑ i ∈ s, (if 0 ≤ b i then (1:ℝ) else 0) * b i) =
          ∑ i ∈ s, (|b i| + b i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        split
        · rename_i hi
          rw [abs_of_nonneg hi]
          ring
        · rename_i hi
          rw [abs_of_neg (not_le.mp hi)]
          ring
      rw [sum_add_distrib, hb] at h
      linarith

/-- Reciprocal refresh probability. -/
def width (w : ℝ) (n : ℕ) := min w (n+1 : ℝ)

def balance (w : ℝ) (n : ℕ) := 2*min w (n:ℝ)-1

def refresh (w : ℝ) (n : ℕ) := 1/width w n

def harmonic (n : ℕ) := ∑ i ∈ range n, 1/(i+1:ℝ)

def harmonic_bounds_stmt : Prop :=
  ∀ n : ℕ, harmonic n ≤ (n:ℝ) ∧ harmonic n ^ 2 ≤ 3*n ∧ harmonic n ^ 3 ≤ 13*n

theorem harmonic_bounds : harmonic_bounds_stmt := by
  intro n
  induction n with
  | zero => norm_num [harmonic]
  | succ n ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    have h : 0 ≤ harmonic n := by unfold harmonic; positivity
    have hr : 0 < (n:ℝ)+1 := by positivity
    have hs : 0 < 1 / ((n:ℝ)+1) := by positivity
    have hx : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one hr).mpr (by simp)
    have hm : harmonic n * (1/((n:ℝ)+1)) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hr]
      linarith
    have hq : harmonic n ^ 2 * (1/((n:ℝ)+1)) ≤ 3 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hr]
      linarith
    have hmn : harmonic n * (1/((n:ℝ)+1))^2 ≤ 1 := by
      rw [sq, ← mul_assoc]
      exact mul_le_one₀ hm hs.le hx
    have hx2 : (1/((n:ℝ)+1))^2 ≤ 1 := pow_le_one₀ hs.le hx
    have hx3 : (1/((n:ℝ)+1))^3 ≤ 1 := pow_le_one₀ hs.le hx
    have he : harmonic (n+1) = harmonic n + 1/(n+1:ℝ) :=
      sum_range_succ _ _
    rw [he, Nat.cast_succ]
    refine ⟨by linarith, ?_, ?_⟩
    · linarith [add_sq (harmonic n) (1/((n:ℝ)+1))]
    · linarith only [h3,hq,hmn,hx3]

def refresh_budget_stmt : Prop :=
  ∀ (w : ℝ) (n : ℕ), 2 ≤ w →
    (∑ i ∈ range n, refresh w i) ≤ (n:ℝ)/w + harmonic n

theorem refresh_budget : refresh_budget_stmt := by
  intro w n hw
  have h : ∀ i : ℕ, refresh w i ≤ 1/w + 1/(i+1:ℝ) := by
    intro i
    have hp : 0 < w := by linarith
    unfold refresh width
    rcases le_total w (i+1 : ℝ) with hi | hi
    · rw [min_eq_left hi]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hi]
      exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum (fun i (_ : i ∈ range n) => h i)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact le_rfl

def potential_coefficient_stmt : Prop :=
  ∀ (w : ℝ) (n : ℕ), 2 ≤ w → 0 < n →
  2*width w n * (1-refresh w n)^2 ≤ balance w n

theorem potential_coefficient : potential_coefficient_stmt := by
  intro w n hw hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hw' : 2 ≤ width w n := le_min hw (by linarith)
  have ha : 0 < width w n := by linarith
  have hb : width w n ≤ min w (n:ℝ) + 1 := by
    unfold width
    rcases le_total w (n:ℝ) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]
      exact min_le_right _ _
  have he : 2*width w n * (1-refresh w n)^2 =
      2*width w n - 4 + 2/width w n := by
    unfold refresh
    field_simp
    ring
  have hf : 2/width w n ≤ 1 := (div_le_one ha).mpr hw'
  unfold balance
  linarith

def tracking_step_stmt : Prop :=
  ∀ (w r h : ℝ) (n : ℕ) (e f v : ℝ),
    2 ≤ w → 0 ≤ r → 0 ≤ e → 0 ≤ v → (n = 0 → e = 0) →
    f ≤ (1-refresh w n)^2*e + r*(h^2*v + (refresh w n)^2) →
    f + (balance w (n+1))*f - (balance w n)*e ≤
      2*w*r*h^2*v + 2*r*refresh w n

theorem tracking_step : tracking_step_stmt := by
  intro w r h n e f v hw hr he hv hz hf
  have hp : 0 < width w n := by
    have hw' : 0 < w := by linarith
    unfold width
    exact lt_min hw' (by positivity)
  have ha := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*width w n by positivity)
  have hb : 2*width w n * (1-refresh w n)^2*e ≤ balance w n*e := by
    by_cases hn : n = 0
    · rw [hz hn, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right
        (potential_coefficient w n hw (Nat.pos_of_ne_zero hn)) he
  have hc := mul_le_mul_of_nonneg_right
    (show width w n ≤ w from min_le_left _ _) (show 0 ≤ 2*r*h^2*v by positivity)
  have hd : 2*width w n*r*(refresh w n)^2 = 2*r*refresh w n := by
    unfold refresh
    field_simp
  have hk : balance w (n+1) = 2*width w n - 1 := by
    simp only [balance, width, Nat.cast_succ]
  rw [hk]
  linarith only [ha,hb,hc,hd]

def total_tracking_stmt : Prop :=
  ∀ (w r h : ℝ) (n : ℕ) (e v : Seq),
    2 ≤ w → 0 ≤ r → e 0 = 0 → (∀ i, 0 ≤ e i) → (∀ i, 0 ≤ v i) →
    (∀ i < n, e (i+1) ≤ (1-refresh w i)^2*e i +
      r*(h^2*v i + (refresh w i)^2)) →
    (∑ i ∈ range n, e (i+1)) ≤
      2*w*r*h^2*(∑ i ∈ range n, v i) + 2*r*((n:ℝ)/w + harmonic n)

theorem total_tracking : total_tracking_stmt := by
  intro w r h n e v hw hr hz he hv ht
  have hs := sum_le_sum (s := range n) (fun i hi => tracking_step w r h i
      (e i) (e (i+1)) (v i) hw hr (he i) (hv i) (fun hi => hi ▸ hz) (ht i (mem_range.mp hi)))
  simp only [add_sub_assoc, sum_add_distrib, ← mul_sum] at hs
  have hd : (∑ i ∈ range n, (balance w (i+1)*e (i+1) - balance w i*e i)) =
      balance w n * e n := by
    rw [sum_range_sub (fun j => balance w j * e j), hz, mul_zero, sub_zero]
  have hn : 0 ≤ balance w n * e n := by
    by_cases h0 : n = 0
    · rw [h0, hz, mul_zero]
    have ha : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    exact mul_nonneg (by unfold balance; linarith [le_min (by linarith : (1:ℝ) ≤ w) ha]) (he n)
  have hb := mul_le_mul_of_nonneg_left (refresh_budget w n hw) (show 0 ≤ 2*r by positivity)
  linarith only [hs, hd, hn, hb]

/-- Variance inputs, ascent, and range in normalized coordinates.
    The squared norms g and v are evaluated before and after the update. -/
def Estimates (w r h : ℝ) (n : ℕ) (e v g J : Seq) : Prop :=
  e 0 = 0 ∧ v 0 = 0 ∧ (∀ i, 0 ≤ e i) ∧ (∀ i, 0 ≤ v i) ∧
  (∀ i < n, e (i+1) ≤ (1-refresh w i)^2*e i +
      r*(h^2*v i + (refresh w i)^2)) ∧
  (∀ i < n, h*(2*g i + v (i+1) - 2*e (i+1)) ≤ 4*(J (i+1) - J i)) ∧
  J n - J 0 ≤ 1

def stationarity_budget_stmt : Prop :=
  ∀ (w r h : ℝ) (n : ℕ) (e v g J : Seq),
    2 ≤ w → 0 ≤ r → 0 < h → 4*w*r*h^2 ≤ 1 → Estimates w r h n e v g J →
    (∑ i ∈ range n, g i) ≤ 2/h + 2*r*((n:ℝ)/w + harmonic n)

theorem stationarity_budget : stationarity_budget_stmt := by
  intro w r h n e v g J hw hr hh hwr he
  obtain ⟨hz, hv, he, hp, ha, hb, hc⟩ := he
  have ht := total_tracking w r h n e v hw hr hz he hp ha
  have hs := sum_le_sum (s := range n) (fun i hi => hb i (mem_range.mp hi))
  rw [← mul_sum, ← mul_sum, sum_range_sub, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum] at hs
  have hv' := sum_range_sub v n
  rw [sum_sub_distrib, hv, sub_zero] at hv'
  have hq := mul_le_mul_of_nonneg_right hwr
    (show 0 ≤ ∑ i ∈ range n, v i from sum_nonneg (fun i _ => hp i))
  have hu : 2*(∑ i ∈ range n, g i) + ∑ i ∈ range n, v (i+1) -
      2*(∑ i ∈ range n, e (i+1)) ≤ 4/h := by
    rw [le_div_iff₀ hh]
    linarith only [hs,hc]
  simp only [div_eq_mul_inv] at hu ht ⊢
  linarith only [hu, hv', hp n, hq, ht]

def rateStep (A s q : ℝ) := s/(4*A*(s+q))

def rateWidth (A s q : ℝ) := s / (4*A*rateStep A s q ^ 2)

def schedule_stmt : Prop :=
  ∀ (A s q : ℝ) (n : ℕ), 1 ≤ A → 1 ≤ s → 0 < q → q^3 = (n:ℝ)*s →
    let h := rateStep A s q
    let w := rateWidth A s q
    0 < h ∧ h ≤ 1/(4*A) ∧ 2 ≤ w ∧ 4*w*(A/s)*h^2 = 1 ∧
    (n:ℝ)/w ≤ q ∧ harmonic n ≤ 3*q

theorem schedule : schedule_stmt := by
  intro A s q n hA hs hq hq3 h w
  have a : 0 < A := by linarith
  have b : 0 < s := by linarith
  have hh : 0 < h := by dsimp [h, rateStep]; positivity
  have hu : h ≤ 1/(4*A) := by
    dsimp [h, rateStep]
    field_simp
    linarith
  have hw : 2 ≤ w := by
    change 2 ≤ s/(4*A*h^2)
    rw [le_div_iff₀ (by positivity)]
    have hh1 : 4*A*h ≤ 1 := by rwa [mul_comm, ← le_div_iff₀ (by positivity)]
    have hh2 : h ≤ 1/4 := hu.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    nlinarith [mul_le_mul_of_nonneg_right hh1 hh.le]
  have ht : (n:ℝ)/w ≤ q := by
    have id : (n:ℝ)/w = q^3 / (4*A*(s+q)^2) := by
      rw [hq3]
      dsimp [w, rateWidth, rateStep]
      field_simp
    rw [id, div_le_iff₀ (by positivity)]
    have ht : q^2 ≤ (s+q)^2 := by nlinarith
    have ht' : q^2 ≤ 4*A*(s+q)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg (s+q))]
    linarith [mul_le_mul_of_nonneg_left ht' hq.le]
  refine ⟨hh,hu,hw,?_,ht,?_⟩
  · change 4*(s/(4*A*h^2))*(A/s)*h^2 = 1
    field_simp
  · by_contra! hc
    have hc' : (3*q)^3 < harmonic n ^ 3 := by gcongr
    have hh3 := (harmonic_bounds n).2.2
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) n)]

def tracked_rate_stmt : Prop :=
  ∀ (A s q : ℝ) (n : ℕ) (e v g J : Seq), 1 ≤ A → 1 ≤ s → 0 < q →
    q^3 = (n:ℝ)*s → Estimates (rateWidth A s q) (A/s) (rateStep A s q) n e v g J →
    (∑ i ∈ range n, g i) ≤ 16*A*(1+(n:ℝ)/q^2)

theorem tracked_rate : tracked_rate_stmt := by
  intro A s q n e v g J hA hs hq hq3 he
  have a : 0 < A := by linarith
  have b : 0 < s := by linarith
  obtain ⟨hh,_,hw,hc,hn,hr⟩ := schedule A s q n hA hs hq hq3
  have ht := stationarity_budget (rateWidth A s q) (A/s) _ n e v g J hw (by positivity) hh hc.le he
  have hi : 2/rateStep A s q = 8*A*(1+q/s) := by
    unfold rateStep
    field_simp
    ring
  have hj : (n:ℝ)/q^2 = q/s := by
    field_simp
    linarith
  rw [hj]
  have hp := mul_le_mul_of_nonneg_left (add_le_add hn hr) (show 0 ≤ 2*(A/s) by positivity)
  rw [hi] at ht
  simp only [div_eq_mul_inv] at ht hp ⊢
  linarith only [ht,hp,hA]

def waiting_budget_stmt : Prop :=
  ∀ (N l H q cost grad C : ℝ),
    0 < N → 0 < l → 0 < q → 0 ≤ C → H*l ≤ 2*N →
    grad ≤ C*(1+H/q^2) → cost ≤ 3*l*grad →
    cost/N ≤ 6*C*(l/N+1/q^2)

theorem waiting_budget : waiting_budget_stmt := by
  intro N l H q cost grad C hN hl hq hC hu hg ht
  have ha := mul_le_mul_of_nonneg_left hg (show 0 ≤ 3*l by positivity)
  have hb : 3*l*(C*(1+H/q^2)) ≤ N*(6*C*(l/N+1/q^2)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hu hC, show 0 ≤ l*C*q^2 by positivity]
  rw [div_le_iff₀ hN, mul_comm _ N]
  exact ht.trans (ha.trans hb)

/-! ## The information lower bound, projected to hit events -/

def eventKL (p q : ℝ) :=
  p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q))

def entropy_penalty_stmt : Prop :=
  ∀ p q a : ℝ, 0 ≤ p → 0 ≤ q → (0 < p → 0 < q) →
    p*(a+1) - q*Real.exp a ≤ p * Real.log (p/q)

theorem entropy_penalty : entropy_penalty_stmt := by
  intro p q a hp hq hac
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    simpa using mul_nonneg hq (Real.exp_pos a).le
  have hk := hac h
  have hl := Real.log_le_sub_one_of_pos (show 0 < q*Real.exp a /p by positivity)
  rw [Real.log_div (by positivity) h.ne',
      Real.log_mul hk.ne' (Real.exp_pos a).ne', Real.log_exp] at hl
  have ht := mul_le_mul_of_nonneg_left hl hp
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at ht
  rw [Real.log_div h.ne' hk.ne']
  linarith

def rare_event_stmt : Prop :=
  ∀ p q a : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q < 1 → (0 < p → 0 < q) →
    q*Real.exp a ≤ 1 → p*a - 1 ≤ eventKL p q

theorem rare_event : rare_event_stmt := by
  intro p q a hp hp' hq hq' ha hb
  have h := entropy_penalty p q a hp hq ha
  have k := entropy_penalty (1-p) (1-q) 0 (by linarith) (by linarith) (by intro; linarith)
  rw [Real.exp_zero] at k
  unfold eventKL
  linarith

/-- A hit under the joint law versus a fresh independent location. -/
def EventTest (p q a δ risk : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q < 1 ∧ (0 < p → 0 < q) ∧
  q*Real.exp a ≤ 1 ∧ (1-p)*δ ≤ risk + δ/10

def information_obstruction_stmt : Prop :=
  ∀ (m : ℕ) (p q : Seq) (a δ risk C N b : ℝ), 4 ≤ (m:ℝ) →
    4 ≤ a → 0 < δ → δ ≤ 1 → 0 ≤ C → 0 ≤ N → 0 ≤ b →
    8*C*N*b ≤ (m:ℝ)^3 →
    (∀ i < m, EventTest (p i) (q i) a δ risk) →
    (∑ i ∈ range m, eventKL (p i) (q i)) ≤
      C*N*b / (m:ℝ)^2 * (1+risk) + 1 →
    δ/10 ≤ risk

theorem information_obstruction : information_obstruction_stmt := by
  intro m p q a δ risk C N b hm ha hd hd' hC hN hb hcube test upper
  by_contra! hr
  have h : ∀ i ∈ range m, 1 ≤ eventKL (p i) (q i) := by
    intro i hi
    obtain ⟨hp,hp',hq,hq',hac,hsm,ht⟩ := test i (mem_range.mp hi)
    have hx : 1/2 ≤ p i := by
      by_contra! hx
      nlinarith [mul_lt_mul_of_pos_right hx hd]
    refine le_trans ?_ (rare_event (p i) (q i) a hp hp' hq hq' hac hsm)
    nlinarith
  have hl := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, mul_one] at hl
  have hm' : 0 < (m:ℝ) := by linarith
  have hc : C*N*b/(m:ℝ)^2 ≤ (m:ℝ)/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ht := mul_le_mul_of_nonneg_left (show 1+risk ≤ 2 by linarith)
    (show 0 ≤ C*N*b/(m:ℝ)^2 by positivity)
  linarith only [ht,hc,hl,upper,hm]

def snapshot_prefix_stmt : Prop :=
  ∀ (N h : ℕ) (loss : Seq) (δ D : ℝ),
    (∀ i, 0 ≤ loss i) → h ≤ N → 0 ≤ δ →
    min (N:ℝ) D ≤ 2*(h:ℝ) →
    (∀ i < h, 9*δ/10 ≤ loss i) →
    (9/20)*δ*min (N:ℝ) D ≤ ∑ i ∈ range N, loss i

theorem snapshot_prefix : snapshot_prefix_stmt := by
  intro N h loss δ D hp hh hd hm ht
  have hl := sum_le_sum (s := range h) (fun i hi => ht i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at hl
  have hu := sum_le_sum_of_subset_of_nonneg (range_mono hh) (f := loss) (fun i _ _ => hp i)
  linarith only [hl,hu,mul_le_mul_of_nonneg_left hm hd]

def bernoulli_information_stmt : Prop :=
  ∀ p v : ℝ, 1/4 ≤ p → p ≤ 3/4 →
    p*(v/p)^2 + (1-p)*(-v/(1-p))^2 =
        v^2/(p*(1-p)) ∧
    v^2/(p*(1-p)) ≤ (16/3)*v^2

theorem bernoulli_information : bernoulli_information_stmt := by
  intro p v hp hq
  have h : 0 < p := by linarith
  have k : 0 < 1-p := by linarith
  constructor
  · field_simp
    ring
  · apply (div_le_iff₀ (by positivity)).mpr
    have hmin : (3:ℝ)/16 ≤ p*(1-p) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hmin (sq_nonneg v)]

def adjacent_cost_stmt : Prop :=
  ∀ (a : ℝ) {ι : Type} (s : Finset ι) (v : ι → ℝ), 0 ≤ a → a ≤ 1 →
    (∑ i ∈ s, (((1-a)*v i)^2 + (a*v i)^2)) ≤ ∑ i ∈ s, (v i)^2

theorem adjacent_cost : adjacent_cost_stmt := by
  intro a ι s v ha hb
  apply sum_le_sum
  intro i _
  linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (sq_nonneg (v i))]

def jitter_cost_stmt : Prop :=
  ∀ P D S T : ℝ, 0 ≤ P → 0 ≤ D → 0 ≤ S →
    D ≤ P + P/1000 + 1 → P ≤ S + P/1000 + 2 → T ≤ D^2 →
    T ≤ 100*(1 + S^2)

theorem jitter_cost : jitter_cost_stmt := by
  intro P D S T hp hd hs ha hb ht
  have hx : D ≤ 2*S+4 := by linarith
  nlinarith [sq_nonneg (S-1), pow_le_pow_left₀ hd hx 2]

def transfer_loss_stmt : Prop :=
  ∀ (u v a δ H f : ℝ), 0 < a →
    δ^2/10 ≤ u → u ≤ 2*v/a^2+2*(δ/10)^2+H*f →
    H*f ≤ δ^2/100 → a^2*δ^2/40 ≤ v

theorem transfer_loss : transfer_loss_stmt := by
  intro u v a δ H f ha hu hv hf
  have h : δ^2/20 ≤ 2*v/a^2 := by linarith [sq_nonneg δ]
  rw [le_div_iff₀ (by positivity)] at h
  linarith

/-- A lattice tie is impossible in odd dimension. Here A is the
    subset rounded to +1. -/
def odd_gap_stmt : Prop :=
  ∀ (n k : ℕ), 1 ≤ |2*(k:ℝ)-(2*(n:ℝ)+1)|

theorem odd_gap : odd_gap_stmt := by
  intro n k
  rcases le_or_gt k n with h|h
  · have hh : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
    linarith [neg_le_abs (2*(k:ℝ)-(2*(n:ℝ)+1))]
  · have hh : (n:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
    linarith [le_abs_self (2*(k:ℝ)-(2*(n:ℝ)+1))]

def rounded_sign (t : ℝ) : ℝ := if 0 ≤ Real.cos t then 1 else -1

def transverse_bound_stmt : Prop :=
  ∀ {ι : Type} (s : Finset ι) (x : ι → ℝ) (n k : ℕ),
    (∑ i ∈ s, rounded_sign (x i)) = 2*(k:ℝ)-(2*(n:ℝ)+1) →
    |∑ i ∈ s, Real.cos (x i)| ≤ 3/4 →
    1/4 ≤ ∑ i ∈ s, Real.sin (x i)^2

theorem transverse_bound : transverse_bound_stmt := by
  intro ι s x n k hsum h
  have ha : ∀ i ∈ s, |rounded_sign (x i)-Real.cos (x i)| ≤ Real.sin (x i)^2 := by
    intro i _
    have u := Real.cos_le_one (x i)
    have l := Real.neg_one_le_cos (x i)
    have q := Real.cos_sq_add_sin_sq (x i)
    unfold rounded_sign
    split
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - Real.cos (x i))]
      nlinarith
    · rw [abs_of_nonpos (by linarith : -1 - Real.cos (x i) ≤ 0)]
      nlinarith
  have hb := (abs_sum_le_sum_abs _ s).trans (sum_le_sum ha)
  rw [sum_sub_distrib, hsum] at hb
  have hc := abs_sub_abs_le_abs_sub (2*(k:ℝ)-(2*(n:ℝ)+1)) (∑ i ∈ s, Real.cos (x i))
  linarith [odd_gap n k]

def falling_gate_stmt : Prop :=
  ∀ (x b e : ℝ), 0 ≤ x → x ≤ 1 → b ≤ 2 →
    (x ≤ 1/4 ∨ 3/4 ≤ x) → |e| ≤ 1/10 →
    |-1 + b*x + e| < 1/4 → 3/4 ≤ x ∧ 0 < b ∧ b < 2

theorem falling_gate : falling_gate_stmt := by
  intro x b e h l hb hx he hcrit
  obtain ⟨el,eu⟩ := abs_le.mp he
  obtain ⟨cl,cu⟩ := abs_lt.mp hcrit
  have hs : 0 < b := by
    by_contra! hn
    nlinarith
  rcases hx with hx|hx
  · nlinarith [mul_le_mul_of_nonneg_right hb h]
  · refine ⟨hx,hs,?_⟩
    by_contra! hn
    nlinarith

/-- In a column of the transcript we record whether the location hits
    the tube and the interpolation weights of all hidden centers. -/
def charged (h : Prop) (w : ℕ → ℝ) (i : ℕ) : Prop := h ∧ 1/2 ≤ w i

def futureHit (h : Prop) (w : ℕ → ℝ) (i : ℕ) : Prop :=
  h ∧ ∃ j > i, 0 < w j

def Adjacent (w : ℕ → ℝ) : Prop :=
  ∃ n, 1 ≤ w n + w (n+1) ∧ (∀ j, 0 < w j → j = n ∨ j = n+1)

def next_charge_stmt : Prop :=
  ∀ (w : ℕ → ℝ) (h : Prop) (i : ℕ), Adjacent w → futureHit h w i →
    charged h w i ∨ ∃ j > i, charged h w j

theorem next_charge : next_charge_stmt := by
  intro w h i hw hf
  obtain ⟨n,ht,hs⟩ := hw
  obtain ⟨hh,j,hij,hj⟩ := hf
  have hn : i ≤ n := by rcases hs j hj with h|h <;> omega
  rcases le_or_gt (1/2:ℝ) (w n) with h|h
  · rcases hn.eq_or_lt with ht|ht
    · exact Or.inl ⟨hh, ht ▸ h⟩
    · exact Or.inr ⟨n,ht,hh,h⟩
  · exact Or.inr ⟨n+1,by omega,hh,by linarith⟩

/-- First hits transfer to a replay with all higher-index gates suppressed.
    This statement is pathwise, with coins fixed. -/
def first_hit_stmt : Prop :=
  ∀ {X : Type} (obs : ℕ → X → Prop) (w : ℕ → X → ℕ → ℝ)
    (real sim : ℕ → X) (i m t : ℕ), i < m →
    real 0 = sim 0 →
    (∀ n < t, real n = sim n →
      ¬futureHit (obs n (real n)) (w n (real n)) i → real (n+1) = sim (n+1)) →
    (∀ n ≤ t, Adjacent (w n (real n))) →
    charged (obs t (real t)) (w t (real t)) m →
    (∃ n ≤ t, charged (obs n (real n)) (w n (real n)) i) ∨
    (∃ n ≤ t, ∃ j > i, charged (obs n (sim n)) (w n (sim n)) j)

theorem first_hit : first_hit_stmt := by
  classical
  intro X obs w real sim i m t him h0 replay adj final
  let seen := fun n => futureHit (obs n (real n)) (w n (real n)) i
  have hem : seen t := ⟨final.1,m,him,lt_of_lt_of_le (by norm_num) final.2⟩
  have hex : ∃ n, seen n := ⟨t,hem⟩
  let k := Nat.find hex
  have hk : k ≤ t := Nat.find_min' hex hem
  have hf : seen k := Nat.find_spec hex
  have agree : ∀ n ≤ k, real n = sim n := by
    intro n
    induction n with
    | zero => exact fun _ => h0
    | succ n ih =>
      intro hn
      exact replay n (by omega) (ih (by omega)) (Nat.find_min hex (show n < k by omega))
  rcases next_charge _ _ i (adj k hk) hf with h|h
  · exact Or.inl ⟨k,hk,h⟩
  · refine Or.inr ⟨k,hk,?_⟩
    rwa [← agree k le_rfl]

def cell_count_stmt : Prop :=
  ∀ (d : ℕ) (x : ℝ), 0 ≤ x → d*x ≤ 1 →
    (1+x)^d ≤ Real.exp 1

theorem cell_count : cell_count_stmt := by
  intro d x hx hd
  calc
    _ ≤ (Real.exp x)^d := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp x]) d
    _ = Real.exp (d*x) := (Real.exp_nat_mul x d).symm
    _ ≤ _ := Real.exp_le_exp.mpr hd

def small_box_stmt : Prop :=
  ∀ (d m U : ℕ), 1 ≤ m → 4*U ≤ 2^m →
    4*(U:ℝ)*2^(2*d+1)*(8/100:ℝ)^(d+1) ≤
      2^m * ((1/3:ℝ)^d)

theorem small_box : small_box_stmt := by
  intro d m U _ hU
  have hu : 4*(U:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hU
  have hi := pow_le_pow_left₀ (show (0:ℝ) ≤ 4*(8/100) by norm_num)
    (show (4:ℝ)*(8/100) ≤ 1/3 by norm_num) d
  have h : (2:ℝ)^(2*d+1)*(8/100:ℝ)^(d+1) =
      (4*(8/100:ℝ))^d * (16/100) := by
    rw [pow_succ, pow_mul, pow_succ (8/100:ℝ) d, mul_pow, show (2:ℝ)^2 = 4 by norm_num]
    ring
  rw [mul_assoc (4*(U:ℝ)), h]
  exact mul_le_mul hu (le_trans (mul_le_of_le_one_right (by positivity) (by norm_num)) hi)
    (by positivity) (by positivity)

/-! ## Exact finite-group variance for a scalar projection

Let r and z be centered, c their covariance, x and y the partial sums.
The centered numerator is updated one pair of scalar observations at a time.
-/

structure PairLaw (ι : Type) where
  s : Finset ι
  p : ι → ℝ
  r : ι → ℝ
  z : ι → ℝ
  positive : ∀ i ∈ s, 0 ≤ p i
  mass : ∑ i ∈ s, p i = 1
  meanR : avg s p r = 0
  meanZ : avg s p z = 0

variable {ι : Type}

def cov (l : PairLaw ι) := avg l.s l.p (fun i => l.r i * l.z i)
def rr (l : PairLaw ι) := avg l.s l.p (fun i => l.r i ^ 2)
def zz (l : PairLaw ι) := avg l.s l.p (fun i => l.z i ^ 2)
def rz2 (l : PairLaw ι) := avg l.s l.p (fun i => l.r i * l.z i ^ 2)
def r2z (l : PairLaw ι) := avg l.s l.p (fun i => l.r i ^ 2 * l.z i)
def quad (l : PairLaw ι) := avg l.s l.p (fun i => l.r i ^ 2 * l.z i ^ 2)
def crossed (l : PairLaw ι) := rr l * zz l + cov l ^ 2

def numerator (k c x y u n : ℝ) :=
  k*u - x*y - (k-1)*n*c

def nextError (k c x y d r z : ℝ) :=
  d + (k-1)*(r*z-c) - x*z - y*r

def numerator_update_stmt : Prop :=
  ∀ k c x y u n r z : ℝ, numerator k c (x+r) (y+z) (u+r*z) (n+1) =
    nextError k c x y (numerator k c x y u n) r z

theorem numerator_update : numerator_update_stmt := by
  intro k c x y u n r z
  unfold numerator nextError
  ring

def spread (l : PairLaw ι) (k x y : ℝ) :=
  (k-1)^2*(quad l - cov l^2) + x^2 * zz l + y^2 * rr l +
    2*x*y*cov l - 2*(k-1)*x*rz2 l - 2*(k-1)*y*r2z l

def innovation_square_stmt : Prop :=
  ∀ {α : Type} (l : PairLaw α) (k x y d : ℝ),
    avg l.s l.p (fun i => nextError k (cov l) x y d (l.r i) (l.z i) ^ 2) =
      d^2 + spread l k x y

theorem innovation_square : innovation_square_stmt := by
  intro α l k x y d
  let f := d - (k-1)*cov l
  have eq (i : α) : l.p i * nextError k (cov l) x y d (l.r i) (l.z i) ^ 2 =
      f^2*l.p i + (k-1)^2*(l.p i*(l.r i ^ 2*l.z i ^ 2)) +
      x^2*(l.p i*l.z i ^ 2) + y^2*(l.p i*l.r i ^ 2) +
      (2*f*(k-1)+2*x*y)*(l.p i*(l.r i*l.z i)) -
      2*(k-1)*x*(l.p i*(l.r i*l.z i ^ 2)) -
      2*(k-1)*y*(l.p i*(l.r i ^ 2*l.z i)) -
      2*f*x*(l.p i*l.z i) - 2*f*y*(l.p i*l.r i) := by
    dsimp [f,nextError]
    ring
  unfold avg
  simp_rw [eq]
  have hr := l.meanR
  have hz := l.meanZ
  unfold avg at hr hz
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, l.mass, hr, hz]
  dsimp [f,spread,quad,cov,rr,zz,rz2,r2z,avg]
  ring

def spread_step_stmt : Prop :=
  ∀ {α : Type} (l : PairLaw α) (k x y : ℝ),
    avg l.s l.p (fun i => spread l k (x+l.r i) (y+l.z i)) =
      spread l k x y + 2*crossed l

theorem spread_step : spread_step_stmt := by
  intro α l k x y
  have eq (i : α) : l.p i * spread l k (x+l.r i) (y+l.z i) =
      spread l k x y * l.p i + zz l*(l.p i * l.r i ^ 2) +
      rr l*(l.p i * l.z i ^ 2) + 2*cov l*(l.p i * (l.r i*l.z i)) +
      (2*x*zz l+2*y*cov l-2*(k-1)*rz2 l)*(l.p i*l.r i) +
      (2*y*rr l+2*x*cov l-2*(k-1)*r2z l)*(l.p i*l.z i) := by
    unfold spread
    ring
  unfold avg
  simp_rw [eq]
  have hr := l.meanR
  have hz := l.meanZ
  unfold avg at hr hz
  simp only [sum_add_distrib, ← mul_sum, l.mass, hr, hz]
  unfold crossed
  unfold cov zz rr avg
  ring

/-- Each draw contributes the paired values r,z. The state d tracks
    the centered numerator, with partial sums x,y. -/
def squareRisk (l : PairLaw ι) (k : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, d => d^2
  | n+1, x, y, d =>
    avg l.s l.p (fun i => squareRisk l k n (x+l.r i) (y+l.z i)
      (nextError k (cov l) x y d (l.r i) (l.z i)))

def accumulated_risk_stmt : Prop :=
  ∀ {α : Type} (l : PairLaw α) (k : ℝ) (n : ℕ) (x y d : ℝ),
    squareRisk l k n x y d = d^2 + n * spread l k x y +
      (n:ℝ)*(n-1)*crossed l

theorem accumulated_risk : accumulated_risk_stmt := by
  intro α l k n
  induction n with
  | zero =>
    intro x y d
    norm_num [squareRisk]
  | succ n ih =>
    intro x y d
    rw [squareRisk]
    simp_rw [ih]
    have a := innovation_square l k x y d
    have b := spread_step l k x y
    unfold avg at a b ⊢
    simp only [mul_add, sum_add_distrib, Nat.cast_succ]
    have dist : ∀ i, l.p i * ((n:ℝ)*spread l k (x+l.r i) (y+l.z i)) =
        n * (l.p i * spread l k (x+l.r i) (y+l.z i)) := by
      intro i
      ring
    simp_rw [dist]
    rw [a, ← mul_sum, b, ← sum_mul, l.mass]
    ring

def finite_group_variance_stmt : Prop :=
  ∀ {α : Type} (l : PairLaw α) (G : ℕ), 2 ≤ G →
    squareRisk l G G 0 0 0 / ((G:ℝ)*(G-1))^2 =
      (quad l-cov l^2)/G + (rr l * zz l + cov l^2)/((G:ℝ)*(G-1))

theorem finite_group_variance : finite_group_variance_stmt := by
  intro α l G hG
  have h : 2 ≤ (G:ℝ) := by exact_mod_cast hG
  have h₁ : 0 < (G:ℝ)-1 := by linarith
  have h₂ : 0 < (G:ℝ) := by linarith
  rw [accumulated_risk]
  unfold spread crossed
  field_simp
  ring

def squared_ratio_tilt_stmt : Prop :=
  ∀ (t : ℕ) (b : ℕ → Bool),
    (∏ i ∈ range t, (if b i then (1:ℝ)/3 else 2/3)) *
      (∏ i ∈ range t, (if b i then (2:ℝ) else 1/2))^2 =
    (3/2:ℝ)^t * (∏ i ∈ range t, if b i then (8:ℝ)/9 else 1/9)

theorem squared_ratio_tilt : squared_ratio_tilt_stmt := by
  intro t b
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [prod_range_succ, prod_range_succ, prod_range_succ, pow_succ _ t, mul_pow]
    rw [show ∀ a b c d : ℝ, a*b*(c*d) = (a*c)*(b*d) by intros; ring]
    rw [ih]
    cases b t <;> norm_num <;> ring

def offpolicy_barrier_stmt : Prop :=
  ∀ g a p L U R : ℝ, 0 ≤ p → p ≤ 1/2 →
    (1-p)*a^2 ≤ L → (1-p)*(a-g)^2 ≤ U → L ≤ R → U ≤ R → g^2/8 ≤ R

theorem offpolicy_barrier : offpolicy_barrier_stmt := by
  intro g a p L U R _ hp hl hu hl' hu'
  linarith only [hl,hu,hl',hu',sq_nonneg (2*a-g),
    mul_nonneg (show 0 ≤ 1/2-p by linarith) (sq_nonneg a),
    mul_nonneg (show 0 ≤ 1/2-p by linarith) (sq_nonneg (a-g))]

def wrong_direction_stmt : Prop :=
  ∀ (x : ℝ), x = 1/3 →
   HasDerivAt (fun u => Real.exp ((2*u-1)*Real.log 2)*(u-2/3))
     (Real.exp ((2*x-1)*Real.log 2)*(1-2*Real.log 2/3)) x ∧
   0 < Real.exp ((2*x-1)*Real.log 2)*(1-2*Real.log 2/3)

theorem wrong_direction : wrong_direction_stmt := by
  intro x hx
  constructor
  · have h := (((((hasDerivAt_id' x).const_mul 2).sub_const 1).mul_const (Real.log 2)).exp).mul
      ((hasDerivAt_id' x).sub_const (2/3))
    convert h using 1
    rw [hx]
    ring
  · apply mul_pos (Real.exp_pos _)
    linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

/-! ## Finite-group whitening -/

def standard (v e x : ℝ) := x/(Real.sqrt (x^2+v)+e)

def spread_comparison_stmt : Prop :=
  ∀ (x y v : ℝ), 0 ≤ v → x ≤ y →
    x*Real.sqrt (y^2+v) ≤ y*Real.sqrt (x^2+v)

theorem spread_comparison : spread_comparison_stmt := by
  intro x y v hv h
  have ht : (x*Real.sqrt (y^2+v))^2 - (y*Real.sqrt (x^2+v))^2 =
      (x^2-y^2)*v := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rcases le_total 0 x with hx | hx
  · have hy : 0 ≤ y := hx.trans h
    have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ hx h 2)) hv
    have hh : 0 ≤ y*Real.sqrt (x^2+v) := by positivity
    nlinarith
  · rcases le_total 0 y with hy | hy
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (Real.sqrt_nonneg _)).trans (by positivity)
    · have he : 0 ≤ (x^2-y^2)*v := mul_nonneg (by nlinarith) hv
      have hh := mul_nonpos_of_nonpos_of_nonneg hx (Real.sqrt_nonneg (y^2+v))
      nlinarith

def standard_order_stmt : Prop :=
  ∀ (x y v e : ℝ), 0 ≤ v → 0 ≤ e → x ≤ y →
    standard v e x ≤ standard v e y

theorem standard_order : standard_order_stmt := by
  intro x y v e hv he h
  unfold standard
  have den : ∀ z : ℝ, 0 ≤ Real.sqrt (z^2+v)+e := by
    intro z
    positivity
  have zero : ∀ z : ℝ, Real.sqrt (z^2+v)+e = 0 → z = 0 := by
    intro z hz
    have hi := Real.sqrt_nonneg (z^2+v)
    have hp := Real.sq_sqrt (show 0 ≤ z^2+v by positivity)
    rw [show Real.sqrt (z^2+v)=0 by linarith] at hp
    nlinarith
  rcases (den x).eq_or_lt with hx|hx
  · have hx' := zero x hx.symm
    have hy : 0 ≤ y := by linarith
    rw [hx', zero_div]
    exact div_nonneg hy (den _)
  rcases (den y).eq_or_lt with hy|hy
  · have hy' := zero y hy.symm
    have hx' : x ≤ 0 := by linarith
    rw [hy', zero_div]
    exact div_nonpos_of_nonpos_of_nonneg hx' (den _)
  rw [div_le_div_iff₀ hx hy]
  nlinarith [spread_comparison x y v hv h]

def standard_gap_stmt : Prop :=
  ∀ (x y v e : ℝ), 0 ≤ v → 0 < e → x < y →
    standard v e x < standard v e y

theorem standard_gap : standard_gap_stmt := by
  intro x y v e hv he h
  unfold standard
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [spread_comparison x y v hv h.le, mul_lt_mul_of_pos_right h he]

def support_order_stmt : Prop :=
  ∀ {α : Type} (s : Finset α) (q m v : α → ℝ) (x y e : ℝ),
    (∀ i ∈ s, 0 ≤ q i ∧ 0 ≤ v i) → x < y → 0 ≤ e →
    (∃ i ∈ s, 0 < q i ∧ m i = x ∧ v i = 0) →
    avg s q (fun i => standard (v i) e (x-m i)) <
      avg s q (fun i => standard (v i) e (y-m i))

theorem support_order : support_order_stmt := by
  intro α s q m v x y e h hxy he ha
  apply sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_left
      (standard_order _ _ _ _ (h i hi).2 he (by linarith)) (h i hi).1
  obtain ⟨i,hi,hq,hm,hv⟩ := ha
  refine ⟨i,hi,mul_lt_mul_of_pos_left ?_ hq⟩
  dsimp only [standard]
  rw [hm,hv,sub_self,zero_div,add_zero]
  have hp : 0 < y-x := sub_pos.mpr hxy
  positivity

def supported_motion_stmt : Prop :=
  ∀ {α : Type} (s : Finset α) (p v : α → ℝ) (c : ℝ), s.Nonempty →
    (∀ i ∈ s, 0 < p i) → (∑ i ∈ s, v i) = 0 →
    (∀ i ∈ s, p i * (v i - c) = 0) →
    ∀ i ∈ s, v i = 0

theorem supported_motion : supported_motion_stmt := by
  intro α s p v c hs hp hz he
  have h : ∀ i ∈ s, v i = c := by
    intro i hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp (he i hi)).resolve_left (hp i hi).ne')
  have hc : (s.card:ℝ)*c = 0 := by
    rw [← nsmul_eq_mul, ← sum_const, ← hz]
    exact sum_congr rfl (fun i hi => (h i hi).symm)
  have h0 := (mul_eq_zero.mp hc).resolve_left
    (show (s.card:ℝ) ≠ 0 by exact_mod_cast (card_pos.mpr hs).ne')
  intro i hi
  exact (h i hi).trans h0

def common_utility_stmt : Prop :=
  ∀ {α : Type} (s : Finset α) (p h l : α → ℝ) (c : ℝ),
    s.Nonempty → (∀ i ∈ s, 0 < p i ∧ 0 < l i) → avg s p h = 0 →
    (∀ i ∈ s, h i/l i = c) → ∀ i ∈ s, h i = 0

theorem common_utility : common_utility_stmt := by
  intro α s p h l c hs hp hh he
  have hl : 0 < avg s p l :=
    sum_pos (fun i hi => mul_pos (hp i hi).1 (hp i hi).2) hs
  have hu : avg s p l * c = 0 := by
    rw [← hh]
    unfold avg
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [(div_eq_iff (hp i hi).2.ne').mp (he i hi)]
    ring
  have hc := (mul_eq_zero.mp hu).resolve_left hl.ne'
  intro i hi
  rw [(div_eq_iff (hp i hi).2.ne').mp (he i hi),hc, zero_mul]

/-! ## Tree selection and unequal response lengths -/

def row_split_stmt : Prop :=
  ∀ {α : Type} (s : Finset α) (p q : α → ℝ) (A B : ℝ),
    A = avg s p q → B = ∑ i ∈ s, p i →
    ∀ C : ℝ, (∑ i ∈ s, p i*(q i-(A+C))) = A*(1-B)-B*C

theorem row_split : row_split_stmt := by
  intro α s p q A B hA hB C
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← hB]
  unfold avg at hA
  rw [← hA]
  ring

def highest_drift_stmt : Prop :=
  ∀ A B C q : ℝ, 0 < B → B < 1 → q*B ≤ A → C < q*(1-B) →
    0 < A*(1-B)-B*C

theorem highest_drift : highest_drift_stmt := by
  intro A B C q hb hb' ha hc
  linarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 1-B),
    mul_lt_mul_of_pos_left hc hb]

def path_progress_stmt : Prop :=
  ∀ (d : ℕ) (x p : Seq) (a c : ℝ),
    x d = c → 0 < c → x 0 ≤ c/2 → 0 < a →
    (∀ i < d, a ≤ p i) →
    ∃ i < d, a*c ≤ 2*d*(p i*(x (i+1)-x i))

theorem path_progress : path_progress_stmt := by
  intro d x p a c he hc h0 ha hp
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h] at he; linarith)
  have h : ∃ i < d, c ≤ 2*d*(x (i+1)-x i) := by
    by_contra! hs
    have ht := sum_lt_sum_of_nonempty (show (range d).Nonempty from ⟨0,mem_range.mpr hd⟩)
      (fun i hi => hs i (mem_range.mp hi))
    rw [← mul_sum, sum_range_sub x, he, sum_const, card_range, nsmul_eq_mul] at ht
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    nlinarith
  obtain ⟨i,hi,hc'⟩ := h
  refine ⟨i,hi,?_⟩
  have pi := hp i hi
  linarith [mul_le_mul_of_nonneg_left hc' (ha.le.trans pi),
    mul_le_mul_of_nonneg_right pi hc.le]

/-- After conditioning a long-time occupation measure on row support,
    supported actions have equal average velocities. -/
def row_balance_stmt : Prop :=
  ∀ {α : Type} (s : Finset α) (v : α → ℝ) (m : ℝ),
    (∑ i ∈ s, v i) = 0 →
    (∃ i ∈ s, v i = m) →
    (∀ i ∈ s, v i = m ∨ v i ≤ 0) → 0 ≤ m

theorem row_balance : row_balance_stmt := by
  intro α s v m h hz ht
  obtain ⟨a,ha,hm⟩ := hz
  by_contra! hn
  have hs : (∑ i ∈ s, v i) < ∑ _i ∈ s, (0:ℝ) := by
    apply sum_lt_sum
    · intro i hi
      rcases ht i hi with h|h <;> linarith
    · exact ⟨a,ha,by linarith⟩
  rw [h,sum_const_zero] at hs
  exact lt_irrefl _ hs

def missing_edge_stmt : Prop :=
  ∀ {α : Type} (s : Finset α) (m v : α → ℝ) (mass w : ℝ),
    (∀ i ∈ s, 0 ≤ m i ∧ (v i = m i ∨ v i ≤ 0)) →
    (∃ i ∈ s, v i ≤ -mass) → w = ∑ i ∈ s, (v i-m i) → w ≤ -mass

theorem missing_edge : missing_edge_stmt := by
  intro α s m v mass w h hz he
  classical
  obtain ⟨a,ha,hv⟩ := hz
  have hi : ∀ i ∈ s, v i-m i ≤ 0 := by
    intro i hi
    obtain ⟨h1,h2|h2⟩ := h i hi <;> linarith
  have hb := sum_nonpos (s := s.erase a)
    (fun i hii => hi i (mem_of_mem_erase hii))
  rw [he, ← add_sum_erase _ _ ha]
  linarith [(h a ha).1]

def failure_clock_stmt : Prop :=
  ∀ (T B a : Seq) (K c C : ℝ) (n : ℕ), 0 < K → 0 < c → 0 ≤ C →
    (∀ j < n, 0 < B j ∧ 0 ≤ a j ∧ T (j+1)-T j = K*B j*a j) →
    (∀ j < n, B n/B j ≤ C*Real.exp (c*(T j-T n))) →
    c*K*B n*(∑ j ∈ range n, a j) ≤ C

theorem failure_clock : failure_clock_stmt := by
  intro T B a K c C n hK hc hC ht hr
  let F := fun i => Real.exp (c*(T i-T n))
  have h : ∀ j ∈ range n, c*K*B n*a j ≤ C*(F (j+1)-F j) := by
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨hp,ha,he⟩ := ht j hj'
    have hl := (div_le_iff₀ hp).mp (hr j hj')
    have hu := mul_le_mul_of_nonneg_right hl (show 0 ≤ c*K*a j by positivity)
    have hw := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*(T (j+1)-T j)))
      (show 0 ≤ C*Real.exp (c*(T j-T n)) by positivity)
    rw [mul_assoc C _ (Real.exp _), ← Real.exp_add,
      show c*(T j-T n)+c*(T (j+1)-T j) = c*(T (j+1)-T n) by ring, he] at hw
    unfold F
    linarith only [hw,hu]
  have hs := sum_le_sum h
  rw [← mul_sum, ← mul_sum, sum_range_sub] at hs
  have hz : F n = 1 := by simp [F]
  rw [hz] at hs
  linarith [mul_nonneg hC (show 0 ≤ F 0 by unfold F; positivity)]

def failure_lower_stmt : Prop :=
  ∀ B a : Seq, ∀ C : ℝ, ∀ n : ℕ, 0 < B n →
    (∀ i < n, 1/B (i+1)-1/B i ≤ C*a i) →
    1 ≤ B n*(1/B 0 + C*(∑ i ∈ range n, a i))

theorem failure_lower : failure_lower_stmt := by
  intro B a C n hp h
  have hs := sum_le_sum (s := range n) (fun i hi => h i (mem_range.mp hi))
  rw [sum_range_sub (fun i => 1 / B i), ← mul_sum] at hs
  have ht : 1/B n ≤ 1/B 0 + C*(∑ i ∈ range n, a i) := by linarith
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp ht

/-! ## A shared logit, two prompts and signed clipping -/

def mass (p w : ℝ) := 1 + p*(w-1)
def scale (p w : ℝ) := w/(mass p w)^2

/-- Fractions of the second step kept by signed token clipping.
    At equality these definitions keep the full slope. -/
def winPart (p w : ℝ) :=
  (if w/mass p w ≤ 6/5 then 1-p else 0) +
  (if 4/5 ≤ 1/mass p w then p else 0)

def losePart (p w : ℝ) :=
  (if 4/5 ≤ w/mass p w then 1-p else 0) +
  (if 1/mass p w ≤ 6/5 then p else 0)

def gain : ℝ := Real.exp (3/10)
def drop : ℝ := Real.exp (-(3/20))

def mix (a b : ℝ) := (2*(3/10)*(1+a) - 3*(3/20)*(1+b))/5

def clipped (p : ℝ) :=
  mix (scale p gain * winPart p gain) (scale p drop * losePart p drop)

def raw (p : ℝ) := mix (scale p gain) (scale p drop)

def ratio_update_stmt : Prop :=
  ∀ (p w : ℝ), 0 < p → p < 1 → 0 < w →
    let t := p*w/mass p w
    t/p = w/mass p w ∧ (1-t)/(1-p) = 1/mass p w ∧
    t/p*(1-t) = (1-p)*scale p w ∧
    (1-t)/(1-p)*t = p*scale p w

theorem ratio_update : ratio_update_stmt := by
  intro p w hp hp' hw t
  have hc : 0 < mass p w := by unfold mass; nlinarith
  have h : 0 < 1-p := by linarith
  dsimp only [t,scale]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> unfold mass <;> ring

def exponential_bracket_stmt : Prop :=
  13/10 < gain ∧ gain < 10/7 ∧ 17/20 < drop ∧ drop < 1

theorem exponential_bracket : exponential_bracket_stmt := by
  have hga := Real.add_one_lt_exp (show (3:ℝ)/10 ≠ 0 by norm_num)
  have hgb := Real.exp_bound_div_one_sub_of_interval'
    (show (0:ℝ) < 3/10 by norm_num) (show (3:ℝ)/10 < 1 by norm_num)
  have hla := Real.add_one_lt_exp (show -(3/20:ℝ) ≠ 0 by norm_num)
  have hlb := Real.exp_lt_exp.mpr (show -(3/20:ℝ) < 0 by norm_num)
  rw [Real.exp_zero] at hlb
  unfold exponential_bracket_stmt gain drop
  norm_num at hgb
  refine ⟨by linarith,hgb,by linarith,hlb⟩

def gain_part_stmt : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    7/10 ≤ scale p gain ∧ scale p gain ≤ 10/7 ∧
    0 ≤ winPart p gain ∧ winPart p gain ≤ 1

theorem gain_part : gain_part_stmt := by
  intro p hp hu
  obtain ⟨ha,hb,_⟩ := exponential_bracket
  have hl : 1 ≤ mass p gain := by unfold mass; nlinarith
  have hh : mass p gain ≤ gain := by unfold mass; nlinarith
  have hpos : 0 < mass p gain := by linarith
  unfold scale winPart
  refine ⟨?_,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hpos.le hh 2]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · split <;> split <;> linarith
  · split <;> split <;> linarith

def gain_clipped_stmt : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (p ≤ 1/50 ∨ 49/50 ≤ p) →
    winPart p gain ≤ 1/50

theorem gain_clipped : gain_clipped_stmt := by
  intro p hp hu hc
  obtain ⟨ha,hb,_⟩ := exponential_bracket
  have hl : 1 ≤ mass p gain := by unfold mass; nlinarith
  have hpos : 0 < mass p gain := by linarith
  unfold winPart
  rcases hc with h|h
  · have hs : 6/5 < gain/mass p gain := by
      rw [lt_div_iff₀ hpos]
      unfold mass
      nlinarith
    rw [if_neg (not_le.mpr hs)]
    split <;> linarith
  · have hs : 1/mass p gain < 4/5 := by
      rw [div_lt_iff₀ hpos]
      unfold mass
      nlinarith
    rw [if_neg (not_le.mpr hs)]
    split <;> linarith

def drop_unclipped_stmt : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    17/20 ≤ scale p drop ∧ scale p drop ≤ 20/17 ∧ losePart p drop = 1

theorem drop_unclipped : drop_unclipped_stmt := by
  intro p hp hu
  obtain ⟨_,_,ha,hb⟩ := exponential_bracket
  have hl : drop ≤ mass p drop := by unfold mass; nlinarith
  have hh : mass p drop ≤ 1 := by unfold mass; nlinarith
  have hpos : 0 < mass p drop := by linarith
  have hf : 4/5 ≤ drop/mass p drop := (le_div_iff₀ hpos).mpr (by linarith)
  have hg : 1/mass p drop ≤ 6/5 := (div_le_iff₀ hpos).mpr (by linarith)
  unfold scale losePart
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hpos.le hh 2]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ drop) hl 2]
  · rw [if_pos hf, if_pos hg]
    ring

def two_pass_reversal_stmt : Prop :=
  (2/5:ℝ) - 3/5*(1/2) = 1/10 ∧ mix 0 0 = 3/100 ∧
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    1/125 < raw p ∧
    ((p ≤ 1/50 ∨ 49/50 ≤ p) → clipped p < -(1/25))

theorem two_pass_reversal : two_pass_reversal_stmt := by
  refine ⟨by norm_num, by norm_num [mix], ?_⟩
  intro p hp hu
  obtain ⟨hl,hh,_,_⟩ := gain_part p hp hu
  obtain ⟨hd,hb,he⟩ := drop_unclipped p hp hu
  constructor
  · unfold raw mix
    linarith
  · intro hc
    have h := gain_clipped p hp hu hc
    have hk := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ scale p gain)
    unfold clipped mix
    rw [he]
    linarith

/-- Conditional mixed-group displacements. -/
def up (p : ℝ) := 3/10*(1+scale p gain * winPart p gain)

def down (p : ℝ) := -(3/20)*(1+scale p drop*losePart p drop)

def jump_interval_stmt : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    3/10 ≤ up p ∧ up p ≤ 3/4 ∧ -(1/3) ≤ down p ∧ down p ≤ -(27/100) ∧
    2/5*up p + 3/5*down p = clipped p

theorem jump_interval : jump_interval_stmt := by
  intro p hp hu
  obtain ⟨hl,hh,ha,hb⟩ := gain_part p hp hu
  obtain ⟨hd,he,hw⟩ := drop_unclipped p hp hu
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ scale p gain by linarith)
  have hi := mul_nonneg (show 0 ≤ scale p gain by linarith) ha
  unfold up down clipped mix
  rw [hw]
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  ring

def small_exp_stmt : Prop :=
  ∀ d : ℝ, -1 ≤ d → d ≤ 1 →
    Real.exp (d/100) ≤ 1 + d/100 + 1/10000

theorem small_exp : small_exp_stmt := by
  intro d hl hu
  have hh : |d/100| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := Real.exp_bound hh (show 0 < (2:ℕ) by decide)
  rw [sq_abs] at h
  norm_num [sum_range_succ] at h
  have h₁ := (abs_le.mp h).2
  nlinarith [show d^2 ≤ 1 by nlinarith]

def discount_drift_stmt : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → (p ≤ 1/50 ∨ 49/50 ≤ p) →
    2/5*Real.exp (up p/100) + 3/5*Real.exp (down p/100) < 9999/10000

theorem discount_drift : discount_drift_stmt := by
  intro p hp hu he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := jump_interval p hp hu
  have hx := (two_pass_reversal.2.2 p hp hu).2 he
  linarith [small_exp (up p) (by linarith) (by linarith),
    small_exp (down p) (by linarith) (by linarith)]

def chance (x : ℝ) := 1/(1+Real.exp (-x))

def chance_range_stmt : Prop :=
  ∀ x : ℝ, 0 < chance x ∧ chance x < 1 ∧
    (x ≤ -Real.log 49 → chance x ≤ 1/50) ∧
    (Real.log 49 ≤ x → 49/50 ≤ chance x)

theorem chance_range : chance_range_stmt := by
  intro x
  have h : 0 < 1 + Real.exp (-x) := by positivity
  unfold chance
  refine ⟨by positivity,(div_lt_one h).mpr (by linarith [Real.exp_pos (-x)]),?_,?_⟩
  · intro hl
    have hw := Real.exp_le_exp.mpr (show Real.log 49 ≤ -x by linarith)
    rw [Real.exp_log (by norm_num : (0:ℝ)<49)] at hw
    exact (div_le_iff₀ h).mpr (by linarith)
  · intro hu
    have hw := Real.exp_le_exp.mpr (show -x ≤ -Real.log 49 by linarith)
    rw [Real.exp_neg (Real.log 49), Real.exp_log (by norm_num : (0:ℝ)<49)] at hw
    exact (le_div_iff₀ h).mpr (by linarith)

/-- Probability of crossing the left threshold in at most n mixed groups. -/
def crossing : ℕ → ℝ → ℝ
  | 0, x => if -Real.log 49 ≤ x then 1 else 0
  | n+1, x => if -Real.log 49 ≤ x then 1 else
      2/5*crossing n (x + up (chance x)) +
      3/5*crossing n (x + down (chance x))

def crossing_bound_stmt : Prop :=
  ∀ (n : ℕ) (x : ℝ), crossing n x ≤ Real.exp ((x + Real.log 49)/100)

theorem crossing_bound : crossing_bound_stmt := by
  intro n
  have ha : ∀ x : ℝ, -Real.log 49 ≤ x → 1 ≤ Real.exp ((x+Real.log 49)/100) := by
    intro x h
    exact Real.one_le_exp_iff.mpr (by linarith)
  induction n with
  | zero =>
    intro x
    rw [crossing]
    split
    · exact ha x (by assumption)
    · exact (Real.exp_pos _).le
  | succ n ih =>
    intro x
    rw [crossing]
    split
    · exact ha x (by assumption)
    rename_i h
    obtain ⟨hp,hu,hl,_⟩ := chance_range x
    have ht := discount_drift (chance x) hp.le hu.le (Or.inl (hl (not_le.mp h).le))
    have he (z : ℝ) : Real.exp ((x+z+Real.log 49)/100) =
        Real.exp ((x+Real.log 49)/100)*Real.exp (z/100) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hw := ih (x + up (chance x))
    have hd := ih (x + down (chance x))
    rw [he] at hw hd
    have hj := mul_lt_mul_of_pos_left ht (Real.exp_pos ((x+Real.log 49)/100))
    linarith only [hw,hd,hj,Real.exp_pos ((x+Real.log 49)/100)]

def losses : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => losses n x + down (chance (losses n x))

def losses_bound_stmt : Prop :=
  ∀ (n : ℕ) (x : ℝ), losses n x ≤ x-(27/100)*n

theorem losses_bound : losses_bound_stmt := by
  intro n x
  induction n with
  | zero => simp [losses]
  | succ n ih =>
    obtain ⟨hp,hu,_⟩ := chance_range (losses n x)
    have hd := (jump_interval _ hp.le hu.le).2.2.2.1
    rw [losses,Nat.cast_succ]
    linarith

def escape_window_stmt : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ≤ Real.log 49 →
    crossing n (losses 40 x) ≤ Real.exp (-(1/100))

theorem escape_window : escape_window_stmt := by
  intro n x hx
  have hl : Real.log 49 < 4 := by
    have he := Real.exp_bound (show |(1:ℝ)| ≤ 1 by norm_num) (show 0 < (6:ℕ) by decide)
    norm_num [sum_range_succ, Nat.factorial] at he
    have hu : (8:ℝ)/3 < Real.exp 1 := by linarith [(abs_le.mp he).1]
    have hw := pow_le_pow_left₀ (by norm_num : 0 ≤ (8:ℝ)/3) hu.le 4
    rw [← Real.exp_nat_mul] at hw
    norm_num at hw
    exact (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<49)).mpr (by linarith)
  refine (crossing_bound _ _).trans (Real.exp_le_exp.mpr ?_)
  have hu := losses_bound 40 x
  norm_num at hu
  linarith

/-! ## Centering, scaling, and the time at which the step is chosen -/

def frequency_gain (d e z : ℝ) := d*z^2/(d*z+e)

def response_spread_stmt : Prop :=
  ∀ p d : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ d →
    Real.sqrt (p*(d-p*d)^2 + (1-p)*(0-p*d)^2) = d*Real.sqrt (p*(1-p))

theorem response_spread : response_spread_stmt := by
  intro p d hp hu hd
  have he : p*(d-p*d)^2 + (1-p)*(0-p*d)^2 = d^2*(p*(1-p)) := by ring
  rw [he,Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd]

def conditional_whitening_stmt : Prop :=
  ∀ f p d z e : ℝ, z^2 = f*(1-f) →
    f*((d-f*d)/(d*z+e))*(1-p) + (1-f)*((0-f*d)/(d*z+e))*(-p) =
      frequency_gain d e z

theorem conditional_whitening : conditional_whitening_stmt := by
  intro f p d z e hz
  unfold frequency_gain
  rw [hz]
  simp only [div_eq_mul_inv]
  ring

def exact_frequency_stmt : Prop :=
  ∀ (d z : ℝ), 0 < d → frequency_gain d 0 z = z

theorem exact_frequency : exact_frequency_stmt := by
  intro d z hd
  unfold frequency_gain
  by_cases h : z = 0
  · simp [h]
  · rw [add_zero]
    field_simp

def whitening_compression_stmt : Prop :=
  ∀ (a b z e : ℝ), 0 < b → b < a → 0 < z → 0 ≤ e →
    b*frequency_gain a e z < a*frequency_gain b e z

theorem whitening_compression : whitening_compression_stmt := by
  intro a b z e hb h hz he
  have ha : 0 < a := by linarith
  unfold frequency_gain
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h (show 0 < a*b*z^3 by positivity)]

def shared_flat_stmt : Prop :=
  ∀ (a b z : ℝ), 0 < b → b < a →
    0 < (a-b)/2 ∧ (frequency_gain a 0 z - frequency_gain b 0 z)/2 = 0

theorem shared_flat : shared_flat_stmt := by
  intro a b z hb h
  rw [exact_frequency a z (hb.trans h), exact_frequency b z hb]
  constructor <;> linarith

def shared_wrong_stmt : Prop :=
  ∀ z : ℝ, 0 < z →
    0 < (2/5:ℝ) * 1 - 3/5 * (1/2) ∧
    2/5 * frequency_gain 1 0 z - 3/5 * frequency_gain (1/2) 0 z < 0

theorem shared_wrong : shared_wrong_stmt := by
  intro z hz
  rw [exact_frequency _ z (by norm_num : (0:ℝ)<1),
    exact_frequency _ z (by norm_num : (0:ℝ)<1/2)]
  constructor <;> linarith

def sample_step_stmt : Prop :=
  ∀ (p : Seq), (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
  ∀ (seen : ℕ → Bool) (n : ℕ),
    let h := fun i : ℕ => (1:ℝ)/(i+1:ℝ)
    let step := fun i => if seen i then h i else h i ^ 2
    let prob := fun i => (p i)^2+(1-p i)^2
    let noise := fun i => ((if seen i then 1 else 0)-prob i)*h i
    (harmonic n)/2 + (∑ i ∈ range n, noise i) ≤ ∑ i ∈ range n, step i ∧
    (∑ i ∈ range n, if seen i then 0 else step i) ≤ ∑ i ∈ range n, (h i)^2 ∧
    (∑ i ∈ range n, (step i)^2) ≤ ∑ i ∈ range n, (h i)^2

theorem sample_step : sample_step_stmt := by
  intro p _ seen n h step prob noise
  have hh (i : ℕ) : 0 ≤ h i ∧ h i ≤ 1 := by
    dsimp [h]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩
  refine ⟨?_,?_,?_⟩
  · unfold harmonic
    rw [sum_div, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hv : 1/2 ≤ prob i := by
      unfold prob
      nlinarith [sq_nonneg (p i-1/2)]
    change h i/2 + noise i ≤ step i
    unfold noise step
    split <;> nlinarith [mul_le_mul_of_nonneg_right hv (hh i).1]
  · apply sum_le_sum
    intro i _
    unfold step
    split
    · exact sq_nonneg _
    · exact le_rfl
  · apply sum_le_sum
    intro i _
    unfold step
    split
    · exact le_rfl
    · exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [(hh i).1,(hh i).2]) 2

end

end Relative

-- Public statement comparisons and dependency reports.
example : Relative.pair_mean_stmt := Relative.pair_mean
#print axioms Relative.pair_mean
example : Relative.paired_correction_stmt := Relative.paired_correction
#print axioms Relative.paired_correction
example : Relative.likelihood_mgf_stmt := Relative.likelihood_mgf
#print axioms Relative.likelihood_mgf
example : Relative.zero_bias_stmt := Relative.zero_bias
#print axioms Relative.zero_bias
example : Relative.sharp_bias_stmt := Relative.sharp_bias
#print axioms Relative.sharp_bias
example : Relative.harmonic_bounds_stmt := Relative.harmonic_bounds
#print axioms Relative.harmonic_bounds
example : Relative.refresh_budget_stmt := Relative.refresh_budget
#print axioms Relative.refresh_budget
example : Relative.potential_coefficient_stmt := Relative.potential_coefficient
#print axioms Relative.potential_coefficient
example : Relative.tracking_step_stmt := Relative.tracking_step
#print axioms Relative.tracking_step
example : Relative.total_tracking_stmt := Relative.total_tracking
#print axioms Relative.total_tracking
example : Relative.stationarity_budget_stmt := Relative.stationarity_budget
#print axioms Relative.stationarity_budget
example : Relative.schedule_stmt := Relative.schedule
#print axioms Relative.schedule
example : Relative.tracked_rate_stmt := Relative.tracked_rate
#print axioms Relative.tracked_rate
example : Relative.waiting_budget_stmt := Relative.waiting_budget
#print axioms Relative.waiting_budget
example : Relative.entropy_penalty_stmt := Relative.entropy_penalty
#print axioms Relative.entropy_penalty
example : Relative.rare_event_stmt := Relative.rare_event
#print axioms Relative.rare_event
example : Relative.information_obstruction_stmt := Relative.information_obstruction
#print axioms Relative.information_obstruction
example : Relative.snapshot_prefix_stmt := Relative.snapshot_prefix
#print axioms Relative.snapshot_prefix
example : Relative.bernoulli_information_stmt := Relative.bernoulli_information
#print axioms Relative.bernoulli_information
example : Relative.adjacent_cost_stmt := Relative.adjacent_cost
#print axioms Relative.adjacent_cost
example : Relative.jitter_cost_stmt := Relative.jitter_cost
#print axioms Relative.jitter_cost
example : Relative.transfer_loss_stmt := Relative.transfer_loss
#print axioms Relative.transfer_loss
example : Relative.odd_gap_stmt := Relative.odd_gap
#print axioms Relative.odd_gap
example : Relative.transverse_bound_stmt := Relative.transverse_bound
#print axioms Relative.transverse_bound
example : Relative.falling_gate_stmt := Relative.falling_gate
#print axioms Relative.falling_gate
example : Relative.next_charge_stmt := Relative.next_charge
#print axioms Relative.next_charge
example : Relative.first_hit_stmt := Relative.first_hit
#print axioms Relative.first_hit
example : Relative.cell_count_stmt := Relative.cell_count
#print axioms Relative.cell_count
example : Relative.small_box_stmt := Relative.small_box
#print axioms Relative.small_box
example : Relative.numerator_update_stmt := Relative.numerator_update
#print axioms Relative.numerator_update
example : Relative.innovation_square_stmt := Relative.innovation_square
#print axioms Relative.innovation_square
example : Relative.spread_step_stmt := Relative.spread_step
#print axioms Relative.spread_step
example : Relative.accumulated_risk_stmt := Relative.accumulated_risk
#print axioms Relative.accumulated_risk
example : Relative.finite_group_variance_stmt := Relative.finite_group_variance
#print axioms Relative.finite_group_variance
example : Relative.squared_ratio_tilt_stmt := Relative.squared_ratio_tilt
#print axioms Relative.squared_ratio_tilt
example : Relative.offpolicy_barrier_stmt := Relative.offpolicy_barrier
#print axioms Relative.offpolicy_barrier
example : Relative.wrong_direction_stmt := Relative.wrong_direction
#print axioms Relative.wrong_direction
example : Relative.spread_comparison_stmt := Relative.spread_comparison
#print axioms Relative.spread_comparison
example : Relative.standard_order_stmt := Relative.standard_order
#print axioms Relative.standard_order
example : Relative.standard_gap_stmt := Relative.standard_gap
#print axioms Relative.standard_gap
example : Relative.support_order_stmt := Relative.support_order
#print axioms Relative.support_order
example : Relative.supported_motion_stmt := Relative.supported_motion
#print axioms Relative.supported_motion
example : Relative.common_utility_stmt := Relative.common_utility
#print axioms Relative.common_utility
example : Relative.row_split_stmt := Relative.row_split
#print axioms Relative.row_split
example : Relative.highest_drift_stmt := Relative.highest_drift
#print axioms Relative.highest_drift
example : Relative.path_progress_stmt := Relative.path_progress
#print axioms Relative.path_progress
example : Relative.row_balance_stmt := Relative.row_balance
#print axioms Relative.row_balance
example : Relative.missing_edge_stmt := Relative.missing_edge
#print axioms Relative.missing_edge
example : Relative.failure_clock_stmt := Relative.failure_clock
#print axioms Relative.failure_clock
example : Relative.failure_lower_stmt := Relative.failure_lower
#print axioms Relative.failure_lower
example : Relative.ratio_update_stmt := Relative.ratio_update
#print axioms Relative.ratio_update
example : Relative.exponential_bracket_stmt := Relative.exponential_bracket
#print axioms Relative.exponential_bracket
example : Relative.gain_part_stmt := Relative.gain_part
#print axioms Relative.gain_part
example : Relative.gain_clipped_stmt := Relative.gain_clipped
#print axioms Relative.gain_clipped
example : Relative.drop_unclipped_stmt := Relative.drop_unclipped
#print axioms Relative.drop_unclipped
example : Relative.two_pass_reversal_stmt := Relative.two_pass_reversal
#print axioms Relative.two_pass_reversal
example : Relative.jump_interval_stmt := Relative.jump_interval
#print axioms Relative.jump_interval
example : Relative.small_exp_stmt := Relative.small_exp
#print axioms Relative.small_exp
example : Relative.discount_drift_stmt := Relative.discount_drift
#print axioms Relative.discount_drift
example : Relative.chance_range_stmt := Relative.chance_range
#print axioms Relative.chance_range
example : Relative.crossing_bound_stmt := Relative.crossing_bound
#print axioms Relative.crossing_bound
example : Relative.losses_bound_stmt := Relative.losses_bound
#print axioms Relative.losses_bound
example : Relative.escape_window_stmt := Relative.escape_window
#print axioms Relative.escape_window
example : Relative.response_spread_stmt := Relative.response_spread
#print axioms Relative.response_spread
example : Relative.conditional_whitening_stmt := Relative.conditional_whitening
#print axioms Relative.conditional_whitening
example : Relative.exact_frequency_stmt := Relative.exact_frequency
#print axioms Relative.exact_frequency
example : Relative.whitening_compression_stmt := Relative.whitening_compression
#print axioms Relative.whitening_compression
example : Relative.shared_flat_stmt := Relative.shared_flat
#print axioms Relative.shared_flat
example : Relative.shared_wrong_stmt := Relative.shared_wrong
#print axioms Relative.shared_wrong
example : Relative.sample_step_stmt := Relative.sample_step
#print axioms Relative.sample_step

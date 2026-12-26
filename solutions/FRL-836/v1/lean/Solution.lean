import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# Gaussian exploration under a confidence target or a sample budget

Finite algebra and deterministic certificates. Counts are relaxed to
reals where the design or the exponent game permits it. Probability
arguments and limiting passages are specified separately in the text.
-/

open Finset Filter Topology

namespace PureExploration

noncomputable section

/-! Pair deviations and characteristic time. -/

def pool (u v a b : ℝ) : ℝ := (u*a+v*b)/(u+v)

def contrast (u v a b : ℝ) : ℝ := u*v/(u+v)*(a-b)^2

def pair_projection_stmt : Prop := ∀ u v a b q : ℝ, 0 < u+v →
  u*(a-q)^2+v*(b-q)^2 = contrast u v a b + (u+v)*(pool u v a b-q)^2
theorem pair_projection : pair_projection_stmt := by
  intro u v a b q h
  unfold pool contrast
  field_simp
  ring

def order_projection_stmt : Prop := ∀ u v a b p q : ℝ, 0 < u → 0 < v → b ≤ a → p ≤ q →
  contrast u v a b ≤ u*(a-p)^2+v*(b-q)^2
theorem order_projection : order_projection_stmt := by
  intro u v a b p q hu hv ha hp
  have h : (a-b)^2 ≤ (a-b-(p-q))^2 := by
    apply pow_le_pow_left₀ (sub_nonneg.mpr ha)
    linarith
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ u*v/(u+v) by positivity)
  have e := pair_projection u v (a-p) (b-q) 0 (by positivity)
  rw [sub_zero, sub_zero, sub_zero] at e
  unfold contrast at *
  rw [show a-b-(p-q)=a-p-(b-q) by ring] at h'
  rw [e]
  exact h'.trans (le_add_of_nonneg_right (by positivity))

def designCharge (x d : ℝ) : ℝ := x*d/(x-d)
def designArm (x d : ℝ) : ℝ := d/(x-d)

def pair_feasibility_stmt : Prop := ∀ x y d : ℝ, 0 < x → 0 < y → 0 < d →
  (1 ≤ x*y/((x+y)*d) ↔ d < x ∧ designCharge x d ≤ y)
theorem pair_feasibility : pair_feasibility_stmt := by
  intro x y d hx hy hd
  rw [le_div_iff₀ (by positivity : 0 < (x+y)*d)]
  unfold designCharge
  constructor
  · intro h
    have hxd : d < x := by
      by_contra! hle
      nlinarith [mul_le_mul_of_nonneg_right hle hy.le]
    exact ⟨hxd,(div_le_iff₀ (sub_pos.mpr hxd)).mpr (by nlinarith)⟩
  · rintro ⟨hxd,h⟩
    nlinarith [(div_le_iff₀ (sub_pos.mpr hxd)).mp h]

def tangency_stmt : Prop := ∀ x d a v : ℝ, (x-d)*a=d →
  d*(1+v)^2 + (x-d)*(v-a)^2 = x*a+x*v^2
theorem tangency : tangency_stmt := by
  intro x d a v h
  linear_combination (a - 2*v - 1) * h

def design_duality_stmt : Prop := ∀ {ι : Type} [Fintype ι] (d a v : ι → ℝ) (x : ℝ),
  (∀ i, (x-d i)*a i=d i) → (∑ i, v i^2)=1 →
  x + (∑ i, x*a i) - (∑ i, d i*(1+v i)^2) =
    ∑ i, (x-d i)*(v i-a i)^2
theorem design_duality : design_duality_stmt := by
  intro ι _ d a v x h hv
  have e := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
    (fun i _ => tangency x (d i) (a i) (v i) (h i))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hv] at e
  rw [← mul_sum]
  linarith

def tangent_error_stmt : Prop := ∀ x t d : ℝ, d < x → d < t →
  designCharge t d - designCharge x d + (designArm x d)^2*(t-x)
    = d^2*(t-x)^2/((x-d)^2*(t-d))
theorem tangent_error : tangent_error_stmt := by
  intro x t d hx ht
  have h1 := sub_pos.mpr hx
  have h2 := sub_pos.mpr ht
  unfold designCharge designArm
  field_simp
  ring

def design_optimum_stmt : Prop := ∀ {ι : Type} [Fintype ι] (d : ι → ℝ) (x t : ℝ),
  (∀ i, d i < x) → (∀ i, d i < t) → (∑ i, (designArm x (d i))^2)=1 →
  x + (∑ i, designCharge x (d i)) ≤ t + ∑ i, designCharge t (d i)
theorem design_optimum : design_optimum_stmt := by
  intro ι _ d x t hx ht ha
  have e : 0 ≤ ∑ i, (designCharge t (d i) - designCharge x (d i)
      + (designArm x (d i))^2*(t-x)) := by
    apply sum_nonneg
    intro i _
    rw [tangent_error x t (d i) (hx i) (ht i)]
    have h := sub_pos.mpr (ht i)
    positivity
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ha] at e
  linarith

def design_loss_stmt : Prop := ∀ {ι : Type} [Fintype ι] (d a v : ι → ℝ) (x : ℝ),
  (∀ i, (x-d i)*a i=d i) → (∀ i, 2*d i ≤ x) → (∑ i, v i^2)=1 →
  (∑ i, d i*(1+v i)^2) + x/2*(∑ i, (v i-a i)^2) ≤ x + ∑ i, x*a i
theorem design_loss : design_loss_stmt := by
  intro ι _ d a v x he hd hv
  have e := design_duality d a v x he hv
  have h : x/2*(∑ i, (v i-a i)^2) ≤ ∑ i, (x-d i)*(v i-a i)^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hd i]) (sq_nonneg _)
  linarith

def design_geometry_stmt : Prop := ∀ {ι : Type} [Fintype ι] (d a : ι → ℝ) (x : ℝ),
  0 < x → (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ a i) →
  (∀ i, (x-d i)*a i=d i) → (∑ i, a i^2)=1 →
  (∀ i, a i ≤ 1 ∧ 2*d i ≤ x) ∧ (∑ i, d i^2) ≤ x^2 ∧ x^2 ≤ 4*∑ i, d i^2
theorem design_geometry : design_geometry_stmt := by
  intro ι _ d a x hx hd ha he hh
  have hb (i : ι) : a i ≤ 1 ∧ 2*d i ≤ x := by
    have h1 : a i ^ 2 ≤ 1 := by
      rw [← hh]
      exact single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have h2 : a i ≤ 1 := by nlinarith
    have h3 : d i ≤ x := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (ha i), he i]
    refine ⟨h2, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h3), he i]
  have hsum : (∑ i, (x*a i)^2) = x^2 := by
    simp_rw [mul_pow]
    rw [← mul_sum, hh, mul_one]
  refine ⟨hb, ?_, ?_⟩
  · rw [← hsum]
    apply sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (hd i)
    nlinarith [he i, mul_nonneg (hd i) (ha i)]
  · rw [← hsum, mul_sum]
    apply sum_le_sum
    intro i _
    have h : x*a i ≤ 2*d i := by
      nlinarith [he i, mul_le_mul_of_nonneg_left (hb i).1 (hd i)]
    nlinarith [pow_le_pow_left₀ (mul_nonneg hx.le (ha i)) h 2]

def design_scale_stmt : Prop := ∀ {ι : Type} [Fintype ι] (d a : ι → ℝ) (x : ℝ),
  (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
  (∀ i, (x-d i)*a i=d i) → (∑ i, a i^2)=1 →
  (∑ i, d i) ≤ x + (∑ i, x*a i) ∧ x + (∑ i, x*a i) ≤ 4*∑ i, d i
theorem design_scale : design_scale_stmt := by
  intro ι _ d a x hd ha he hh
  have hsum := design_duality d a a x he hh
  simp at hsum
  rw [sub_eq_zero.mp hsum]
  constructor
  · apply sum_le_sum
    intro i _
    exact le_mul_of_one_le_right (hd i) (by nlinarith [(ha i).1])
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(ha i).1, (ha i).2]) (hd i)

/-! Tangency in the inverse squared gap and first grid success. -/

def gap_tangent_stmt : Prop := ∀ x d v z : ℝ, z < x → (x-d)*v=d →
  designCharge x z = (1+v)^2*z - x*v^2 + (1+v)^2*(z-d)^2/(x-z)
theorem gap_tangent : gap_tangent_stmt := by
  intro x d v z hz hv
  have he := sub_pos.mpr hz
  unfold designCharge
  field_simp
  linear_combination (x*v + d*v + d - 2*z - 2*v*z) * hv

def gap_sensitivity_stmt : Prop := ∀ x d e : ℝ, d < x → e < x →
  designCharge x d - designCharge x e = x^2*(d-e)/((x-d)*(x-e))
theorem gap_sensitivity : gap_sensitivity_stmt := by
  intro x d e hd he
  have h := sub_pos.mpr hd
  have h' := sub_pos.mpr he
  unfold designCharge
  field_simp
  ring

def count_monotone_stmt : Prop := ∀ x t d : ℝ, d < x → x ≤ t →
  designCharge t d ≤ designCharge x d
theorem count_monotone : count_monotone_stmt := by
  intro x t d hd ht
  unfold designCharge
  rw [div_le_div_iff₀ (sub_pos.mpr (hd.trans_le ht)) (sub_pos.mpr hd)]
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr ht)]

def grid_overshoot_stmt : Prop := ∀ x y y' d d' g e : ℝ,
  0 < x → 0 < y → 0 < y' → 0 < d → 0 < d' → 2*d ≤ x → 2*d' ≤ x →
  1 ≤ x*y/((x+y)*d) → x*y'/((x+y')*d') < 1 →
  y-y' ≤ g → d'-d ≤ e → 0 ≤ e →
  designCharge x d ≤ y ∧ y ≤ designCharge x d + g + 4*e
theorem grid_overshoot : grid_overshoot_stmt := by
  intro x y y' d d' g e hx hy hy' hd hd' hx1 hx2 hp hn hg he he0
  refine ⟨((pair_feasibility x y d hx hy hd).mp hp).2, ?_⟩
  have hx' : d' < x := by linarith
  have hfail : y' < designCharge x d' := by
    by_contra! h
    exact (not_lt.mpr ((pair_feasibility x y' d' hx hy' hd').mpr ⟨hx',h⟩)) hn
  have hgap : designCharge x d' - designCharge x d ≤ 4*e := by
    rw [gap_sensitivity x d' d hx' (by linarith)]
    have h : 0 < x-d' := by linarith
    have h' : 0 < x-d := by linarith
    rw [div_le_iff₀ (by positivity)]
    have hb : x^2 ≤ 4*((x-d')*(x-d)) := by
      nlinarith [mul_le_mul (show x/2 ≤ x-d' by linarith)
        (show x/2 ≤ x-d by linarith) (by linarith : 0 ≤ x/2) h.le]
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg x),
      mul_le_mul_of_nonneg_right hb he0]
  linarith

def inverse_error_stmt : Prop := ∀ d r : ℝ, -(1/2 : ℝ) ≤ r → r ≤ 1/2 → 0 ≤ d →
  0 ≤ d/(1+r)^2 - d*(1-2*r) ∧ d/(1+r)^2 - d*(1-2*r) ≤ 16*d*r^2
theorem inverse_error : inverse_error_stmt := by
  intro d r hl hr hd
  have hp : 0 < 1+r := by linarith
  have hid : d/(1+r)^2 - d*(1-2*r) = d*r^2*(3+2*r)/(1+r)^2 := by
    field_simp
    ring
  rw [hid]
  constructor
  · have h : 0 < 3+2*r := by linarith
    positivity
  · rw [div_le_iff₀ (by positivity)]
    have h : 3+2*r ≤ 16*(1+r)^2 := by nlinarith [sq_nonneg (r+1/2)]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d*r^2 by positivity)]

def paid_tangent_stmt : Prop := ∀ x p v z n d r b g e : ℝ, z < x → (x-p)*v=p →
  n ≤ designCharge x z + g → z ≤ d - r + b →
  (1+v)^2*(z-p)^2/(x-z) ≤ e →
  n + x*v^2 ≤ d*(1+v)^2 - r*(1+v)^2 + (1+v)^2*b+g+e
theorem paid_tangent : paid_tangent_stmt := by
  intro x p v z n d r b g e hz hp hn hd he
  rw [gap_tangent x p v z hz hp] at hn
  linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (1+v))]

def signedNoise (r v s t : ℝ) : ℝ := 2*r*(1+v)*s - 2*r*v*(1+v)*t

def noise_absorption_stmt : Prop := ∀ r v a s t k : ℝ, 0 < k →
  0 ≤ v → v ≤ 1 → 0 ≤ a → a ≤ 1 →
  signedNoise r v s t ≤ signedNoise r a s t + k*(v-a)^2 +
    18*r^2*(s^2+t^2)/k
theorem noise_absorption : noise_absorption_stmt := by
  intro r v a s t k hk hv hv' ha ha'
  let u := 1+v+a
  have hu : u^2 ≤ 9 := by unfold u; nlinarith
  have hq : (s-u*t)^2 ≤ 18*(s^2+t^2) := by
    nlinarith [sq_nonneg (s+u*t), mul_le_mul_of_nonneg_right hu (sq_nonneg t), sq_nonneg s]
  have h : k*(signedNoise r v s t - signedNoise r a s t - k*(v-a)^2)
      ≤ 18*r^2*(s^2+t^2) := by
    have hs := sq_nonneg (k*(v-a)-r*(s-u*t))
    have hp := mul_le_mul_of_nonneg_left hq (sq_nonneg r)
    unfold signedNoise
    unfold u at hs hp
    linarith only [hs, hp]
  linarith [(le_div_iff₀ hk).mpr (show
    (signedNoise r v s t - signedNoise r a s t - k*(v-a)^2)*k ≤ 18*r^2*(s^2+t^2)
    by rw [mul_comm]; exact h)]

def total_charge_stmt : Prop := ∀ {ι : Type} [Fintype ι]
    (d a v r s n err : ι → ℝ) (x y t L : ℝ),
    0 < x → 0 < L → (∑ i, v i^2)=1 →
    (∀ i, (x-d i)*a i=d i) → (∀ i, 2*d i ≤ x) →
    (∀ i, 0 ≤ v i ∧ v i ≤ 1) → (∀ i, 0 ≤ a i ∧ a i ≤ 1) →
    (∀ i, n i + y*v i^2 ≤ 2*L*d i*(1+v i)^2 +
      signedNoise (r i) (v i) (s i) t + err i) →
    y + (∑ i, n i) + L*x/2*(∑ i, (v i-a i)^2) ≤
      2*L*(x + ∑ i, x*a i) +
      ∑ i, (signedNoise (r i) (a i) (s i) t + err i + 36*(r i)^2*(s i^2+t^2)/(L*x))
theorem total_charge : total_charge_stmt := by
  intro ι _ d a v r s n err x y t L hx hL hn he hd hv ha h
  have e := design_loss d a v x he hd hn
  have e' := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*L by positivity)
  have localBound (i : ι) : n i + y*v i^2 ≤
      2*L*(d i*(1+v i)^2) + L*x/2*(v i-a i)^2 +
      (signedNoise (r i) (a i) (s i) t + err i + 36*(r i)^2*(s i^2+t^2)/(L*x)) := by
    have g := noise_absorption (r i) (v i) (a i) (s i) t (L*x/2) (by positivity)
      (hv i).1 (hv i).2 (ha i).1 (ha i).2
    rw [div_div_eq_mul_div, show 18*(r i)^2*(s i^2+t^2)*2=36*(r i)^2*(s i^2+t^2) by ring] at g
    linarith only [h i, g]
  have sm := sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
  simp only [sum_add_distrib, ← mul_sum, hn, mul_one] at sm
  simp only [sum_add_distrib]
  linarith only [sm, e']

/-! The comparison experiments give an exact accounting identity for all
allocations, including those which do not follow the design. -/

def comparison (a b v : ℝ) : ℝ := (a+v*b)/(1+v)
def multiplier (d v : ℝ) : ℝ := 2*d*(1+v)^2
def moveKL (n m a b q : ℝ) := (n*(a-q)^2+m*(b-q)^2)/2

def comparison_charge_stmt : Prop := ∀ n m a b d v : ℝ, 0 ≤ v → d*(a-b)^2=1 →
  multiplier d v * moveKL n m a b (comparison a b v)=m+v^2*n
theorem comparison_charge : comparison_charge_stmt := by
  intro n m a b d v hv hd
  unfold multiplier moveKL comparison
  field_simp
  linear_combination (m+v^2*n) * hd

def price_accounting_stmt : Prop := ∀ {ι : Type} [Fintype ι]
  (d a m b : ι → ℝ) (n u x : ℝ), (∀ i, d i*(u-b i)^2=1) →
  (∀ i, 0 ≤ a i) → (∀ i, (x-d i)*a i=d i) → (∑ i, a i^2)=1 →
  (∑ i, multiplier (d i) (a i) * moveKL n (m i) u (b i) (comparison u (b i) (a i))) =
    n + (∑ i, m i) ∧ (∑ i, multiplier (d i) (a i))=2*(x + ∑ i, x*a i)
theorem price_accounting : price_accounting_stmt := by
  intro ι _ d a m b n u x hd ha he hh
  constructor
  · have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
      (fun i _ => comparison_charge n (m i) u (b i) (d i) (a i) (ha i) (hd i))
    rw [eq, sum_add_distrib, ← sum_mul, hh, one_mul, add_comm]
  · have e := design_duality d a a x he hh
    simp at e
    rw [sub_eq_zero.mp e, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold multiplier
    ring

def weighted_lower_stmt : Prop := ∀ {ι : Type} [Fintype ι]
  (d a m b tail : ι → ℝ) (n u x L : ℝ), (∀ i, d i*(u-b i)^2=1) →
  (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ a i) → (∀ i, (x-d i)*a i=d i) → (∑ i, a i^2)=1 →
  (∀ i, L + tail i ≤ moveKL n (m i) u (b i) (comparison u (b i) (a i))) →
  2*(x + ∑ i, x*a i)*L + (∑ i, multiplier (d i) (a i)*tail i) ≤ n + ∑ i, m i
theorem weighted_lower : weighted_lower_stmt := by
  intro ι _ d a m b tail n u x L hd hd0 ha he hh h
  obtain ⟨e,f⟩ := price_accounting d a m b n u x hd ha he hh
  rw [← e, ← f, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left (h i)
  unfold multiplier
  specialize hd0 i
  positivity

def derivative_floor_stmt : Prop := ∀ x dx D r : ℝ, 0 < x → 2*D^2 ≤ x → 0 ≤ r →
  -2*D*x ≤ dx → 1/2 ≤ 1 + r^2/x + dx*r/x^2
theorem derivative_floor : derivative_floor_stmt := by
  intro x dx D r hx hD hr hd
  have h : x^2/2 ≤ x^2 + r^2*x + dx*r := by
    nlinarith [mul_le_mul_of_nonneg_right hd hr, mul_le_mul_of_nonneg_right hD hx.le,
      mul_nonneg (sq_nonneg (D-r)) hx.le]
  field_simp
  linarith

def tilt_interval_stmt : Prop := ∀ u a x k : ℝ, 0 < x → 0 < k → k ≤ a → 2*a^2 ≤ x →
  u-1/(2*k) ≤ u-a/x ∧ u-a/x ≤ u
theorem tilt_interval : tilt_interval_stmt := by
  intro u a x k hx hk ha h
  have ha0 : 0 < a := by linarith
  constructor
  · have t : a/x ≤ 1/(2*k) := by
      rw [div_le_div_iff₀ hx (by positivity)]
      nlinarith
    linarith
  · exact sub_le_self _ (by positivity)

def information_split_stmt : Prop := ∀ {ι : Type} [Fintype ι]
  (p r : ι → ℝ) (q mix : ℝ), 0 < q → 0 < mix →
  (∀ i, 0 < r i) → (∑ i, p i*r i)=mix →
  (∑ i, p i*(r i*Real.log (r i/q))) =
    mix*Real.log (mix/q) + ∑ i, p i*(r i*Real.log (r i/mix))
theorem information_split : information_split_stmt := by
  intro ι _ p r q mix hq hm hr h
  have e : mix*Real.log (mix/q)=(∑ i, p i*r i*Real.log (mix/q)) := by
    rw [← sum_mul, h]
  rw [e, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Real.log_div (hr i).ne' hq.ne', Real.log_div hm.ne' hq.ne',
    Real.log_div (hr i).ne' hm.ne']
  ring

def gibbs_stmt : Prop := ∀ {ι : Type} [Fintype ι] (p q : ι → ℝ),
  (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∑ i, q i) ≤ (∑ i, p i) →
  0 ≤ ∑ i, p i*Real.log (p i/q i)
theorem gibbs : gibbs_stmt := by
  intro ι _ p q hp hq h
  calc
    0 ≤ (∑ i, p i) - (∑ i, q i) := sub_nonneg.mpr h
    _ ≤ ∑ i, p i*Real.log (p i/q i) := by
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      have key := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le
      rw [Real.log_div (hp i).ne' (hq i).ne']
      rw [Real.log_div (hq i).ne' (hp i).ne', mul_sub, mul_sub, mul_div_cancel₀ _ (hp i).ne'] at key
      linarith

def small_group_entropy_stmt : Prop := ∀ u : ℝ, 0 < u →
  u^2*Real.log (1/u^2) ≤ 2*u
theorem small_group_entropy : small_group_entropy_stmt := by
  intro u h
  have e := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 1/u by positivity)) (sq_nonneg u)
  rw [Real.log_div one_ne_zero h.ne', Real.log_one, mul_sub, mul_sub,
    show u^2*(1/u)=u by field_simp] at e
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
  norm_num
  nlinarith

/-! Two-arm normalization, slope grids, and the remaining null budget. -/

def sign_reduction_stmt : Prop := ∀ Δ T : ℝ, Δ ≠ 0 →
  2*T/(8/Δ^2)=(Δ/Real.sqrt 2)^2/2*T ∧ T/(8/Δ^2)=(Δ/2)^2/2*T
theorem sign_reduction : sign_reduction_stmt := by
  intro d t hd
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> field_simp <;> ring

def slope_efficiency_stmt : Prop := ∀ s θ : ℝ, θ ≠ 0 →
  s*θ-s^2/2 = θ^2/2*(1-(s/θ-1)^2)
theorem slope_efficiency : slope_efficiency_stmt := by
  intro s θ h
  field_simp
  ring

def grid_cost_stmt : Prop := ∀ s θ T A C m : ℝ, θ ≠ 0 → 0 < m →
  0 ≤ T → 0 ≤ C → (s/θ-1)^2 ≤ 1/16 → m*(s/θ-1)^2 ≤ 1 →
  A+C ≤ C*m → T*(s*θ-s^2/2) ≤ A+C → θ^2/2*T ≤ A+3*C
theorem grid_cost : grid_cost_stmt := by
  intro s θ T A C m hθ hm ht hc hq hg ha h
  rw [slope_efficiency s θ hθ] at h
  let y := θ^2/2*T
  let q := (s/θ-1)^2
  have hp : 0 ≤ y := by unfold y; positivity
  have hq0 : 0 ≤ q := sq_nonneg _
  have h1 : y*(1-q) ≤ A+C := by unfold y q; linarith
  have h2 : y ≤ 2*(C*m) := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have h3 : y*q ≤ 2*C := by
    nlinarith [mul_le_mul_of_nonneg_right h2 hq0, mul_le_mul_of_nonneg_left hg hc]
  change y ≤ _
  linarith

def calibrate_stmt : Prop := ∀ a δ : ℝ, 0 ≤ a → a ≤ δ → δ ≤ 1/10 →
  let g := (2*δ-a)/(1-a)
  0 ≤ g ∧ g ≤ 1 ∧ g/2+(1-g)*(a/2)=δ ∧ 1-g=(1-2*δ)/(1-a)
theorem calibrate : calibrate_stmt := by
  intro a δ ha had hd
  have h : 0 < 1-a := by linarith
  dsimp
  refine ⟨div_nonneg (by linarith) h.le, (div_le_iff₀ h).mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

def weighted_comparison_stmt : Prop := ∀ {ι : Type} [Fintype ι]
    (p q w : ι → ℝ) (P Q : ℝ),
    0 < P → 0 < Q → (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, 0 < w i) →
    (∑ i, p i)=P → (∑ i, q i*w i)=Q →
    P*Real.log (P/Q) + (∑ i, p i*Real.log (w i)) ≤ ∑ i, p i*Real.log (p i/q i)
theorem weighted_comparison : weighted_comparison_stmt := by
  intro ι _ p q w P Q hp hq hp' hq' hw hP hQ
  have h (i : ι) : q i*w i*(P/Q) - p i ≥
      p i*Real.log (P/Q)+p i*Real.log (w i)-p i*Real.log (p i/q i) := by
    have g := div_pos (mul_pos (mul_pos (hq' i) (hw i)) (div_pos hp hq)) (hp' i)
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos g) (hp' i).le
    rw [mul_sub, mul_div_cancel₀ _ (hp' i).ne',
      Real.log_div (mul_pos (mul_pos (hq' i) (hw i)) (div_pos hp hq)).ne' (hp' i).ne',
      Real.log_mul (mul_pos (hq' i) (hw i)).ne' (div_pos hp hq).ne',
      Real.log_mul (hq' i).ne' (hw i).ne'] at b
    rw [Real.log_div (hp' i).ne' (hq' i).ne']
    linarith
  have b := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hP, sum_sub_distrib,
    ← sum_mul, hQ, mul_div_cancel₀ _ hq.ne'] at b
  linarith

def tail_inverse_stmt : Prop := ∀ b q p e : ℝ, 4/5 ≤ b → 0 ≤ q → b+q ≤ 1 →
  0 ≤ e → e ≤ 1/5 → b+q-e ≤ p → 1/p ≤ 1/b-q+3*e
theorem tail_inverse : tail_inverse_stmt := by
  intro b q p e hb hq hsum he he' hp
  have hbp : 0 < b := by linarith
  have hsp : 0 < b+q := by linarith
  have hpp : 0 < p := by linarith
  have h1 : 1/(b+q) ≤ 1/b-q := by
    field_simp
    nlinarith [mul_nonneg hq (show 0 ≤ 1-b*(b+q) by nlinarith)]
  have h2 : 1/p ≤ 1/(b+q)+3*e := by
    have h : 1 ≤ 3*p*(b+q) := by
      nlinarith [mul_le_mul (show 3/5 ≤ p by linarith) (show 4/5 ≤ b+q by linarith)
        (by norm_num : (0:ℝ) ≤ 4/5) hpp.le]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h he]
  linarith

/-! A finite zero-drift budget. Index points in increasing order of
available future mass. Unused points have z = 0 but still spend q. -/

def exponential_step_stmt : Prop := ∀ t r : ℝ, 0 ≤ r → r ≤ 1 → r ≤ t →
  r ≤ 2*(1-Real.exp (-t))
theorem exponential_step : exponential_step_stmt := by
  intro t r hr hf ht
  have h : Real.exp (-t)*(1+r) ≤ 1 := by
    calc
      _ ≤ Real.exp (-t)*Real.exp t := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply le_of_mul_le_mul_right _ (show 0 < 1+r by linarith)
  nlinarith

def null_increment_stmt : Prop := ∀ a q z Q : ℝ, 0 < a → 0 ≤ z →
  a*z ≤ Real.exp (-(a*Q)) → z*Real.exp (a*Q) ≤ q →
  a*z ≤ 2*(Real.exp (-(a*Q))-Real.exp (-(a*(Q+q))))
theorem null_increment : null_increment_stmt := by
  intro a q z Q ha hz hb hq
  have inv : Real.exp (-(a*Q))*Real.exp (a*Q) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hb' : a*z*Real.exp (a*Q) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans inv.le
  have ht : a*z*Real.exp (a*Q) ≤ a*q := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq ha.le
  have step := exponential_step (a*q) _ (by positivity) hb' ht
  have h := mul_le_mul_of_nonneg_left step (Real.exp_pos (-(a*Q))).le
  rw [show -(a*(Q+q))= -(a*Q) + -(a*q) by ring, Real.exp_add]
  linarith [congrArg (fun r : ℝ => a*z*r) inv]

def null_ledger_stmt : Prop := ∀ (n : ℕ) (a B : ℝ) (q z Q : ℕ → ℝ),
  0 < a → Q 0=0 → Q n ≤ B →
  (∀ i < n, Q (i+1)=Q i+q i) →
  (∀ i < n, 0 ≤ z i) → (∀ i < n, a*z i ≤ Real.exp (-(a*B))) →
  (∀ i < n, z i*Real.exp (a*Q i) ≤ q i) →
  (∑ i ∈ range n, z i) ≤ 2*min (1/a) B
theorem null_ledger : null_ledger_stmt := by
  intro n a B q z Q ha h0 hB hQ hz hcap hq
  have hnn (i : ℕ) (hi : i < n) : 0 ≤ q i :=
    (mul_nonneg (hz i hi) (Real.exp_pos _).le).trans (hq i hi)
  have hm (j : ℕ) (hj : j ≤ n) (i : ℕ) (hi : i ≤ j) : Q i ≤ Q j := by
    induction j with
    | zero => rw [show i = 0 by omega]
    | succ j ih =>
      by_cases h : i = j+1
      · rw [h]
      · have h' : j < n := by omega
        rw [hQ j h']
        exact (ih (by omega) (by omega)).trans (le_add_of_nonneg_right (hnn j h'))
  let f (i : ℕ) := Real.exp (-(a*Q i))
  have inc (i : ℕ) (hi : i ∈ range n) : a*z i ≤ 2*(f i - f (i+1)) := by
    have hi' := mem_range.mp hi
    unfold f
    rw [hQ i hi']
    apply null_increment a (q i) (z i) (Q i) ha (hz i hi') _ (hq i hi')
    exact (hcap i hi').trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left ((hm n le_rfl i hi'.le).trans hB) ha.le)))
  have e := sum_le_sum inc
  rw [← mul_sum, ← mul_sum, sum_range_sub'] at e
  unfold f at e
  rw [h0, mul_zero, neg_zero, Real.exp_zero] at e
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · rw [← mul_div_assoc, le_div_iff₀ ha]
    linarith [Real.exp_pos (-(a*Q n))]
  · apply le_of_mul_le_mul_left _ ha
    nlinarith [mul_le_mul_of_nonneg_left hB ha.le, Real.add_one_le_exp (-(a*Q n))]

/-! Centering without loss of chronological information.
The bilinear contrast identity holds for arbitrary sequences, so either input
can be a reward sequence or a column of action indicators. -/

def prefixSum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i

def centeredPair (f g : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ range n, f i*g i) - prefixSum f n*prefixSum g n/n

def residual (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i:ℝ)*f i - prefixSum f i)/Real.sqrt ((i:ℝ)*(i+1))

def increment_covariance_stmt : Prop := ∀ a b x y n : ℝ, 0 < n →
  x*y-(a+x)*(b+y)/(n+1)+a*b/n =
    ((n*x-a)/Real.sqrt (n*(n+1)))*((n*y-b)/Real.sqrt (n*(n+1)))
theorem increment_covariance : increment_covariance_stmt := by
  intro a b x y n h
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity)]
  field_simp
  ring

def residual_covariance_stmt : Prop := ∀ (f g : ℕ → ℝ) (n : ℕ),
  (∑ i ∈ range n, residual f i*residual g i)=centeredPair f g n
theorem residual_covariance : residual_covariance_stmt := by
  intro f g n
  induction n with
  | zero => simp [centeredPair, prefixSum]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : n=0
    · subst n
      simp [residual, prefixSum, centeredPair]
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    have e := increment_covariance (prefixSum f n) (prefixSum g n) (f n) (g n) n hn
    unfold residual centeredPair
    simp only [prefixSum, sum_range_succ, Nat.cast_add, Nat.cast_one] at *
    linarith

def residual_shift_stmt : Prop := ∀ (f : ℕ → ℝ) (c : ℝ) (n : ℕ),
  residual (fun i => f i+c) n = residual f n
theorem residual_shift : residual_shift_stmt := by
  intro f c n
  unfold residual prefixSum
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

def residual_linear_stmt : Prop := ∀ (f g : ℕ → ℝ) (n : ℕ),
  residual (fun i => f i-g i) n = residual f n - residual g n
theorem residual_linear : residual_linear_stmt := by
  intro f g n
  unfold residual prefixSum
  rw [sum_sub_distrib]
  ring

def reconstruct_stmt : Prop := ∀ (f : ℕ → ℝ) (i : ℕ), 0 < i →
  f i = (residual f i*Real.sqrt ((i:ℝ)*(i+1)) + prefixSum f i)/i
theorem reconstruct : reconstruct_stmt := by
  intro f i h
  have hp : (0:ℝ) < i := by exact_mod_cast h
  unfold residual
  rw [div_mul_cancel₀ _ (by positivity)]
  field_simp
  ring

def center_minimum_stmt : Prop := ∀ (f : ℕ → ℝ) (n : ℕ) (q : ℝ), 0 < n →
  (∑ i ∈ range n, (f i-q)^2) =
    (∑ i ∈ range n, (residual f i)^2) + n*(q-prefixSum f n/n)^2
theorem center_minimum : center_minimum_stmt := by
  intro f n q h
  have hp : (0:ℝ) < n := by exact_mod_cast h
  have e := residual_covariance f f n
  have g : (∑ i ∈ range n, (f i-q)^2) =
      (∑ i ∈ range n, f i*f i) - 2*q*prefixSum f n + n*q^2 := by
    unfold prefixSum
    rw [mul_sum, ← sum_sub_distrib, show (n:ℝ)*q^2 = ∑ _i ∈ range n, q^2 by
      rw [sum_const, card_range, nsmul_eq_mul],
      ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [g]
  simp_rw [sq (residual f _)]
  rw [e]
  unfold centeredPair
  field_simp
  ring

def least_shift_stmt : Prop := ∀ (f g : ℕ → ℝ) (n : ℕ), 0 < n →
  IsLeast (Set.range (fun q : ℝ => ∑ i ∈ range n, (f i-g i-q)^2))
    (∑ i ∈ range n, (residual f i-residual g i)^2)
theorem least_shift : least_shift_stmt := by
  intro f g n h
  have e := fun q => center_minimum (fun i => f i-g i) n q h
  simp only [residual_linear f g] at e
  constructor
  · refine ⟨prefixSum (fun i => f i-g i) n/n, ?_⟩
    dsimp
    rw [e]
    simp
  · rintro _ ⟨q,rfl⟩
    dsimp
    rw [e]
    exact le_add_of_nonneg_right (by positivity)

def gaussian_score_stmt : Prop := ∀ (f y : ℕ → ℝ) (n : ℕ),
  (∑ i ∈ range n, ((residual y i)^2 - (residual y i-residual f i)^2)/2) =
    centeredPair f y n - centeredPair f f n/2
theorem gaussian_score : gaussian_score_stmt := by
  intro f y n
  rw [← residual_covariance, ← residual_covariance, sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-! Threshold losses and finite flow certificates. Time can be included
in the state. A transition may lose mass at an exit cell. -/

def thresholds_stmt : Prop := ∀ (g : ℕ → ℝ) (n j : ℕ),
  StrictMono g → g 0=0 → j ≤ n →
  (∑ i ∈ range n, (g (i+1)-g i)*(if g i < g j then (1:ℝ) else 0))=g j
theorem thresholds : thresholds_stmt := by
  intro g n j hm h0 hj
  have h : (∑ i ∈ range n, (g (i+1)-g i)*(if g i < g j then (1:ℝ) else 0)) =
      ∑ i ∈ range j, (g (i+1)-g i)*(if g i < g j then (1:ℝ) else 0) := by
    symm
    apply sum_subset (range_mono hj)
    intro i _ h
    have hi := not_lt.mp (mt mem_range.mpr h)
    rw [if_neg (not_lt.mpr (hm.monotone hi)), mul_zero]
  rw [h]
  calc
    _ = ∑ i ∈ range j, (g (i+1)-g i) := by
      apply sum_congr rfl
      intro i hi
      rw [if_pos (hm (mem_range.mp hi)), mul_one]
    _ = g j := by rw [sum_range_sub, h0, sub_zero]

def simplex {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i)=1

def normalize {α : Type} [Fintype α] (f defaultKernel : α → ℝ) : α → ℝ :=
  fun i => if (∑ j, f j)=0 then defaultKernel i else f i/(∑ j, f j)

def policy_recovery_stmt : Prop := ∀ {α : Type} [Fintype α] (f p : α → ℝ),
  (∀ i, 0 ≤ f i) → simplex p →
  simplex (normalize f p) ∧ (∀ i, (∑ j, f j)*normalize f p i = f i)
theorem policy_recovery : policy_recovery_stmt := by
  intro α _ f p h hp
  have h0 : 0 ≤ ∑ j, f j := sum_nonneg (fun i _ => h i)
  by_cases he : (∑ j, f j)=0
  · have zz : ∀ i, f i=0 := fun i => le_antisymm
      ((single_le_sum (f := f) (fun j _ => h j) (mem_univ i)).trans he.le) (h i)
    have e : normalize f p=p := by
      funext i
      unfold normalize
      rw [if_pos he]
    rw [e]
    exact ⟨hp, fun i => by rw [he, zero_mul, zz i]⟩
  · unfold simplex
    simp only [normalize, if_neg he]
    refine ⟨⟨fun i => div_nonneg (h i) h0, ?_⟩, fun i => mul_div_cancel₀ _ he⟩
    rw [← sum_div, div_self he]

def stepFlow {S A : Type} [Fintype S] [Fintype A]
    (mass : S → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) (s' : S) :=
  ∑ s, ∑ a, (mass s*π s a)*p s a s'

def flow_pairing_stmt : Prop := ∀ {S A : Type} [Fintype S] [Fintype A]
  (mass : S → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) (v : S → ℝ),
  (∑ s', stepFlow mass π p s'*v s') =
  ∑ s, mass s*(∑ a, π s a*(∑ s', p s a s'*v s'))
theorem flow_pairing : flow_pairing_stmt := by
  intro S A _ _ mass π p v
  unfold stepFlow
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro a _
  simp_rw [mul_sum]
  exact sum_congr rfl (fun s' _ => by ring)

def bellman_gap_stmt : Prop := ∀ {S A : Type} [Fintype S] [Fintype A]
  (mass : S → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) (u v : S → ℝ),
  (∀ s, simplex (π s)) →
  (∑ s', stepFlow mass π p s'*v s') - (∑ s, mass s*u s) =
  ∑ s, mass s*(∑ a, π s a*((∑ s', p s a s'*v s')-u s))
theorem bellman_gap : bellman_gap_stmt := by
  intro S A _ _ mass π p u v h
  rw [flow_pairing mass π p v, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, (h s).2, one_mul]
  ring

def bellman_lower_stmt : Prop := ∀ {S A : Type} [Fintype S] [Fintype A]
  (mass : S → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) (u v : S → ℝ),
  (∀ s, 0 ≤ mass s) → (∀ s, simplex (π s)) →
  (∀ s a, u s ≤ ∑ s', p s a s'*v s') →
  (∑ s, mass s*u s) ≤ ∑ s', stepFlow mass π p s'*v s'
theorem bellman_lower : bellman_lower_stmt := by
  intro S A _ _ mass π p u v hm hπ h
  apply sub_nonneg.mp
  rw [bellman_gap mass π p u v hπ]
  exact sum_nonneg fun s _ => mul_nonneg (hm s) (sum_nonneg fun a _ =>
    mul_nonneg ((hπ s).1 a) (sub_nonneg.mpr (h s a)))

def bellman_attain_stmt : Prop := ∀ {S A : Type} [Fintype S] [Fintype A]
  (mass : S → ℝ) (p : S → A → S → ℝ) (u v : S → ℝ),
  (∀ s, ∃ a, u s = ∑ s', p s a s'*v s') →
  ∃ π : S → A → ℝ, (∀ s, simplex (π s)) ∧
    (∑ s, mass s*u s) = ∑ s', stepFlow mass π p s'*v s'
theorem bellman_attain : bellman_attain_stmt := by
  classical
  intro S A _ _ mass p u v h
  choose g hg using h
  refine ⟨fun s a => if g s=a then 1 else 0, fun s => ⟨?_, ?_⟩, ?_⟩
  · intro a
    dsimp
    split <;> norm_num
  · simp
  · rw [flow_pairing]
    apply sum_congr rfl
    intro s _
    simp [hg s]

def finite_horizon_lower_stmt : Prop := ∀ {S A : Type} [Fintype S] [Fintype A]
  (mass v : ℕ → S → ℝ) (π : ℕ → S → A → ℝ) (p : ℕ → S → A → S → ℝ) (n : ℕ),
  (∀ t < n, ∀ s, 0 ≤ mass t s) → (∀ t < n, ∀ s, simplex (π t s)) →
  (∀ t < n, ∀ s a, v t s ≤ ∑ s', p t s a s'*v (t+1) s') →
  (∀ t < n, mass (t+1) = stepFlow (mass t) (π t) (p t)) →
  (∑ s, mass 0 s*v 0 s) ≤ ∑ s, mass n s*v n s
theorem finite_horizon_lower : finite_horizon_lower_stmt := by
  intro S A _ _ mass v π p n hm hπ h hstep
  have byTime (t : ℕ) (ht : t ≤ n) :
      (∑ s, mass 0 s*v 0 s) ≤ ∑ s, mass t s*v t s := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      apply (ih (by omega)).trans
      rw [hstep t ht]
      exact bellman_lower _ _ _ _ _ (hm t ht) (hπ t ht) (h t ht)
  exact byTime n le_rfl

def flow_nonnegative_stmt : Prop := ∀ {S A : Type} [Fintype S] [Fintype A]
  (mass : S → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ),
  (∀ s, 0 ≤ mass s) → (∀ s, simplex (π s)) → (∀ s a r, 0 ≤ p s a r) →
  ∀ r, 0 ≤ stepFlow mass π p r
theorem flow_nonnegative : flow_nonnegative_stmt := by
  intro S A _ _ mass π p hm hπ hp r
  exact sum_nonneg fun s _ => sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (hm s) ((hπ s).1 a)) (hp s a r)

def step_diameter_stmt : Prop := ∀ (f : ℕ → ℝ) (A : ℝ) (n : ℕ),
  (∀ i, -A ≤ f i ∧ f i ≤ 0) →
  |(n:ℝ)*f n-prefixSum f n| ≤ n*A
theorem step_diameter : step_diameter_stmt := by
  intro f A n h
  have e : (n:ℝ)*f n-prefixSum f n = ∑ i ∈ range n, (f n-f i) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rfl
  rw [e]
  have g : (∑ i ∈ range n, |f n-f i|) ≤ ∑ _i ∈ range n, A := by
    exact sum_le_sum fun i _ => abs_le.mpr ⟨by linarith [(h i).2,(h n).1],
      by linarith [(h n).2,(h i).1]⟩
  rw [sum_const, card_range, nsmul_eq_mul] at g
  exact (abs_sum_le_sum_abs _ _).trans g

def score_rounding_stmt : Prop := ∀ (f r : ℕ → ℝ) (A h η : ℝ) (n : ℕ),
  0 ≤ A → 0 ≤ h → (∀ i, -A ≤ f i ∧ f i ≤ 0) →
  (∀ i < n, |r i| ≤ h) → n^2*(1+A)*h ≤ η →
  |∑ i ∈ range n, ((i:ℝ)*f i-prefixSum f i)*r i| ≤ η
theorem score_rounding : score_rounding_stmt := by
  intro f r A h η n ha hh hf hr hn
  have hsum : (∑ i ∈ range n, |((i:ℝ)*f i-prefixSum f i)*r i|) ≤
      ∑ _i ∈ range n, (n:ℝ)*(1+A)*h := by
    apply sum_le_sum
    intro i hi
    rw [abs_mul]
    have hle : (i:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le
    have e : (i:ℝ)*A ≤ n*(1+A) := by
      nlinarith [mul_le_mul_of_nonneg_right hle ha, Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul ((step_diameter f A i hf).trans e) (hr i (mem_range.mp hi))
      (abs_nonneg _) (by positivity)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  exact (abs_sum_le_sum_abs _ _).trans (hsum.trans (by linarith))

def risk_floor_stmt : Prop := ∀ k U q p : ℝ, 0 < k → 0 < U → 1/k ≤ q → q^2 ≤ p*U →
  1/(k^2*U) ≤ p
theorem risk_floor : risk_floor_stmt := by
  intro k U q p hk hu hq h
  have e := (pow_le_pow_left₀ (by positivity) hq 2).trans h
  rw [div_pow, one_pow] at e
  rw [div_le_iff₀ (by positivity)] at e ⊢
  linarith

def path_transfer_stmt : Prop := ∀ {ι : Type} [Fintype ι] (w a b : ι → ℝ) (e : ℝ),
  (∀ i, 0 ≤ w i) → (∀ i, |a i-b i| ≤ e) →
  Real.exp (-e)*(∑ i, w i*Real.exp (b i)) ≤ (∑ i, w i*Real.exp (a i)) ∧
    (∑ i, w i*Real.exp (a i)) ≤ Real.exp e*(∑ i, w i*Real.exp (b i))
theorem path_transfer : path_transfer_stmt := by
  intro ι _ w a b e hw h
  rw [mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h i)).1])) (hw i)
  · apply sum_le_sum
    intro i _
    rw [mul_left_comm (Real.exp e), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h i)).2])) (hw i)

def path_product_stmt : Prop := ∀ (p q : ℕ → ℝ) (e : ℝ) (n : ℕ),
    (∀ i < n, 0 ≤ p i) → (∀ i < n, p i ≤ q i) →
    (∀ i < n, q i ≤ Real.exp e*p i) →
    (∏ i ∈ range n, p i) ≤ (∏ i ∈ range n, q i) ∧
    (∏ i ∈ range n, q i) ≤ Real.exp (n*e)*(∏ i ∈ range n, p i)
theorem path_product : path_product_stmt := by
  intro p q e n hp h hq
  constructor
  · exact prod_le_prod (fun i hi => hp i (mem_range.mp hi)) (fun i hi => h i (mem_range.mp hi))
  · have g := prod_le_prod (s := range n) (fun i hi =>
      (hp i (mem_range.mp hi)).trans (h i (mem_range.mp hi))) (fun i hi => hq i (mem_range.mp hi))
    rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_nat_mul] at g
    exact g

def rounding_factor_stmt : Prop := ∀ η : ℝ, 0 ≤ η → η ≤ 1/100 →
  (Real.exp (3*η)/(1-η))^2 ≤ 1 + 100*η
theorem rounding_factor : rounding_factor_stmt := by
  intro η h h'
  have hn : 0 < 1-3*η := by linarith
  have h0 : 0 < 1-η := by linarith
  have h1 : (1-3*η)*Real.exp (3*η) ≤ 1 := by
    calc
      _ ≤ Real.exp (-(3*η))*Real.exp (3*η) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (-(3*η))]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (3*η) ≤ 1+4*η := by
    apply le_of_mul_le_mul_left _ hn
    nlinarith
  have h3 : Real.exp (3*η)/(1-η) ≤ 1+6*η := by
    rw [div_le_iff₀ h0]
    nlinarith
  exact (pow_le_pow_left₀ (by positivity) h3 2).trans (by nlinarith)

def relative_simulation_stmt : Prop := ∀ p r s z η : ℝ,
  0 ≤ η → η ≤ 1/100 → 0 ≤ p → p ≤ s → 0 ≤ r →
  Real.exp (-(3*η))*z ≤ r → s ≤ Real.exp (3*η)*z+η*p →
  s ≤ (1+100*η)*r
theorem relative_simulation : relative_simulation_stmt := by
  intro p r s z η h h' hp hps hr hz hs
  have h0 : 0 < 1-η := by linarith
  have he := Real.exp_pos (3*η)
  have e : z ≤ Real.exp (3*η)*r := by
    rw [Real.exp_neg, inv_mul_le_iff₀ he] at hz
    exact hz
  have g : (1-η)*s ≤ (Real.exp (3*η))^2*r := by
    nlinarith [mul_le_mul_of_nonneg_left e he.le, mul_le_mul_of_nonneg_left hps h]
  have hf := rounding_factor η h h'
  rw [div_pow, div_le_iff₀ (by positivity)] at hf
  apply le_of_mul_le_mul_left _ h0
  have t := mul_le_mul_of_nonneg_right hf hr
  nlinarith [mul_le_mul_of_nonneg_right
    (show (1-η)^2 ≤ 1-η by nlinarith) (show 0 ≤ (1+100*η)*r by positivity)]

def policy_lower_mass_stmt : Prop := ∀ {ι : Type} [Fintype ι] (p r : ι → ℝ),
  (∀ i, 0 ≤ p i) → (∑ i, p i*r i)^2 ≤ (∑ i, p i)*(∑ i, p i*r i^2)
theorem policy_lower_mass : policy_lower_mass_stmt := by
  intro ι _ p r hp
  have t : 0 ≤ ∑ i, ∑ j, p i*p j*(r i-r j)^2 := by
    apply sum_nonneg
    intro i _
    exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)
  have identity (i j : ι) : p i*p j*(r i-r j)^2 =
      p i*r i^2*p j+p i*(p j*r j^2)-2*(p i*r i)*(p j*r j) := by ring
  simp_rw [identity, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at t
  rw [← mul_sum] at t
  linarith

def uniform_threshold_stmt : Prop := ∀ {ι : Type} [Fintype ι]
  (p r w : ι → ℝ) (B : ℝ), (∀ i, 0 ≤ w i) → (∀ i, p i ≤ B*r i) →
  (∑ i, w i*p i) ≤ B*∑ i, w i*r i
theorem uniform_threshold : uniform_threshold_stmt := by
  intro ι _ p r w B hw h
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h i) (hw i)

/-! The perfect-information game. A scenario can include an arbitrary
real common shift, imposing the centered constraint by quantification.
Neither the set of scenarios nor the opponent's moves have to be finite. -/

structure Game (α Θ : Type) where
  value : α → Θ → ℝ
  bad : α → Θ → Prop

def loss {α Θ : Type} (g : Game α Θ) (a : α) (y : ℝ) (h : Θ) : ℝ :=
  (y-g.value a h)^2/2

def canForce {α Θ : Type} (g : Game α Θ) : ℕ → (Θ → ℝ) → Prop
  | 0, v => ∃ a, ∀ h, g.bad a h → v h ≤ 0
  | n+1, v => ∃ a, ∀ y : ℝ, canForce g n (fun h => v h-loss g a y h)

def feasible {α Θ : Type} (g : Game α Θ) (n : ℕ) (r : Θ → ℝ) :=
  canForce g n (fun h => n*r h)

def game_weaken_stmt : Prop := ∀ {α Θ : Type} (g : Game α Θ)
    (n : ℕ) (v w : Θ → ℝ), (∀ h, w h ≤ v h) → canForce g n v → canForce g n w
theorem game_weaken : game_weaken_stmt := by
  intro α Θ g n
  induction n with
  | zero =>
    intro v w h hv
    rw [canForce] at hv ⊢
    obtain ⟨a,ha⟩ := hv
    exact ⟨a,fun θ ht => (h θ).trans (ha θ ht)⟩
  | succ n ih =>
    intro v w h hv
    rw [canForce] at hv ⊢
    obtain ⟨a,ha⟩ := hv
    exact ⟨a,fun y => ih _ _ (fun θ => sub_le_sub (h θ) le_rfl) (ha y)⟩

def game_padding_stmt : Prop := ∀ {α Θ : Type} (g : Game α Θ) (m : ℕ) (v : Θ → ℝ),
    canForce g 0 v → canForce g m v
theorem game_padding : game_padding_stmt := by
  intro α Θ g m v h
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [canForce] at h
    rw [canForce]
    obtain ⟨a,_⟩ := h
    refine ⟨a,fun y => game_weaken g m v _ ?_ ih⟩
    intro θ
    exact sub_le_self _ (by unfold loss; positivity)

def batch_strategy_stmt : Prop := ∀ {α Θ : Type} (g : Game α Θ)
    (a : α) (n b : ℕ) (v : Θ → ℝ),
    (∀ y : ℕ → ℝ, canForce g n (fun h => v h - ∑ i ∈ range b, loss g a (y i) h)) →
    canForce g (n+b) v
theorem batch_strategy : batch_strategy_stmt := by
  intro α Θ g a n b
  induction b with
  | zero =>
    intro v h
    simpa using h (fun _ => 0)
  | succ b ih =>
    intro v h
    rw [Nat.add_succ, canForce]
    refine ⟨a,fun z => ih _ ?_⟩
    intro y
    let y' : ℕ → ℝ := fun i => if i=0 then z else y (i-1)
    apply game_weaken g n _ _ _ (h y')
    intro θ
    rw [sum_range_succ']
    simp only [y', Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith

def batch_average_stmt : Prop := ∀ {α Θ : Type} (g : Game α Θ)
    (a : α) (h : Θ) (b : ℕ) (y : ℕ → ℝ), 0 < b →
    b*loss g a (prefixSum y b/b) h ≤ ∑ i ∈ range b, loss g a (y i) h
theorem batch_average : batch_average_stmt := by
  intro α Θ g a h b y hb
  have e := center_minimum y b (g.value a h) hb
  unfold loss
  rw [← sum_div, e, sub_sq_comm (g.value a h)]
  have h' : 0 ≤ ∑ i ∈ range b, residual y i^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

def repeat_game_stmt : Prop := ∀ {α Θ : Type} (g : Game α Θ)
    (n b : ℕ) (v : Θ → ℝ), 0 < b → canForce g n v →
    canForce g (n*b) (fun h => b*v h)
theorem repeat_game : repeat_game_stmt := by
  intro α Θ g n b v hb h
  induction n generalizing v with
  | zero =>
    rw [Nat.zero_mul, canForce]
    rw [canForce] at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun θ hθ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (ha θ hθ)⟩
  | succ n ih =>
    rw [canForce] at h
    obtain ⟨a,ha⟩ := h
    rw [Nat.succ_mul]
    apply batch_strategy g a
    intro y
    apply game_weaken g _ _ _ _ (ih _ (ha (prefixSum y b/b)))
    intro θ
    linarith [batch_average g a θ b y hb]

def repeat_rate_stmt : Prop := ∀ {α Θ : Type} (g : Game α Θ)
    (n b : ℕ) (r : Θ → ℝ), 0 < b → feasible g n r → feasible g (n*b) r
theorem repeat_rate : repeat_rate_stmt := by
  intro α Θ g n b r hb h
  apply game_weaken g _ _ _ _ (repeat_game g n b _ hb h)
  intro θ
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

def credit {α Θ : Type} [Fintype α] (g : Game α Θ)
    (r : α → ℕ) (y : α → ℝ) (h : Θ) : ℝ :=
  ∑ i, (r i : ℝ)*loss g i (y i) h

def replace_sum_stmt : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α]
    (r : α → ℕ) (a : α) (z : ℕ),
    (∑ i, Function.update r a z i)+r a=(∑ i, r i)+z
theorem replace_sum : replace_sum_stmt := by
  intro α _ _ r a z
  have h : (∑ i, (Function.update r a z i + if i=a then r a else 0)) =
      ∑ i, (r i + if i=a then z else 0) := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i=a
    · subst i
      simp [add_comm]
    · simp [hi]
  simpa only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] using h

def replace_credit_stmt : Prop := ∀ {α Θ : Type} [Fintype α] [DecidableEq α]
    (g : Game α Θ) (r : α → ℕ) (y : α → ℝ) (h : Θ) (a : α) (z : ℕ) (v : ℝ),
    credit g (Function.update r a z) (Function.update y a v) h + r a*loss g a (y a) h =
      credit g r y h + z*loss g a v h
theorem replace_credit : replace_credit_stmt := by
  intro α Θ _ _ g r y h a z v
  have e : (∑ i, ((Function.update r a z i : ℝ)*
        loss g i (Function.update y a v i) h + if i=a then r a*loss g a (y a) h else 0)) =
      ∑ i, ((r i:ℝ)*loss g i (y i) h + if i=a then z*loss g a v h else 0) := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i=a
    · subst i
      simp [add_comm]
    · simp [hi]
  simpa only [credit, sum_add_distrib, sum_ite_eq', mem_univ, if_true] using e

def credit_nonnegative_stmt : Prop := ∀ {α Θ : Type} [Fintype α]
    (g : Game α Θ) (r : α → ℕ) (y : α → ℝ) (h : Θ), 0 ≤ credit g r y h
theorem credit_nonnegative : credit_nonnegative_stmt := by
  intro α Θ _ g r y h
  apply sum_nonneg
  intro i _
  unfold loss
  positivity

def stock_bound_stmt : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α]
    (r : α → ℕ) (a : α) (b z : ℕ), (∀ i, r i < b) → z < b →
    (∀ i, Function.update r a z i < b) ∧ (∑ i, r i) ≤ Fintype.card α*(b-1)
theorem stock_bound : stock_bound_stmt := by
  intro α _ _ r a b z hr hz
  constructor
  · intro i
    by_cases hi : i=a
    · subst i
      simpa using hz
    · simpa [hi] using hr i
  · have e : (∑ i, r i) ≤ ∑ _i : α, (b-1) :=
      sum_le_sum fun i _ => by have := hr i; omega
    simpa using e

def reserve_simulation_stmt : Prop := ∀ {α Θ : Type} [Fintype α]
    (g : Game α Θ) (n b m : ℕ) (r : α → ℕ) (y : α → ℝ) (u v : Θ → ℝ),
    0 < b → (∀ i, r i < b) →
    n+Fintype.card α*(b-1) ≤ m*b+∑ i, r i →
    (∀ h, b*v h+credit g r y h ≤ u h) →
    canForce g n u → canForce g m v
theorem reserve_simulation : reserve_simulation_stmt := by
  classical
  intro α Θ _ g n b
  induction n with
  | zero =>
    intro m r y u v hb _ _ h hv
    apply game_padding g m
    rw [canForce] at hv ⊢
    obtain ⟨a,ha⟩ := hv
    refine ⟨a,fun θ hθ => ?_⟩
    have hp : (0:ℝ) < b := by exact_mod_cast hb
    apply nonpos_of_mul_nonpos_right _ hp
    linarith [h θ, credit_nonnegative g r y θ, ha θ hθ]
  | succ n ih =>
    intro m r y u v hb hr hN h hv
    rw [canForce] at hv
    obtain ⟨a,ha⟩ := hv
    by_cases h0 : r a=0
    · obtain ⟨hb',hr'⟩ := stock_bound r a b (b-1) hr (by omega)
      cases m with
      | zero => simp only [Nat.zero_mul, zero_add] at hN; omega
      | succ m =>
        rw [canForce]
        refine ⟨a,fun z => ih m (Function.update r a (b-1)) (Function.update y a z)
          _ _ hb hb' ?_ ?_ (ha z)⟩
        · rw [Nat.succ_mul] at hN
          have e := replace_sum r a (b-1)
          omega
        · intro θ
          have e := replace_credit g r y θ a (b-1) z
          rw [h0, Nat.cast_zero, Nat.cast_sub hb, Nat.cast_one] at e
          linarith [h θ]
    · have hr' := (stock_bound r a b (r a-1) hr (by have := hr a; omega)).1
      refine ih m (Function.update r a (r a-1)) (Function.update y a (y a))
        _ _ hb hr' ?_ ?_ (ha (y a))
      · have e := replace_sum r a (r a-1)
        omega
      · intro θ
        have e := replace_credit g r y θ a (r a-1) (y a)
        rw [Nat.cast_sub (by omega : 1 ≤ r a), Nat.cast_one] at e
        linarith [h θ]

def finite_transfer_stmt : Prop := ∀ {α Θ : Type} [Fintype α]
    (g : Game α Θ) (n m : ℕ) (r : Θ → ℝ), 0 < n → Fintype.card α < m →
    feasible g n r → feasible g m (fun h => (1-(Fintype.card α:ℝ)/m)*r h)
theorem finite_transfer : finite_transfer_stmt := by
  intro α Θ _ g n m r hn hm hr
  let k := Fintype.card α
  have h : k < m := hm
  have hw := repeat_rate g n (m-k) r (by omega) hr
  apply reserve_simulation g (n*(m-k)) n m (fun _ => 0) (fun _ => 0) _ _ hn
    (fun _ => hn) _ _ hw
  · change n*(m-k)+k*(n-1) ≤ m*n + _
    have e : n*(m-k)+k*n=m*n := by
      rw [Nat.mul_comm n, ← Nat.add_mul, Nat.sub_add_cancel h.le]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.sub_le n 1)) _).trans
      (by rw [e]; omega)
  · intro θ
    have hmp : (0:ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
    change (n:ℝ)*(m*((1-(k:ℝ)/m)*r θ))+_ ≤ (↑(n*(m-k)):ℝ)*r θ
    simp only [credit, Nat.cast_zero, zero_mul, sum_const_zero, add_zero, Nat.cast_mul,
      Nat.cast_sub h.le]
    exact le_of_eq (by field_simp)

def closed_game_stmt : Prop := ∀ {α Θ : Type} [Fintype α] (g : Game α Θ) (n : ℕ),
    IsClosed {v | canForce g n v}
theorem closed_game : closed_game_stmt := by
  intro α Θ _ g n
  induction n with
  | zero =>
    simp only [canForce, Set.setOf_exists, Set.setOf_forall]
    apply isClosed_iUnion_of_finite
    intro a
    apply isClosed_iInter
    intro h
    exact isClosed_iInter fun _ => isClosed_le (continuous_apply h) continuous_const
  | succ n ih =>
    rw [show {v | canForce g (n+1) v} =
        ⋃ a, ⋂ y, {v | canForce g n (fun h => v h-loss g a y h)} by
          ext; simp [canForce]]
    apply isClosed_iUnion_of_finite
    intro a
    apply isClosed_iInter
    intro y
    exact ih.preimage (f := fun (v : Θ → ℝ) h => v h-loss g a y h)
      (continuous_pi fun h => (continuous_apply h).sub continuous_const)

def limitingRates {α Θ : Type} (g : Game α Θ) :=
  closure {r : Θ → ℝ | ∃ n : ℕ, 0 < n ∧ feasible g n r}

def exact_game_comparison_stmt : Prop := ∀ {α Θ : Type} [Fintype α]
    (g : Game α Θ) (m : ℕ), Fintype.card α < m → ∀ r : Θ → ℝ,
    (r ∈ limitingRates g → feasible g m (fun h => (1-(Fintype.card α:ℝ)/m)*r h)) ∧
    (feasible g m r → r ∈ limitingRates g)
theorem exact_game_comparison : exact_game_comparison_stmt := by
  intro α Θ _ g m hm r
  let f : (Θ → ℝ) → Θ → ℝ := fun z h => m*((1-(Fintype.card α:ℝ)/m)*z h)
  have hc : Continuous f := continuous_pi fun h =>
    continuous_const.mul (continuous_const.mul (continuous_apply h))
  have hsub : limitingRates g ⊆ f ⁻¹' {v | canForce g m v} := by
    apply closure_minimal _ ((closed_game g m).preimage hc)
    rintro z ⟨n,hn,hz⟩
    exact finite_transfer g n m z hn hm hz
  exact ⟨fun h => hsub h, fun hv => subset_closure ⟨m,Nat.zero_lt_of_lt hm,hv⟩⟩

/-! Finite witnesses for failure. At a fixed horizon, every initial
action needs only one refuting reply and a witness for the continuation. -/

def restricted {α Θ : Type} (g : Game α Θ) (S : Finset Θ) : Game α Θ :=
  ⟨g.value, fun a h => h ∈ S ∧ g.bad a h⟩

def restrict_game_stmt : Prop := ∀ {α Θ : Type} (g : Game α Θ)
    (n : ℕ) (v : Θ → ℝ) (S : Finset Θ),
    canForce g n v → canForce (restricted g S) n v
theorem restrict_game : restrict_game_stmt := by
  intro α Θ g n v S h
  induction n generalizing v with
  | zero =>
    rw [canForce] at h ⊢
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun θ ht => ha θ ht.2⟩
  | succ n ih =>
    rw [canForce] at h ⊢
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun y => ih _ (ha y)⟩

def obstruction_stmt : Prop := ∀ {α Θ : Type} [Fintype α] (g : Game α Θ)
    (n : ℕ) (v : Θ → ℝ), ¬canForce g n v →
    ∃ S : Finset Θ, S.card ≤ (Fintype.card α)^(n+1) ∧
      ∀ T : Finset Θ, S ⊆ T → ¬canForce (restricted g T) n v
theorem obstruction : obstruction_stmt := by
  classical
  intro α Θ _ g n
  induction n with
  | zero =>
    intro v h
    rw [canForce] at h
    push Not at h
    choose z hz using h
    refine ⟨univ.image z, ?_, ?_⟩
    · simpa using (card_image_le (f := z) (s := univ))
    · intro T hT hw
      rw [canForce] at hw
      obtain ⟨a,ha⟩ := hw
      exact (hz a).2.not_ge (ha (z a) ⟨hT (mem_image_of_mem z (mem_univ a)), (hz a).1⟩)
  | succ n ih =>
    intro v h
    rw [canForce] at h
    push Not at h
    choose y hy using h
    choose S hs using fun a => ih _ (hy a)
    refine ⟨univ.biUnion S, ?_, ?_⟩
    · calc
        _ ≤ ∑ a, (S a).card := card_biUnion_le
        _ ≤ ∑ _a : α, (Fintype.card α)^(n+1) := sum_le_sum (fun a _ => (hs a).1)
        _ = (Fintype.card α)^(n+1+1) := by
          rw [sum_const, card_univ, smul_eq_mul, pow_succ _ (n+1), mul_comm]
    · intro T hT hw
      rw [canForce] at hw
      obtain ⟨a,ha⟩ := hw
      exact (hs a).2 T (fun _ hi => hT (mem_biUnion.mpr ⟨a,mem_univ a,hi⟩)) (ha (y a))

def finite_criterion_stmt : Prop := ∀ {α Θ : Type} [Fintype α] (g : Game α Θ)
    (n : ℕ) (r : Θ → ℝ), feasible g n r ↔ ∀ S : Finset Θ,
    S.card ≤ (Fintype.card α)^(n+1) → feasible (restricted g S) n r
theorem finite_criterion : finite_criterion_stmt := by
  intro α Θ _ g n r
  constructor
  · exact fun h S _ => restrict_game g n _ S h
  · intro h
    by_contra hn
    obtain ⟨S,hs,ht⟩ := obstruction g n _ hn
    exact ht S (fun _ hi => hi) (h S hs)

/-! Smoothing sends the previous estimate to the game. Equation (41)
comes from completion of the square with the Gaussian density. -/

def smoothed (η e ξ : ℝ) : ℝ := (1-η)*e+η*ξ

def potential_square_stmt : Prop := ∀ η e ξ : ℝ, 0 < η →
  e^2/2+(smoothed η e ξ)^2/(2*η)-ξ^2/2 = e^2/(2*η)-(1-η)*(ξ-e)^2/2
theorem potential_square : potential_square_stmt := by
  intro η e ξ h
  unfold smoothed
  field_simp
  ring

def gaussian_density_stmt : Prop := ∀ η e ξ : ℝ, 0 < η → η < 1 →
  Real.exp (e^2/2+(smoothed η e ξ)^2/(2*η))*Real.exp (-(ξ^2/2)) =
    Real.exp (e^2/(2*η))*Real.exp (-((Real.sqrt (1-η)*(ξ-e))^2/2))
theorem gaussian_density : gaussian_density_stmt := by
  intro η e ξ h ht
  rw [← Real.exp_add, ← Real.exp_add, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.le),
      ← sub_eq_add_neg, ← sub_eq_add_neg, potential_square η e ξ h]

def smoothing_potential_stmt : Prop := ∀ {α : Type} [Fintype α] [DecidableEq α]
    (a : α) (x : α → ℝ) (η ξ : ℝ), 0 < η →
    let y := Function.update x a (smoothed η (x a) ξ)
    x a^2/2+(∑ i, y i^2)/(2*η)-ξ^2/2 =
      (∑ i, x i^2)/(2*η)-(1-η)*(ξ-x a)^2/2
theorem smoothing_potential : smoothing_potential_stmt := by
  intro α _ _ a x η ξ h y
  have e : (∑ i, y i^2) = (∑ i, x i^2) + (smoothed η (x a) ξ)^2 - (x a)^2 := by
    have h' : ∀ i, y i^2 = x i^2 + if i=a then (smoothed η (x a) ξ)^2 - (x a)^2 else 0 := by
      intro i
      by_cases hi : i=a
      · subst i
        simp [y]
      · simp [hi,y]
    simp_rw [h']
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
    ring
  rw [e, sub_div, add_div]
  linarith [potential_square η (x a) ξ h]

def initial_density_stmt : Prop := ∀ η z t : ℝ, 0 < η → 0 < t → 2 ≤ t*η →
  (z/Real.sqrt t)^2/(2*η)-z^2/2 ≤ -z^2/4
theorem initial_density : initial_density_stmt := by
  intro η z t h ht he
  rw [div_pow, Real.sq_sqrt ht.le]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg z)]

def potential_iteration_stmt : Prop := ∀ (p : ℕ → ℝ) (b : ℝ) (n : ℕ), 0 ≤ b →
  (∀ t < n, p (t+1) ≤ b*p t) → p n ≤ b^n*p 0
theorem potential_iteration : potential_iteration_stmt := by
  intro p b n h hh
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (hh n (by omega)).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi => hh i (by omega)) h)

def exponential_risk_stmt : Prop := ∀ (p : ℕ → ℝ) (a b r k R : ℝ) (m : ℕ), 0 ≤ b →
  p 0 ≤ a → (∀ t < m, p (t+1) ≤ b*p t) →
  R*Real.exp ((m-k)*r) ≤ p m → R ≤ a*b^m*Real.exp (-((m-k)*r))
theorem exponential_risk : exponential_risk_stmt := by
  intro p a b r k R m hb h0 h hR
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm a]
  exact hR.trans ((potential_iteration p b m hb h).trans
    (mul_le_mul_of_nonneg_left h0 (pow_nonneg hb m)))

def opponent_likelihood_stmt : Prop := ∀ μ m ξ : ℝ,
  ((m+ξ-μ)^2-ξ^2)/2 = (m-μ)^2/2 + (m-μ)*ξ
theorem opponent_likelihood : opponent_likelihood_stmt := by
  intro μ m ξ
  ring

def opponent_tilt_stmt : Prop := ∀ r x c b : ℝ, 0 < r → 0 < x →
  c < r → 2*Real.sqrt (r*x) ≤ b →
  x ≤ Real.sqrt (x/r)*b-(Real.sqrt (x/r))^2*c
theorem opponent_tilt : opponent_tilt_stmt := by
  intro r x c b hr hx hc hb
  have h := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (x/r))
  rw [mul_left_comm, ← Real.sqrt_mul (by positivity),
    show (x/r)*(r*x)=x^2 by field_simp, Real.sqrt_sq hx.le] at h
  rw [Real.sq_sqrt (by positivity)]
  have e : x/r*c ≤ x := by
    calc
      _ ≤ x/r*r := mul_le_mul_of_nonneg_left hc.le (by positivity)
      _ = x := div_mul_cancel₀ _ hr.ne'
  linarith

def opponent_union_stmt : Prop := ∀ {ι : Type} [Fintype ι]
  (q p z : ι → ℝ), 1/2 ≤ (∑ i, q i) →
  (∀ i, q i ≤ p i*Real.exp (z i)) →
  ∃ i, (1/2)*Real.exp (-(z i)) ≤ (Fintype.card ι:ℝ)*p i
theorem opponent_union : opponent_union_stmt := by
  intro ι _ q p z h hq
  have hn : Nonempty ι := by
    by_contra he
    haveI : IsEmpty ι := not_nonempty_iff.mp he
    norm_num at h
  by_contra! hbad
  have hp : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs (i : ι) : q i < 1/2/(Fintype.card ι:ℝ) := by
    rw [lt_div_iff₀ hp]
    have b := hbad i
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at b
    linarith [mul_le_mul_of_nonneg_right (hq i) hp.le]
  have t := sum_lt_sum_of_nonempty (s := (univ : Finset ι)) univ_nonempty (fun i _ => hs i)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne'] at t
  linarith

/-! Two labels. Counts differ by at most one at the maximizer, including
odd budgets. The three-label example has incompatible objectives. -/

def binary_variance_stmt : Prop := ∀ (d : ℝ) (a : ℕ → Bool) (n : ℕ), 0 < n →
  let f := fun i => if a i then d else 0
  let k := ((range n).filter (fun i => a i)).card
  (∑ i ∈ range n, (residual f i)^2) = d^2*k*(n-(k:ℝ))/n
theorem binary_variance : binary_variance_stmt := by
  intro d a n hn f k
  have t := residual_covariance f f n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : prefixSum f n = k*d := by
    unfold prefixSum f
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e : (∑ i ∈ range n, f i*f i)=k*(d*d) := by
    have hh : ∀ i, f i*f i=if a i then d*d else 0 := by
      intro i
      unfold f
      split <;> simp
    simp_rw [hh]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  unfold centeredPair at t
  rw [h,e] at t
  simp_rw [sq (residual f _)]
  rw [t]
  field_simp

def split_product_stmt : Prop := ∀ x y n : ℕ, x+y=n →
  x*y ≤ (n/2)*((n+1)/2)
theorem split_product : split_product_stmt := by
  intro x y n h
  have key (u v m : ℕ) (hu : u ≤ v) (he : u+v=m) :
      u*v ≤ (m/2)*((m+1)/2) := by
    have hs : m/2+(m+1)/2=m := by omega
    have hl : u ≤ m/2 := by omega
    have hr : m/2 ≤ v := by omega
    have hb : (u:ℝ)*v ≤ ((m/2:ℕ):ℝ)*(((m+1)/2:ℕ):ℝ) := by
      have hx : (u:ℝ) ≤ ((m/2:ℕ):ℝ) := by exact_mod_cast hl
      have hy : ((m/2:ℕ):ℝ) ≤ v := by exact_mod_cast hr
      have hz : (u:ℝ)+v=((m/2:ℕ):ℝ)+(((m+1)/2:ℕ):ℝ) := by exact_mod_cast he.trans hs.symm
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    exact_mod_cast hb
  rcases le_total x y with h'|h'
  · exact key x y n h' h
  · rw [mul_comm x]
    exact key y x n h' (by omega)

def binary_information_stmt : Prop := ∀ (d : ℝ) (a : ℕ → Bool) (n : ℕ), 0 < n →
  let f := fun i => if a i then d else 0
  (∑ i ∈ range n, (residual f i)^2) ≤ d^2*((n/2:ℕ):ℝ)*(((n+1)/2:ℕ):ℝ)/n
theorem binary_information : binary_information_stmt := by
  intro d a n hn
  have h := binary_variance d a n hn
  let k := ((range n).filter (fun i => a i)).card
  have hk : k ≤ n := (card_filter_le _ _).trans (card_range n).le
  have hprod : (k:ℝ)*((n:ℝ)-k) ≤ ((n/2:ℕ):ℝ)*(((n+1)/2:ℕ):ℝ) := by
    rw [← Nat.cast_sub hk]
    exact_mod_cast split_product k (n-k) n (by omega)
  dsimp only at h ⊢
  rw [h]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (sq_nonneg _)

def threshold_conflict_stmt : Prop := ∀ a p : ℝ, 0 < a → 0 ≤ p → p ≤ 1 →
  let u := Real.exp (-(a^2/4))
  let v := Real.exp (-(a^2))
  let q := p*(2*u)+(1-p)*(u+v)
  (2*u-q)+(q-(u+v)) = u-v ∧
    0 < u-v ∧ (q=2*u ↔ p=1) ∧ (q=u+v ↔ p=0)
theorem threshold_conflict : threshold_conflict_stmt := by
  intro a p ha _ _ u v q
  have h : v < u := Real.exp_lt_exp.mpr (by nlinarith)
  have eq : q=2*u ↔ (1-p)*(u-v)=0 := by unfold q; constructor <;> intro he <;> linarith
  have eq' : q=u+v ↔ p*(u-v)=0 := by unfold q; constructor <;> intro he <;> linarith
  refine ⟨by ring,sub_pos.mpr h,?_,?_⟩
  · rw [eq, mul_eq_zero, or_iff_left (sub_ne_zero.mpr (ne_of_gt h)), sub_eq_zero, eq_comm]
  · rw [eq', mul_eq_zero, or_iff_left (sub_ne_zero.mpr (ne_of_gt h))]

def two_thresholds_stmt : Prop := ∀ a u v p q : ℝ, 0 < a → a < 1 → 0 ≤ v → v ≤ u →
  0 ≤ p → 0 ≤ q → p+q ≤ 1 →
  a*p+q = a*(p+q)+(1-a)*q ∧
  (p+q ≤ u → q ≤ v → a*p+q ≤ a*u+v)
theorem two_thresholds : two_thresholds_stmt := by
  intro a u v p q ha _ _ _ _ hq _
  refine ⟨by ring,?_⟩
  intro h h'
  nlinarith [mul_le_mul_of_nonneg_left h ha.le]

/-! Signed overlaps of nested prefixes. A difference of two means is
already a case where unsigned tail squares do not give the right answer. -/

def invTime (n : ℕ) := 1/(n:ℝ)
def dropAt (n : ℕ) := invTime n - invTime (n+1)
def onTape (t j : ℕ) := if j<t then invTime t else 0

def tape_overlap_ordered_stmt : Prop := ∀ u v T : ℕ, 0 < u → u ≤ v → v ≤ T →
  (∑ j ∈ range T, onTape u j * onTape v j)=invTime v
theorem tape_overlap_ordered : tape_overlap_ordered_stmt := by
  intro u v T hu hv ht
  have e : ∀ j, onTape u j*onTape v j=if j<u then invTime u*invTime v else 0 := by
    intro j
    unfold onTape
    by_cases hj : j < u
    · rw [if_pos hj, if_pos (hj.trans_le hv), if_pos hj]
    · rw [if_neg hj, if_neg hj, zero_mul]
  have hf : (range T).filter (fun j => j<u)=range u := by
    ext j
    simp
    omega
  simp_rw [e]
  rw [← sum_filter, hf, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  have h : (0:ℝ)<u := by exact_mod_cast hu
  unfold invTime
  rw [mul_div_cancel₀ _ h.ne', one_mul]

def tape_overlap_stmt : Prop := ∀ u v T : ℕ, 0 < u → 0 < v → u ≤ T → v ≤ T →
  (∑ j ∈ range T, onTape u j * onTape v j)=invTime (max u v)
theorem tape_overlap : tape_overlap_stmt := by
  intro u v T hu hv ht ht'
  rcases le_total u v with h|h
  · rw [max_eq_right h]
    exact tape_overlap_ordered u v T hu h ht'
  · simp_rw [mul_comm (onTape u _) (onTape v _)]
    rw [max_eq_left h]
    exact tape_overlap_ordered v u T hv h ht

def drops_sum_stmt : Prop := ∀ u T : ℕ, u ≤ T →
  (∑ j ∈ Ico u T, dropAt j) = invTime u - invTime T
theorem drops_sum : drops_sum_stmt := by
  intro u T h
  have e := sum_Ico_sub (fun t => -invTime t) h
  simp only [neg_sub_neg] at e
  exact e

def drop_mono_stmt : Prop := ∀ v j : ℕ, 0 < v → v ≤ j →
    0 ≤ dropAt j ∧ dropAt j ≤ dropAt v ∧ dropAt v ≤ (invTime v)^2
theorem drop_mono : drop_mono_stmt := by
  intro v j hv h
  have e (t : ℕ) (ht : 0 < t) : dropAt t=1/((t:ℝ)*(t+1)) := by
    have hp : (0:ℝ) < t := by exact_mod_cast ht
    unfold dropAt invTime
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hj : (v:ℝ) ≤ j := by exact_mod_cast h
  have hj' := hv'.trans_le hj
  rw [e v hv, e j (hv.trans_le h)]
  unfold invTime
  rw [div_pow, one_pow]
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by nlinarith),
    one_div_le_one_div_of_le (by positivity) (by nlinarith)⟩

def overlap_removed_stmt : Prop := ∀ t s u T : ℕ, u ≤ t → u ≤ s → t ≤ T → s ≤ T →
  (∑ v ∈ Ico u T, if v<t ∨ v<s then dropAt v else 0) =
    invTime u - invTime (max t s)
theorem overlap_removed : overlap_removed_stmt := by
  intro t s u T ht _ ht' hs'
  rw [← sum_filter, ← drops_sum u (max t s) (by omega)]
  congr 1
  ext v
  simp
  omega

def square_by_pairs_stmt : Prop := ∀ {ι : Type} [Fintype ι]
  (x : ι → ℝ), (∑ i, x i)^2=∑ i, ∑ j, x i*x j
theorem square_by_pairs : square_by_pairs_stmt := by
  intro ι _ x
  rw [sq, sum_mul_sum]

def tapes_to_gram_stmt : Prop := ∀ {ι : Type} [Fintype ι]
    (t : ι → ℕ) (b : ι → ℝ) (T : ℕ), (∀ i, 0 < t i) → (∀ i, t i ≤ T) →
    (∑ j ∈ range T, (∑ i, b i*onTape (t i) j)^2) =
    ∑ i, ∑ l, b i*b l*invTime (max (t i) (t l))
theorem tapes_to_gram : tapes_to_gram_stmt := by
  intro ι _ t b T ht hT
  have e (j : ℕ) := square_by_pairs (fun i => b i*onTape (t i) j)
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [← tape_overlap (t i) (t l) T (ht i) (ht l) (hT i) (hT l), mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

def tailMass {ι : Type} [Fintype ι] (t : ι → ℕ) (b : ι → ℝ) (v : ℕ) :=
  ∑ i, if v<t i then b i else 0

def signedSaving (C H : ℝ) := 2*C*H-H^2

def both_early_stmt : Prop := ∀ {ι : Type} [Fintype ι]
    (t : ι → ℕ) (b : ι → ℝ) (v : ℕ),
    signedSaving (∑ i, b i) (tailMass t b v) =
      ∑ i, ∑ j, if v<t i ∨ v<t j then b i*b j else 0
theorem both_early : both_early_stmt := by
  intro ι _ t b v
  let a (i : ι) := b i-(if v<t i then b i else 0)
  have eq : signedSaving (∑ i, b i) (tailMass t b v) = (∑ i, b i)^2-(∑ i, a i)^2 := by
    unfold signedSaving tailMass a
    rw [sum_sub_distrib]
    ring
  rw [eq, square_by_pairs b, square_by_pairs a, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold a
  by_cases h : v < t i <;> by_cases h' : v < t j <;> simp [h,h']

def signed_variance_stmt : Prop := ∀ {ι : Type} [Fintype ι]
    (t : ι → ℕ) (b : ι → ℝ) (u T : ℕ), 0 < u →
    (∀ i, u ≤ t i) → (∀ i, t i ≤ T) →
    (∑ j ∈ range T, (∑ i, b i*onTape (t i) j)^2) =
      (∑ i, b i)^2*invTime u -
        ∑ v ∈ Ico u T, dropAt v * signedSaving (∑ i, b i) (tailMass t b v)
theorem signed_variance : signed_variance_stmt := by
  intro ι _ t b u T hu ht hT
  rw [tapes_to_gram t b T (fun i => hu.trans_le (ht i)) hT,
    square_by_pairs b]
  simp_rw [both_early t b, mul_sum]
  rw [sum_comm (s := Ico u T), sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := Ico u T), sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have e := overlap_removed (t i) (t j) u T (ht i) (ht j) (hT i) (hT j)
  have h : (∑ v ∈ Ico u T, dropAt v*(if v<t i ∨ v<t j then b i*b j else 0)) =
      (invTime u-invTime (max (t i) (t j)))*(b i*b j) := by
    rw [← e, sum_mul]
    exact sum_congr rfl (fun v _ => by split <;> simp)
  rw [h]
  ring

def direct_overlap_test_stmt : Prop :=
  (∑ j ∈ range 2, (onTape 1 j+onTape 2 j)^2)=5/2 ∧
  (∑ j ∈ range 2, (onTape 1 j-onTape 2 j)^2)=1/2 ∧
  signedSaving 0 (-1) = -1
theorem direct_overlap_test : direct_overlap_test_stmt := by
  norm_num [direct_overlap_test_stmt, onTape, invTime, sum_range_succ, signedSaving]

def signed_gain_stmt : Prop := ∀ C H : ℝ, signedSaving C H = C^2-(H-C)^2 ∧
    signedSaving (-C) (-H)=H*(2*C-H)
theorem signed_gain : signed_gain_stmt := by
  intro C H
  unfold signedSaving
  constructor <;> ring

/-! Chronological form of the signed identity, including rounds in which a
given label is not pulled. The terminal comparison lives at index m. -/

def moveTime (m : ℕ) (n : ℕ → ℕ) (i : Fin (m+1)) := n i
def moveMass (m : ℕ) (D : ℕ → ℝ) (i : Fin (m+1)) := D i - D (i.val+1)

def calendar_total_stmt : Prop := ∀ (m : ℕ) (D : ℕ → ℝ), D (m+1)=0 →
  (∑ i, moveMass m D i)=D 0
theorem calendar_total : calendar_total_stmt := by
  intro m D h
  unfold moveMass
  rw [Fin.sum_univ_eq_sum_range (fun i => D i-D (i+1)), sum_range_sub', h, sub_zero]

def calendar_tail_stmt : Prop := ∀ (n : ℕ → ℕ) (D : ℕ → ℝ) (m s : ℕ),
    Monotone n → s < m → n (s+1)=n s+1 → D (m+1)=0 →
    tailMass (moveTime m n) (moveMass m D) (n s) = D (s+1)
theorem calendar_tail : calendar_tail_stmt := by
  intro n D m s hn hs hp hd
  unfold tailMass moveTime moveMass
  rw [Fin.sum_univ_eq_sum_range (fun i => if n s<n i then D i-D (i+1) else 0), ← sum_filter]
  have e : (range (m+1)).filter (fun i => n s<n i) = Ico (s+1) (m+1) := by
    ext i
    rw [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hi,hl⟩
      exact ⟨by by_contra! h; exact hl.not_ge (hn (by omega)),hi⟩
    · rintro ⟨hl,hi⟩
      exact ⟨hi, by have := hn hl; omega⟩
  rw [e, sum_Ico_eq_sub _ (by omega : s+1 ≤ m+1), sum_range_sub', sum_range_sub', hd]
  ring

def clock_transfer_stmt : Prop := ∀ (n : ℕ → ℕ) (f : ℕ → ℝ) (m : ℕ),
    Monotone n → (∀ s < m, n (s+1)=n s ∨ n (s+1)=n s+1) →
    (∑ j ∈ Ico (n 0) (n m), f j) =
      ∑ s ∈ range m, if n (s+1)=n s+1 then f (n s) else 0
theorem clock_transfer : clock_transfer_stmt := by
  intro n f m hn h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih (fun s hs => h s (by omega))]
    rcases h m (by omega) with he|he
    · rw [he, if_neg (by omega : ¬n m=n m+1), add_zero]
    · rw [he, if_pos rfl, sum_Ico_succ_top (hn (Nat.zero_le m))]

def tapeFunctional (m : ℕ) (n : ℕ → ℕ) (D : ℕ → ℝ) (j : ℕ) :=
  ∑ i, moveMass m D i*onTape (moveTime m n i) j

def calendar_saving_stmt : Prop := ∀ (n : ℕ → ℕ) (D : ℕ → ℝ) (m : ℕ),
    0 < n 0 → Monotone n → (∀ s < m, n (s+1)=n s ∨ n (s+1)=n s+1) → D (m+1)=0 →
    (∑ j ∈ range (n m), (tapeFunctional m n D j)^2) =
      (D 0)^2*invTime (n 0) - ∑ s ∈ range m,
        if n (s+1)=n s+1 then dropAt (n s)*signedSaving (D 0) (D (s+1)) else 0
theorem calendar_saving : calendar_saving_stmt := by
  intro n D m h0 hn hp hd
  have e := signed_variance (moveTime m n) (moveMass m D) (n 0) (n m) h0
    (fun i => hn (Nat.zero_le _)) (fun i => hn (Nat.le_of_lt_succ i.isLt))
  rw [calendar_total m D hd, clock_transfer n _ m hn hp] at e
  unfold tapeFunctional
  rw [e]
  congr 1
  apply sum_congr rfl
  intro s hs
  by_cases hv : n (s+1)=n s+1
  · rw [if_pos hv, if_pos hv, calendar_tail n D m s hn (mem_range.mp hs) hv hd]
  · rw [if_neg hv, if_neg hv]

def tape_dot_stmt : Prop := ∀ (n : ℕ → ℕ) (D z : ℕ → ℝ) (m : ℕ),
    Monotone n →
    (∑ j ∈ range (n m), tapeFunctional m n D j*z j) =
      ∑ s ∈ range (m+1), (D s-D (s+1))*(prefixSum z (n s)*invTime (n s))
theorem tape_dot : tape_dot_stmt := by
  intro n D z m hn
  unfold tapeFunctional
  simp_rw [sum_mul]
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have h := hn (Nat.le_of_lt_succ i.isLt)
  have he : (range (n m)).filter (fun j => j<n i.val)=range (n i.val) := by
    ext j
    simp
    omega
  unfold moveTime moveMass onTape prefixSum
  simp only [mul_ite, mul_zero, ite_mul, zero_mul]
  rw [← sum_filter, he, sum_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-! Accounting on cumulative clocks. An inverse-time difference is a
nonnegative saving. Taking the minimum of two clocks charges simultaneous
increments at the more expensive clock. -/

def saving (n : ℕ → ℕ) (s : ℕ) := invTime (n s)-invTime (n (s+1))
def stepClock (n : ℕ → ℕ) (m : ℕ) :=
  0 < n 0 ∧ Monotone n ∧ ∀ s < m, n (s+1)=n s ∨ n (s+1)=n s+1

def inv_order_stmt : Prop := ∀ u v : ℕ, 0 < u → u ≤ v → invTime v ≤ invTime u
theorem inv_order : inv_order_stmt := by
  intro u v hu h
  exact one_div_le_one_div_of_le (by exact_mod_cast hu) (by exact_mod_cast h)

def saving_nonneg_stmt : Prop := ∀ (n : ℕ → ℕ) (s : ℕ), 0 < n 0 → Monotone n → 0 ≤ saving n s
theorem saving_nonneg : saving_nonneg_stmt := by
  intro n s hp hn
  exact sub_nonneg.mpr (inv_order _ _ (hp.trans_le (hn (Nat.zero_le s))) (hn (by omega)))

def saving_range_stmt : Prop := ∀ (n : ℕ → ℕ) (m : ℕ),
    (∑ s ∈ range m, saving n s) = invTime (n 0)-invTime (n m)
theorem saving_range : saving_range_stmt := by
  intro n m
  exact sum_range_sub' (fun s => invTime (n s)) m

def tick_stmt : Prop := ∀ (n : ℕ → ℕ) (s m : ℕ), stepClock n m → s<m →
    saving n s = if n (s+1)=n s+1 then dropAt (n s) else 0
theorem tick : tick_stmt := by
  intro n s m h hs
  unfold saving
  rcases h.2.2 s hs with he|he
  · rw [he, if_neg (by omega : ¬n s=n s+1), sub_self]
  · rw [he, if_pos rfl]
    rfl

def clock_variance_stmt : Prop := ∀ (n : ℕ → ℕ) (D : ℕ → ℝ) (m : ℕ),
    stepClock n m → D (m+1)=0 →
    (∑ j ∈ range (n m), (tapeFunctional m n D j)^2) =
      (D 0)^2*invTime (n 0) -
        ∑ s ∈ range m, saving n s*signedSaving (D 0) (D (s+1))
theorem clock_variance : clock_variance_stmt := by
  intro n D m h hd
  rw [calendar_saving n D m h.1 h.2.1 h.2.2 hd]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [tick n s m h (mem_range.mp hs)]
  split <;> simp

def early_clock_stmt : Prop := ∀ (a b : ℕ → ℕ) (s m : ℕ),
    stepClock a m → stepClock b m → s < m → a s ≤ b s →
    a s < a (s+1) → saving b s ≤ saving a s
theorem early_clock : early_clock_stmt := by
  intro a b s m ha hb hs he h
  rw [tick a s m ha hs, if_pos (by have := ha.2.2 s hs; omega :
    a (s+1)=a s+1), tick b s m hb hs]
  have h' := ha.1.trans_le (ha.2.1 (Nat.zero_le s))
  split
  · exact (drop_mono (a s) (b s) h' he).2.1
  · exact (drop_mono (a s) (a s) h' le_rfl).1

def minimum_clock_stmt : Prop := ∀ (a b : ℕ → ℕ) (m : ℕ),
    stepClock a m → stepClock b m → stepClock (fun s => min (a s) (b s)) m
theorem minimum_clock : minimum_clock_stmt := by
  intro a b m ha hb
  refine ⟨lt_min ha.1 hb.1, fun i j hij => min_le_min (ha.2.1 hij) (hb.2.1 hij), ?_⟩
  intro s h
  have h1 := ha.2.2 s h
  have h2 := hb.2.2 s h
  dsimp
  omega

def joint_saving_stmt : Prop := ∀ (a b : ℕ → ℕ) (s m : ℕ),
    stepClock a m → stepClock b m → s < m → a s < a (s+1) →
    saving b s ≤ saving (fun j => min (a j) (b j)) s
theorem joint_saving : joint_saving_stmt := by
  intro a b s m ha hb hs h
  have hm := minimum_clock a b m ha hb
  rcases hb.2.2 s hs with h'|h'
  · rw [show saving b s=0 by unfold saving; rw [h', sub_self]]
    exact saving_nonneg _ s hm.1 hm.2.1
  · exact early_clock _ _ _ m hm hb hs (min_le_right _ _) (by omega)

def cost_per_exception_stmt : Prop := ∀ (n : ℕ → ℕ) (m s : ℕ),
    stepClock n m → s < m → saving n s ≤ (invTime (n 0))^2
theorem cost_per_exception : cost_per_exception_stmt := by
  intro n m s h hs
  rw [tick n s m h hs]
  split
  · have ht := (drop_mono (n 0) (n s) h.1 (h.2.1 (Nat.zero_le s))).2
    exact ht.1.trans ht.2
  · exact sq_nonneg _

def weighted_clock_stmt : Prop := ∀ (a b : ℕ → ℕ) (c : ℕ → ℝ) (m : ℕ),
    0 < b 0 → a 0=b 0 → Monotone b → (∀ i ≤ m, b i ≤ a i) →
    (∀ i ≤ m, 0 ≤ c i) → (∀ i < m, c (i+1) ≤ c i) →
    (∑ i ∈ range m, saving b i*c i) ≤ ∑ i ∈ range m, saving a i*c i
theorem weighted_clock : weighted_clock_stmt := by
  intro a b c m hb he hb' h hc hdec
  let d (i : ℕ) := invTime (b i)-invTime (a i)
  have hd (i : ℕ) (hi : i ≤ m) : 0 ≤ d i :=
    sub_nonneg.mpr (inv_order _ _ (hb.trans_le (hb' (Nat.zero_le _))) (h i hi))
  have e : (∑ i ∈ range m, (saving b i*c i-saving a i*c i)) ≤
      ∑ i ∈ range m, (d i*c i-d (i+1)*c (i+1)) := by
    apply sum_le_sum
    intro i hi
    have h' := mem_range.mp hi
    have t := mul_le_mul_of_nonneg_left (hdec i h') (hd (i+1) h')
    unfold d at t ⊢
    unfold saving
    linarith
  rw [sum_sub_distrib, sum_range_sub' (fun j => d j*c j)] at e
  have z : d 0=0 := by unfold d; rw [he,sub_self]
  rw [z] at e
  linarith [mul_nonneg (hd m le_rfl) (hc m le_rfl)]

def retained (b D : ℝ) : ℝ := if D=0 then 0 else b
def surplus (b D : ℝ) : ℝ := D-retained b D
def extraClock (a b : ℕ → ℕ) := fun s => min (a s) (b s)

def retained_split_stmt : Prop := ∀ b D : ℝ,
    signedSaving b D = (retained b D)^2 - (surplus b D)^2
theorem retained_split : retained_split_stmt := by
  intro b D
  by_cases h : D=0
  · simp [h, signedSaving, surplus, retained]
  · simp only [surplus, retained, if_neg h]
    exact (signed_gain b D).1

def credit_survivor_stmt : Prop := ∀ (a b : ℕ → ℕ) (x D : ℝ) (m s : ℕ),
    stepClock a m → stepClock b m → s < m →
    D ≠ 0 → a s ≤ b s → a s < a (s+1) →
    saving b s*x^2 ≤ saving a s*(retained x D)^2
theorem credit_survivor : credit_survivor_stmt := by
  intro a b x D m s ha hb hs hd hle h
  rw [retained, if_neg hd]
  exact mul_le_mul_of_nonneg_right (early_clock a b s m ha hb hs hle h) (sq_nonneg _)

def surplus_cost_stmt : Prop := ∀ (a f : ℕ → ℕ) (x D : ℝ) (m s : ℕ),
    stepClock a m → stepClock f m → s < m →
    (a s < a (s+1) → D ≠ 0 → D ≠ x → f s ≤ a s ∧ f s < f (s+1)) →
    saving a s*(surplus x D)^2 ≤ saving f s*(surplus x D)^2
theorem surplus_cost : surplus_cost_stmt := by
  intro a f x D m s ha hf hs h
  by_cases z : D=0
  · simp [surplus,retained,z]
  by_cases e : D=x
  · have p : retained x D=x := if_neg z
    rw [surplus,p,e,sub_self]
    simp
  rcases ha.2.2 s hs with he|he
  · rw [show saving a s=0 by unfold saving; rw [he,sub_self], zero_mul]
    exact mul_nonneg (saving_nonneg f s hf.1 hf.2.1) (sq_nonneg _)
  · obtain ⟨h1,h2⟩ := h (by omega) z e
    exact mul_le_mul_of_nonneg_right (early_clock f a s m hf ha hs h1 h2) (sq_nonneg _)

def comparison_budget_stmt : Prop := ∀ (a w f r : ℕ → ℕ) (x D E : ℝ) (m s : ℕ),
    stepClock a m → stepClock w m → stepClock f m → stepClock r m → s < m →
    0 ≤ E →
    (w s < w (s+1) → (D ≠ 0 ∧ a s ≤ w s ∧ a s < a (s+1)) ∨
        r s < r (s+1) ∨ (invTime (w 0))^2 ≤ E) →
    (a s < a (s+1) → D ≠ 0 → D ≠ x → f s ≤ a s ∧ f s < f (s+1)) →
    saving w s*x^2 ≤ saving a s*signedSaving x D + saving (extraClock r w) s*x^2 +
      E*x^2 + saving f s*(surplus x D)^2
theorem comparison_budget : comparison_budget_stmt := by
  intro a w f r x D E m s ha hw hf hr hs hE hwit hsur
  have h := surplus_cost a f x D m s ha hf hs hsur
  have hh := minimum_clock r w m hr hw
  have h0 := mul_nonneg (saving_nonneg a s ha.1 ha.2.1) (sq_nonneg (retained x D))
  have h1 := mul_nonneg (saving_nonneg (extraClock r w) s hh.1 hh.2.1) (sq_nonneg x)
  have h2 := mul_nonneg hE (sq_nonneg x)
  rw [retained_split x D]
  rcases hw.2.2 s hs with e|e
  · rw [show saving w s=0 by unfold saving; rw [e,sub_self]]
    linarith
  rcases hwit (by omega) with ⟨hd,hle,hi⟩|hwin|hbad
  · linarith [credit_survivor a w x D m s ha hw hs hd hle hi]
  · have h3 : saving w s ≤ saving (extraClock r w) s := joint_saving r w s m hr hw hs hwin
    linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg x)]
  · linarith [mul_le_mul_of_nonneg_right
      ((cost_per_exception w m s hw hs).trans hbad) (sq_nonneg x)]

def excess_square_stmt : Prop := ∀ {ι : Type} [Fintype ι] (b D : ι → ℝ) (l : ℝ),
    (∀ i, 0 ≤ b i) → (∀ i, D i=0 ∨ b i ≤ D i) →
    (∃ i, D i ≠ 0 ∧ l ≤ b i) →
    (∑ i, (surplus (b i) (D i))^2) ≤ ((∑ i, D i)-l)^2
theorem excess_square : excess_square_stmt := by
  intro ι _ b D l hb hd h
  obtain ⟨a,ha,hle⟩ := h
  have hp (i : ι) : 0 ≤ surplus (b i) (D i) := by
    unfold surplus retained
    split
    · rename_i he
      rw [he,sub_self]
    · rename_i he
      exact sub_nonneg.mpr ((hd i).resolve_left he)
  have hk (i : ι) : 0 ≤ retained (b i) (D i) := by
    unfold retained
    split
    · exact le_rfl
    · exact hb i
  have hsum : l ≤ ∑ i, retained (b i) (D i) := by
    have e := single_le_sum (f := fun i => retained (b i) (D i))
      (fun i _ => hk i) (mem_univ a)
    have ea : retained (b a) (D a)=b a := if_neg ha
    exact (hle.trans ea.ge).trans e
  apply (sum_sq_le_sq_sum_of_nonneg (fun i _ => hp i)).trans
  apply pow_le_pow_left₀ (sum_nonneg (fun i _ => hp i))
  unfold surplus
  rw [sum_sub_distrib]
  linarith

/-! A certificate records local comparisons of counts and masses, rather
than a bound on its variance. The next results derive the variance charge
from those local conditions. r is the winner clock, f counts full rounds,
a and w are actual and virtual clocks. D excludes the winner. -/

structure Routing (ι : Type) [Fintype ι] (m : ℕ) where
  r : ℕ → ℕ
  f : ℕ → ℕ
  a : ι → ℕ → ℕ
  w : ι → ℕ → ℕ
  b : ι → ℝ
  D : ι → ℕ → ℝ
  l : ℝ
  expansions : Finset ℕ
  hr : stepClock r m
  hf : stepClock f m
  ha : ∀ i, stepClock (a i) m
  hw : ∀ i, stepClock (w i) m
  f0 : f 0=r 0
  a0 : ∀ i, a i 0=r 0
  w0 : ∀ i, w i 0=r 0
  hfLe : ∀ s ≤ m, f s ≤ r s
  hsimplex : simplex b
  hl : 0 ≤ l
  hsmall : (∑ i, b i^2) ≤ 2*l-l^2
  initD : ∀ i, D i 0=b i
  endD : ∀ i, D i (m+1)=0
  hactive : ∀ i s, s ≤ m → D i s=0 ∨ b i ≤ D i s
  hstay : ∀ s ≤ m, ∃ i, D i s ≠ 0 ∧ l ≤ b i
  decreasing : ∀ s < m, (∑ i, D i (s+1)) ≤ ∑ i, D i s
  virtual : ∀ i s, s < m → w i s < w i (s+1) →
    (D i (s+1) ≠ 0 ∧ a i s ≤ w i s ∧ a i s < a i (s+1)) ∨
    r s < r (s+1) ∨ s ∈ expansions
  raised : ∀ i s, s < m → a i s < a i (s+1) → D i (s+1) ≠ 0 → D i (s+1) ≠ b i →
    f s ≤ a i s ∧ f s < f (s+1)

section

variable {ι : Type} [Fintype ι] {m : ℕ}

def magnitude (c : Routing ι m) (s : ℕ) := ∑ i, c.D i s
def budget (c : Routing ι m) (s : ℕ) :=
  if s ∈ c.expansions then (invTime (c.r 0))^2 else 0
def reserve (c : Routing ι m) (s : ℕ) :=
  (magnitude c (min (s+1) m)-c.l)^2
def payment (c : Routing ι m) (i : ι) (s : ℕ) :=
  saving (c.a i) s*signedSaving (c.b i) (c.D i (s+1))

def magnitude_limits_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m) (s : ℕ), s ≤ m → c.l ≤ magnitude c s ∧ magnitude c s ≤ 1
theorem magnitude_limits : magnitude_limits_stmt := by
  intro ι _ m c s hs
  have h (i : ι) : 0 ≤ c.D i s := by
    rcases c.hactive i s hs with e|e
    · exact e.ge
    · exact (c.hsimplex.1 i).trans e
  obtain ⟨a,ha,hb⟩ := c.hstay s hs
  constructor
  · exact (hb.trans ((c.hactive a s hs).resolve_left ha)).trans
      (single_le_sum (fun i _ => h i) (mem_univ a))
  · clear h ha hb
    induction s with
    | zero =>
      unfold magnitude
      simp_rw [c.initD]
      exact c.hsimplex.2.le
    | succ s ih => exact (c.decreasing s hs).trans (ih (by omega))

def reserve_decreases_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m) (s : ℕ), s < m → reserve c (s+1) ≤ reserve c s
theorem reserve_decreases : reserve_decreases_stmt := by
  intro ι _ m c s hs
  unfold reserve
  rw [min_eq_left (by omega : s+1 ≤ m)]
  by_cases h : s+1 < m
  · rw [min_eq_left (by omega : s+1+1 ≤ m)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (magnitude_limits c _ h).1)
      (sub_le_sub (c.decreasing _ h) le_rfl) _
  · rw [min_eq_right (by omega : m ≤ s+1+1), show s+1=m by omega]

def winner_allowance_stmt : Prop := ∀ R l H : ℝ, l ≤ R → R ≤ 1 → H ≤ 2*l-l^2 →
    H + (R-l)^2 ≤ signedSaving (-1) (-R)
theorem winner_allowance : winner_allowance_stmt := by
  intro R l H h k e
  unfold signedSaving
  nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h)]

def surplus_allowance_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m) (s : ℕ), s < m →
    (∑ i, (surplus (c.b i) (c.D i (s+1)))^2) ≤ reserve c s
theorem surplus_allowance : surplus_allowance_stmt := by
  intro ι _ m c s hs
  unfold reserve
  rw [min_eq_left (by omega : s+1 ≤ m)]
  exact excess_square _ (fun i => c.D i (s+1)) _ c.hsimplex.1
    (fun i => c.hactive i (s+1) hs) (c.hstay (s+1) hs)

def joint_budget_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m) (i : ι),
    (∑ s ∈ range m, saving (extraClock c.r (c.w i)) s) ≤
      ∑ s ∈ range m, saving c.r s
theorem joint_budget : joint_budget_stmt := by
  intro ι _ m c i
  rw [saving_range, saving_range]
  unfold extraClock
  rw [c.w0,min_self]
  have h := minimum_clock _ _ m c.hr (c.hw i)
  exact sub_le_sub le_rfl (inv_order _ _ (h.1.trans_le (h.2.1 (Nat.zero_le m))) (min_le_left _ _))

def fullCost (c : Routing ι m) (i : ι) (s : ℕ) :=
  saving c.f s*(surplus (c.b i) (c.D i (s+1)))^2

def priceByArm (c : Routing ι m) (i : ι) :=
  (c.b i)^2*invTime (c.w i m)

def column_budget_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m) (i : ι),
    (c.b i)^2*invTime (c.r 0) - (∑ s ∈ range m, payment c i s) ≤
      priceByArm c i + ((∑ s ∈ range m, saving c.r s)+(∑ s ∈ range m, budget c s))*c.b i^2
      + (∑ s ∈ range m, fullCost c i s)
theorem column_budget : column_budget_stmt := by
  intro ι _ m c i
  have hlocal (s : ℕ) (hs : s ∈ range m) :
      saving (c.w i) s*c.b i^2 ≤ payment c i s + saving (extraClock c.r (c.w i)) s*c.b i^2
        + budget c s*c.b i^2 + fullCost c i s := by
    have hs' := mem_range.mp hs
    apply comparison_budget _ _ _ _ _ _ _ m s (c.ha i) (c.hw i) c.hf c.hr hs' _
      _ (c.raised i s hs')
    · unfold budget
      split <;> positivity
    · intro hw
      rcases c.virtual i s hs' hw with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right
        rw [budget, if_pos h, c.w0]
  have e := sum_le_sum hlocal
  rw [← sum_mul, saving_range, c.w0, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_mul, ← sum_mul] at e
  unfold priceByArm
  linarith only [e, mul_le_mul_of_nonneg_right (joint_budget c i) (sq_nonneg (c.b i))]

def expansion_cost_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m), (∑ s ∈ range m, budget c s) ≤ c.expansions.card*(invTime (c.r 0))^2
theorem expansion_cost : expansion_cost_stmt := by
  intro ι _ m c
  unfold budget
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : (range m).filter (fun s => s ∈ c.expansions) ⊆ c.expansions :=
    fun _ hs => (mem_filter.mp hs).2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card h) (sq_nonneg _)

def winner_cost_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m),
    (∑ s ∈ range m, saving c.r s)*(∑ i, c.b i^2) +
      (∑ i, ∑ s ∈ range m, fullCost c i s) ≤
      ∑ s ∈ range m, saving c.r s*signedSaving (-1) (-(magnitude c (s+1)))
theorem winner_cost : winner_cost_stmt := by
  intro ι _ m c
  have h1 : (∑ i, ∑ s ∈ range m, fullCost c i s) ≤
      ∑ s ∈ range m, saving c.f s*reserve c s := by
    rw [sum_comm]
    apply sum_le_sum
    intro s hs
    unfold fullCost
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (surplus_allowance c s (mem_range.mp hs))
      (saving_nonneg c.f s c.hf.1 c.hf.2.1)
  have h2 := weighted_clock c.r c.f (reserve c) m c.hf.1 c.f0.symm c.hf.2.1 c.hfLe
    (fun _ _ => sq_nonneg _) (reserve_decreases c)
  apply (add_le_add le_rfl (h1.trans h2)).trans
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  rw [← mul_add, reserve, min_eq_left (mem_range.mp hs : s+1 ≤ m)]
  have he := magnitude_limits c (s+1) (mem_range.mp hs)
  exact mul_le_mul_of_nonneg_left (winner_allowance _ _ _ he.1 he.2 c.hsmall)
    (saving_nonneg c.r s c.hr.1 c.hr.2.1)

def tapeEnergy (n : ℕ → ℕ) (D : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range (n j), tapeFunctional j n D i ^ 2

def routedNorm (c : Routing ι m) :=
  tapeEnergy c.r (fun j => -magnitude c j) m +
  ∑ i, tapeEnergy (c.a i) (c.D i) m

def routed_variance_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m),
  routedNorm c ≤ invTime (c.r 0)+(∑ i, priceByArm c i)+c.expansions.card*(invTime (c.r 0))^2
theorem routed_variance : routed_variance_stmt := by
  intro ι _ m c
  have he (i : ι) : tapeEnergy (c.a i) (c.D i) m =
      c.b i^2*invTime (c.r 0) - ∑ s ∈ range m, payment c i s := by
    unfold tapeEnergy payment
    rw [clock_variance (c.a i) (c.D i) m (c.ha i) (c.endD i), c.initD, c.a0]
  have hzero : -magnitude c (m+1)=0 := by
    unfold magnitude
    simp [c.endD]
  have h1 : magnitude c 0=1 := by
    unfold magnitude
    simp_rw [c.initD]
    exact c.hsimplex.2
  have hs := sum_le_sum (s := (univ : Finset ι)) (fun i _ => column_budget c i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
  have hb : (∑ i, c.b i^2) ≤ 1 := c.hsmall.trans (by nlinarith [sq_nonneg (c.l-1)])
  have h0 : 0 ≤ ∑ s ∈ range m, budget c s := by
    apply sum_nonneg
    intro s _
    unfold budget
    split <;> positivity
  have h2 := mul_le_mul_of_nonneg_left hb h0
  unfold routedNorm
  simp_rw [he]
  unfold tapeEnergy
  rw [clock_variance c.r (fun j => -magnitude c j) m c.hr hzero, h1]
  linarith only [hs, h2, winner_cost c, expansion_cost c]

def observed (n : ℕ → ℕ) (z : ℕ → ℝ) (g : ℝ) (s : ℕ) :=
  prefixSum z (n s)*invTime (n s)-g

def transfer (n : ℕ → ℕ) (D z : ℕ → ℝ) (g : ℝ) (s : ℕ) :=
  (D s-D (s+1))*observed n z g s

def oneMean (m : ℕ) (n : ℕ → ℕ) (D z : ℕ → ℝ) :=
  ∑ j ∈ range (n m), tapeFunctional m n D j*z j

def leaderWeight (c : Routing ι m) (s : ℕ) := -magnitude c s
def functional (c : Routing ι m) (z : ℕ → ℝ) (Z : ι → ℕ → ℝ) :=
  oneMean m c.r (leaderWeight c) z + ∑ i, oneMean m (c.a i) (c.D i) (Z i)
def pathCost (c : Routing ι m) (z : ℕ → ℝ) (Z : ι → ℕ → ℝ) :=
  (∑ j ∈ range (c.r m), (z j)^2) + ∑ i, ∑ j ∈ range (c.a i m), (Z i j)^2
def comparisons (c : Routing ι m) (z : ℕ → ℝ) (Z : ι → ℕ → ℝ) (g : ι → ℝ) :=
  ∀ s ≤ m, 0 ≤ transfer c.r (leaderWeight c) z 0 s +
    ∑ i, transfer (c.a i) (c.D i) (Z i) (g i) s

def telescope_means_stmt : Prop := ∀ (m : ℕ) (n : ℕ → ℕ) (D z : ℕ → ℝ) (g : ℝ),
    Monotone n → D (m+1)=0 →
    (∑ s ∈ range (m+1), transfer n D z g s) = oneMean m n D z - D 0*g
theorem telescope_means : telescope_means_stmt := by
  intro m n D z g h hd
  unfold transfer observed oneMean
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, sum_range_sub', hd, sub_zero, tape_dot n D z m h]

def path_signal_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m) (z : ℕ → ℝ) (Z : ι → ℕ → ℝ) (g : ι → ℝ),
    comparisons c z Z g → (∑ i, c.b i*g i) ≤ functional c z Z
theorem path_signal : path_signal_stmt := by
  intro ι _ m c z Z g h
  have h0 : leaderWeight c (m+1)=0 := by simp [leaderWeight, magnitude, c.endD]
  have he (i : ι) := telescope_means m _ _ (Z i) (g i) (c.ha i).2.1 (c.endD i)
  have t := sum_nonneg (s := range (m+1)) (fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_add_distrib, telescope_means m c.r _ z 0 c.hr.2.1 h0, sum_comm] at t
  simp_rw [he, c.initD, sum_sub_distrib] at t
  unfold functional
  linarith

def tape_square_bound_stmt : Prop := ∀ (m : ℕ) (n : ℕ → ℕ) (D z : ℕ → ℝ) (x : ℝ),
    2*x*oneMean m n D z ≤ x^2*tapeEnergy n D m+(∑ j ∈ range (n m), z j^2)
theorem tape_square_bound : tape_square_bound_stmt := by
  intro m n D z x
  unfold oneMean tapeEnergy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (x*tapeFunctional m n D i-z i)]

def path_square_bound_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m) (z : ℕ → ℝ) (Z : ι → ℕ → ℝ) (x : ℝ),
    2*x*functional c z Z ≤ x^2*routedNorm c+pathCost c z Z
theorem path_square_bound : path_square_bound_stmt := by
  intro ι _ m c z Z x
  have hw := tape_square_bound m c.r (leaderWeight c) z x
  have hi := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    tape_square_bound m (c.a i) (c.D i) (Z i) x)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hi
  unfold functional routedNorm pathCost
  unfold leaderWeight at *
  linarith only [hw,hi]

def observation_cost_stmt : Prop := ∀ {ι : Type} [Fintype ι] {m : ℕ}
    (c : Routing ι m) (z : ℕ → ℝ) (Z : ι → ℕ → ℝ) (g : ι → ℝ) (H V : ℝ),
    0 ≤ H → 0 < V → H ≤ (∑ i, c.b i*g i) →
    invTime (c.r 0)+(∑ i, priceByArm c i)+c.expansions.card*(invTime (c.r 0))^2 ≤ V →
    comparisons c z Z g → H^2/V ≤ pathCost c z Z
theorem observation_cost : observation_cost_stmt := by
  intro ι _ m c z Z g H V hH hV hgap hv h
  have e1 := mul_le_mul_of_nonneg_left (hgap.trans (path_signal c z Z g h))
    (show 0 ≤ 2*(H/V) by positivity)
  have e2 := path_square_bound c z Z (H/V)
  have e3 := mul_le_mul_of_nonneg_left ((routed_variance c).trans hv) (sq_nonneg (H/V))
  calc
    H^2/V = 2*(H/V)*H-(H/V)^2*V := by field_simp; ring
    _ ≤ _ := by linarith only [e1,e2,e3]

end

/-! The price recursion. For one contact, t is the new allocation, v the
earlier allocations, y the displacement, g the competing gaps and b the
supporting direction. -/

def levelCost {ι : Type} [Fintype ι] (v g : ι → ℝ) (t y : ℝ) :=
  t*y^2 + ∑ i, v i*(g i-y)^2

def supporting_sum_stmt : Prop := ∀ {ι : Type} [Fintype ι]
    (v g b : ι → ℝ) (t y : ℝ), 0 < t → 0 < y →
    (∀ i, v i*(g i-y)=t*y*b i) →
    (∑ i, v i*g i)=(t+∑ i, v i)*y → (∑ i, b i)=1
theorem supporting_sum : supporting_sum_stmt := by
  intro ι _ v g b t y ht hy he h
  have e := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum] at e
  apply mul_left_cancel₀ (mul_pos ht hy).ne'
  linarith

def support_length_stmt : Prop := ∀ {ι : Type} [Fintype ι]
    (v g b : ι → ℝ) (t y : ℝ), 0 < t → 0 < y → (∀ i, 0 < v i) →
    (∀ i, v i*(g i-y)=t*y*b i) →
    (∑ i, b i)=1 → levelCost v g t y=1 →
    (∑ i, b i*g i)^2 = 1/t+∑ i, b i^2/v i
theorem support_length : support_length_stmt := by
  intro ι _ v g b t y ht hy hv he hs hc
  have e₁ (i : ι) : v i*(g i-y)^2=(t*y)^2*(b i^2/v i) := by
    rw [← mul_div_assoc, ← mul_pow, ← he i]
    have h := hv i
    field_simp
  have e₂ (i : ι) : b i*g i=b i*y+t*y*(b i^2/v i) := by
    have h := hv i
    field_simp
    linear_combination b i * he i
  unfold levelCost at hc
  simp_rw [e₁, ← mul_sum] at hc
  simp_rw [e₂, sum_add_distrib, ← mul_sum, ← sum_mul, hs, one_mul]
  have h : 1/t+(∑ i, b i^2/v i)=1/(t*y)^2 := by
    field_simp
    linarith
  have h' : y+t*y*(∑ i, b i^2/v i)=1/(t*y) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [h', h, div_pow, one_pow]

def contact_optimal_stmt : Prop := ∀ {ι : Type} [Fintype ι]
    (v g b z : ι → ℝ) (t y w : ℝ), 0 < t → 0 < y →
    (∀ i, v i*(g i-y)=t*y*b i) → (∑ i, b i)=1 →
    (∑ i, b i*g i) ≤ (∑ i, b i*z i) →
    levelCost v g t y + t*(w-y)^2 + (∑ i, v i*((z i-w)-(g i-y))^2) ≤ levelCost v z t w
theorem contact_optimal : contact_optimal_stmt := by
  intro ι _ v g b z t y w ht hy he hs hz
  have e (i : ι) : v i*(z i-w)^2=
      v i*(g i-y)^2+v i*((z i-w)-(g i-y))^2+
      2*t*y*(b i*z i-b i*g i-b i*(w-y)) := by
    linear_combination 2*(z i-w-(g i-y)) * he i
  unfold levelCost
  simp_rw [e, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, hs]
  linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*t*y by positivity)]

def support_order_stmt : Prop := ∀ v u b a g d t y : ℝ,
    0 < u → u ≤ v → 0 < t → 0 < y → 0 ≤ b → 0 ≤ a →
    v*(g-y)=t*y*b → u*(d-y)=t*y*a → (d < g → b < a) → g ≤ d
theorem support_order : support_order_stmt := by
  intro v u b a g d t y hu hv ht hy _ ha hb he h
  by_contra! h'
  have hd : 0 ≤ d-y := nonneg_of_mul_nonneg_right
    (by rw [he]; positivity : 0 ≤ u*(d-y)) hu
  have m := mul_lt_mul_of_pos_left (h h') (mul_pos ht hy)
  nlinarith [mul_le_mul_of_nonneg_right hv hd]

def support_ceiling_stmt : Prop := ∀ v b g t y : ℝ, 0 < t → t ≤ v → 0 < y →
    0 ≤ b → b ≤ 1 → v*(g-y)=t*y*b → 0 ≤ (g-y)^2 ∧ (g-y)^2 ≤ y^2
theorem support_ceiling : support_ceiling_stmt := by
  intro v b g t y ht hv hy hb hb' he
  have hv' := ht.trans_le hv
  have hl : 0 ≤ g-y := nonneg_of_mul_nonneg_right (by rw [he]; positivity : 0 ≤ v*(g-y)) hv'
  have h : g-y ≤ y := by
    apply le_of_mul_le_mul_left _ hv'
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hb' (mul_pos ht hy).le]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ hl h 2⟩

def scale_elimination_stmt : Prop := ∀ x y t s : ℝ, 0 < s → 0 < t →
    t*y^2 + s*(x-y)^2 = s*t*x^2/(s+t) + (s+t)*(y-s*x/(s+t))^2
theorem scale_elimination : scale_elimination_stmt := by
  intro x y t s hs ht
  field_simp
  ring

def abel_prefix_stmt : Prop := ∀ (z a : ℕ → ℝ) (n : ℕ),
    (∑ i ∈ range (n+1), a i*z i) =
    a n*prefixSum z (n+1) - ∑ j ∈ range n, (a (j+1)-a j)*prefixSum z (j+1)
theorem abel_prefix : abel_prefix_stmt := by
  intro z a n
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => (a (j+1)-a j)*prefixSum z (j+1))]
    rw [show prefixSum z (n+1+1)=prefixSum z (n+1)+z (n+1) by
      unfold prefixSum; rw [sum_range_succ]]
    ring

def supporting_cut_stmt : Prop := ∀ (z a : ℕ → ℝ) (n : ℕ),
    (∀ j < n, 0 ≤ prefixSum z (j+1)) →
    (∀ j < n, a j ≤ a (j+1)) → 0 < a n →
    (0 ≤ ∑ i ∈ range (n+1), a i*z i) → 0 ≤ prefixSum z (n+1)
theorem supporting_cut : supporting_cut_stmt := by
  intro z a n hz ha hn h
  rw [abel_prefix z a n] at h
  have g : 0 ≤ ∑ j ∈ range n, (a (j+1)-a j)*prefixSum z (j+1) :=
    sum_nonneg fun j hj => mul_nonneg (sub_nonneg.mpr (ha j (mem_range.mp hj)))
      (hz j (mem_range.mp hj))
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ a n*prefixSum z (n+1)) hn

def all_price_cuts_stmt : Prop := ∀ (w q : ℕ → ℝ) (α : ℕ → ℕ → ℝ) (n : ℕ),
    (∀ j < n, α (j+1) 0=α (j+1) 1) →
    (∀ j < n, ∀ i < j+1, α (j+1) i ≤ α (j+1) (i+1)) →
    (∀ j < n, 0 < α (j+1) (j+1)) →
    (∀ j < n, (∑ i ∈ range (j+2), α (j+1) i*q i) ≤ ∑ i ∈ range (j+2), α (j+1) i*w i) →
    (∑ i ∈ range (n+1), q i) ≤ (∑ i ∈ range (n+1), w i) ∨ n=0
theorem all_price_cuts : all_price_cuts_stmt := by
  intro w q α n hb hm hp hc
  let z (i : ℕ) := w i-q i
  have pref (j : ℕ) (hj : j < n) : 0 ≤ prefixSum z (j+2) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have g : 0 ≤ ∑ i ∈ range (j+2), α (j+1) i*z i := by
        unfold z
        simp_rw [mul_sub, sum_sub_distrib]
        exact sub_nonneg.mpr (hc j hj)
      rw [abel_prefix z (α (j+1)) (j+1)] at g
      have t : 0 ≤ ∑ i ∈ range (j+1),
          (α (j+1) (i+1)-α (j+1) i)*prefixSum z (i+1) := by
        apply sum_nonneg
        intro i hi
        have ht := mem_range.mp hi
        cases i with
        | zero => simp [hb j hj]
        | succ i =>
          exact mul_nonneg (sub_nonneg.mpr (hm j hj (i+1) ht))
            (ih i (by omega) (by omega))
      exact nonneg_of_mul_nonneg_right (show 0 ≤ α (j+1) (j+1)*prefixSum z (j+2)
        by linarith) (hp j hj)
  cases n with
  | zero => exact Or.inr rfl
  | succ k =>
    have h := pref k (by omega)
    unfold prefixSum z at h
    rw [sum_sub_distrib] at h
    exact Or.inl (sub_nonneg.mp h)

def shape_constants_stmt : Prop := ∀ (B l X Y : ℝ),
    0 < l → 0 < X → 0 < Y → l ≤ B →
    B/l ≤ (Y/X)^6 → l ≤ 3/13 → Y/X ≤ 1092/1000 → B ≤ (2-l)*l
theorem shape_constants : shape_constants_stmt := by
  intro B l X Y hl hx hy _ h hz h'
  have g := pow_le_pow_left₀ (div_pos hy hx).le h' 6
  have a : B/l ≤ 2-l := by linarith
  exact (div_le_iff₀ hl).mp a

/-! Mixing permutations of a supporting vector and its clock together. -/

def blend {α : Type} [Fintype α] (p x : α → ℝ) := ∑ i, p i*x i

def blend_order_stmt : Prop := ∀ {α : Type} [Fintype α] (p x y : α → ℝ),
    simplex p → (∀ i, x i ≤ y i) → blend p x ≤ blend p y
theorem blend_order : blend_order_stmt := by
  intro α _ p x y hp h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

def blend_constant_stmt : Prop := ∀ {α : Type} [Fintype α] (p : α → ℝ) (x : ℝ),
    simplex p → blend p (fun _ => x)=x
theorem blend_constant : blend_constant_stmt := by
  intro α _ p x hp
  rw [blend, ← sum_mul, hp.2, one_mul]

def blend_perspective_stmt : Prop := ∀ {α : Type} [Fintype α] (p x v : α → ℝ),
    simplex p → (∀ i, 0 < v i) → 0 < blend p v →
    (blend p x)^2 / blend p v ≤ blend p (fun i => x i^2/v i)
theorem blend_perspective : blend_perspective_stmt := by
  intro α _ p x v hp hv h
  let t := blend p x/blend p v
  have a (i : α) : 2*t*x i - t^2*v i ≤ x i^2/v i := by
    rw [le_div_iff₀ (hv i)]
    nlinarith only [sq_nonneg (x i-t*v i)]
  have b := blend_order p _ _ hp a
  have e : blend p (fun i => 2*t*x i - t^2*v i) = 2*t*blend p x - t^2*blend p v := by
    unfold blend
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [e] at b
  apply le_trans _ b
  unfold t
  apply le_of_eq
  field_simp
  ring

def blend_square_stmt : Prop := ∀ {α : Type} [Fintype α] (p x : α → ℝ),
    simplex p → (blend p x)^2 ≤ blend p (fun i => x i^2)
theorem blend_square : blend_square_stmt := by
  intro α _ p x hp
  have h := blend_perspective p x (fun _ => 1) hp (fun _ => zero_lt_one)
    (by rw [blend_constant p 1 hp]; exact zero_lt_one)
  simpa [blend_constant p 1 hp] using h

def shuffled {α β : Type} [Fintype α] (p : α → ℝ) (σ : α → Equiv.Perm β)
    (x : β → ℝ) (i : β) := blend p (fun j => x (σ j i))

def shuffle_sum_stmt : Prop := ∀ {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (σ : α → Equiv.Perm β) (x : β → ℝ),
    simplex p → (∑ i, shuffled p σ x i)=(∑ i, x i)
theorem shuffle_sum : shuffle_sum_stmt := by
  intro α β _ _ p σ x hp
  unfold shuffled blend
  rw [sum_comm]
  simp_rw [← mul_sum, Equiv.sum_comp]
  exact blend_constant p _ hp

def shuffle_floor_stmt : Prop := ∀ {α β : Type} [Fintype α] (p : α → ℝ)
    (σ : α → Equiv.Perm β) (x : β → ℝ) (l : ℝ),
    simplex p → (∀ i, l ≤ x i) → ∀ i, l ≤ shuffled p σ x i
theorem shuffle_floor : shuffle_floor_stmt := by
  intro α β _ p σ x l hp hl i
  exact (blend_constant p l hp).ge.trans (blend_order p _ _ hp fun j => hl (σ j i))

def shuffle_guard_stmt : Prop := ∀ {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (σ : α → Equiv.Perm β) (x : β → ℝ) (l : ℝ),
    simplex p → (∑ i, x i^2) ≤ 2*l-l^2 →
    (∑ i, (shuffled p σ x i)^2) ≤ 2*l-l^2
theorem shuffle_guard : shuffle_guard_stmt := by
  intro α β _ _ p σ x l hp h
  rw [← shuffle_sum p σ (fun j => x j^2) hp] at h
  exact (sum_le_sum fun i _ => blend_square p (fun j => x (σ j i)) hp).trans h

def shuffle_perspective_stmt : Prop := ∀ {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (σ : α → Equiv.Perm β) (x u : β → ℝ),
    simplex p → (∀ i, 0 < u i) → (∀ i, 0 < shuffled p σ u i) →
    (∑ i, (shuffled p σ x i)^2 / shuffled p σ u i) ≤ ∑ i, x i^2/u i
theorem shuffle_perspective : shuffle_perspective_stmt := by
  intro α β _ _ p σ x u hp h k
  rw [← shuffle_sum p σ (fun j => x j^2/u j) hp]
  exact sum_le_sum fun i _ => blend_perspective p (fun j => x (σ j i))
    (fun j => u (σ j i)) hp (fun j => h (σ j i)) (k i)

def shuffle_direction_stmt : Prop := ∀ {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (σ : α → Equiv.Perm β) (b g : β → ℝ) (G : ℝ),
    simplex p → (∀ τ : Equiv.Perm β, G ≤ ∑ i, b i * g (τ i)) →
    G ≤ ∑ i, shuffled p σ b i * g i
theorem shuffle_direction : shuffle_direction_stmt := by
  intro α β _ _ p σ b g G hp hg
  have h (j : α) : G ≤ ∑ i, b (σ j i) * g i := by
    have e := Equiv.sum_comp (σ j) (fun i => b i*g ((σ j).symm i))
    simp only [Equiv.symm_apply_apply] at e
    rw [e]
    exact hg _
  apply (blend_constant p G hp).ge.trans
  apply (blend_order p _ _ hp h).trans
  unfold shuffled blend
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [mul_sum]
  exact le_rfl

def scaled_length_stmt : Prop := ∀ {β : Type} [Fintype β] (b u q : β → ℝ)
    (v t N H : ℝ), 0 < N → 0 < t → N*t ≤ v → (∀ i, 0 < q i) → (∀ i, N*q i ≤ u i) →
    1/t + (∑ i, b i^2/q i) = H^2 → 1/v + (∑ i, b i^2/u i) ≤ H^2/N
theorem scaled_length : scaled_length_stmt := by
  intro β _ b u q v t N H hn ht hv hq hu he
  rw [← he, add_div, sum_div]
  apply add_le_add
  · rw [div_div, mul_comm t N]
    exact one_div_le_one_div_of_le (mul_pos hn ht) hv
  · apply sum_le_sum
    intro i _
    rw [div_div, mul_comm (q i) N]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hn (hq i)) (hu i)

def mixed_length_stmt : Prop := ∀ {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (σ : α → Equiv.Perm β) (b u q : β → ℝ) (v t N H : ℝ),
    simplex p → 0 < N → 0 < t → N*t ≤ v → (∀ i, 0 < q i) → (∀ i, N*q i ≤ u i) →
    (∀ i, 0 < shuffled p σ u i) → 1/t + (∑ i, b i^2/q i) = H^2 →
    1/v + (∑ i, (shuffled p σ b i)^2/shuffled p σ u i) ≤ H^2/N
theorem mixed_length : mixed_length_stmt := by
  intro α β _ _ p σ b u q v t N H hp hn ht hv hq hu hs he
  have h := shuffle_perspective p σ b u hp (fun i => (mul_pos hn (hq i)).trans_le (hu i)) hs
  exact (add_le_add le_rfl h).trans (scaled_length b u q v t N H hn ht hv hq hu he)

def loss_ratio_stmt : Prop := ∀ N t H E f : ℝ,
    0 < N → 0 < t → 0 < H → 0 ≤ E → 0 ≤ f →
    (Real.sqrt (2*f)*H)^2 / (H^2/N + E*(1/(N*t))^2) =
      2*N*f/(1+(E/(t^2*H^2))/N)
theorem loss_ratio : loss_ratio_stmt := by
  intro N t H E f hn ht hh he hf
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

def routed_path_bound_stmt : Prop := ∀ {α β : Type} [Fintype α] [Fintype β] {m : ℕ}
    (c : Routing β m) (p : α → ℝ) (σ : α → Equiv.Perm β) (b u q g : β → ℝ)
    (z : ℕ → ℝ) (Z : β → ℕ → ℝ) (t N H f : ℝ),
    simplex p → 0 < N → 0 < t → 0 < H → 0 ≤ f → N*t ≤ (c.r 0:ℝ) →
    (∀ i, 0 < q i) → (∀ i, N*q i ≤ u i) → 1/t + (∑ i, b i^2/q i) = H^2 →
    (∀ i, c.b i = shuffled p σ b i) → (∀ i, (c.w i m : ℝ) = shuffled p σ u i) →
    (∀ τ : Equiv.Perm β, Real.sqrt (2*f)*H ≤ ∑ i, b i*g (τ i)) →
    comparisons c z Z g →
    N*f/(1+((c.expansions.card:ℝ)/(t^2*H^2))/N) ≤ pathCost c z Z/2
theorem routed_path_bound : routed_path_bound_stmt := by
  intro α β _ _ m c p σ b u q g z Z t N H f hp hn ht hh hf hr hq hu he hb hw hg h
  have hs (i : β) : 0 < shuffled p σ u i := by
    rw [← hw i]
    exact_mod_cast (c.hw i).1.trans_le ((c.hw i).2.1 (Nat.zero_le m))
  have hl := mixed_length p σ b u q _ t N H hp hn ht hr hq hu hs he
  have hl' : invTime (c.r 0) + (∑ i, priceByArm c i) ≤ H^2/N := by
    unfold priceByArm invTime
    simp_rw [hb, hw, mul_one_div]
    exact hl
  have hsig : Real.sqrt (2*f)*H ≤ ∑ i, c.b i*g i := by
    simp_rw [hb]
    exact shuffle_direction p σ b g _ hp hg
  have hbnd : invTime (c.r 0) ≤ 1/(N*t) := one_div_le_one_div_of_le (mul_pos hn ht) hr
  have hpos : 0 ≤ invTime (c.r 0) := by unfold invTime; positivity
  have res := observation_cost c z Z g (Real.sqrt (2*f)*H)
    (H^2/N+(c.expansions.card:ℝ)*(1/(N*t))^2) (by positivity) (by positivity)
    hsig (add_le_add hl' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hbnd 2)
      (by positivity))) h
  rw [loss_ratio N t H _ f hn ht hh (by positivity) hf] at res
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ res
  exact le_of_eq (by ring)

/-! Constructing the certificate. The active sets are nested, with the
last transfer at m. Each row of ρ allocates the pooled donations, its
unused share going to the winner. Thus a point recipient is allowed, as
is splitting between unsampled recipients. -/

structure Schedule (β : Type) [Fintype β] (m : ℕ) where
  r : ℕ → ℕ
  f : ℕ → ℕ
  a : β → ℕ → ℕ
  w : β → ℕ → ℕ
  b : β → ℝ
  A : ℕ → Finset β
  ρ : ℕ → β → ℝ
  l : ℝ
  expansions : Finset ℕ
  hr : stepClock r m
  hf : stepClock f m
  ha : ∀ i, stepClock (a i) m
  hw : ∀ i, stepClock (w i) m
  f0 : f 0=r 0
  a0 : ∀ i, a i 0=r 0
  w0 : ∀ i, w i 0=r 0
  winner : ∀ s < m, f s < f (s+1) → r s < r (s+1)
  hsimplex : simplex b
  hl : 0 < l
  floor : ∀ i, l ≤ b i
  hsmall : (∑ i, b i^2) ≤ 2*l-l^2
  first : ∀ i, i ∈ A 0
  last : A (m+1)=∅
  nested : ∀ s ≤ m, A (s+1) ⊆ A s
  stay : ∀ s ≤ m, (A s).Nonempty
  hρ : ∀ s ≤ m, (∀ i, 0 ≤ ρ s i) ∧ (∑ i, ρ s i) ≤ 1
  unsampled : ∀ s ≤ m, ∀ i, ρ s i ≠ 0 → i ∈ A (s+1) ∧ a i (s+1) = a i s
  full : ∀ i s, s < m → f s < f (s+1) → i ∈ A (s+1) → a i s < a i (s+1)
  counted : ∀ i s, s < m → a i s < a i (s+1) → i ∈ A (s+1) → w i s < w i (s+1)
  filled : ∀ i s, s < m → w i s < w i (s+1) →
    (i ∈ A (s+1) ∧ a i s < a i (s+1)) ∨ r s < r (s+1) ∨ s ∈ expansions

def subclock_stmt : Prop := ∀ (a w : ℕ → ℕ) (s m : ℕ), s ≤ m → stepClock a m →
    stepClock w m → a 0=w 0 → (∀ j < s, a j < a (j+1) → w j < w (j+1)) → a s ≤ w s
theorem subclock : subclock_stmt := by
  intro a w s m hs ha hw h0 h
  induction s with
  | zero => exact h0.le
  | succ s ih =>
    have h1 := ih (by omega) (fun j hj => h j (by omega))
    have h2 : w s ≤ w (s+1) := hw.2.1 (Nat.le_succ s)
    rcases ha.2.2 s hs with e|e
    · omega
    · have h3 := h s (by omega) (by omega)
      omega

def nested_clocks_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (i : β) (s : ℕ), s ≤ m → i ∈ c.A s →
    c.f s ≤ c.a i s ∧ c.a i s ≤ c.w i s
theorem nested_clocks : nested_clocks_stmt := by
  intro β _ m c i s hs hi
  have h (j : ℕ) (hj : j ≤ s) : i ∈ c.A j := by
    induction hj using Nat.decreasingInduction with
    | self => exact hi
    | of_succ j _ ih => exact c.nested j (by omega) ih
  constructor
  · apply subclock _ _ s m hs c.hf (c.ha i) (c.f0.trans (c.a0 i).symm)
    exact fun j hj ht => c.full i j (by omega) ht (h (j+1) hj)
  · apply subclock _ _ s m hs (c.ha i) (c.hw i) ((c.a0 i).trans (c.w0 i).symm)
    exact fun j hj ht => c.counted i j (by omega) ht (h (j+1) hj)

def donates {β : Type} [Fintype β] {m : ℕ} (c : Schedule β m) (s : ℕ) (i : β) : Prop :=
  i ∉ c.A (s+1) ∨ (c.a i s < c.a i (s+1) ∧ c.f (s+1)=c.f s)

open scoped Classical in
def remains {β : Type} [Fintype β] {m : ℕ} (c : Schedule β m)
    (s : ℕ) (x : β → ℝ) (i : β) :=
  if i ∈ c.A (s+1) then
    if c.a i s < c.a i (s+1) ∧ c.f (s+1)=c.f s then c.b i else x i
  else 0

def outgoing {β : Type} [Fintype β] {m : ℕ} (c : Schedule β m)
    (s : ℕ) (x : β → ℝ) (i : β) := x i-remains c s x i

def distribute {β : Type} [Fintype β] {m : ℕ} (c : Schedule β m)
    (s : ℕ) (x : β → ℝ) (i : β) :=
  remains c s x i + c.ρ s i * ∑ j, outgoing c s x j

def holdings {β : Type} [Fintype β] {m : ℕ} (c : Schedule β m) : ℕ → β → ℝ
  | 0 => c.b
  | s+1 => distribute c s (holdings c s)

def supportedOn {β : Type} [Fintype β] {m : ℕ} (c : Schedule β m)
    (s : ℕ) (x : β → ℝ) :=
  ∀ i, (i ∈ c.A s → c.b i ≤ x i) ∧ (i ∉ c.A s → x i=0)

def outgoing_limits_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (s : ℕ) (x : β → ℝ), s ≤ m → supportedOn c s x →
    ∀ i, 0 ≤ outgoing c s x i ∧ (outgoing c s x i ≠ 0 → i ∈ c.A s ∧ donates c s i)
theorem outgoing_limits : outgoing_limits_stmt := by
  intro β _ m c s x hs hx i
  classical
  have h : 0 ≤ x i := by
    by_cases hi : i ∈ c.A s
    · exact (c.hsimplex.1 i).trans ((hx i).1 hi)
    · exact ((hx i).2 hi).ge
  unfold outgoing remains
  split
  · rename_i hi
    have ha := c.nested s hs hi
    split
    · rename_i e
      exact ⟨sub_nonneg.mpr ((hx i).1 ha), fun _ => ⟨ha,Or.inr e⟩⟩
    · simp
  · rename_i hi
    rw [sub_zero]
    exact ⟨h, fun hne => ⟨Classical.byContradiction fun hn => hne ((hx i).2 hn), Or.inl hi⟩⟩

def mass_support_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (s : ℕ), s ≤ m+1 → supportedOn c s (holdings c s)
theorem mass_support : mass_support_stmt := by
  intro β _ m c s hs
  induction s with
  | zero =>
    intro i
    exact ⟨fun _ => le_rfl,fun hn => (hn (c.first i)).elim⟩
  | succ s ih =>
    have hs' : s ≤ m := by omega
    have h := ih (by omega)
    have hsum := sum_nonneg (s := univ)
      (fun i _ => (outgoing_limits c s _ hs' h i).1)
    intro i
    rw [holdings]
    constructor
    · intro hi
      apply le_add_of_le_of_nonneg _ (mul_nonneg ((c.hρ s hs').1 i) hsum)
      unfold remains
      rw [if_pos hi]
      split
      · exact le_rfl
      · exact (h i).1 (c.nested s hs' hi)
    · intro hi
      have hρ : c.ρ s i=0 := Classical.byContradiction fun hn => hi (c.unsampled s hs' i hn).1
      unfold distribute remains
      rw [hρ, zero_mul, add_zero, if_neg hi]

def donated_total_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (s : ℕ), s ≤ m →
    (∑ i, holdings c (s+1) i) ≤ ∑ i, holdings c s i
theorem donated_total : donated_total_stmt := by
  intro β _ m c s hs
  have hx := mass_support c s (by omega)
  have hn := sum_nonneg (s := univ)
    (fun i _ => (outgoing_limits c s _ hs hx i).1)
  rw [holdings]
  unfold distribute
  rw [sum_add_distrib, ← sum_mul]
  have h := mul_le_mul_of_nonneg_right (c.hρ s hs).2 hn
  rw [one_mul] at h
  apply (add_le_add le_rfl h).trans
  unfold outgoing
  rw [sum_sub_distrib]
  linarith

def live_holdings_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (s : ℕ), s ≤ m+1 → ∀ i, holdings c s i ≠ 0 ↔ i ∈ c.A s
theorem live_holdings : live_holdings_stmt := by
  intro β _ m c s hs i
  have h := mass_support c s hs i
  exact ⟨fun hn => Classical.byContradiction fun h' => hn (h.2 h'),
    fun hi => ((c.hl.trans_le (c.floor i)).trans_le (h.1 hi)).ne'⟩

def no_extra_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (s : ℕ), s < m → ∀ i, c.a i s < c.a i (s+1) →
    holdings c (s+1) i ≠ 0 → holdings c (s+1) i ≠ c.b i →
    c.f s ≤ c.a i s ∧ c.f s < c.f (s+1)
theorem no_extra : no_extra_stmt := by
  intro β _ m c s hs i h hn hne
  have hi := (live_holdings c (s+1) (by omega) i).mp hn
  have hρ : c.ρ s i=0 := by
    by_contra e
    exact h.ne (c.unsampled s hs.le i e).2.symm
  refine ⟨(nested_clocks c i s hs.le (c.nested s hs.le hi)).1, ?_⟩
  rcases c.hf.2.2 s hs with e|e
  · apply (hne ?_).elim
    rw [holdings, distribute, remains, if_pos hi, if_pos ⟨h,e⟩, hρ, zero_mul, add_zero]
  · omega

def route {β : Type} [Fintype β] {m : ℕ} (c : Schedule β m) : Routing β m where
  r := c.r
  f := c.f
  a := c.a
  w := c.w
  b := c.b
  D := fun i s => holdings c s i
  l := c.l
  expansions := c.expansions
  hr := c.hr
  hf := c.hf
  ha := c.ha
  hw := c.hw
  f0 := c.f0
  a0 := c.a0
  w0 := c.w0
  hfLe := fun s hs => subclock c.f c.r s m hs c.hf c.hr c.f0
    (fun j hj => c.winner j (hj.trans_le hs))
  hsimplex := c.hsimplex
  hl := c.hl.le
  hsmall := c.hsmall
  initD := fun _ => rfl
  endD := fun i => (mass_support c (m+1) le_rfl i).2 (by rw [c.last]; simp)
  hactive := by
    intro i s hs
    have h := mass_support c s (by omega) i
    by_cases hi : i ∈ c.A s
    · exact Or.inr (h.1 hi)
    · exact Or.inl (h.2 hi)
  hstay := by
    intro s hs
    obtain ⟨i,hi⟩ := c.stay s hs
    exact ⟨i,(live_holdings c s (by omega) i).mpr hi,c.floor i⟩
  decreasing := fun s hs => donated_total c s hs.le
  virtual := by
    intro i s hs h
    rcases c.filled i s hs h with ⟨hi,ha⟩|he
    · have hle := (nested_clocks c i s hs.le (c.nested s hs.le hi)).2
      exact Or.inl ⟨(live_holdings c (s+1) (by omega) i).mpr hi,hle,ha⟩
    · exact Or.inr he
  raised := fun i s hs => no_extra c s hs i

def debit_identity_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (s : ℕ) (x v : β → ℝ) (r : ℝ),
    (-(∑ i, x i) - (-(∑ i, distribute c s x i)))*r +
    (∑ i, (x i-distribute c s x i)*v i) =
      ∑ i, outgoing c s x i * (v i-r-∑ j, c.ρ s j*(v j-r))
theorem debit_identity : debit_identity_stmt := by
  intro β _ m c s x v r
  have e : (∑ i, (x i-distribute c s x i)*v i) =
      ∑ i, (outgoing c s x i*v i - c.ρ s i*v i*(∑ j, outgoing c s x j)) := by
    apply sum_congr rfl
    intro i _
    unfold distribute outgoing
    ring
  rw [e, sum_sub_distrib, ← sum_mul]
  have f : (∑ i, distribute c s x i) =
      (∑ i, x i) - (∑ i, outgoing c s x i) + (∑ i, c.ρ s i)*(∑ i, outgoing c s x i) := by
    unfold distribute
    rw [sum_add_distrib, ← sum_mul]
    congr 1
    unfold outgoing
    rw [sum_sub_distrib]
    ring
  rw [f]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

def donor_score_stmt : Prop := ∀ {β : Type} [Fintype β] (ρ v : β → ℝ) (x r : ℝ),
    (∀ j, 0 ≤ ρ j) → (∑ j, ρ j) ≤ 1 →
    (∀ j, ρ j ≠ 0 → v j ≤ x) → ((∑ j, ρ j) < 1 → r ≤ x) →
    0 ≤ x-r-∑ j, ρ j*(v j-r)
theorem donor_score : donor_score_stmt := by
  intro β _ ρ v x r h he hj hr
  have a : (∑ j, ρ j*(v j-r)) ≤ ∑ j, ρ j*(x-r) := by
    apply sum_le_sum
    intro j _
    by_cases e : ρ j=0
    · simp [e]
    · exact mul_le_mul_of_nonneg_left (sub_le_sub (hj j e) le_rfl) (h j)
  rw [← sum_mul] at a
  apply sub_nonneg.mpr
  apply a.trans
  rcases he.eq_or_lt with e|e
  · rw [e,one_mul]
  · exact mul_le_of_le_one_left (sub_nonneg.mpr (hr e)) he

def respectsRank {β : Type} [Fintype β] {m : ℕ} (c : Schedule β m)
    (z : ℕ → ℝ) (Z : β → ℕ → ℝ) (g : β → ℝ) :=
  ∀ s ≤ m, ∀ i ∈ c.A s, donates c s i →
    (∀ j, c.ρ s j ≠ 0 →
      observed (c.a j) (Z j) (g j) s ≤ observed (c.a i) (Z i) (g i) s) ∧
    ((∑ j, c.ρ s j)<1 → observed c.r z 0 s ≤ observed (c.a i) (Z i) (g i) s)

def ranked_comparisons_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (z : ℕ → ℝ) (Z : β → ℕ → ℝ) (g : β → ℝ),
    respectsRank c z Z g → comparisons (route c) z Z g
theorem ranked_comparisons : ranked_comparisons_stmt := by
  intro β _ m c z Z g h s hs
  let v (i : β) := observed (c.a i) (Z i) (g i) s
  let r := observed c.r z 0 s
  change 0 ≤ (-(∑ i, holdings c s i) - (-(∑ i, holdings c (s+1) i)))*r +
    ∑ i, (holdings c s i-holdings c (s+1) i)*v i
  rw [holdings, debit_identity c s (holdings c s) v r]
  apply sum_nonneg
  intro i _
  have ho := outgoing_limits c s _ hs (mass_support c s (by omega)) i
  by_cases e : outgoing c s (holdings c s) i=0
  · rw [e,zero_mul]
  obtain ⟨ha,hd⟩ := ho.2 e
  have ht := h s hs i ha hd
  exact mul_nonneg ho.1 (donor_score (c.ρ s) v (v i) r (c.hρ s hs).1
    (c.hρ s hs).2 ht.1 ht.2)

def ranked_cost_stmt : Prop := ∀ {α β : Type} [Fintype α] [Fintype β] {m : ℕ}
    (c : Schedule β m) (p : α → ℝ) (σ : α → Equiv.Perm β) (b u q g : β → ℝ)
    (z : ℕ → ℝ) (Z : β → ℕ → ℝ) (t N H f : ℝ),
    simplex p → 0 < N → 0 < t → 0 < H → 0 ≤ f → N*t ≤ (c.r 0:ℝ) →
    (∀ i, 0 < q i) → (∀ i, N*q i ≤ u i) → 1/t + (∑ i, b i^2/q i) = H^2 →
    (∀ i, c.b i = shuffled p σ b i) → (∀ i, (c.w i m : ℝ) = shuffled p σ u i) →
    (∀ τ : Equiv.Perm β, Real.sqrt (2*f)*H ≤ ∑ i, b i*g (τ i)) →
    respectsRank c z Z g →
    N*f/(1+((c.expansions.card:ℝ)/(t^2*H^2))/N) ≤
      ((∑ j ∈ range (c.r m), (z j)^2) + ∑ i, ∑ j ∈ range (c.a i m), (Z i j)^2)/2
theorem ranked_cost : ranked_cost_stmt := by
  intro α β _ _ m c p σ b u q g z Z t N H f hp hn ht hh hf hr hq hu he hb hw hg h
  exact routed_path_bound (route c) p σ b u q g z Z t N H f hp hn ht hh hf hr hq hu he
    hb hw hg (ranked_comparisons c z Z g h)

def error_path_cost_stmt : Prop := ∀ {β : Type} [Fintype β] {m : ℕ}
    (c : Schedule β m) (z : ℕ → ℝ) (Z : β → ℕ → ℝ) (g : β → ℝ) (H : ℝ),
    0 ≤ H → H ≤ (∑ i, c.b i*g i) → respectsRank c z Z g →
    H^2/(invTime (c.r 0) + (∑ i, c.b i^2*invTime (c.w i m)) +
      c.expansions.card*(invTime (c.r 0))^2) ≤ pathCost (route c) z Z
theorem error_path_cost : error_path_cost_stmt := by
  intro β _ m c z Z g H hh hg h
  apply observation_cost (route c) z Z g H _ hh _ hg le_rfl (ranked_comparisons c z Z g h)
  have he := c.hr.1
  apply add_pos_of_pos_of_nonneg
  · apply add_pos_of_pos_of_nonneg
    · exact one_div_pos.mpr (by exact_mod_cast he)
    · exact sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by unfold invTime; positivity)
  · positivity

/-! A three-arm witness. One pull of every arm is followed by the two
competitors together and then a full round on the surviving pair. -/

def sampleBook : Schedule Bool 2 where
  r := fun s => 1+(s-1)
  f := fun s => 1+(s-1)
  a := fun i s => if i then 1+min s 1 else 1+s
  w := fun _ s => 1+s
  b := fun _ => 1/2
  A := fun s => if s=0 then univ else if s ≤ 2 then {false} else ∅
  ρ := fun _ _ => 0
  l := 1/2
  expansions := {0}
  hr := by
    refine ⟨by decide,fun j k h => ?_,fun s hs => ?_⟩ <;> dsimp <;> omega
  hf := by
    refine ⟨by decide,fun j k h => ?_,fun s hs => ?_⟩ <;> dsimp <;> omega
  ha := by
    intro i
    cases i <;> refine ⟨by decide,fun j k h => ?_,fun s hs => ?_⟩ <;> simp <;> omega
  hw := by
    intro i
    refine ⟨by decide,fun j k h => ?_,fun s hs => ?_⟩ <;> simp <;> omega
  f0 := rfl
  a0 := by intro i; cases i <;> rfl
  w0 := fun _ => rfl
  winner := fun _ _ h => h
  hsimplex := by norm_num [simplex, Fintype.sum_bool]
  hl := by norm_num
  floor := fun _ => le_rfl
  hsmall := by norm_num [Fintype.sum_bool]
  first := by simp
  last := by decide
  nested := by
    intro s hs
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with e|e|e <;> subst s <;> decide
  stay := by
    intro s hs
    refine ⟨false,?_⟩
    by_cases h : s=0
    · simp [h]
    · simp [h,hs]
  hρ := by simp
  unsampled := by simp
  full := by
    intro i s hs
    rcases (show s=0 ∨ s=1 by omega) with e|e <;> subst s <;> cases i <;> decide
  counted := by
    intro i s _ _ _
    exact Nat.lt_succ_self _
  filled := by
    intro i s hs _
    rcases (show s=0 ∨ s=1 by omega) with e|e <;> subst s <;> cases i <;> decide

def sampleTape (i : Bool) (s : ℕ) : ℝ := if i && s == 1 then -1 else 2

def witness_rank_stmt : Prop := respectsRank sampleBook (fun _ => 0) sampleTape (fun _ => 1)
theorem witness_rank : witness_rank_stmt := by
  intro s hs i hi _
  rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with e|e|e <;> subst s <;>
    cases i <;> simp [sampleBook] at hi
  all_goals norm_num [sampleBook, observed, sampleTape, prefixSum, invTime,
      sum_range_succ]

def witness_price_stmt : Prop :=
    ∃ (p : Unit → ℝ) (σ : Unit → Equiv.Perm Bool) (b u q g : Bool → ℝ)
      (t N H f : ℝ),
      simplex p ∧ 0 < N ∧ 0 < t ∧ 0 < H ∧ 0 < f ∧ N*t ≤ (sampleBook.r 0:ℝ) ∧
      (∀ i, 0 < q i) ∧ (∀ i, N*q i ≤ u i) ∧ 1/t + (∑ i, b i^2/q i) = H^2 ∧
      (∀ i, sampleBook.b i = shuffled p σ b i) ∧
      (∀ i, (sampleBook.w i 2 : ℝ) = shuffled p σ u i) ∧
      (∀ τ : Equiv.Perm Bool, Real.sqrt (2*f)*H ≤ ∑ i, b i*g (τ i)) ∧
      respectsRank sampleBook (fun _ => 0) sampleTape g ∧ sampleBook.expansions.card=1 ∧
      1/(2*(t+∑ i, q i))=7/64
theorem witness_price : witness_price_stmt := by
  refine ⟨fun _ => 1,fun _ => Equiv.refl Bool,fun _ => 1/2,fun _ => 3,fun _ => 2,
    fun _ => 1,4/7,3/2,Real.sqrt 2,1/4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,witness_rank,?_,?_⟩
  all_goals try positivity
  all_goals try norm_num [simplex, sampleBook, shuffled, blend, Fintype.sum_bool, Real.sq_sqrt]

def price_two_challengers_stmt : Prop := ∀ c q t : ℝ, 0 < t → 0 < q →
    1/t+1/(2*q) = c → t = 1/(c-1/(2*q))
theorem price_two_challengers : price_two_challengers_stmt := by
  intro c q t ht _ h
  rw [← h, add_sub_cancel_right, one_div, one_div, inv_inv]

def static_price_three_stmt : Prop := ∀ t : ℝ, 0 < t →
    1/t+1/(2*(1/2))=(1+Real.sqrt 2)^2 →
    1/2+1/2+t = (1+Real.sqrt 2)/2
theorem static_price_three : static_price_three_stmt := by
  intro t ht h
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h1 : 1/t=2+2*Real.sqrt 2 := by linarith
  have h2 := (div_eq_iff ht.ne').mp h1
  have h3 : 2*t=Real.sqrt 2 - 1 := by
    linear_combination (1-Real.sqrt 2)*h2 - 2*t*he
  linarith

def normalized_price_three_stmt : Prop := ∀ t : ℝ, 0 < t →
    1/t+1/(2*2)=2 → 1/(2*(2+2+t))=7/64
theorem normalized_price_three : normalized_price_three_stmt := by
  intro t ht h
  rw [price_two_challengers 2 2 t ht (by norm_num) h]
  norm_num

/-! Lower bound (49), including nonconstant contact directions. -/

def scalar_dual_stmt : Prop := ∀ x a w : ℝ, 0 < w → 2*a*x ≤ w*x^2+a^2/w
theorem scalar_dual : scalar_dual_stmt := by
  intro x a w hw
  rw [← sub_le_iff_le_add', le_div_iff₀ hw]
  nlinarith only [sq_nonneg (a-w*x)]

def contact_dual_stmt : Prop := ∀ {β : Type} [Fintype β] (v g b : β → ℝ)
    (t y u : ℝ), 0 < t → (∀ i, 0 < v i) → (∑ i, b i)=1 →
    2*u*(∑ i, b i*g i) ≤ levelCost v g t y + u^2*(1/t+∑ i, b i^2/v i)
theorem contact_dual : contact_dual_stmt := by
  intro β _ v g b t y u ht hv hb
  have h : (∑ i, 2*u*(b i*g i-b i*y)) ≤
      ∑ i, (v i*(g i-y)^2+u^2*(b i^2/v i)) := by
    apply sum_le_sum
    intro i _
    have e := scalar_dual (g i-y) (u*b i) (v i) (hv i)
    rw [mul_pow, mul_div_assoc] at e
    linarith only [e]
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, hb, sum_add_distrib, ← mul_sum] at h
  have h' := scalar_dual y u t ht
  unfold levelCost
  rw [mul_add,mul_one_div]
  linarith only [h,h']

def separation_bound_stmt : Prop := ∀ {β : Type} [Fintype β] (v g b : β → ℝ)
    (t y c : ℝ), 0 < t → (∀ i, 0 < v i) → (∑ i, b i)=1 →
    0 ≤ c → c ≤ (∑ i, b i*g i) →
    c^2/(1/t+∑ i, b i^2/v i) ≤ levelCost v g t y
theorem separation_bound : separation_bound_stmt := by
  intro β _ v g b t y c ht hv hb hc he
  let L := 1/t+∑ i, b i^2/v i
  have hl : 0 < L := add_pos_of_pos_of_nonneg (one_div_pos.mpr ht)
    (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hv i).le)
  have h := contact_dual v g b t y (c/L) ht hv hb
  have e := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(c/L) by positivity)
  change c^2/L ≤ _
  calc
    _ = 2*(c/L)*c-(c/L)^2*L := by field_simp; ring
    _ ≤ _ := by unfold L at *; linarith only [h,e]

def displacement (g : ℕ → ℕ → ℝ) (y : ℕ → ℝ) (d i : ℕ) :=
  if i < d then (g d i-y d)^2 else (y d)^2

def challenge (w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (y : ℕ → ℝ) (d : ℕ) :=
  w d*(y d)^2 + ∑ i ∈ range d, w i*(g d i-y d)^2

def displacement_sum_stmt : Prop := ∀ (w : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (y : ℕ → ℝ) (d : ℕ),
    challenge w g y d = ∑ i ∈ range (d+1), displacement g y d i*w i
theorem displacement_sum : displacement_sum_stmt := by
  intro w g y d
  rw [challenge, sum_range_succ, add_comm]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [displacement, if_pos (mem_range.mp hi), mul_comm]
  · rw [displacement, if_neg (lt_irrefl _), mul_comm]

def hierarchical_converse_stmt : Prop := ∀ (w q : ℕ → ℝ) (g b : ℕ → ℕ → ℝ)
    (y : ℕ → ℝ) (n : ℕ), 0 < n → q 0=q 1 → b 1 0=1 →
    (∀ d ≤ n, 0 < q d) →
    (∀ d ≤ n, ∀ i < d, q d ≤ q i) →
    (∀ d ≤ n, 0 < d → 0 < y d) →
    (∀ d ≤ n, ∀ i < d, 0 ≤ b d i ∧ b d i ≤ 1) →
    (∀ d ≤ n, ∀ i < d, q i*(g d i-y d) = q d*y d*b d i) →
    (∀ d ≤ n, ∀ i < d, ∀ j < d, g d j < g d i → b d i < b d j) →
    (∀ d ≤ n, 0 < d → challenge q g y d = 1) →
    (∀ d ≤ n, 0 < d → 1 ≤ challenge w g y d) →
    (∑ i ∈ range (n+1), q i) ≤ (∑ i ∈ range (n+1), w i)
theorem hierarchical_converse : hierarchical_converse_stmt := by
  intro w q g b y n hn he hb hq hmono hy hp hc hord ht hw
  have hgap (d : ℕ) (hd : d ≤ n) (i : ℕ) (hi : i < d) :
      0 ≤ g d i-y d := by
    apply nonneg_of_mul_nonneg_right _ (hq i (by omega))
    rw [hc d hd i hi]
    exact mul_nonneg (mul_pos (hq d hd) (hy d hd (by omega))).le (hp d hd i hi).1
  have order (d : ℕ) (hd : d ≤ n) (i j : ℕ) (hi : i < d) (hj : j < d)
      (hq' : q j ≤ q i) : g d i ≤ g d j :=
    support_order _ _ _ _ _ _ _ _ (hq j (by omega)) hq' (hq d hd)
      (hy d hd (by omega)) (hp d hd i hi).1 (hp d hd j hj).1
      (hc d hd i hi) (hc d hd j hj) (hord d hd i hi j hj)
  refine (all_price_cuts w q (displacement g y) n ?_ ?_ ?_ ?_).resolve_right hn.ne'
  · intro j hj
    cases j with
    | zero =>
      have h := hc 1 hn 0 (by omega)
      rw [hb,he,mul_one] at h
      have a := mul_left_cancel₀ (hq 1 hn).ne' h
      simp [displacement,a]
    | succ j =>
      have a := order (j+2) hj 0 1 (by omega) (by omega) he.ge
      have e := order (j+2) hj 1 0 (by omega) (by omega) he.le
      rw [displacement,displacement,if_pos (by omega),if_pos (by omega),le_antisymm a e]
  · intro j hj i hi
    rw [displacement, if_pos hi, displacement]
    split
    · rename_i hl
      have h := order (j+1) hj i (i+1) hi hl (hmono (i+1) (by omega) i (by omega))
      exact pow_le_pow_left₀ (hgap (j+1) hj i hi) (sub_le_sub h le_rfl) _
    · exact (support_ceiling _ _ _ _ _ (hq _ hj) (hmono _ hj _ hi)
        (hy _ hj (by omega)) (hp _ hj _ hi).1 (hp _ hj _ hi).2 (hc _ hj _ hi)).2
  · intro j hj
    rw [displacement, if_neg (lt_irrefl _)]
    exact sq_pos_of_pos (hy _ hj (by omega))
  · intro j hj
    have h := (ht (j+1) hj (by omega)).le.trans (hw _ hj (by omega))
    rwa [displacement_sum w, displacement_sum q] at h

/-! Budget, reverse scan and virtual subset inequalities. -/

def rate_budget_stmt : Prop := ∀ {β : Type} [Fintype β]
    (q : β → ℝ) (n : ℕ), Fintype.card β < n → (∀ i, 0 < q i) → 0 < ∑ i, q i →
    let N := ((n:ℝ)-Fintype.card β)/(∑ i, q i)
    (∑ i, ⌈N*q i⌉₊) ≤ n
theorem rate_budget : rate_budget_stmt := by
  intro β _ q n hn hq hs N
  have h : (Fintype.card β : ℝ) < n := by exact_mod_cast hn
  have hN : 0 < N := div_pos (sub_pos.mpr h) hs
  have hc : ∀ i, (⌈N*q i⌉₊:ℝ) ≤ N*q i+1 :=
    fun i => (Nat.ceil_lt_add_one (mul_pos hN (hq i)).le).le
  have e := sum_le_sum (s := univ) (fun i _ => hc i)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, card_univ] at e
  have he : N * (∑ i, q i) = (n:ℝ)-Fintype.card β := div_mul_cancel₀ _ hs.ne'
  rw [he, sub_add_cancel] at e
  exact_mod_cast e

def width (β : Type) [Fintype β] (u : β → ℕ) (s : ℕ) :=
  (univ.filter fun i => s<u i).card

def total_width_stmt : Prop := ∀ {β : Type} [Fintype β]
    (u : β → ℕ) (T : ℕ), (∀ i, u i ≤ T) → (∑ s ∈ range T, width β u s)=∑ i, u i
theorem total_width : total_width_stmt := by
  intro β _ u T ht
  have e (s : ℕ) : width β u s=∑ i, if s<u i then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h : (range T).filter (fun s => s<u i)=range (u i) := by
    ext s
    simp
    exact fun hs => hs.trans_le (ht i)
  rw [← sum_filter,h,sum_const,card_range,smul_eq_mul,mul_one]

open scoped Classical in
def reverseSet {β : Type} (S A : Finset β) :=
  if S ⊆ A ∨ A ⊆ S then A else A ∪ S

def reverse_order_stmt : Prop := ∀ {β : Type} (S A : Finset β),
    A ⊆ reverseSet S A ∧
    (reverseSet S A = A ∨ (A.card < (reverseSet S A).card ∧ S.card < (reverseSet S A).card))
theorem reverse_order : reverse_order_stmt := by
  intro β S A
  classical
  unfold reverseSet
  split
  · exact ⟨Subset.rfl,Or.inl rfl⟩
  · rename_i h
    push Not at h
    exact ⟨subset_union_left,Or.inr ⟨card_lt_card ⟨subset_union_left,
      fun hd => h.1 (subset_union_right.trans hd)⟩,card_lt_card ⟨subset_union_right,
      fun hd => h.2 (subset_union_left.trans hd)⟩⟩⟩

def reverse_expansions_stmt : Prop := ∀ {β : Type}
    (S A : ℕ → Finset β) (T : ℕ),
    (∀ s < T, A s = reverseSet (S s) (A (s+1))) →
    ((range T).filter fun s => (A (s+1)).card < (A s).card).card + (A T).card ≤ (A 0).card
theorem reverse_expansions : reverse_expansions_stmt := by
  intro β S A T h
  induction T with
  | zero => simp
  | succ T ih =>
    have b := ih (fun j hj => h j (by omega))
    have d := card_le_card (reverse_order (S T) (A (T+1))).1
    rw [← h T (by omega)] at d
    rw [range_add_one, filter_insert]
    have e : T ∉ (range T).filter (fun s => (A (s+1)).card < (A s).card) :=
      fun ht => Nat.lt_irrefl T (mem_range.mp (mem_filter.mp ht).1)
    split
    · rw [card_insert_of_notMem e]; omega
    · omega

def virtual_subset_stmt : Prop := ∀ {β : Type} [DecidableEq β] (S : ℕ → Finset β)
    (u m : ℕ) (L : β → ℕ) (J : Finset β),
    (∀ i, L i=u+((range m).filter (fun s => i ∈ S s)).card) →
    (∑ i ∈ J, L i) ≤ J.card*u + ∑ s ∈ range m, min J.card (S s).card
theorem virtual_subset : virtual_subset_stmt := by
  intro β _ S u m L J h
  have e (i : β) : L i=u+∑ s ∈ range m, if i ∈ S s then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, h]
  simp_rw [e]
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro s _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact le_min (card_filter_le _ _) (card_le_card fun i hi => (mem_filter.mp hi).2)

def bookends_stmt : Prop := ∀ {β : Type} [Fintype β] (u : β → ℕ)
    (J : Finset β) (a m : ℕ), (∀ i, a ≤ u i) → (∀ i, u i ≤ a+m) →
    (∀ i ∈ J, ∀ j ∉ J, u j ≤ u i) →
    (∑ i ∈ J, u i)=J.card*a+∑ s ∈ range m, min J.card (width β u (a+s))
theorem bookends : bookends_stmt := by
  intro β _ u J a m ha hm h
  classical
  have e (i : β) : u i=a+∑ s ∈ range m, if a+s<u i then 1 else 0 := by
    have k : (range m).filter (fun s => a+s<u i)=range (u i-a) := by
      ext s
      simp
      have h1 := ha i
      have h2 := hm i
      omega
    rw [← sum_filter,k,sum_const,card_range,smul_eq_mul,mul_one,Nat.add_sub_of_le (ha i)]
  conv_lhs => arg 2; ext i; rw [e]
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,width]
  by_cases k : ∀ i ∈ J, a+s<u i
  · rw [filter_true_of_mem k]
    exact (min_eq_left (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,k i hi⟩))).symm
  push Not at k
  obtain ⟨j,hj,hj'⟩ := k
  have sub : (univ.filter (fun i => a+s<u i)) ⊆ J := by
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2.not_ge ((h j hj i hn).trans hj')
  rw [min_eq_right (card_le_card sub)]
  congr 1
  exact Subset.antisymm
    (fun i hi => mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2⟩)
    (fun i hi => mem_filter.mpr ⟨sub hi,(mem_filter.mp hi).2⟩)

def virtual_majorization_stmt : Prop := ∀ {β : Type} [Fintype β] [DecidableEq β]
    (u L : β → ℕ) (S : ℕ → Finset β) (J I : Finset β) (a m : ℕ),
    (∀ i, a ≤ u i) → (∀ i, u i ≤ a+m) →
    (∀ i, L i=a+((range m).filter (fun s => i ∈ S s)).card) →
    (∀ s < m, (S s).card=width β u (a+s)) → J.card=I.card →
    (∀ i ∈ I, ∀ j ∉ I, u j ≤ u i) → (∑ i ∈ J, L i) ≤ ∑ i ∈ I, u i
theorem virtual_majorization : virtual_majorization_stmt := by
  intro β _ _ u L S J I a m ha hm hL hw he hi
  apply (virtual_subset S a m L J hL).trans
  rw [bookends u I a m ha hm hi,he]
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun s hs => by rw [hw s (mem_range.mp hs)]

def balanced_norm_stmt : Prop := ∀ {β : Type} [Fintype β] (b : β → ℝ) (B l : ℝ),
    simplex b → (∀ i, b i ≤ B) → B ≤ (2-l)*l → (∑ i, b i^2) ≤ 2*l-l^2
theorem balanced_norm : balanced_norm_stmt := by
  intro β _ b B l h hb hB
  have hs := sum_le_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_right (hb i) (h.1 i))
  simp_rw [← sq, ← mul_sum, h.2] at hs
  linarith

def high_dimension_shape_stmt : Prop := ∀ B l : ℝ,
    0 < l → l ≤ 1/10 → B/l ≤ (1+l)^6 → B ≤ (2-l)*l
theorem high_dimension_shape : high_dimension_shape_stmt := by
  intro B l hl h he
  have g := pow_le_pow_left₀ (show 0 ≤ 1+l by positivity)
    (show 1+l ≤ 1+1/10 by linarith) 6
  exact (div_le_iff₀ hl).mp (by linarith)

end

end PureExploration

-- Public statement comparisons and dependency reports.
example : PureExploration.pair_projection_stmt := PureExploration.pair_projection
#print axioms PureExploration.pair_projection
example : PureExploration.order_projection_stmt := PureExploration.order_projection
#print axioms PureExploration.order_projection
example : PureExploration.pair_feasibility_stmt := PureExploration.pair_feasibility
#print axioms PureExploration.pair_feasibility
example : PureExploration.tangency_stmt := PureExploration.tangency
#print axioms PureExploration.tangency
example : PureExploration.design_duality_stmt := PureExploration.design_duality
#print axioms PureExploration.design_duality
example : PureExploration.tangent_error_stmt := PureExploration.tangent_error
#print axioms PureExploration.tangent_error
example : PureExploration.design_optimum_stmt := PureExploration.design_optimum
#print axioms PureExploration.design_optimum
example : PureExploration.design_loss_stmt := PureExploration.design_loss
#print axioms PureExploration.design_loss
example : PureExploration.design_geometry_stmt := PureExploration.design_geometry
#print axioms PureExploration.design_geometry
example : PureExploration.design_scale_stmt := PureExploration.design_scale
#print axioms PureExploration.design_scale
example : PureExploration.gap_tangent_stmt := PureExploration.gap_tangent
#print axioms PureExploration.gap_tangent
example : PureExploration.gap_sensitivity_stmt := PureExploration.gap_sensitivity
#print axioms PureExploration.gap_sensitivity
example : PureExploration.count_monotone_stmt := PureExploration.count_monotone
#print axioms PureExploration.count_monotone
example : PureExploration.grid_overshoot_stmt := PureExploration.grid_overshoot
#print axioms PureExploration.grid_overshoot
example : PureExploration.inverse_error_stmt := PureExploration.inverse_error
#print axioms PureExploration.inverse_error
example : PureExploration.paid_tangent_stmt := PureExploration.paid_tangent
#print axioms PureExploration.paid_tangent
example : PureExploration.noise_absorption_stmt := PureExploration.noise_absorption
#print axioms PureExploration.noise_absorption
example : PureExploration.total_charge_stmt := PureExploration.total_charge
#print axioms PureExploration.total_charge
example : PureExploration.comparison_charge_stmt := PureExploration.comparison_charge
#print axioms PureExploration.comparison_charge
example : PureExploration.price_accounting_stmt := PureExploration.price_accounting
#print axioms PureExploration.price_accounting
example : PureExploration.weighted_lower_stmt := PureExploration.weighted_lower
#print axioms PureExploration.weighted_lower
example : PureExploration.derivative_floor_stmt := PureExploration.derivative_floor
#print axioms PureExploration.derivative_floor
example : PureExploration.tilt_interval_stmt := PureExploration.tilt_interval
#print axioms PureExploration.tilt_interval
example : PureExploration.information_split_stmt := PureExploration.information_split
#print axioms PureExploration.information_split
example : PureExploration.gibbs_stmt := PureExploration.gibbs
#print axioms PureExploration.gibbs
example : PureExploration.small_group_entropy_stmt := PureExploration.small_group_entropy
#print axioms PureExploration.small_group_entropy
example : PureExploration.sign_reduction_stmt := PureExploration.sign_reduction
#print axioms PureExploration.sign_reduction
example : PureExploration.slope_efficiency_stmt := PureExploration.slope_efficiency
#print axioms PureExploration.slope_efficiency
example : PureExploration.grid_cost_stmt := PureExploration.grid_cost
#print axioms PureExploration.grid_cost
example : PureExploration.calibrate_stmt := PureExploration.calibrate
#print axioms PureExploration.calibrate
example : PureExploration.weighted_comparison_stmt := PureExploration.weighted_comparison
#print axioms PureExploration.weighted_comparison
example : PureExploration.tail_inverse_stmt := PureExploration.tail_inverse
#print axioms PureExploration.tail_inverse
example : PureExploration.exponential_step_stmt := PureExploration.exponential_step
#print axioms PureExploration.exponential_step
example : PureExploration.null_increment_stmt := PureExploration.null_increment
#print axioms PureExploration.null_increment
example : PureExploration.null_ledger_stmt := PureExploration.null_ledger
#print axioms PureExploration.null_ledger
example : PureExploration.increment_covariance_stmt := PureExploration.increment_covariance
#print axioms PureExploration.increment_covariance
example : PureExploration.residual_covariance_stmt := PureExploration.residual_covariance
#print axioms PureExploration.residual_covariance
example : PureExploration.residual_shift_stmt := PureExploration.residual_shift
#print axioms PureExploration.residual_shift
example : PureExploration.residual_linear_stmt := PureExploration.residual_linear
#print axioms PureExploration.residual_linear
example : PureExploration.reconstruct_stmt := PureExploration.reconstruct
#print axioms PureExploration.reconstruct
example : PureExploration.center_minimum_stmt := PureExploration.center_minimum
#print axioms PureExploration.center_minimum
example : PureExploration.least_shift_stmt := PureExploration.least_shift
#print axioms PureExploration.least_shift
example : PureExploration.gaussian_score_stmt := PureExploration.gaussian_score
#print axioms PureExploration.gaussian_score
example : PureExploration.thresholds_stmt := PureExploration.thresholds
#print axioms PureExploration.thresholds
example : PureExploration.policy_recovery_stmt := PureExploration.policy_recovery
#print axioms PureExploration.policy_recovery
example : PureExploration.flow_pairing_stmt := PureExploration.flow_pairing
#print axioms PureExploration.flow_pairing
example : PureExploration.bellman_gap_stmt := PureExploration.bellman_gap
#print axioms PureExploration.bellman_gap
example : PureExploration.bellman_lower_stmt := PureExploration.bellman_lower
#print axioms PureExploration.bellman_lower
example : PureExploration.bellman_attain_stmt := PureExploration.bellman_attain
#print axioms PureExploration.bellman_attain
example : PureExploration.finite_horizon_lower_stmt := PureExploration.finite_horizon_lower
#print axioms PureExploration.finite_horizon_lower
example : PureExploration.flow_nonnegative_stmt := PureExploration.flow_nonnegative
#print axioms PureExploration.flow_nonnegative
example : PureExploration.step_diameter_stmt := PureExploration.step_diameter
#print axioms PureExploration.step_diameter
example : PureExploration.score_rounding_stmt := PureExploration.score_rounding
#print axioms PureExploration.score_rounding
example : PureExploration.risk_floor_stmt := PureExploration.risk_floor
#print axioms PureExploration.risk_floor
example : PureExploration.path_transfer_stmt := PureExploration.path_transfer
#print axioms PureExploration.path_transfer
example : PureExploration.path_product_stmt := PureExploration.path_product
#print axioms PureExploration.path_product
example : PureExploration.rounding_factor_stmt := PureExploration.rounding_factor
#print axioms PureExploration.rounding_factor
example : PureExploration.relative_simulation_stmt := PureExploration.relative_simulation
#print axioms PureExploration.relative_simulation
example : PureExploration.policy_lower_mass_stmt := PureExploration.policy_lower_mass
#print axioms PureExploration.policy_lower_mass
example : PureExploration.uniform_threshold_stmt := PureExploration.uniform_threshold
#print axioms PureExploration.uniform_threshold
example : PureExploration.game_weaken_stmt := PureExploration.game_weaken
#print axioms PureExploration.game_weaken
example : PureExploration.game_padding_stmt := PureExploration.game_padding
#print axioms PureExploration.game_padding
example : PureExploration.batch_strategy_stmt := PureExploration.batch_strategy
#print axioms PureExploration.batch_strategy
example : PureExploration.batch_average_stmt := PureExploration.batch_average
#print axioms PureExploration.batch_average
example : PureExploration.repeat_game_stmt := PureExploration.repeat_game
#print axioms PureExploration.repeat_game
example : PureExploration.repeat_rate_stmt := PureExploration.repeat_rate
#print axioms PureExploration.repeat_rate
example : PureExploration.replace_sum_stmt := PureExploration.replace_sum
#print axioms PureExploration.replace_sum
example : PureExploration.replace_credit_stmt := PureExploration.replace_credit
#print axioms PureExploration.replace_credit
example : PureExploration.credit_nonnegative_stmt := PureExploration.credit_nonnegative
#print axioms PureExploration.credit_nonnegative
example : PureExploration.stock_bound_stmt := PureExploration.stock_bound
#print axioms PureExploration.stock_bound
example : PureExploration.reserve_simulation_stmt := PureExploration.reserve_simulation
#print axioms PureExploration.reserve_simulation
example : PureExploration.finite_transfer_stmt := PureExploration.finite_transfer
#print axioms PureExploration.finite_transfer
example : PureExploration.closed_game_stmt := PureExploration.closed_game
#print axioms PureExploration.closed_game
example : PureExploration.exact_game_comparison_stmt := PureExploration.exact_game_comparison
#print axioms PureExploration.exact_game_comparison
example : PureExploration.restrict_game_stmt := PureExploration.restrict_game
#print axioms PureExploration.restrict_game
example : PureExploration.obstruction_stmt := PureExploration.obstruction
#print axioms PureExploration.obstruction
example : PureExploration.finite_criterion_stmt := PureExploration.finite_criterion
#print axioms PureExploration.finite_criterion
example : PureExploration.potential_square_stmt := PureExploration.potential_square
#print axioms PureExploration.potential_square
example : PureExploration.gaussian_density_stmt := PureExploration.gaussian_density
#print axioms PureExploration.gaussian_density
example : PureExploration.smoothing_potential_stmt := PureExploration.smoothing_potential
#print axioms PureExploration.smoothing_potential
example : PureExploration.initial_density_stmt := PureExploration.initial_density
#print axioms PureExploration.initial_density
example : PureExploration.potential_iteration_stmt := PureExploration.potential_iteration
#print axioms PureExploration.potential_iteration
example : PureExploration.exponential_risk_stmt := PureExploration.exponential_risk
#print axioms PureExploration.exponential_risk
example : PureExploration.opponent_likelihood_stmt := PureExploration.opponent_likelihood
#print axioms PureExploration.opponent_likelihood
example : PureExploration.opponent_tilt_stmt := PureExploration.opponent_tilt
#print axioms PureExploration.opponent_tilt
example : PureExploration.opponent_union_stmt := PureExploration.opponent_union
#print axioms PureExploration.opponent_union
example : PureExploration.binary_variance_stmt := PureExploration.binary_variance
#print axioms PureExploration.binary_variance
example : PureExploration.split_product_stmt := PureExploration.split_product
#print axioms PureExploration.split_product
example : PureExploration.binary_information_stmt := PureExploration.binary_information
#print axioms PureExploration.binary_information
example : PureExploration.threshold_conflict_stmt := PureExploration.threshold_conflict
#print axioms PureExploration.threshold_conflict
example : PureExploration.two_thresholds_stmt := PureExploration.two_thresholds
#print axioms PureExploration.two_thresholds
example : PureExploration.tape_overlap_ordered_stmt := PureExploration.tape_overlap_ordered
#print axioms PureExploration.tape_overlap_ordered
example : PureExploration.tape_overlap_stmt := PureExploration.tape_overlap
#print axioms PureExploration.tape_overlap
example : PureExploration.drops_sum_stmt := PureExploration.drops_sum
#print axioms PureExploration.drops_sum
example : PureExploration.drop_mono_stmt := PureExploration.drop_mono
#print axioms PureExploration.drop_mono
example : PureExploration.overlap_removed_stmt := PureExploration.overlap_removed
#print axioms PureExploration.overlap_removed
example : PureExploration.square_by_pairs_stmt := PureExploration.square_by_pairs
#print axioms PureExploration.square_by_pairs
example : PureExploration.tapes_to_gram_stmt := PureExploration.tapes_to_gram
#print axioms PureExploration.tapes_to_gram
example : PureExploration.both_early_stmt := PureExploration.both_early
#print axioms PureExploration.both_early
example : PureExploration.signed_variance_stmt := PureExploration.signed_variance
#print axioms PureExploration.signed_variance
example : PureExploration.direct_overlap_test_stmt := PureExploration.direct_overlap_test
#print axioms PureExploration.direct_overlap_test
example : PureExploration.signed_gain_stmt := PureExploration.signed_gain
#print axioms PureExploration.signed_gain
example : PureExploration.calendar_total_stmt := PureExploration.calendar_total
#print axioms PureExploration.calendar_total
example : PureExploration.calendar_tail_stmt := PureExploration.calendar_tail
#print axioms PureExploration.calendar_tail
example : PureExploration.clock_transfer_stmt := PureExploration.clock_transfer
#print axioms PureExploration.clock_transfer
example : PureExploration.calendar_saving_stmt := PureExploration.calendar_saving
#print axioms PureExploration.calendar_saving
example : PureExploration.tape_dot_stmt := PureExploration.tape_dot
#print axioms PureExploration.tape_dot
example : PureExploration.inv_order_stmt := PureExploration.inv_order
#print axioms PureExploration.inv_order
example : PureExploration.saving_nonneg_stmt := PureExploration.saving_nonneg
#print axioms PureExploration.saving_nonneg
example : PureExploration.saving_range_stmt := PureExploration.saving_range
#print axioms PureExploration.saving_range
example : PureExploration.tick_stmt := PureExploration.tick
#print axioms PureExploration.tick
example : PureExploration.clock_variance_stmt := PureExploration.clock_variance
#print axioms PureExploration.clock_variance
example : PureExploration.early_clock_stmt := PureExploration.early_clock
#print axioms PureExploration.early_clock
example : PureExploration.minimum_clock_stmt := PureExploration.minimum_clock
#print axioms PureExploration.minimum_clock
example : PureExploration.joint_saving_stmt := PureExploration.joint_saving
#print axioms PureExploration.joint_saving
example : PureExploration.cost_per_exception_stmt := PureExploration.cost_per_exception
#print axioms PureExploration.cost_per_exception
example : PureExploration.weighted_clock_stmt := PureExploration.weighted_clock
#print axioms PureExploration.weighted_clock
example : PureExploration.retained_split_stmt := PureExploration.retained_split
#print axioms PureExploration.retained_split
example : PureExploration.credit_survivor_stmt := PureExploration.credit_survivor
#print axioms PureExploration.credit_survivor
example : PureExploration.surplus_cost_stmt := PureExploration.surplus_cost
#print axioms PureExploration.surplus_cost
example : PureExploration.comparison_budget_stmt := PureExploration.comparison_budget
#print axioms PureExploration.comparison_budget
example : PureExploration.excess_square_stmt := PureExploration.excess_square
#print axioms PureExploration.excess_square
example : PureExploration.magnitude_limits_stmt := PureExploration.magnitude_limits
#print axioms PureExploration.magnitude_limits
example : PureExploration.reserve_decreases_stmt := PureExploration.reserve_decreases
#print axioms PureExploration.reserve_decreases
example : PureExploration.winner_allowance_stmt := PureExploration.winner_allowance
#print axioms PureExploration.winner_allowance
example : PureExploration.surplus_allowance_stmt := PureExploration.surplus_allowance
#print axioms PureExploration.surplus_allowance
example : PureExploration.joint_budget_stmt := PureExploration.joint_budget
#print axioms PureExploration.joint_budget
example : PureExploration.column_budget_stmt := PureExploration.column_budget
#print axioms PureExploration.column_budget
example : PureExploration.expansion_cost_stmt := PureExploration.expansion_cost
#print axioms PureExploration.expansion_cost
example : PureExploration.winner_cost_stmt := PureExploration.winner_cost
#print axioms PureExploration.winner_cost
example : PureExploration.routed_variance_stmt := PureExploration.routed_variance
#print axioms PureExploration.routed_variance
example : PureExploration.telescope_means_stmt := PureExploration.telescope_means
#print axioms PureExploration.telescope_means
example : PureExploration.path_signal_stmt := PureExploration.path_signal
#print axioms PureExploration.path_signal
example : PureExploration.tape_square_bound_stmt := PureExploration.tape_square_bound
#print axioms PureExploration.tape_square_bound
example : PureExploration.path_square_bound_stmt := PureExploration.path_square_bound
#print axioms PureExploration.path_square_bound
example : PureExploration.observation_cost_stmt := PureExploration.observation_cost
#print axioms PureExploration.observation_cost
example : PureExploration.supporting_sum_stmt := PureExploration.supporting_sum
#print axioms PureExploration.supporting_sum
example : PureExploration.support_length_stmt := PureExploration.support_length
#print axioms PureExploration.support_length
example : PureExploration.contact_optimal_stmt := PureExploration.contact_optimal
#print axioms PureExploration.contact_optimal
example : PureExploration.support_order_stmt := PureExploration.support_order
#print axioms PureExploration.support_order
example : PureExploration.support_ceiling_stmt := PureExploration.support_ceiling
#print axioms PureExploration.support_ceiling
example : PureExploration.scale_elimination_stmt := PureExploration.scale_elimination
#print axioms PureExploration.scale_elimination
example : PureExploration.abel_prefix_stmt := PureExploration.abel_prefix
#print axioms PureExploration.abel_prefix
example : PureExploration.supporting_cut_stmt := PureExploration.supporting_cut
#print axioms PureExploration.supporting_cut
example : PureExploration.all_price_cuts_stmt := PureExploration.all_price_cuts
#print axioms PureExploration.all_price_cuts
example : PureExploration.shape_constants_stmt := PureExploration.shape_constants
#print axioms PureExploration.shape_constants
example : PureExploration.blend_order_stmt := PureExploration.blend_order
#print axioms PureExploration.blend_order
example : PureExploration.blend_constant_stmt := PureExploration.blend_constant
#print axioms PureExploration.blend_constant
example : PureExploration.blend_perspective_stmt := PureExploration.blend_perspective
#print axioms PureExploration.blend_perspective
example : PureExploration.blend_square_stmt := PureExploration.blend_square
#print axioms PureExploration.blend_square
example : PureExploration.shuffle_sum_stmt := PureExploration.shuffle_sum
#print axioms PureExploration.shuffle_sum
example : PureExploration.shuffle_floor_stmt := PureExploration.shuffle_floor
#print axioms PureExploration.shuffle_floor
example : PureExploration.shuffle_guard_stmt := PureExploration.shuffle_guard
#print axioms PureExploration.shuffle_guard
example : PureExploration.shuffle_perspective_stmt := PureExploration.shuffle_perspective
#print axioms PureExploration.shuffle_perspective
example : PureExploration.shuffle_direction_stmt := PureExploration.shuffle_direction
#print axioms PureExploration.shuffle_direction
example : PureExploration.scaled_length_stmt := PureExploration.scaled_length
#print axioms PureExploration.scaled_length
example : PureExploration.mixed_length_stmt := PureExploration.mixed_length
#print axioms PureExploration.mixed_length
example : PureExploration.loss_ratio_stmt := PureExploration.loss_ratio
#print axioms PureExploration.loss_ratio
example : PureExploration.routed_path_bound_stmt := PureExploration.routed_path_bound
#print axioms PureExploration.routed_path_bound
example : PureExploration.subclock_stmt := PureExploration.subclock
#print axioms PureExploration.subclock
example : PureExploration.nested_clocks_stmt := PureExploration.nested_clocks
#print axioms PureExploration.nested_clocks
example : PureExploration.outgoing_limits_stmt := PureExploration.outgoing_limits
#print axioms PureExploration.outgoing_limits
example : PureExploration.mass_support_stmt := PureExploration.mass_support
#print axioms PureExploration.mass_support
example : PureExploration.donated_total_stmt := PureExploration.donated_total
#print axioms PureExploration.donated_total
example : PureExploration.live_holdings_stmt := PureExploration.live_holdings
#print axioms PureExploration.live_holdings
example : PureExploration.no_extra_stmt := PureExploration.no_extra
#print axioms PureExploration.no_extra
example : PureExploration.debit_identity_stmt := PureExploration.debit_identity
#print axioms PureExploration.debit_identity
example : PureExploration.donor_score_stmt := PureExploration.donor_score
#print axioms PureExploration.donor_score
example : PureExploration.ranked_comparisons_stmt := PureExploration.ranked_comparisons
#print axioms PureExploration.ranked_comparisons
example : PureExploration.ranked_cost_stmt := PureExploration.ranked_cost
#print axioms PureExploration.ranked_cost
example : PureExploration.error_path_cost_stmt := PureExploration.error_path_cost
#print axioms PureExploration.error_path_cost
example : PureExploration.witness_rank_stmt := PureExploration.witness_rank
#print axioms PureExploration.witness_rank
example : PureExploration.witness_price_stmt := PureExploration.witness_price
#print axioms PureExploration.witness_price
example : PureExploration.price_two_challengers_stmt := PureExploration.price_two_challengers
#print axioms PureExploration.price_two_challengers
example : PureExploration.static_price_three_stmt := PureExploration.static_price_three
#print axioms PureExploration.static_price_three
example : PureExploration.normalized_price_three_stmt := PureExploration.normalized_price_three
#print axioms PureExploration.normalized_price_three
example : PureExploration.scalar_dual_stmt := PureExploration.scalar_dual
#print axioms PureExploration.scalar_dual
example : PureExploration.contact_dual_stmt := PureExploration.contact_dual
#print axioms PureExploration.contact_dual
example : PureExploration.separation_bound_stmt := PureExploration.separation_bound
#print axioms PureExploration.separation_bound
example : PureExploration.displacement_sum_stmt := PureExploration.displacement_sum
#print axioms PureExploration.displacement_sum
example : PureExploration.hierarchical_converse_stmt := PureExploration.hierarchical_converse
#print axioms PureExploration.hierarchical_converse
example : PureExploration.rate_budget_stmt := PureExploration.rate_budget
#print axioms PureExploration.rate_budget
example : PureExploration.total_width_stmt := PureExploration.total_width
#print axioms PureExploration.total_width
example : PureExploration.reverse_order_stmt := PureExploration.reverse_order
#print axioms PureExploration.reverse_order
example : PureExploration.reverse_expansions_stmt := PureExploration.reverse_expansions
#print axioms PureExploration.reverse_expansions
example : PureExploration.virtual_subset_stmt := PureExploration.virtual_subset
#print axioms PureExploration.virtual_subset
example : PureExploration.bookends_stmt := PureExploration.bookends
#print axioms PureExploration.bookends
example : PureExploration.virtual_majorization_stmt := PureExploration.virtual_majorization
#print axioms PureExploration.virtual_majorization
example : PureExploration.balanced_norm_stmt := PureExploration.balanced_norm
#print axioms PureExploration.balanced_norm
example : PureExploration.high_dimension_shape_stmt := PureExploration.high_dimension_shape
#print axioms PureExploration.high_dimension_shape

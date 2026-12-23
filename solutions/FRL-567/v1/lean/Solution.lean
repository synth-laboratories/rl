import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
namespace FrontierRL.Censor567

open Finset Real
open MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def derivU (μ a x : ℝ) : ℝ := μ * (a * x ^ (a-1))

def augmented (μ a c x : ℝ) : ℝ := μ * x ^ a + c/2*x^2
def slopeU (μ a c x : ℝ) : ℝ := derivU μ a x + c*x

theorem augmented_deriv {μ a c x : ℝ} (hx : 0 < x) :
    HasDerivAt (augmented μ a c) (slopeU μ a c x) x := by
  have h := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hx.ne')).const_mul μ
  have s := ((hasDerivAt_id' x).pow 2).const_mul (c/2)
  convert h.add s using 1
  unfold slopeU derivU
  norm_num
  ring

theorem slopeU_deriv {μ a c x : ℝ} (hx : 0 < x) :
    HasDerivAt (slopeU μ a c) (μ * (a * ((a-1)*x^(a-1-1))) + c) x := by
  have h := ((Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hx.ne')).const_mul a).const_mul μ
  have s := (hasDerivAt_id' x).const_mul c
  convert h.add s using 1
  simp

theorem slopeU_anti {μ a c : ℝ} (hu : 0 ≤ μ) (ha : 0 < a) (hb : a < 1)
    (hc : c ≤ μ*a*(1-a)) : AntitoneOn (slopeU μ a c) (Set.Ioc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · exact fun x hx => (slopeU_deriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    exact (slopeU_deriv (interior_subset hx).1).differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨hx0,hx1⟩ := interior_subset hx
    rw [(slopeU_deriv hx0).deriv]
    have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1
      (show a-1-1 ≤ 0 by linarith)
    have g := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg hu ha.le)
      (sub_nonneg.mpr hb.le))
    linarith only [g,hc]

theorem tangent {f g : ℝ → ℝ} {x y : ℝ}
    (hd : ∀ z ∈ Set.Ioc (0:ℝ) 1, HasDerivAt f (g z) z)
    (hg : AntitoneOn g (Set.Ioc 0 1)) (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) : f x - f y ≤ g y * (x-y) := by
  have aux (v w : ℝ) (hv : v ∈ Set.Ioc (0:ℝ) 1) (hw : w ∈ Set.Ioc (0:ℝ) 1)
      (hlt : v < w) : ∃ t ∈ Set.Ioc (0:ℝ) 1, v < t ∧ t < w ∧
      f w - f v = g t * (w-v) := by
    have h (t : ℝ) (ht : t ∈ Set.Icc v w) : t ∈ Set.Ioc (0:ℝ) 1 :=
      ⟨hv.1.trans_le ht.1,ht.2.trans hw.2⟩
    obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope f g hlt
      (fun t ht => (hd t (h t ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (h t (Set.Ioo_subset_Icc_self ht)))
    exact ⟨t,h t (Set.Ioo_subset_Icc_self ht),ht.1,ht.2,
      ((eq_div_iff (sub_pos.mpr hlt).ne').mp hs).symm⟩
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨t,ht,_,h₁,h₂⟩ := aux x y hx hy h
    linarith only [h₂,mul_le_mul_of_nonneg_right (hg ht hy h₁.le) (sub_nonneg.mpr h.le)]
  · simp [h]
  · obtain ⟨t,ht,h₁,_,h₂⟩ := aux y x hy hx h
    exact h₂.le.trans (mul_le_mul_of_nonneg_right (hg hy ht h₁.le) (sub_nonneg.mpr h.le))

theorem power_loss {x y μ a c : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) (hu : 0 ≤ μ) (ha : 0 < a) (hb : a < 1)
    (hc : c ≤ μ*a*(1-a)) :
    μ * x ^ a - μ * y ^ a ≤ derivU μ a y * (x-y) - c/2 * (x-y)^2 := by
  have h := tangent (f:=augmented μ a c) (g:=slopeU μ a c)
    (fun _ hz => augmented_deriv hz.1) (slopeU_anti hu ha hb hc) hx hy
  unfold augmented slopeU at h
  linarith only [h]

theorem power_grad {x a b : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1)
    (ha : 0 < a) (hb : a < 1) (hp : 0 < b) (h : b ≤ x) :
    0 ≤ a * x^(a-1) ∧ a * x^(a-1) ≤ 1/b := by
  rw [Real.rpow_sub_one hx.1.ne', ← mul_div_assoc]
  have p := Real.rpow_pos_of_pos hx.1 a
  exact ⟨div_nonneg (mul_nonneg ha.le p.le) hx.1.le,
    div_le_div₀ zero_le_one (mul_le_one₀ hb.le p.le (Real.rpow_le_one hx.1.le hx.2 ha.le))
      hp h⟩

theorem young {z d g b c : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hg : 0 ≤ g ∧ g ≤ 1/b) :
    z * g * d - c/2 * d^2 ≤ z^2 / (2*c*b^2) := by
  have h := (le_div_iff₀ hb).mp hg.2
  have hsq : (g*b)^2 ≤ 1 := pow_le_one₀ (mul_nonneg hg.1 hb.le) h
  apply (le_div_iff₀ (by positivity : 0 < 2*c*b^2)).mpr
  linarith only [sq_nonneg (c*b*d - z*g*b), mul_le_mul_of_nonneg_left hsq (sq_nonneg z)]

theorem coordinate_price {x y μ ν a c b price : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hu : 0 ≤ μ) (ha : 0 < a) (hb : a < 1) (hc : c ≤ μ*a*(1-a))
    (hp : 0 < c) (hpos : 0 < b) (h : b ≤ y) (hs : derivU ν a y = price) :
    μ*x^a - μ*y^a ≤ price*(x-y) + (μ-ν)^2/(2*c*b^2) := by
  have h₁ := power_loss hx hy hu ha hb hc
  have h₂ := young (z:=μ-ν) (d:=x-y) hp hpos (power_grad hy ha hb hpos h)
  rw [← hs]
  unfold derivU at *
  linarith only [h₁,h₂]

def score {K : ℕ} (a μ x : Fin K → ℝ) := ∑ i, μ i * (x i)^(a i)
def err {K : ℕ} (μ ν : Fin K → ℝ) := ∑ i, (μ i-ν i)^2

theorem allocation_price {K : ℕ} {x y μ ν a : Fin K → ℝ} {b c price : ℝ}
    (hx : ∀ i, x i ∈ Set.Ioc (0:ℝ) 1) (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    (hsx : ∑ i, x i = 1) (hsy : ∑ i, y i = 1)
    (hu : ∀ i, 0 ≤ μ i) (ha : ∀ i, 0 < a i ∧ a i < 1)
    (hc : ∀ i, c ≤ μ i*a i*(1-a i)) (hp : 0 < c) (hb : 0 < b)
    (h : ∀ i, b ≤ y i) (hs : ∀ i, derivU (ν i) (a i) (y i) = price) :
    score a μ x - score a μ y ≤ err μ ν / (2*c*b^2) := by
  unfold score err
  have H := sum_le_sum (s := (univ : Finset (Fin K))) fun i _ =>
    coordinate_price (hx i) (hy i) (hu i) (ha i).1 (ha i).2 (hc i) hp hb (h i) (hs i)
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hsx, hsy, sub_self, mul_zero,
    zero_add, div_eq_mul_inv, ← Finset.sum_mul] at H
  rw [div_eq_mul_inv]
  exact H

theorem multiplier_bound {K : ℕ} {ν a y : Fin K → ℝ} {price : ℝ}
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (hsy : ∑ i, y i = 1)
    (hv : ∀ i, ν i ∈ Set.Ioc (0:ℝ) 1) (ha : ∀ i, 0 < a i ∧ a i < 1)
    (hs : ∀ i, derivU (ν i) (a i) (y i) = price) : price ≤ K := by
  have bound (i : Fin K) : price * y i ≤ 1 := by
    rw [← hs i, derivU, Real.rpow_sub_one (hy i).1.ne', ← mul_assoc,
      ← mul_div_assoc, div_mul_cancel₀ _ (hy i).1.ne']
    exact mul_le_one₀ (mul_le_one₀ (hv i).2 (ha i).1.le (ha i).2.le)
      (Real.rpow_nonneg (hy i).1.le _) (Real.rpow_le_one (hy i).1.le (hy i).2 (ha i).1.le)
  have h := sum_le_sum (s:=univ) (fun i _ => bound i)
  simpa [← mul_sum,hsy] using h

def lowest (m u v K : ℝ) : ℝ := (m*u/(2*K)) ^ (1/(1-v))

theorem positive_share {m u v K x ν a price : ℝ} (hm : 0 < m)
    (hu : 0 < u) (hv : v < 1) (hK : 0 < K)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (ha : u ≤ a) (hb : a ≤ v) (hn : m/2 ≤ ν)
    (hs : derivU ν a x = price) (hp : price ≤ K) :
    lowest m u v K ≤ x := by
  have h1 : 0 < 1-a := by linarith
  have h2 : 0 < 1-v := by linarith
  have h3 : price * x^(1-a) = ν*a := by
    rw [← hs, derivU, ← mul_assoc, mul_assoc (ν*a), ← Real.rpow_add hx.1]
    rw [show a-1+(1-a) = 0 by ring, Real.rpow_zero,mul_one]
  have h4 : m*u/(2*K) ≤ x^(1-a) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
    have h := mul_le_mul hn ha hu.le (show 0 ≤ ν by linarith)
    linarith only [h,h3,mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hx.1.le (1-a))]
  unfold lowest
  apply le_trans (Real.rpow_le_rpow (by positivity) h4
    (show 0 ≤ 1/(1-v) by positivity))
  have g := Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos hx.1 (1-a))
    (Real.rpow_le_one hx.1.le hx.2 h1.le)
    (show 1/(1-a) ≤ 1/(1-v) from one_div_le_one_div_of_le h2 (by linarith))
  rw [← Real.rpow_mul hx.1.le (1-a) (1/(1-a)), mul_one_div_cancel h1.ne', Real.rpow_one] at g
  exact g

theorem power_cover {x a : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) (ha : a < 1) :
    x ≤ x^a := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 ha.le

theorem good_inputs {K : ℕ} {μ ν : Fin K → ℝ} {m : ℝ} (hm : 0 < m)
    (hμ : ∀ i, m ≤ μ i) (h : err μ ν ≤ m^2/4) (i : Fin K) : m/2 ≤ ν i := by
  have h₁ : (μ i-ν i)^2 ≤ err μ ν := single_le_sum
    (f:=fun j => (μ j-ν j)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have h₂ : μ i-ν i ≤ m/2 := le_of_sq_le_sq (by linarith) (by positivity)
  linarith [hμ i]

theorem square_sum {n : ℕ} (Y : Fin n → Ω → ℝ)
    (hint : ∀ i j, Integrable (fun w => Y i w * Y j w) P)
    (huncor : ∀ i j, i ≠ j → (∫ w, Y i w * Y j w ∂P) = 0) :
    Integrable (fun w => (∑ i, Y i w)^2) P ∧
    (∫ w, (∑ i, Y i w)^2 ∂P) = ∑ i, ∫ w, Y i w ^ 2 ∂P := by
  have h (w : Ω) : (∑ i, Y i w)^2 = ∑ i, ∑ j, Y i w * Y j w := by
    simp only [← mul_sum, ← Finset.sum_mul, sq]
  have h₁ (i : Fin n) : Integrable (fun w => ∑ j, Y i w * Y j w) P :=
    integrable_finset_sum univ (fun j _ => hint i j)
  simp only [h]
  refine ⟨integrable_finset_sum univ (fun i _ => h₁ i), ?_⟩
  rw [integral_finset_sum univ (fun i _ => h₁ i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum univ (f:=fun j w => Y i w * Y j w) (fun j _ => hint i j)]
  rw [sum_eq_single i]
  · simp only [sq]
  · intro j _ hj
    exact huncor i j (Ne.symm hj)
  · simp

theorem truncated_sq {μ x : ℝ} (hμ : μ ≤ 1) : (min 1 x - μ)^2 ≤ (x-μ)^2 := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hμ) (by linarith) _

def estimate {n : ℕ} (Y : Fin n → Ω → ℝ) (p : ℝ) (w : Ω) : ℝ :=
  min 1 ((∑ i, Y i w) / (n*p))

theorem masked_mse {n : ℕ} (Y : Fin n → Ω → ℝ) (hn : 0 < n) {p μ : ℝ}
    (hp : 0 < p) (hμ : μ ≤ 1)
    (hint : ∀ i j, Integrable (fun w => (Y i w - p*μ) * (Y j w - p*μ)) P)
    (hc : ∀ i j, i ≠ j → (∫ w, (Y i w - p*μ) * (Y j w - p*μ) ∂P) = 0)
    (hvar : ∀ i, (∫ w, (Y i w - p*μ)^2 ∂P) ≤ p) :
    (∫ w, (estimate Y p w - μ)^2 ∂P) ≤ 1/(n*p) := by
  let Z := fun i w => Y i w - p*μ
  have hh := square_sum (P:=P) Z hint hc
  have hnp : 0 < (n:ℝ)*p := by positivity
  calc
    _ ≤ ∫ w, (∑ i, Z i w)^2 / ((n:ℝ)*p)^2 ∂P := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hh.1.div_const _)
      apply Filter.Eventually.of_forall
      intro w
      apply le_trans (truncated_sq (x:=(∑ i, Y i w)/((n:ℝ)*p)) hμ)
      have hh' : (∑ i, Y i w)/((n:ℝ)*p) - μ = (∑ i, Z i w)/((n:ℝ)*p) := by
        simp only [Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hh', div_pow]
    _ ≤ _ := by
      rw [integral_div, hh.2]
      have hs : (∑ i, ∫ w, Z i w ^ 2 ∂P) ≤ (n:ℝ)*p := by
        simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
          sum_le_sum (s:=univ) (f:=fun i => ∫ w, Z i w ^ 2 ∂P) (g:=fun _ => p)
            (fun i _ => hvar i)
      apply (div_le_div_of_nonneg_right hs (sq_nonneg _)).trans
      exact (show (n:ℝ)*p/((n:ℝ)*p)^2 = 1/((n:ℝ)*p) by field_simp).le

theorem variance_mask [IsProbabilityMeasure P] {Y B : Ω → ℝ} {p μ : ℝ}
    (hb : Integrable B P) (hy : Integrable Y P)
    (hs : Integrable (fun w => (Y w)^2) P)
    (h : ∀ w, 0 ≤ Y w ∧ Y w ≤ B w ∧ B w ≤ 1)
    (hp : (∫ w, B w ∂P) = p) (hm : (∫ w, Y w ∂P) = p*μ) :
    (∫ w, (Y w-p*μ)^2 ∂P) ≤ p := by
  have le : (∫ w, (Y w)^2 ∂P) ≤ ∫ w, B w ∂P := by
    apply integral_mono hs hb
    intro w
    obtain ⟨h₁,h₂,h₃⟩ := h w
    dsimp
    nlinarith only [h₂, mul_nonneg h₁ (sub_nonneg.mpr (h₂.trans h₃))]
  simp only [sub_sq]
  have I : Integrable (fun w => 2 * Y w * (p*μ)) P := (hy.const_mul _).mul_const _
  have J : Integrable (fun w => Y w ^ 2 - 2 * Y w * (p*μ)) P := hs.sub I
  rw [integral_add J (integrable_const _),
    integral_sub hs I, integral_mul_const,
    integral_const_mul,hm,integral_const]
  simp [Measure.real]
  linarith only [le,hp,sq_nonneg (p*μ)]

theorem all_coordinates {K : ℕ} {n b : ℝ} (hn : 0 < n) (hb : 0 < b)
    (x : Fin K → Ω → ℝ) (p : Fin K → ℝ)
    (hh : ∀ i, b ≤ p i) (hi : ∀ i, Integrable (x i) P)
    (he : ∀ i, (∫ w, x i w ∂P) ≤ 1/(n*p i)) :
    (∫ w, ∑ i, x i w ∂P) ≤ K/(n*b) := by
  rw [integral_finset_sum univ (fun i _ => hi i)]
  calc
    _ ≤ ∑ _i : Fin K, 1/(n*b) :=
      sum_le_sum fun i _ => (he i).trans (one_div_le_one_div_of_le (mul_pos hn hb)
        (mul_le_mul_of_nonneg_left (hh i) hn.le))
    _ = _ := by simp [div_eq_mul_inv]

theorem floor_mse {K n : ℝ} (hK : 0 < K) (hn : 0 < n) :
    K / (n*(1/(K*√n))) = K^2/√n := by
  have h := Real.sqrt_pos.mpr hn
  field_simp
  rw [Real.sq_sqrt hn.le]

def momentConstant (K b m : ℝ) : ℝ := K/b + 4*√2*K^4/m^2

theorem integrate_step [IsProbabilityMeasure P] {K b m n : ℝ} {loss input : Ω → ℝ}
    (hK : 0 < K) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (hi : Integrable input P) (hl : Integrable loss P)
    (hnn : ∀ w, 0 ≤ input w)
    (prev : (∫ w, input w ∂P) ≤ K^2/√(n/2))
    (floorBound : ∀ w, loss w ≤ K^2/√n)
    (interior : ∀ w, input w ≤ m^2/4 → loss w ≤ K/(n*b)) :
    (∫ w, loss w ∂P) ≤ momentConstant K b m/n := by
  let r := 4*K^2/(m^2*√n)
  have h : 0 ≤ r := by unfold r; positivity
  have h₁ := Real.sqrt_pos.mpr hn
  have h₂ : 0 < √(2:ℝ) := by positivity
  calc
    _ ≤ ∫ w, K/(n*b) + r * input w ∂P := by
      apply integral_mono hl ((integrable_const _).add (hi.const_mul _))
      intro w
      by_cases hgood : input w ≤ m^2/4
      · exact (interior w hgood).trans (le_add_of_nonneg_right (mul_nonneg h (hnn w)))
      · have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge hgood) h
        have hid : r * (m^2/4) = K^2/√n := by unfold r; field_simp
        exact (floorBound w).trans ((hid.ge.trans hmul).trans
          (le_add_of_nonneg_left (by positivity)))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
        integral_const,show P.real Set.univ = 1 by simp [Measure.real],one_smul]
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left prev h)).trans
      unfold momentConstant r
      rw [Real.sqrt_div hn.le]
      apply le_of_eq
      field_simp
      rw [Real.sq_sqrt hn.le]
      ring

def stability (K b c m : ℝ) := max (2/(c*b^2)) (4*K/m^2)

theorem good_bad_price {K b c m e r : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hb : 0 < b) (he : 0 ≤ e) (hK : 0 ≤ K)
    (good : e ≤ m^2/4 → r ≤ e/(2*c*b^2)) (worst : r ≤ K) :
    r ≤ stability K b c m * e := by
  unfold stability
  by_cases h : e ≤ m^2/4
  · apply (good h).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
    field_simp
    linarith
  · apply worst.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < m^2)]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hK]

/-- One block of length n supplies the estimate for at most 2n more rounds.
The conditional error v is averaged over the incoming histories. -/
structure Fresh (P : Measure Ω) (K b m L n R : ℝ) (u v : Ω → ℝ) : Prop where
  prior_integrable : Integrable u P
  next_integrable : Integrable v P
  squared : ∀ w, 0 ≤ u w
  prior : (∫ w, u w ∂P) ≤ K^2/√(n/2)
  floor : ∀ w, v w ≤ K^2/√n
  interior : ∀ w, u w ≤ m^2/4 → v w ≤ K/(n*b)
  next_cost : R ≤ 2*n*L*(∫ w, v w ∂P)

theorem Fresh.cost [IsProbabilityMeasure P] {K b m L n R : ℝ} {u v : Ω → ℝ}
    (h : Fresh P K b m L n R u v)
    (hK : 0 < K) (hb : 0 < b) (hm : 0 < m) (hL : 0 ≤ L) (hn : 0 < n) :
    R ≤ 2*L*momentConstant K b m := by
  have bound := integrate_step hK hb hm hn h.prior_integrable h.next_integrable h.squared
    h.prior h.floor h.interior
  apply h.next_cost.trans
  apply (mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*n*L by positivity)).trans
  apply le_of_eq
  field_simp

theorem geometric_cost {K A : ℝ} (r : ℕ → ℝ) (cut j : ℕ)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (early : ∀ i ≤ cut, r i ≤ K*2^i)
    (late : ∀ i ≥ cut, i < j → r (i+1) ≤ A) :
    ∑ i ∈ range (j+1), r i ≤ 2*K*2^cut + (j+1:ℝ)*A := by
  have small (i : ℕ) (hi : i ≤ cut) : ∑ l ∈ range (i+1), r l ≤ 2*K*2^i - K := by
    induction i with
    | zero => simpa using (show r 0 ≤ 2*K*2^0 - K by linarith [early 0 hi])
    | succ i ih =>
      rw [sum_range_succ, pow_succ]
      have h := early (i+1) hi
      rw [pow_succ] at h
      linarith only [ih (by omega), h]
  induction j with
  | zero =>
    rw [sum_range_one]
    have h := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=cut)
    push_cast
    linarith [mul_le_mul_of_nonneg_left h hK,early 0 (Nat.zero_le _)]
  | succ j ih =>
    by_cases h : j < cut
    · have b := small (j+1) h
      have c := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show j+1 ≤ cut from h)) hK
      have d := mul_nonneg (show 0 ≤ ((j+1:ℕ):ℝ)+1 by positivity) hA
      linarith only [b,c,d,hK]
    · rw [sum_range_succ]
      have b := ih (fun i hi hj => late i hi (by omega))
      have c := late j (by omega) (by omega)
      push_cast
      linarith only [b,c]

theorem count_blocks {T : ℝ} {j : ℕ} (hT : (2:ℝ)^j ≤ T) :
    (j:ℝ) ≤ Real.log T / Real.log 2 := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hT

/-- The block cost theorem also allows the last block to be truncated. -/
theorem logarithmic [IsProbabilityMeasure P] {K b m L T : ℝ} {cut j : ℕ}
    (r : ℕ → ℝ) (hK : 0 < K) (hb : 0 < b) (hm : 0 < m) (hL : 0 ≤ L)
    (hT : (2:ℝ)^j ≤ T) (early : ∀ i ≤ cut, r i ≤ K*2^i)
    (fresh : ∀ i ≥ cut, i < j → ∃ u v, Fresh P K b m L (2^i) (r (i+1)) u v) :
    ∑ i ∈ range (j+1), r i ≤
      2*K*2^cut + (1 + Real.log T / Real.log 2)*(2*L*momentConstant K b m) := by
  have h : 0 ≤ 2*L*momentConstant K b m := by unfold momentConstant; positivity
  have late (i : ℕ) (hi : cut ≤ i) (hj : i < j) :
      r (i+1) ≤ 2*L*momentConstant K b m := by
    obtain ⟨u,v,g⟩ := fresh i hi hj
    exact g.cost hK hb hm hL (by positivity)
  apply (geometric_cost r cut j hK.le h early late).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [count_blocks hT]) h)

/-- Two square-root tasks with means (1+t)/2 and 1/2. -/
def optimalShare (t : ℝ) : ℝ := (1+t)^2 / (1+(1+t)^2)

theorem share_separation {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (h : x ≤ y) :
    2/25 * (y-x) ≤ optimalShare y - optimalShare x := by
  have bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 1+(1+t)^2 ≤ 5 := by
    have hlt := pow_le_pow_left₀ (show 0 ≤ 1+t by linarith [ht.1])
      (show 1+t ≤ 2 by linarith [ht.2]) 2
    linarith
  have den : (1+(1+y)^2)*(1+(1+x)^2) ≤ 25 := by
    have b := mul_le_mul (bound _ hy) (bound _ hx) (by positivity) (by norm_num)
    norm_num at b
    exact b
  unfold optimalShare
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  apply (le_div_iff₀ (by positivity : 0 < (1+(1+y)^2)*(1+(1+x)^2))).mpr
  have e := mul_le_mul_of_nonneg_left den (sub_nonneg.mpr h)
  have d := pow_le_pow_left₀ hx.1 h 2
  linarith only [e,d]

theorem uniform_sum (s : ℕ) :
    ∑ u ∈ range (s+1), ((u:ℝ)+1)*((s:ℝ)-u+1) =
      ((s:ℝ)+1)*(s+2)*(s+3)/6 := by
  have aux (n : ℕ) : ∑ u ∈ range n, ((u:ℝ)+1) = (n:ℝ)*(n+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [sum_range_succ]
    have h (u : ℕ) : ((u:ℝ)+1)*(((s+1:ℕ):ℝ)-u+1) =
        ((u:ℝ)+1)*((s:ℝ)-u+1)+((u:ℝ)+1) := by push_cast; ring
    simp_rw [h]
    rw [sum_add_distrib,ih,aux]
    push_cast
    ring

def betaVariance (s u : ℕ) : ℝ :=
  ((u:ℝ)+1)*((s:ℝ)-u+1)/(((s:ℝ)+2)^2*(s+3))

theorem posterior_average (s : ℕ) :
    (∑ u ∈ range (s+1), betaVariance s u) / ((s:ℝ)+1) = 1/(6*(s+2:ℝ)) := by
  unfold betaVariance
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [uniform_sum]
  field_simp

theorem posterior_loss {s : ℕ} {loss diff : Ω → ℝ} {x y : Ω → ℝ}
    (h₁ : ∀ w, x w ∈ Set.Icc (0:ℝ) 1) (h₂ : ∀ w, y w ∈ Set.Icc (0:ℝ) 1)
    (hL : Integrable loss P) (hd : Integrable diff P)
    (hg : ∀ w, loss w = (optimalShare (x w)-optimalShare (y w))^2/2)
    (ht : ∀ w, diff w = (x w-y w)^2/2)
    (hmean : (∫ w, diff w ∂P) = 1/(6*(s+2:ℝ))) :
    1/(15000*(s+2:ℝ)) ≤ (∫ w, loss w ∂P)/16 := by
  have hsep (w : Ω) : (2/25:ℝ)^2 * diff w ≤ loss w := by
    rw [hg,ht]
    rcases le_total (x w) (y w) with h | h
    · have g := share_separation (h₁ w) (h₂ w) h
      have v := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) g 2
      linarith only [v]
    · have g := share_separation (h₂ w) (h₁ w) h
      have v := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) g 2
      linarith only [v]
  have h : (∫ w, (2/25:ℝ)^2 * diff w ∂P) ≤ (∫ w, loss w ∂P) :=
    integral_mono (hd.const_mul _) hL hsep
  rw [integral_const_mul,hmean] at h
  apply le_trans _ (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 16))
  field_simp
  norm_num

theorem log_increment (s : ℕ) :
    Real.log ((s:ℝ)+3) - Real.log (s+2:ℝ) ≤ 1/((s:ℝ)+2) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  apply le_of_eq
  field_simp
  ring

theorem harmonic_regret (T : ℕ) (r : ℕ → ℝ)
    (h : ∀ s < T, 1/(15000*(s+2:ℝ)) ≤ r s) :
    (Real.log ((T:ℝ)+2) - Real.log 2)/15000 ≤ ∑ s ∈ range T, r s := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ]
    have g := ih (fun i hi => h i (by omega))
    have v := h T (by omega)
    rw [show ((T+1:ℕ):ℝ)+2 = (T:ℝ)+3 by push_cast; ring]
    have b := log_increment T
    rw [show 1/(15000*(T+2:ℝ)) = (1/((T:ℝ)+2))/15000 by field_simp] at v
    linarith only [g,v,b]

end

-- Target comparisons and dependency checks.
example : ∀ {μ a c x : ℝ} (_hx : 0 < x), HasDerivAt (augmented μ a c) (slopeU μ a c x) x := FrontierRL.Censor567.augmented_deriv
#print axioms FrontierRL.Censor567.augmented_deriv
example : ∀ {μ a c x : ℝ} (_hx : 0 < x), HasDerivAt (slopeU μ a c) (μ * (a * ((a-1)*x^(a-1-1))) + c) x := FrontierRL.Censor567.slopeU_deriv
#print axioms FrontierRL.Censor567.slopeU_deriv
example : ∀ {μ a c : ℝ} (_hu : 0 ≤ μ) (_ha : 0 < a) (_hb : a < 1) (_hc : c ≤ μ*a*(1-a)), AntitoneOn (slopeU μ a c) (Set.Ioc 0 1) := FrontierRL.Censor567.slopeU_anti
#print axioms FrontierRL.Censor567.slopeU_anti
example : ∀ {f g : ℝ → ℝ} {x y : ℝ} (_hd : ∀ z ∈ Set.Ioc (0:ℝ) 1, HasDerivAt f (g z) z) (_hg : AntitoneOn g (Set.Ioc 0 1)) (_hx : x ∈ Set.Ioc (0:ℝ) 1) (_hy : y ∈ Set.Ioc (0:ℝ) 1), f x - f y ≤ g y * (x-y) := FrontierRL.Censor567.tangent
#print axioms FrontierRL.Censor567.tangent
example : ∀ {x y μ a c : ℝ} (_hx : x ∈ Set.Ioc (0:ℝ) 1) (_hy : y ∈ Set.Ioc (0:ℝ) 1) (_hu : 0 ≤ μ) (_ha : 0 < a) (_hb : a < 1) (_hc : c ≤ μ*a*(1-a)), μ * x ^ a - μ * y ^ a ≤ derivU μ a y * (x-y) - c/2 * (x-y)^2 := FrontierRL.Censor567.power_loss
#print axioms FrontierRL.Censor567.power_loss
example : ∀ {x a b : ℝ} (_hx : x ∈ Set.Ioc (0:ℝ) 1) (_ha : 0 < a) (_hb : a < 1) (_hp : 0 < b) (_h : b ≤ x), 0 ≤ a * x^(a-1) ∧ a * x^(a-1) ≤ 1/b := FrontierRL.Censor567.power_grad
#print axioms FrontierRL.Censor567.power_grad
example : ∀ {z d g b c : ℝ} (_hc : 0 < c) (_hb : 0 < b) (_hg : 0 ≤ g ∧ g ≤ 1/b), z * g * d - c/2 * d^2 ≤ z^2 / (2*c*b^2) := FrontierRL.Censor567.young
#print axioms FrontierRL.Censor567.young
example : ∀ {x y μ ν a c b price : ℝ} (_hx : x ∈ Set.Ioc (0:ℝ) 1) (_hy : y ∈ Set.Ioc (0:ℝ) 1) (_hu : 0 ≤ μ) (_ha : 0 < a) (_hb : a < 1) (_hc : c ≤ μ*a*(1-a)) (_hp : 0 < c) (_hpos : 0 < b) (_h : b ≤ y) (_hs : derivU ν a y = price), μ*x^a - μ*y^a ≤ price*(x-y) + (μ-ν)^2/(2*c*b^2) := FrontierRL.Censor567.coordinate_price
#print axioms FrontierRL.Censor567.coordinate_price
example : ∀ {K : ℕ} {x y μ ν a : Fin K → ℝ} {b c price : ℝ} (_hx : ∀ i, x i ∈ Set.Ioc (0:ℝ) 1) (_hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (_hsx : ∑ i, x i = 1) (_hsy : ∑ i, y i = 1) (_hu : ∀ i, 0 ≤ μ i) (_ha : ∀ i, 0 < a i ∧ a i < 1) (_hc : ∀ i, c ≤ μ i*a i*(1-a i)) (_hp : 0 < c) (_hb : 0 < b) (_h : ∀ i, b ≤ y i) (_hs : ∀ i, derivU (ν i) (a i) (y i) = price), score a μ x - score a μ y ≤ err μ ν / (2*c*b^2) := FrontierRL.Censor567.allocation_price
#print axioms FrontierRL.Censor567.allocation_price
example : ∀ {K : ℕ} {ν a y : Fin K → ℝ} {price : ℝ} (_hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (_hsy : ∑ i, y i = 1) (_hv : ∀ i, ν i ∈ Set.Ioc (0:ℝ) 1) (_ha : ∀ i, 0 < a i ∧ a i < 1) (_hs : ∀ i, derivU (ν i) (a i) (y i) = price), price ≤ K := FrontierRL.Censor567.multiplier_bound
#print axioms FrontierRL.Censor567.multiplier_bound
example : ∀ {m u v K x ν a price : ℝ} (_hm : 0 < m) (_hu : 0 < u) (_hv : v < 1) (_hK : 0 < K) (_hx : x ∈ Set.Ioc (0:ℝ) 1) (_ha : u ≤ a) (_hb : a ≤ v) (_hn : m/2 ≤ ν) (_hs : derivU ν a x = price) (_hp : price ≤ K), lowest m u v K ≤ x := FrontierRL.Censor567.positive_share
#print axioms FrontierRL.Censor567.positive_share
example : ∀ {x a : ℝ} (_hx : x ∈ Set.Ioc (0:ℝ) 1) (_ha : a < 1), x ≤ x^a := FrontierRL.Censor567.power_cover
#print axioms FrontierRL.Censor567.power_cover
example : ∀ {K : ℕ} {μ ν : Fin K → ℝ} {m : ℝ} (_hm : 0 < m) (_hμ : ∀ i, m ≤ μ i) (_h : err μ ν ≤ m^2/4) (i : Fin K), m/2 ≤ ν i := FrontierRL.Censor567.good_inputs
#print axioms FrontierRL.Censor567.good_inputs
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (Y : Fin n → Ω → ℝ) (_hint : ∀ i j, Integrable (fun w => Y i w * Y j w) P) (_huncor : ∀ i j, i ≠ j → (∫ w, Y i w * Y j w ∂P) = 0), Integrable (fun w => (∑ i, Y i w)^2) P ∧ (∫ w, (∑ i, Y i w)^2 ∂P) = ∑ i, ∫ w, Y i w ^ 2 ∂P := FrontierRL.Censor567.square_sum
#print axioms FrontierRL.Censor567.square_sum
example : ∀ {μ x : ℝ} (_hμ : μ ≤ 1), (min 1 x - μ)^2 ≤ (x-μ)^2 := FrontierRL.Censor567.truncated_sq
#print axioms FrontierRL.Censor567.truncated_sq
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (Y : Fin n → Ω → ℝ) (_hn : 0 < n) {p μ : ℝ} (_hp : 0 < p) (_hμ : μ ≤ 1) (_hint : ∀ i j, Integrable (fun w => (Y i w - p*μ) * (Y j w - p*μ)) P) (_hc : ∀ i j, i ≠ j → (∫ w, (Y i w - p*μ) * (Y j w - p*μ) ∂P) = 0) (_hvar : ∀ i, (∫ w, (Y i w - p*μ)^2 ∂P) ≤ p), (∫ w, (estimate Y p w - μ)^2 ∂P) ≤ 1/(n*p) := FrontierRL.Censor567.masked_mse
#print axioms FrontierRL.Censor567.masked_mse
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y B : Ω → ℝ} {p μ : ℝ} (_hb : Integrable B P) (_hy : Integrable Y P) (_hs : Integrable (fun w => (Y w)^2) P) (_h : ∀ w, 0 ≤ Y w ∧ Y w ≤ B w ∧ B w ≤ 1) (_hp : (∫ w, B w ∂P) = p) (_hm : (∫ w, Y w ∂P) = p*μ), (∫ w, (Y w-p*μ)^2 ∂P) ≤ p := FrontierRL.Censor567.variance_mask
#print axioms FrontierRL.Censor567.variance_mask
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ} {n b : ℝ} (_hn : 0 < n) (_hb : 0 < b) (x : Fin K → Ω → ℝ) (p : Fin K → ℝ) (_hh : ∀ i, b ≤ p i) (_hi : ∀ i, Integrable (x i) P) (_he : ∀ i, (∫ w, x i w ∂P) ≤ 1/(n*p i)), (∫ w, ∑ i, x i w ∂P) ≤ K/(n*b) := FrontierRL.Censor567.all_coordinates
#print axioms FrontierRL.Censor567.all_coordinates
example : ∀ {K n : ℝ} (_hK : 0 < K) (_hn : 0 < n), K / (n*(1/(K*√n))) = K^2/√n := FrontierRL.Censor567.floor_mse
#print axioms FrontierRL.Censor567.floor_mse
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K b m n : ℝ} {loss input : Ω → ℝ} (_hK : 0 < K) (_hb : 0 < b) (_hm : 0 < m) (_hn : 0 < n) (_hi : Integrable input P) (_hl : Integrable loss P) (_hnn : ∀ w, 0 ≤ input w) (_prev : (∫ w, input w ∂P) ≤ K^2/√(n/2)) (_floorBound : ∀ w, loss w ≤ K^2/√n) (_interior : ∀ w, input w ≤ m^2/4 → loss w ≤ K/(n*b)), (∫ w, loss w ∂P) ≤ momentConstant K b m/n := FrontierRL.Censor567.integrate_step
#print axioms FrontierRL.Censor567.integrate_step
example : ∀ {K b c m e r : ℝ} (_hm : 0 < m) (_hc : 0 < c) (_hb : 0 < b) (_he : 0 ≤ e) (_hK : 0 ≤ K) (_good : e ≤ m^2/4 → r ≤ e/(2*c*b^2)) (_worst : r ≤ K), r ≤ stability K b c m * e := FrontierRL.Censor567.good_bad_price
#print axioms FrontierRL.Censor567.good_bad_price
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K b m L n R : ℝ} {u v : Ω → ℝ} (_h : Fresh P K b m L n R u v) (_hK : 0 < K) (_hb : 0 < b) (_hm : 0 < m) (_hL : 0 ≤ L) (_hn : 0 < n), R ≤ 2*L*momentConstant K b m := FrontierRL.Censor567.Fresh.cost
#print axioms FrontierRL.Censor567.Fresh.cost
example : ∀ {K A : ℝ} (r : ℕ → ℝ) (cut j : ℕ) (_hK : 0 ≤ K) (_hA : 0 ≤ A) (_early : ∀ i ≤ cut, r i ≤ K*2^i) (_late : ∀ i ≥ cut, i < j → r (i+1) ≤ A), ∑ i ∈ range (j+1), r i ≤ 2*K*2^cut + (j+1:ℝ)*A := FrontierRL.Censor567.geometric_cost
#print axioms FrontierRL.Censor567.geometric_cost
example : ∀ {T : ℝ} {j : ℕ} (_hT : (2:ℝ)^j ≤ T), (j:ℝ) ≤ Real.log T / Real.log 2 := FrontierRL.Censor567.count_blocks
#print axioms FrontierRL.Censor567.count_blocks
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K b m L T : ℝ} {cut j : ℕ} (r : ℕ → ℝ) (_hK : 0 < K) (_hb : 0 < b) (_hm : 0 < m) (_hL : 0 ≤ L) (_hT : (2:ℝ)^j ≤ T) (_early : ∀ i ≤ cut, r i ≤ K*2^i) (_fresh : ∀ i ≥ cut, i < j → ∃ u v, Fresh P K b m L (2^i) (r (i+1)) u v), ∑ i ∈ range (j+1), r i ≤ 2*K*2^cut + (1 + Real.log T / Real.log 2)*(2*L*momentConstant K b m) := FrontierRL.Censor567.logarithmic
#print axioms FrontierRL.Censor567.logarithmic
example : ∀ {x y : ℝ} (_hx : x ∈ Set.Icc (0:ℝ) 1) (_hy : y ∈ Set.Icc (0:ℝ) 1) (_h : x ≤ y), 2/25 * (y-x) ≤ optimalShare y - optimalShare x := FrontierRL.Censor567.share_separation
#print axioms FrontierRL.Censor567.share_separation
example : ∀ (s : ℕ), ∑ u ∈ range (s+1), ((u:ℝ)+1)*((s:ℝ)-u+1) = ((s:ℝ)+1)*(s+2)*(s+3)/6 := FrontierRL.Censor567.uniform_sum
#print axioms FrontierRL.Censor567.uniform_sum
example : ∀ (s : ℕ), (∑ u ∈ range (s+1), betaVariance s u) / ((s:ℝ)+1) = 1/(6*(s+2:ℝ)) := FrontierRL.Censor567.posterior_average
#print axioms FrontierRL.Censor567.posterior_average
example : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : ℕ} {loss diff : Ω → ℝ} {x y : Ω → ℝ} (_h₁ : ∀ w, x w ∈ Set.Icc (0:ℝ) 1) (_h₂ : ∀ w, y w ∈ Set.Icc (0:ℝ) 1) (_hL : Integrable loss P) (_hd : Integrable diff P) (_hg : ∀ w, loss w = (optimalShare (x w)-optimalShare (y w))^2/2) (_ht : ∀ w, diff w = (x w-y w)^2/2) (_hmean : (∫ w, diff w ∂P) = 1/(6*(s+2:ℝ))), 1/(15000*(s+2:ℝ)) ≤ (∫ w, loss w ∂P)/16 := FrontierRL.Censor567.posterior_loss
#print axioms FrontierRL.Censor567.posterior_loss
example : ∀ (s : ℕ), Real.log ((s:ℝ)+3) - Real.log (s+2:ℝ) ≤ 1/((s:ℝ)+2) := FrontierRL.Censor567.log_increment
#print axioms FrontierRL.Censor567.log_increment
example : ∀ (T : ℕ) (r : ℕ → ℝ) (_h : ∀ s < T, 1/(15000*(s+2:ℝ)) ≤ r s), (Real.log ((T:ℝ)+2) - Real.log 2)/15000 ≤ ∑ s ∈ range T, r s := FrontierRL.Censor567.harmonic_regret
#print axioms FrontierRL.Censor567.harmonic_regret

end FrontierRL.Censor567

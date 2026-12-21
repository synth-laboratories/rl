import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace FrontierRL.Shift

abbrev X := Fin 6
abbrev Vec := X → ℝ
abbrev Kernel := X → X → ℝ

noncomputable def compose (p q : Kernel) (x y : X) : ℝ :=
  ∑ z : X, p x z * q z y

noncomputable def rowSq (ν : Vec) (p : Kernel) (x : X) : ℝ :=
  ∑ z : X, (p x z)^2 / ν z

def Markov (ν : Vec) (p : Kernel) : Prop :=
  (∀ x, 0 < ν x) ∧ (∑ x : X, ν x) = 1 ∧
  (∀ x y, 0 ≤ p x y) ∧ (∀ x, (∑ y : X, p x y) = 1) ∧
  (∀ y, (∑ x : X, ν x * p x y) = ν y)

def UnitCentered (ν f : Vec) : Prop :=
  (∑ x : X, ν x * f x) = 0 ∧ (∑ x : X, ν x * (f x)^2) = 1

-- The full kernel equality leaves no further positive singular terms.
-- Constant functions on both sides form the first normalized pair.
def TwoTermSVD (ν : Vec) (a : Kernel) (h σ : ℝ) (left right : Vec) : Prop :=
  0 < σ ∧ σ ≤ h ∧ UnitCentered ν left ∧ UnitCentered ν right ∧
  ∀ x y, a x y = (h + σ * left x * right y) * ν y

noncomputable def diagonal (h σ : ℝ) (left : Vec) (x : X) : ℝ :=
  h + σ * (left x)^2

def HasMax (f : Vec) (r : ℝ) : Prop := (∀ x, f x ≤ r) ∧ ∃ x, f x = r

-- k = 1. Third-step stationarity is imposed in addition to the question.
def sixState : Prop :=
  ∃ (ν : Vec) (p : Kernel) (l r : Vec), Markov ν p ∧
    (∀ x y, compose p (compose p p) x y = ν y) ∧
    HasMax (rowSq ν p) 2 ∧ TwoTermSVD ν (compose p p) 1 (3/8) l r ∧
    HasMax (diagonal 1 (3/8) l) (5/2)

-- M1 = P(I - γP)⁻¹ and M2 = P M1, via the resolvent equation.
-- Setting γ to zero recovers the transition comparison at k = 1.
def noConstant : Prop :=
  ∀ (γ c : ℝ), 0 ≤ γ → γ < 1 → 0 ≤ c →
    let h : ℝ := 1 / (1 - γ)
    ∃ (ν : Vec) (p m₁ m₂ : Kernel) (l r : Vec) (σ : ℝ),
      Markov ν p ∧ (∀ x y, compose p (compose p p) x y = ν y) ∧
      (∀ x y, m₁ x y = p x y + γ * m₂ x y) ∧ m₂ = compose p m₁ ∧
      HasMax (rowSq ν p) 2 ∧ (∀ x, rowSq ν m₁ x ≤ 2*h^2) ∧
      TwoTermSVD ν m₂ h σ l r ∧
      ∃ x, ∀ y, c*h*rowSq ν m₁ y < diagonal h σ l x ∧
                 c*h*rowSq ν p y < diagonal h σ l x

end FrontierRL.Shift

namespace FrontierRL.Shift
noncomputable section

private def six (a b c d e f : ℝ) (i : X) : ℝ :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private theorem sixSum (w : X → ℝ) :
    (∑ i : X, w i) = w 0 + (w 1 + (w 2 + (w 3 + (w 4 + w 5)))) := by
  simp [Fin.sum_univ_succ, X]

private def mass (t : ℝ) : Vec :=
  six (t^2/2) (t^2/2) ((1-2*t^2)/4) ((1-2*t^2)/4) (1/4) (1/4)

private def f : Vec := six 1 (-1) 0 0 0 0
private def g : Vec := six 0 0 1 (-1) 1 (-1)
private def h : Vec := six 1 1 1 1 (-1) (-1)
private def left (t : ℝ) (x : X) := f x / t

private def chain (t : ℝ) (x y : X) :=
  (1 + f x * g y + g x * h y) * mass t y

private def second (t H : ℝ) (x y : X) :=
  (H + (1-t^2)*f x*h y) * mass t y

private def first (t H γ : ℝ) (x y : X) :=
  chain t x y + γ * second t H x y

private theorem positive {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) (x : X) :
    0 < mass t x := by
  have ht2 : 0 < (1-2*t^2)/4 := by nlinarith [mul_le_mul_of_nonneg_left hb ht.le]
  fin_cases x <;> change 0 < (six _ _ _ _ _ _ _) <;>
    first | exact ht2 | exact div_pos (sq_pos_of_pos ht) (by norm_num) | norm_num [six]

private theorem sumMass (t : ℝ) : (∑ x : X, mass t x) = 1 := by
  rw [sixSum]
  change t^2/2 + (t^2/2 + ((1-2*t^2)/4 + ((1-2*t^2)/4 + (1/4 + 1/4)))) = 1
  ring

private theorem centered (t : ℝ) :
    (∑ x : X, mass t x * f x) = 0 ∧ (∑ x : X, mass t x * g x) = 0 ∧
    (∑ x : X, mass t x * h x) = 0 := by
  simp only [sixSum]
  norm_num [mass, f, g, h, six]
  ring

private theorem rangeDensity (x y : X) :
    0 ≤ 1 + f x * g y + g x * h y ∧ 1 + f x * g y + g x * h y ≤ 2 := by
  fin_cases x <;> fin_cases y <;> norm_num [f, g, h, six]

private theorem valid {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) :
    Markov (mass t) (chain t) := by
  obtain ⟨a,b,c⟩ := centered t
  refine ⟨positive ht hb, sumMass t, fun x y => mul_nonneg (rangeDensity x y).1
    (positive ht hb y).le, ?_, ?_⟩
  · intro x
    calc
      _ = ∑ y : X, (mass t y + f x * (mass t y * g y) + g x * (mass t y * h y)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold chain
        ring
      _ = 1 := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, b, c, sumMass]; ring
  · intro y
    calc
      _ = ∑ x : X, (mass t x + g y * (mass t x * f x) + h y * (mass t x * g x)) * mass t y := by
        apply Finset.sum_congr rfl
        intro i _
        unfold chain
        ring
      _ = mass t y := by rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, a, b, sumMass]; ring

private theorem square (t : ℝ) : compose (chain t) (chain t) = second t 1 := by
  funext x y
  unfold compose
  rw [sixSum]
  norm_num [chain, second, mass, f, g, h, six]
  ring

private theorem third (t H : ℝ) (x y : X) :
    compose (chain t) (second t H) x y = H * mass t y := by
  unfold compose
  rw [sixSum]
  norm_num [chain, second, mass, f, g, h, six]
  ring

private theorem thirdExact (t : ℝ) (x y : X) :
    compose (chain t) (compose (chain t) (chain t)) x y = mass t y := by
  rw [square, third, one_mul]

private theorem rowBound {ν : Vec} {p : Kernel} {H : ℝ} {x : X}
    (pos : ∀ y, 0 < ν y) (lower : ∀ y, 0 ≤ p x y)
    (upper : ∀ y, p x y ≤ 2 * H * ν y) (sum : (∑ y : X, p x y) = H) :
    rowSq ν p x ≤ 2*H^2 := by
  unfold rowSq
  calc
    _ ≤ ∑ y : X, 2 * H * p x y := by
      apply Finset.sum_le_sum
      intro y _
      apply (div_le_iff₀ (pos y)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right (upper y) (lower y)]
    _ = _ := by rw [← Finset.mul_sum, sum]; ring

private theorem cap {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) (x y : X) :
    chain t x y ≤ 2 * mass t y :=
  mul_le_mul_of_nonneg_right (rangeDensity x y).2 (positive ht hb y).le

private theorem sharp {t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) :
    HasMax (rowSq (mass t) (chain t)) 2 := by
  obtain ⟨pos, _, nn, sums, _⟩ := valid ht hb
  constructor
  · intro x
    have bound := rowBound pos (nn x) (H := 1) (by simpa using cap ht hb x) (sums x)
    simpa using bound
  · refine ⟨2, ?_⟩
    unfold rowSq
    calc
      _ = ∑ y : X, 2 * chain t 2 y := by
        apply Finset.sum_congr rfl
        intro y _
        apply (div_eq_iff (pos y).ne').mpr
        have hz : chain t 2 y = 0 ∨ chain t 2 y = 2 * mass t y := by
          fin_cases y <;> norm_num [chain, g, f, h, six]
        rcases hz with h0|h2
        · rw [h0]; ring
        · rw [h2]; ring
      _ = 2 := by rw [← Finset.mul_sum, sums, mul_one]

private theorem divSum (x : X → ℝ) (d : ℝ) :
    (∑ i : X, x i / d) = (∑ i : X, x i) / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem svd {t H : ℝ} (ht : 0 < t) (hb : t ≤ 1/2) (hh : 1 ≤ H) :
    TwoTermSVD (mass t) (second t H) H (t*(1-t^2)) (left t) h := by
  have hs : 0 < 1-t^2 := by nlinarith [mul_le_mul_of_nonneg_left hb ht.le]
  refine ⟨mul_pos ht hs, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ht.le (sq_nonneg t)]
  · constructor
    · simp only [left, ← mul_div_assoc, divSum, (centered t).1, zero_div]
    · have e : (∑ x : X, mass t x * f x ^ 2) = t^2 := by
        rw [sixSum]
        norm_num [mass, f, six]
      simp only [left, div_pow, ← mul_div_assoc, divSum, e,
        div_self (pow_ne_zero 2 ht.ne')]
  · refine ⟨(centered t).2.2, ?_⟩
    have e : ∀ x, h x ^ 2 = 1 := by intro x; fin_cases x <;> norm_num [h, six]
    simp only [e, mul_one, sumMass]
  · intro x y
    unfold left second
    field_simp

theorem checkedSixState : sixState := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  refine ⟨mass (1/2), chain (1/2), left (1/2), h, valid ht le_rfl, thirdExact _,
    sharp ht le_rfl, ?_, ?_⟩
  · rw [square]
    convert svd ht le_rfl (le_refl (1:ℝ)) using 1
    norm_num
  · constructor
    · intro x
      fin_cases x <;> norm_num [diagonal, left, f, six]
    · exact ⟨0, by norm_num [diagonal, left, f, six]⟩

private theorem resolvent {H γ : ℝ} (eq : 1 + γ * H = H) (t : ℝ) :
    second t H = compose (chain t) (first t H γ) := by
  funext x y
  have e : compose (chain t) (first t H γ) x y =
      compose (chain t) (chain t) x y + γ * compose (chain t) (second t H) x y := by
    unfold compose first
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [e, third, square]
  unfold second
  linear_combination -(mass t y) * eq

private theorem discountedCap {t H γ : ℝ} (ht : 0 < t) (hb : t ≤ 1/2)
    (hg : 0 ≤ γ) (hh : 1 ≤ H) (eq : 1 + γ * H = H) (x : X) :
    rowSq (mass t) (first t H γ) x ≤ 2*H^2 := by
  obtain ⟨pos, _, nn, sums, _⟩ := valid ht hb
  have rel (y : X) : second t H x y = compose (chain t) (chain t) x y + (H-1)*mass t y := by
    rw [square]; unfold second; ring
  have norm (y : X) : 0 ≤ compose (chain t) (chain t) x y ∧
      compose (chain t) (chain t) x y ≤ 2 * mass t y := by
    constructor
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (nn x z) (nn z y)
    · calc
        _ ≤ ∑ z : X, chain t x z * (2 * mass t y) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cap ht hb z y) (nn x z)
        _ = _ := by rw [← Finset.sum_mul, sums, one_mul]
  apply rowBound pos
  · intro y
    rw [first, rel]
    exact add_nonneg (nn x y) (mul_nonneg hg (add_nonneg (norm y).1
      (mul_nonneg (sub_nonneg.mpr hh) (pos y).le)))
  · intro y
    have aux : second t H x y ≤ 2 * H * mass t y := by
      rw [rel]
      nlinarith only [(norm y).2, mul_nonneg (sub_nonneg.mpr hh) (pos y).le]
    calc
      _ ≤ 2 * mass t y + γ * (2 * H * mass t y) :=
        add_le_add (cap ht hb x y) (mul_le_mul_of_nonneg_left aux hg)
      _ = 2 * H * mass t y := by linear_combination (2 * mass t y) * eq
  · have e : (∑ y : X, compose (chain t) (chain t) x y) = 1 := by
      unfold compose
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sums, mul_one]
    unfold first
    simp only [rel, Finset.sum_add_distrib, ← Finset.mul_sum, sums, e, sumMass]
    linarith

private theorem large {b : ℝ} (hb : 0 ≤ b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ b*t < 1 - t^2 := by
  let t := 1 / (4 * (1 + b))
  have ht : 0 < t := by unfold t; positivity
  have he : t * (4 * (1 + b)) = 1 := by
    unfold t
    exact one_div_mul_cancel (by positivity)
  have tcap : t ≤ 1/2 := by nlinarith [mul_nonneg hb ht.le]
  exact ⟨t, ht, tcap, by nlinarith [mul_le_mul_of_nonneg_left tcap ht.le]⟩

theorem checkedNoConstant : noConstant := by
  intro γ c hg hg1 hc
  dsimp only
  let H := 1 / (1 - γ)
  have hp : 0 < 1 - γ := by linarith
  have hh : 1 ≤ H := by
    unfold H
    exact (le_div_iff₀ hp).mpr (by linarith)
  have he : 1 + γ * H = H := by
    have aux : H * (1 - γ) = 1 := one_div_mul_cancel hp.ne'
    linarith
  obtain ⟨t, ht, hb, huge⟩ := large (b := c*H*(2*H^2)) (by positivity)
  refine ⟨mass t, chain t, first t H γ, second t H, left t, h, t*(1-t^2),
    valid ht hb, thirdExact _, fun _ _ => rfl, resolvent he t, sharp ht hb,
    discountedCap ht hb hg hh he, svd ht hb hh, 0, ?_⟩
  intro y
  have gx : diagonal H (t*(1-t^2)) (left t) 0 = H + (1-t^2)/t := by
    change H + t*(1-t^2) * (1/t)^2 = _
    field_simp
  have strict : c*H*(2*H^2) < diagonal H (t*(1-t^2)) (left t) 0 := by
    rw [gx]
    have aux := (lt_div_iff₀ ht).mpr huge
    linarith
  have hm : 0 ≤ c*H := by positivity
  constructor
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (discountedCap ht hb hg hh he y) hm) strict
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_trans ((sharp ht hb).1 y) (by nlinarith : (2:ℝ) ≤ 2*H^2)) hm) strict

end
end FrontierRL.Shift

-- Public target comparisons and axiom reports.
example : FrontierRL.Shift.sixState := FrontierRL.Shift.checkedSixState
#print axioms FrontierRL.Shift.checkedSixState
example : FrontierRL.Shift.noConstant := FrontierRL.Shift.checkedNoConstant
#print axioms FrontierRL.Shift.checkedNoConstant

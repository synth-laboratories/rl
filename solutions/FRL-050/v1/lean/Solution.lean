import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Testing the gap in a reservoir of optimal arms

A single finite adaptive experiment is evaluated under all the proposed
Bernoulli reservoirs. A fair-sign reference experiment, two stopped
martingales and an explicit charge for the recommended label give a
simultaneous bound. The conclusion quantifies over randomized trees.
-/

open Finset Filter Topology

namespace Reservoir
noncomputable section

/-! ## Analytic estimates for a Bernoulli tilt -/

def grow_stmt : Prop := ∀ (f d : ℝ → ℝ),
    (∀ x : ℝ, HasDerivAt f (d x) x) → (∀ x : ℝ, 0 ≤ x → 0 ≤ d x) →
    ∀ x : ℝ, 0 ≤ x → f 0 ≤ f x

theorem grow : grow_stmt := by
  intro f d h hd x hx
  have M : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact (continuous_iff_continuousAt.mpr (fun y => (h y).continuousAt)).continuousOn
    · exact (fun y _ => (h y).differentiableAt.differentiableWithinAt)
    · intro y hy
      rw [(h y).deriv]
      exact hd y (interior_subset hy)
  exact M (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

def sinh_low_stmt : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ Real.sinh x

theorem sinh_low : sinh_low_stmt := by
  intro x hx
  have h := grow (fun y => Real.sinh y - y) (fun y => Real.cosh y - 1)
    (fun y => (Real.hasDerivAt_sinh y).sub (hasDerivAt_id' y))
    (fun y _ => sub_nonneg.mpr (Real.one_le_cosh y)) x hx
  simp only [Real.sinh_zero] at h
  linarith

def sinh_high_stmt : Prop := ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x

theorem sinh_high : sinh_high_stmt := by
  intro x hx
  have h := grow (fun y => y * Real.cosh y - Real.sinh y)
    (fun y => 1 * Real.cosh y + y * Real.sinh y - Real.cosh y)
    (fun y => ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y))
    (fun y hy => by
      simpa only [one_mul, add_sub_cancel_left] using
        (show 0 ≤ 1 * Real.cosh y + y * Real.sinh y - Real.cosh y by
          linarith [mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy)])) x hx
  simp only [Real.sinh_zero] at h
  linarith

def lcUpper_stmt : Prop := ∀ x : ℝ, 0 ≤ x → Real.log (Real.cosh x) ≤ x ^ 2 / 2

theorem lcUpper : lcUpper_stmt := by
  intro x hx
  have h := grow (fun y => y^2 / 2 - Real.log (Real.cosh y))
    (fun y => (2 : ℕ) * y ^ (2 - 1 : ℕ) * 1 / 2 - Real.sinh y / Real.cosh y)
    (fun y => (((hasDerivAt_id' y).pow 2).div_const (2 : ℝ)).sub
      ((Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne'))
    (fun y hy => by
      have h1 := (div_le_iff₀ (Real.cosh_pos y)).mpr (sinh_high y hy)
      norm_num
      linarith) x hx
  simp only [Real.cosh_zero, Real.log_one] at h
  linarith

def tangent_stmt : Prop := ∀ a b : ℝ, 0 < a → 0 < b →
    b * (Real.log a - Real.log b) ≤ a - b

theorem tangent : tangent_stmt := by
  intro a b ha hb
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have e := (le_div_iff₀ hb).mp (show Real.log a - Real.log b + 1 ≤ a / b by linarith)
  linarith

def cosh_low_stmt : Prop := ∀ x : ℝ, 1 + x ^ 2 / 2 ≤ Real.cosh x

theorem cosh_low : cosh_low_stmt := by
  intro x
  have aux : ∀ y : ℝ, 0 ≤ y → 1 + y ^ 2 / 2 ≤ Real.cosh y := by
    intro y hy
    have h := Real.cosh_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring] at h
    nlinarith [Real.sinh_sq (y / 2), sinh_low (y / 2) (by linarith)]
  rcases le_total 0 x with h | h
  · exact aux x h
  · simpa using aux (-x) (by linarith)

def lcLower_stmt : Prop := ∀ x : ℝ, x ^ 2 / 2 - x ^ 4 / 4 ≤ Real.log (Real.cosh x)

theorem lcLower : lcLower_stmt := by
  intro x
  have hp : 0 < 1 + x ^ 2 / 2 := by positivity
  refine le_trans ?_ (Real.log_le_log hp (cosh_low x))
  have h := tangent 1 (1 + x ^ 2 / 2) one_pos hp
  rw [Real.log_one] at h
  apply le_of_mul_le_mul_left _ hp
  linarith [show 0 ≤ x ^ 6 by positivity]

def mixLog_stmt : Prop := ∀ w x : ℝ, 0 ≤ w → w ≤ 1 → 0 < x →
    w * Real.log x ≤ Real.log (1 - w + w * x)

theorem mixLog : mixLog_stmt := by
  intro w x hw hw' hx
  let y := 1 - w + w*x
  have hy : 0 < y := by
    dsimp [y]
    rcases eq_or_lt_of_le hw with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw') (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (tangent 1 y one_pos hy) (sub_nonneg.mpr hw')
  rw [Real.log_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (tangent x y hx hy) hw
  change w * Real.log x ≤ Real.log y
  apply le_of_mul_le_mul_left _ hy
  linarith [show y = 1 - w + w*x from rfl]

def gap (t : ℝ) := Real.sinh t / (2 * Real.cosh t)

def gapPos_stmt : Prop := ∀ t : ℝ, 0 < t → t ≤ 1 →
    t / 4 ≤ gap t ∧ gap t < 1/2

theorem gapPos : gapPos_stmt := by
  intro t ht ht'
  unfold gap
  have h : 0 < 2 * Real.cosh t := by linarith [Real.cosh_pos t]
  constructor
  · rw [le_div_iff₀ h]
    have u : t ≤ (1+t) * (Real.sinh t / Real.cosh t) := by
      rw [← mul_div_assoc, le_div_iff₀ (Real.cosh_pos t), Real.cosh_eq, Real.sinh_eq]
      have a := Real.add_one_le_exp (2*t)
      rw [two_mul, Real.exp_add] at a
      have b := Real.exp_neg t
      have c := (Real.exp_pos t).ne'
      have e : Real.exp t * Real.exp (-t) = 1 := by rw [b, mul_inv_cancel₀ c]
      apply le_of_mul_le_mul_left _ (Real.exp_pos t)
      linarith [congrArg (fun z : ℝ => t * z) e]
    have b := mul_le_mul_of_nonneg_right (show 1+t ≤ 2 by linarith)
      (div_nonneg (Real.sinh_nonneg_iff.mpr ht.le) (Real.cosh_pos t).le)
    have a := le_trans u b
    rw [← mul_div_assoc, le_div_iff₀ (Real.cosh_pos t)] at a
    linarith
  · rw [div_lt_iff₀ h, Real.cosh_eq, Real.sinh_eq]
    linarith [Real.exp_pos (-t)]

/-! ## Sufficient statistics and mean-preserving updates -/

structure Score where
  n : ℕ
  s : ℝ
  kept : ℕ → ℝ
  agrees : ∀ k, n ≤ k → kept k = s

def start : Score := ⟨0, 0, fun _ => 0, fun _ _ => rfl⟩

def tick (a : Score) (x : ℝ) : Score where
  n := a.n + 1
  s := a.s + x
  kept k := if a.n < k then a.kept k + x else a.kept k
  agrees k hk := by
    have h : a.n < k := hk
    rw [if_pos h, a.agrees k h.le]

def stopped (a : Score) (k : ℕ) : ℝ := (min a.n k : ℕ)

def fourth (m s : ℝ) := s ^ 4 - 6*m*s^2 + 3*m^2 + 2*m

def value (t m s : ℝ) := t^2*(m-s^2) + t^4*fourth m s

def charge (t : ℝ) (k : ℕ) (a : Score) := value t (stopped a k) (a.kept k)

def harmonic (f : Score → ℝ) : Prop :=
  ∀ a, (f (tick a 1) + f (tick a (-1))) / 2 = f a

def stoppedMean_stmt : Prop := ∀ (t : ℝ) (k : ℕ), harmonic (charge t k)

theorem stoppedMean : stoppedMean_stmt := by
  intro t k a
  by_cases h : a.n < k
  · have ha : a.n+1 ≤ k := h
    simp only [charge, stopped, tick, if_pos h, min_eq_left h.le, min_eq_left ha,
      Nat.cast_add, Nat.cast_one, value, fourth]
    ring
  · have ha : k ≤ a.n := le_of_not_gt h
    have hb := ha.trans (Nat.le_succ _)
    simp only [charge, stopped, tick, if_neg h, min_eq_right ha, min_eq_right hb]
    ring

/-- The reservoir puts probabilities p, 1 - 2p, p on upper, middle and lower. -/
def mass (p : ℝ) : Option Bool → ℝ
  | none => 1-2*p
  | some true => p
  | some false => p

def GoodP (p : ℝ) : Prop := 0 < p ∧ p ≤ 1/4

def prior_stmt : Prop := ∀ p : ℝ, GoodP p →
    (∀ u : Option Bool, 0 < mass p u) ∧ ∑ u : Option Bool, mass p u = 1

theorem prior : prior_stmt := by
  rintro p ⟨h, b⟩
  constructor
  · rintro (_ | (_ | _)) <;> simp only [mass] <;> linarith
  · rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [mass]
    ring

def side : Bool → ℝ
  | true => 1
  | false => -1

def like (t : ℝ) (a : Score) : Option Bool → ℝ
  | none => 1
  | some b => Real.exp (side b * t * a.s - (a.n:ℝ) * Real.log (Real.cosh t))

def factor (t : ℝ) (u : Option Bool) (x : ℝ) : ℝ :=
  match u with
  | none => 1
  | some b => Real.exp (side b * t * x) / Real.cosh t

def bernoulli_stmt : Prop := ∀ t : ℝ,
    factor t (some true) 1 / 2 = 1/2 + gap t ∧
    factor t none 1 / 2 = 1/2 ∧
    factor t (some false) 1 / 2 = 1/2 - gap t ∧
    ∀ u, 0 < factor t u 1 ∧ 0 < factor t u (-1) ∧
      factor t u 1 + factor t u (-1) = 2

theorem bernoulli : bernoulli_stmt := by
  intro t
  have hc := Real.cosh_pos t
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp only [factor, side, one_mul, mul_one, gap]
    field_simp
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  · simp only [factor, side, neg_one_mul, mul_one, gap]
    field_simp
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  · rintro (_ | (_ | _))
    · norm_num [factor]
    all_goals
      simp only [factor, side, neg_one_mul, one_mul, mul_one, mul_neg, neg_neg]
      refine ⟨by positivity, by positivity, ?_⟩
      rw [← add_div, div_eq_iff hc.ne', Real.cosh_eq]
      ring

def startLike_stmt : Prop := ∀ t u, like t start u = 1

theorem startLike : startLike_stmt := by
  rintro t (_ | b) <;> simp [like, start]

def likeStep_stmt : Prop := ∀ t a u x,
    like t (tick a x) u = like t a u * factor t u x

theorem likeStep : likeStep_stmt := by
  rintro t a (_ | b) x
  · simp [like, factor]
  simp only [like, tick, Nat.cast_add, Nat.cast_one, factor]
  rw [show side b * t * (a.s+x) - ((a.n:ℝ)+1) * Real.log (Real.cosh t) =
    (side b * t * a.s - (a.n:ℝ) * Real.log (Real.cosh t)) +
    (side b * t * x - Real.log (Real.cosh t)) by ring,
    Real.exp_add, Real.exp_sub (side b*t*x), Real.exp_log (Real.cosh_pos t)]

def ratio (p t : ℝ) (a : Score) := ∑ u, mass p u * like t a u

def ratioStart_stmt : Prop := ∀ p : ℝ, GoodP p → ∀ t, ratio p t start = 1

theorem ratioStart : ratioStart_stmt := by
  intro p hp t
  simp only [ratio, startLike t, mul_one, (prior p hp).2]

def ratioMean_stmt : Prop := ∀ p t : ℝ, harmonic (ratio p t)

theorem ratioMean : ratioMean_stmt := by
  intro p t a
  unfold ratio
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro u _
  rw [likeStep, likeStep]
  have h := ((bernoulli t).2.2.2 u).2.2
  linear_combination mass p u * like t a u / 2 * h

def alt (t : ℝ) (a : Score) :=
  Real.exp (-((a.n:ℝ) * Real.log (Real.cosh t))) * Real.cosh (t*a.s)

def ratioForm_stmt : Prop := ∀ p t a, ratio p t a = 1 - 2*p + 2*p * alt t a

theorem ratioForm : ratioForm_stmt := by
  intro p t a
  unfold ratio alt
  rw [Fintype.sum_option, Fintype.sum_bool, Real.cosh_eq (t*a.s)]
  simp only [mass, like, side, one_mul, neg_mul, mul_one, sub_eq_add_neg, Real.exp_add]
  ring

def altPos_stmt : Prop := ∀ t a, 0 < alt t a

theorem altPos : altPos_stmt := by
  intro t a
  exact mul_pos (Real.exp_pos _) (Real.cosh_pos _)

def ratioPositive_stmt : Prop := ∀ p, GoodP p → ∀ t a, 0 < ratio p t a

theorem ratioPositive : ratioPositive_stmt := by
  rintro p ⟨hp, hp'⟩ t a
  rw [ratioForm]
  exact add_pos (by linarith) (mul_pos (by linarith) (altPos t a))

def ratioFloor_stmt : Prop := ∀ p, GoodP p → ∀ t : ℝ, 0 ≤ t → ∀ a,
    1 - p * t^2 * (a.n:ℝ) ≤ ratio p t a

theorem ratioFloor : ratioFloor_stmt := by
  intro p hp t ht a
  rw [ratioForm]
  have h : 1 - (a.n:ℝ) * (t^2/2) ≤ alt t a := by
    unfold alt
    have h1 := mul_le_mul_of_nonneg_left (lcUpper t ht) (Nat.cast_nonneg (α := ℝ) a.n)
    have h2 := Real.add_one_le_exp (-((a.n:ℝ) * Real.log (Real.cosh t)))
    have h3 := mul_le_mul_of_nonneg_left (Real.one_le_cosh (t*a.s))
      (Real.exp_pos (-((a.n:ℝ) * Real.log (Real.cosh t)))).le
    linarith
  linarith [mul_le_mul_of_nonneg_left h hp.1.le]

/-! ## Stopped likelihood inequality (10) -/

def priorCost_stmt : Prop := ∀ p, GoodP p → -Real.log (1 - 2*p) ≤ 4*p

theorem priorCost : priorCost_stmt := by
  rintro p ⟨hp, hb⟩
  have h : 0 < 1-2*p := by linarith
  have h1 := tangent 1 (1-2*p) one_pos h
  rw [Real.log_one] at h1
  apply le_of_mul_le_mul_left _ h
  nlinarith

def rawLog_stmt : Prop := ∀ p, GoodP p → ∀ t : ℝ, 0 ≤ t → ∀ a : Score,
    -Real.log (ratio p t a) ≤ p * (t^2*((a.n:ℝ)-a.s^2) + t^4*a.s^4/2)

theorem rawLog : rawLog_stmt := by
  intro p hp t ht a
  have h := mixLog (2*p) (alt t a) (by linarith [hp.1]) (by linarith [hp.2]) (altPos t a)
  rw [← ratioForm] at h
  unfold alt at h
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp] at h
  have h2 := mul_le_mul_of_nonneg_left (lcUpper t ht) (Nat.cast_nonneg (α := ℝ) a.n)
  have h3 := mul_le_mul_of_nonneg_left (lcLower (t*a.s)) hp.1.le
  linarith [mul_le_mul_of_nonneg_left h2 hp.1.le]

def preCap_stmt : Prop := ∀ p, GoodP p → ∀ t : ℝ, 0 ≤ t → ∀ (k : ℕ) (a : Score), a.n ≤ k →
    -Real.log (ratio p t a) ≤ p * (charge t k a + 15*t^4*(stopped a k)^2)

theorem preCap : preCap_stmt := by
  intro p hp t ht k a ha
  refine le_trans (rawLog p hp t ht a) ?_
  apply mul_le_mul_of_nonneg_left _ hp.1.le
  rw [charge, a.agrees k ha, stopped, min_eq_left ha, value, fourth]
  have h : 0 ≤ t ^ 4 * ((a.s ^ 2 - 6*(a.n:ℝ))^2/2 + 2*(a.n:ℝ)) := by positivity
  linarith

def capPoly_stmt : Prop := ∀ t k s : ℝ, 0 ≤ k → t^2*k = 1 →
    4 ≤ value t k s + 15*t^4*k^2

theorem capPoly : capPoly_stmt := by
  intro t k s hk he
  have h : value t k s + 15*t^4*k^2 =
      (t^2*s^2-7/2)^2 + 27/4 + 2*t^4*k := by
    unfold value fourth
    linear_combination (18*(t^2*k+1)+1-6*t^2*s^2) * he
  rw [h]
  linarith [sq_nonneg (t^2*s^2-7/2), show 0 ≤ 2*t^4*k by positivity]

def cover_stmt : Prop := ∀ p, GoodP p → ∀ (t : ℝ) (k : ℕ), 0 ≤ t → t^2*(k:ℝ) = 1 →
    ∀ a, -Real.log (ratio p t a) ≤ p * (charge t k a + 15*t^4*(stopped a k)^2)

theorem cover : cover_stmt := by
  intro p hp t k ht he a
  rcases le_total a.n k with h | h
  · exact preCap p hp t ht k a h
  have h1 : 1-2*p ≤ ratio p t a := by
    rw [ratioForm]
    linarith [mul_pos hp.1 (altPos t a)]
  have h2 := Real.log_le_log (by linarith [hp.2] : 0 < 1 - 2*p) h1
  have h3 := mul_le_mul_of_nonneg_left (capPoly t k (a.kept k) (by positivity) he) hp.1.le
  rw [charge, stopped, min_eq_right h]
  linarith [priorCost p hp]

/-! ## Finite expectations. No independence is assumed by the linearity lemmas. -/

structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  const : ∀ c, E (fun _ => c) = c
  mono : ∀ f g, (∀ x, f x ≤ g x) → E f ≤ E g
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  scale : ∀ c f, E (fun x => c * f x) = c * E f

def unitLaw {α : Type} (a : α) : Law α where
  E f := f a
  const _ := rfl
  mono _ _ h := h a
  add _ _ := rfl
  scale _ _ := rfl

def pairLaw {α : Type} (P Q : Law α) : Law α where
  E f := (P.E f + Q.E f)/2
  const _ := by rw [P.const, Q.const]; ring
  mono f g h := by linarith [P.mono f g h, Q.mono f g h]
  add f g := by rw [P.add, Q.add]; ring
  scale c f := by rw [P.scale, Q.scale]; ring

def mixture {α Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∑ i, w i = 1) (P : Ω → Law α) : Law α where
  E f := ∑ i, w i * (P i).E f
  const c := by
    simp_rw [fun i => (P i).const c]
    rw [← sum_mul, h, one_mul]
  mono f g hl := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((P i).mono _ _ hl) (hw i)
  add f g := by
    simp_rw [fun i => (P i).add f g, mul_add]
    rw [sum_add_distrib]
  scale c f := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [(P i).scale]
    ring

def expectSub_stmt : Prop := ∀ {α : Type} (P : Law α) f g,
    P.E (fun a => f a - g a) = P.E f - P.E g

theorem expectSub : expectSub_stmt := by
  intro α P f g
  have h := P.add (fun a => f a - g a) g
  simp only [sub_add_cancel] at h
  linarith

def expectNeg_stmt : Prop := ∀ {α : Type} (P : Law α) f,
    P.E (fun a => -f a) = -P.E f

theorem expectNeg : expectNeg_stmt := by
  intro α P f
  simpa only [neg_one_mul] using P.scale (-1) f

def expectSum_stmt : Prop := ∀ {α ι : Type} (P : Law α) (s : Finset ι) (f : α → ι → ℝ),
    P.E (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, P.E (fun a => f a i)

theorem expectSum : expectSum_stmt := by
  intro α ι P s f
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.const]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [P.add, ih]

def expectLog_stmt : Prop := ∀ {α : Type} (P : Law α) (f : α → ℝ),
    (∀ a, 0 < f a) → ∀ b, P.E f ≤ b →
    0 < b ∧ P.E (fun a => Real.log (f a)) ≤ Real.log b

theorem expectLog : expectLog_stmt := by
  intro α P f hf b hb
  let s := P.E (fun a => Real.log (f a))
  have h := P.mono (fun a => Real.exp s * (Real.log (f a) - Real.log (Real.exp s)))
    (fun a => f a - Real.exp s) (fun a => tangent _ _ (hf a) (Real.exp_pos s))
  rw [P.scale, expectSub, expectSub P f, P.const, P.const, Real.log_exp] at h
  change Real.exp s * (s-s) ≤ _ at h
  rw [sub_self, mul_zero] at h
  have h' := le_trans (sub_nonneg.mp h) hb
  have hpos := lt_of_lt_of_le (Real.exp_pos s) h'
  exact ⟨hpos, (Real.le_log_iff_exp_le hpos).mpr h'⟩

/-!
Each node names any label to query. The two continuations may be unrelated.
A seed randomizes over these trees. At fixed horizon, even a general
external seed induces a law on a finite set of trees for finite labels.
Labels may be numbered in order of first appearance, with one spare
for an unobserved recommendation.
-/

inductive Plan (ι : Type) : ℕ → Type where
  | leaf (i : ι) : Plan ι 0
  | ask {n : ℕ} (i : ι) (yes no : Plan ι n) : Plan ι (n+1)

abbrev Report (ι : Type) := (ι → Score) × ι

def changeAt {ι : Type} [DecidableEq ι] (a : ι → Score) (i : ι) (x : ℝ) :=
  fun j => if j = i then tick (a j) x else a j

def fair {ι : Type} [DecidableEq ι] : {n : ℕ} → Plan ι n → (ι → Score) → Law (Report ι)
  | _, .leaf i, a => unitLaw (a,i)
  | _, .ask i yes no, a => pairLaw (fair yes (changeAt a i 1)) (fair no (changeAt a i (-1)))

def fairMean_stmt : Prop := ∀ {ι : Type} [DecidableEq ι] {n : ℕ}
    (A : Plan ι n) (a : ι → Score) (f : Score → ℝ), harmonic f → ∀ i,
    (fair A a).E (fun z => f (z.1 i)) = f (a i)

theorem fairMean : fairMean_stmt := by
  intro ι inst n A a f hf j
  induction A generalizing a with
  | leaf i => rfl
  | ask i yes no hy hn =>
    simp only [fair, pairLaw]
    rw [hy, hn]
    by_cases e : j = i
    · simpa only [changeAt, if_pos e] using hf (a j)
    · simp only [changeAt, if_neg e]
      ring

def pullCount {ι : Type} [Fintype ι] (a : ι → Score) := ∑ i, ((a i).n:ℝ)

def countStep_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → Score) i x, pullCount (changeAt a i x) = pullCount a + 1

theorem countStep : countStep_stmt := by
  intro ι it ie a i x
  have h : ∀ j, ((changeAt a i x j).n : ℝ) = ((a j).n:ℝ) + if j = i then 1 else 0 := by
    intro j
    by_cases hj : j = i <;> simp [changeAt, hj, tick]
  unfold pullCount
  simp_rw [h, sum_add_distrib]
  simp

def fairBudget_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : Plan ι n) (a : ι → Score),
    (fair A a).E (fun z => pullCount z.1) = pullCount a + (n:ℝ)

theorem fairBudget : fairBudget_stmt := by
  intro ι it ie n A a
  induction A generalizing a with
  | leaf i => simp [fair, unitLaw]
  | ask i yes no hy hn =>
    simp only [fair, pairLaw]
    rw [hy, hn, countStep, countStep]
    push_cast
    ring

structure Policy (ι Ω : Type) [Fintype Ω] (T : ℕ) where
  w : Ω → ℝ
  nonneg : ∀ o, 0 ≤ w o
  total : ∑ o, w o = 1
  play : Ω → Plan ι T

def reference {ι Ω : Type} [DecidableEq ι] [Fintype Ω] {T : ℕ}
    (A : Policy ι Ω T) : Law (Report ι) :=
  mixture A.w A.nonneg A.total (fun o => fair (A.play o) (fun _ => start))

def optional_stmt : Prop := ∀ {ι Ω : Type} [DecidableEq ι] [Fintype Ω] {T : ℕ}
    (A : Policy ι Ω T) (f : Score → ℝ), harmonic f → ∀ i,
    (reference A).E (fun z => f (z.1 i)) = f start

theorem optional : optional_stmt := by
  intro ι Ω ie ot T A f hf i
  simp only [reference, mixture]
  have h := fun o => fairMean (A.play o) (fun _ => start) f hf i
  simp_rw [h]
  rw [← sum_mul, A.total, one_mul]

def budget_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {T : ℕ}
    (A : Policy ι Ω T), (reference A).E (fun z => pullCount z.1) = (T:ℝ)

theorem budget : budget_stmt := by
  intro ι Ω it ie ot T A
  simp only [reference, mixture]
  simp_rw [fun o => fairBudget (A.play o) (fun _ => start)]
  rw [← sum_mul, A.total, one_mul]
  simp [pullCount, start]

/-!
## The actual Bernoulli error and its change of measure

Types are drawn once, independently, before any observations. At an ask
node the branch probabilities are factor / 2 for its two signs.
-/

def miss (u : Option Bool) : ℝ := if u = some true then 0 else 1

def conditional {ι : Type} (t : ℝ) (u : ι → Option Bool) : {n : ℕ} → Plan ι n → ℝ
  | _, .leaf i => miss (u i)
  | _, .ask i yes no =>
    (factor t (u i) 1 * conditional t u yes + factor t (u i) (-1) * conditional t u no) / 2

def error {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {T : ℕ}
    (A : Policy ι Ω T) (p t : ℝ) : ℝ :=
  ∑ u : ι → Option Bool, (∏ i, mass p (u i)) *
    ∑ o, A.w o * conditional t u (A.play o)

def pathLike {ι : Type} [Fintype ι] (t : ℝ) (u : ι → Option Bool) (a : ι → Score) :=
  ∏ i, like t (a i) (u i)

def singletonProd_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : ι → ℝ), (∏ j, if j = i then f j else 1) = f i

theorem singletonProd : singletonProd_stmt := by
  intro ι it ie i f
  simp

def pathStep_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    t (u : ι → Option Bool) a i x,
    pathLike t u (changeAt a i x) = pathLike t u a * factor t (u i) x

theorem pathStep : pathStep_stmt := by
  intro ι it ie t u a i x
  unfold pathLike
  have h : ∀ j, like t (changeAt a i x j) (u j) =
      like t (a j) (u j) * (if j = i then factor t (u j) x else 1) := by
    intro j
    by_cases e : j = i
    · rw [changeAt, if_pos e, if_pos e, likeStep]
    · rw [changeAt, if_neg e, if_neg e, mul_one]
  simp_rw [h]
  rw [prod_mul_distrib, singletonProd]

def fairTransform_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    t u (A : Plan ι n) (a : ι → Score),
    (fair A a).E (fun z => pathLike t u z.1 * miss (u z.2)) =
    pathLike t u a * conditional t u A

theorem fairTransform : fairTransform_stmt := by
  intro ι it ie n t u A a
  induction A generalizing a with
  | leaf i => rfl
  | ask i yes no hy hn =>
    simp only [fair, pairLaw, conditional]
    rw [hy, hn, pathStep, pathStep]
    ring

def transform_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {T : ℕ} (A : Policy ι Ω T) t u,
    (reference A).E (fun z => pathLike t u z.1 * miss (u z.2)) =
    ∑ o, A.w o * conditional t u (A.play o)

theorem transform : transform_stmt := by
  intro ι Ω it ie ot T A t u
  simp only [reference, mixture]
  apply sum_congr rfl
  intro o _
  rw [fairTransform]
  simp [pathLike, startLike t]

def actual {ι : Type} [Fintype ι] [DecidableEq ι] (p t : ℝ) (z : Report ι) :=
  ∑ u : ι → Option Bool, (∏ i, mass p (u i)) * (pathLike t u z.1 * miss (u z.2))

def actualError_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {T : ℕ} (A : Policy ι Ω T) p t, (reference A).E (actual p t) = error A p t

theorem actualError : actualError_stmt := by
  intro ι Ω it ie ot T A p t
  unfold actual error
  rw [expectSum]
  apply sum_congr rfl
  intro u _
  rw [(reference A).scale, transform]

/-! Retain exactly the histories on which the selected type is middle. -/

def middle (b : Option Bool) : ℝ := if b = none then 1 else 0

def retained {ι : Type} [DecidableEq ι] (p t : ℝ) (z : Report ι) (i : ι) (b : Option Bool) :=
  (mass p b * like t (z.1 i) b) * (if i = z.2 then middle b else 1)

def retainedProduct_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    p t (z : Report ι) (u : ι → Option Bool),
    (∏ i, retained p t z i (u i)) =
    (∏ i, mass p (u i)) * (pathLike t u z.1 * middle (u z.2))

theorem retainedProduct : retainedProduct_stmt := by
  intro ι it ie p t z u
  unfold retained pathLike
  rw [prod_mul_distrib, prod_mul_distrib, singletonProd, mul_assoc]

def retainedMass_stmt : Prop := ∀ {ι : Type} [DecidableEq ι] p t (z : Report ι) i,
    (∑ b, retained p t z i b) = if i = z.2 then 1-2*p else ratio p t (z.1 i)

theorem retainedMass : retainedMass_stmt := by
  intro ι ie p t z i
  by_cases e : i = z.2
  · rw [if_pos e, Fintype.sum_option, Fintype.sum_bool]
    simp [retained, e, middle, mass, like]
  · simp [retained, e, ratio]

def lower {ι : Type} [Fintype ι] [DecidableEq ι] (p t : ℝ) (z : Report ι) :=
  ∏ i, if i = z.2 then 1-2*p else ratio p t (z.1 i)

def retainedLower_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    p, GoodP p → ∀ t (z : Report ι), lower p t z ≤ actual p t z

theorem retainedLower : retainedLower_stmt := by
  intro ι it ie p hp t z
  have h : lower p t z = ∏ i, ∑ b, retained p t z i b := by
    apply prod_congr rfl
    intro i _
    exact (retainedMass p t z i).symm
  rw [h, Fintype.prod_sum]
  apply sum_le_sum
  intro u _
  rw [retainedProduct]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => ((prior p hp).1 (u i)).le)
  apply mul_le_mul_of_nonneg_left
  · cases u z.2 with
    | none => simp [middle, miss]
    | some b => cases b <;> simp [middle, miss]
  · apply prod_nonneg
    intro i _
    cases u i with
    | none => exact zero_le_one
    | some b => exact (Real.exp_pos _).le

def lowerPos_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    p, GoodP p → ∀ t (z : Report ι), 0 < lower p t z

theorem lowerPos : lowerPos_stmt := by
  intro ι it ie p hp t z
  apply prod_pos
  intro i _
  split
  · linarith [hp.2]
  · exact ratioPositive p hp t (z.1 i)

def logLower_stmt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    p, GoodP p → ∀ t (z : Report ι),
    -Real.log (lower p t z) = -Real.log (1-2*p) +
      (∑ i, -Real.log (ratio p t (z.1 i))) + Real.log (ratio p t (z.1 z.2))

theorem logLower : logLower_stmt := by
  intro ι it ie p hp t z
  have h : ∀ i, Real.log (if i = z.2 then 1-2*p else ratio p t (z.1 i)) =
      Real.log (ratio p t (z.1 i)) +
      (if i = z.2 then Real.log (1-2*p) - Real.log (ratio p t (z.1 z.2)) else 0) := by
    intro i
    by_cases e : i = z.2
    · rw [if_pos e, if_pos e, e]
      ring
    · simp [e]
  unfold lower
  rw [Real.log_prod]
  · simp_rw [h]
    rw [sum_add_distrib, sum_neg_distrib]
    simp
    ring
  · intro i _
    split
    · linarith [hp.2]
    · exact (ratioPositive p hp t (z.1 i)).ne'

/-! ## Paying for adaptive selection without a factor for the number of labels -/

def marked {ι : Type} (p t : ℝ) (z : Report ι) := ratio p t (z.1 z.2)

def selectionPointwise_stmt : Prop := ∀ {ι : Type} [Fintype ι] p, GoodP p →
    ∀ t : ℝ, 0 ≤ t → ∀ z : Report ι, marked p t z ≤
      1 + (∑ i, (ratio p t (z.1 i) - 1)) + p*t^2*pullCount z.1

theorem selectionPointwise : selectionPointwise_stmt := by
  intro ι it p hp t ht z
  have h : ∀ i, 0 ≤ ratio p t (z.1 i) - 1 + p*t^2*((z.1 i).n:ℝ) :=
    fun i => by linarith [ratioFloor p hp t ht (z.1 i)]
  have e := single_le_sum (f := fun i => ratio p t (z.1 i) - 1 + p*t^2*((z.1 i).n:ℝ))
    (fun i _ => h i) (mem_univ z.2)
  rw [sum_add_distrib, ← mul_sum] at e
  unfold marked pullCount
  linarith [show 0 ≤ p*t^2*((z.1 z.2).n:ℝ) from
    mul_nonneg (mul_nonneg hp.1.le (sq_nonneg _)) (by positivity)]

def selection_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {T : ℕ} (A : Policy ι Ω T) p, GoodP p → ∀ t, 0 ≤ t →
    (reference A).E (marked p t) ≤ 1+p*t^2*(T:ℝ)

theorem selection : selection_stmt := by
  intro ι Ω it ie ot T A p hp t ht
  have h := (reference A).mono _ _ (selectionPointwise (ι := ι) p hp t ht)
  rw [(reference A).add, (reference A).add, (reference A).const,
    (reference A).scale, budget, expectSum] at h
  have h0 : ∀ i, (reference A).E (fun z => ratio p t (z.1 i) - 1) = 0 := by
    intro i
    rw [expectSub, (reference A).const, optional A _ (ratioMean p t), ratioStart p hp, sub_self]
  simp only [h0, sum_const_zero, add_zero] at h
  exact h

def logRoot_stmt : Prop := ∀ x : ℝ, 0 ≤ x → Real.log (1+x) ≤ 2 * Real.sqrt x

theorem logRoot : logRoot_stmt := by
  intro x hx
  have h1 : 1+x ≤ (1+Real.sqrt x)^2 := by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  refine le_trans (Real.log_le_log (by positivity) h1) ?_
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.sqrt x by positivity)]

def work {ι : Type} [Fintype ι] (p t : ℝ) (z : Report ι) :=
  ∑ i, -Real.log (ratio p t (z.1 i))

def testing_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {T : ℕ} (A : Policy ι Ω T) p, GoodP p → ∀ t, 0 ≤ t →
    0 < error A p t ∧ -Real.log (error A p t) ≤
    1 + (reference A).E (work p t) + 2 * Real.sqrt (p*t^2*(T:ℝ))

theorem testing : testing_stmt := by
  intro ι Ω it ie ot T A p hp t ht
  have h := (reference A).mono _ _ (retainedLower (ι := ι) p hp t)
  rw [actualError] at h
  obtain ⟨hpos, hl⟩ := expectLog (reference A) _ (lowerPos p hp t) _ h
  refine ⟨hpos, ?_⟩
  have h1 := neg_le_neg hl
  rw [← expectNeg] at h1
  have eq : (fun z : Report ι => -Real.log (lower p t z)) =
      (fun z => -Real.log (1-2*p) + work p t z + Real.log (marked p t z)) :=
    funext (logLower p hp t)
  rw [eq, (reference A).add, (reference A).add, (reference A).const] at h1
  have h2 := (expectLog (reference A) (marked p t)
    (fun z => ratioPositive p hp t (z.1 z.2)) _ (selection A p hp t ht)).2
  have h3 := logRoot (p*t^2*(T:ℝ))
    (mul_nonneg (mul_nonneg hp.1.le (sq_nonneg _)) (by positivity))
  linarith [priorCost p hp, hp.2]

/-! ## Simultaneous, pathwise summation over the grid -/

def grid (j : ℕ) : ℝ := 4 ^ j
def tilt (j : ℕ) : ℝ := (2 ^ j : ℝ)⁻¹

def gridFacts_stmt : Prop := ∀ j : ℕ, 0 < grid j ∧ 0 < tilt j ∧ tilt j ≤ 1 ∧
    tilt j ^ 2 * grid j = 1 ∧ ((4^j : ℕ) : ℝ) = grid j

theorem gridFacts : gridFacts_stmt := by
  intro j
  unfold grid tilt
  have h : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  refine ⟨by positivity, by positivity, inv_le_one_of_one_le₀ h, ?_, by norm_cast⟩
  rw [inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  exact inv_mul_cancel₀ (by positivity)

def gridNext_stmt : Prop := ∀ j, grid (j+1) = 4 * grid j

theorem gridNext : gridNext_stmt := by
  intro j
  exact pow_succ' (4:ℝ) j

def seriesCost (n : ℝ) (j : ℕ) := (min n (grid j))^2 / grid j

def smallResolution_stmt : Prop := ∀ n j, grid j ≤ n → seriesCost n j = grid j

theorem smallResolution : smallResolution_stmt := by
  intro n j h
  unfold seriesCost
  rw [min_eq_right h, div_eq_iff (gridFacts j).1.ne']
  ring

def largeResolution_stmt : Prop := ∀ n j, n ≤ grid j → seriesCost n j = n^2 / grid j

theorem largeResolution : largeResolution_stmt := by
  intro n j h
  rw [seriesCost, min_eq_left h]

def transition_stmt : Prop := ∀ k n : ℝ, 0 < k → k ≤ n → n ≤ 4*k →
    4*k/3 + n^2/(4*k) + n^2/(3*(4*k)) ≤ 5*n/3

theorem transition : transition_stmt := by
  intro k n hk hn h
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h)]

def gridSeries_stmt : Prop := ∀ n : ℝ, 0 ≤ n → ∀ J,
    (grid J ≤ n → ∑ j ∈ range (J+1), seriesCost n j ≤ 4 * grid J / 3) ∧
    (n ≤ grid J → (∑ j ∈ range (J+1), seriesCost n j) + n^2/(3*grid J) ≤ 5*n/3)

theorem gridSeries : gridSeries_stmt := by
  intro n hn J
  induction J with
  | zero =>
    rw [sum_range_succ, sum_range_zero, zero_add]
    constructor
    · intro h
      rw [smallResolution n 0 h]
      norm_num [grid]
    · intro h
      rw [largeResolution n 0 h]
      norm_num [grid] at h ⊢
      nlinarith
  | succ j ih =>
    have hk := (gridFacts j).1
    rw [sum_range_succ]
    constructor
    · intro h
      rw [smallResolution n _ h, gridNext]
      rw [gridNext] at h
      linarith [ih.1 (by linarith)]
    · intro h
      rw [largeResolution n _ h, gridNext]
      rw [gridNext] at h
      rcases le_total (grid j) n with h' | h'
      · linarith [transition (grid j) n hk h' h, ih.1 h']
      · have e : n^2/(4*grid j) + n^2/(3*(4*grid j)) = n^2/(3*grid j) := by
          field_simp
          ring
        linarith [ih.2 h']

def scaleSum_stmt : Prop := ∀ n : ℝ, 0 ≤ n → ∀ J,
    ∑ j ∈ range J, seriesCost n j ≤ 5*n/3

theorem scaleSum : scaleSum_stmt := by
  intro n hn J
  cases J with
  | zero => simp; linarith
  | succ j =>
    have a := gridSeries n hn j
    rcases le_total (grid j) n with h | h
    · linarith [a.1 h]
    · have h0 := (gridFacts j).1
      linarith [a.2 h, show 0 ≤ n^2/(3*grid j) by positivity]

def weightedStep_stmt : Prop := ∀ p, GoodP p → ∀ j a,
    grid j * -Real.log (ratio p (tilt j) a) ≤
      grid j * p * charge (tilt j) (4^j) a + 15*p * seriesCost a.n j

theorem weightedStep : weightedStep_stmt := by
  intro p hp j a
  obtain ⟨hg, ht, _, he, hc⟩ := gridFacts j
  have h := cover p hp (tilt j) (4^j) ht.le (by rw [hc, he]) a
  refine le_trans (mul_le_mul_of_nonneg_left h hg.le) (le_of_eq ?_)
  have e : stopped a (4^j) = min (a.n:ℝ) (grid j) := by
    rw [stopped, Nat.cast_min, hc]
  rw [seriesCost, ← e]
  have key : grid j * (tilt j)^4 = 1 / grid j := by
    rw [eq_div_iff hg.ne', show grid j * tilt j ^ 4 * grid j =
      (tilt j ^ 2 * grid j)^2 by ring, he, one_pow]
  linear_combination 15*p*(stopped a (4^j))^2 * key

def expectedStep_stmt : Prop := ∀ {ι Ω : Type} [DecidableEq ι] [Fintype Ω] {T : ℕ}
    (A : Policy ι Ω T) p, GoodP p → ∀ j i,
    grid j * (reference A).E (fun z => -Real.log (ratio p (tilt j) (z.1 i))) ≤
    15*p * (reference A).E (fun z => seriesCost (z.1 i).n j)

theorem expectedStep : expectedStep_stmt := by
  intro ι Ω ie ot T A p hp j i
  let P := reference A
  have h := P.mono (fun z => grid j * -Real.log (ratio p (tilt j) (z.1 i)))
    (fun z => grid j * p * charge (tilt j) (4^j) (z.1 i) + 15*p * seriesCost (z.1 i).n j)
    (fun z => weightedStep p hp j (z.1 i))
  rw [P.add, P.scale, P.scale, P.scale] at h
  have h1 : P.E (fun z => charge (tilt j) (4^j) (z.1 i)) = 0 := by
    rw [show P = reference A from rfl, optional A _ (stoppedMean _ _)]
    simp [charge, value, fourth, stopped, start]
  rw [h1, mul_zero, zero_add] at h
  exact h

def costOne_stmt : Prop := ∀ {ι Ω : Type} [DecidableEq ι] [Fintype Ω] {T : ℕ}
    (A : Policy ι Ω T) p, GoodP p → ∀ J i,
    ∑ j ∈ range J, grid j * (reference A).E (fun z => -Real.log (ratio p (tilt j) (z.1 i))) ≤
      25*p * (reference A).E (fun z => ((z.1 i).n:ℝ))

theorem costOne : costOne_stmt := by
  intro ι Ω ie ot T A p hp J i
  refine le_trans (sum_le_sum fun j _ => expectedStep A p hp j i) ?_
  rw [← mul_sum, ← expectSum (reference A) (range J)
    (fun z j => seriesCost (z.1 i).n j)]
  have h := (reference A).mono (fun z => ∑ j ∈ range J, seriesCost (z.1 i).n j)
    (fun z => (5/3 : ℝ) * ((z.1 i).n:ℝ)) (fun z => by
      linarith [scaleSum (z.1 i).n (by positivity) J])
  rw [(reference A).scale] at h
  linarith [mul_le_mul_of_nonneg_left h hp.1.le]

def costAll_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {T : ℕ}
    (A : Policy ι Ω T) p, GoodP p → ∀ J,
    ∑ j ∈ range J, grid j * (reference A).E (work p (tilt j)) ≤ 25*p * (T:ℝ)

theorem costAll : costAll_stmt := by
  intro ι Ω it ie ot T A p hp J
  have h := sum_le_sum (s := univ) (fun i _ => costOne A p hp J i)
  rw [← mul_sum, ← expectSum (reference A) univ (fun z i => ((z.1 i).n:ℝ)),
    sum_comm] at h
  have b : (reference A).E (fun z => ∑ i, ((z.1 i).n:ℝ)) = (T:ℝ) := budget A
  rw [b] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j _
  unfold work
  rw [expectSum, mul_sum]

def rootGrid_stmt : Prop := ∀ j, (2^j : ℝ)^2 = grid j

theorem rootGrid : rootGrid_stmt := by
  intro j
  rw [← pow_mul, Nat.mul_comm, pow_mul, grid]
  norm_num

def gridMono_stmt : Prop := ∀ i j : ℕ, i ≤ j → grid i ≤ grid j

theorem gridMono : gridMono_stmt := by
  intro i j h
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h

def rootSeries_stmt : Prop := ∀ J : ℕ,
    ∑ j ∈ range (J+1), (2:ℝ)^j ≤ 2*(2:ℝ)^J

theorem rootSeries : rootSeries_stmt := by
  intro J
  induction J with
  | zero => norm_num
  | succ j ih =>
    rw [sum_range_succ, pow_succ]
    linarith

def rootFactor_stmt : Prop := ∀ p T : ℝ, 0 ≤ p*T → ∀ j,
    grid j * Real.sqrt (p*tilt j^2*T) = 2^j * Real.sqrt (p*T)

theorem rootFactor : rootFactor_stmt := by
  intro p T h j
  obtain ⟨hg, ht, _, he, _⟩ := gridFacts j
  have hp : 0 ≤ p*tilt j^2*T := by
    rw [mul_right_comm]
    exact mul_nonneg h (sq_nonneg _)
  have e : (grid j * Real.sqrt (p*tilt j^2*T))^2 = (2^j * Real.sqrt (p*T))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt h, rootGrid]
    linear_combination grid j*p*T*he
  nlinarith [show 0 ≤ grid j * Real.sqrt (p*tilt j^2*T) by positivity,
    show 0 ≤ 2^j * Real.sqrt (p*T) by positivity]

def rootPayment_stmt : Prop := ∀ p T : ℝ, 0 ≤ p*T → ∀ J, grid J ≤ p*T →
    (∑ j ∈ range (J+1), grid j * (1 + 2 * Real.sqrt (p * tilt j ^ 2 * T))) ≤ 6 * p*T

theorem rootPayment : rootPayment_stmt := by
  intro p T h J hJ
  have h1 : ∀ j, j ≤ J → 2^j ≤ Real.sqrt (p*T) := by
    intro j hj
    exact (Real.le_sqrt (by positivity) h).mpr (by
      rw [rootGrid]
      exact le_trans (gridMono j J hj) hJ)
  calc
    _ ≤ ∑ j ∈ range (J+1), 2^j * (3 * Real.sqrt (p*T)) := by
      apply sum_le_sum
      intro j hj
      have q := mul_le_mul_of_nonneg_left (h1 j (Nat.le_of_lt_succ (mem_range.mp hj)))
        (show (0:ℝ) ≤ 2^j by positivity)
      nlinarith [rootGrid j, rootFactor p T h j]
    _ = (∑ j ∈ range (J+1), (2:ℝ)^j) * (3 * Real.sqrt (p*T)) := (sum_mul _ _ _).symm
    _ ≤ (2 * Real.sqrt (p*T)) * (3 * Real.sqrt (p*T)) :=
      mul_le_mul_of_nonneg_right (by linarith [rootSeries J, h1 J le_rfl]) (by positivity)
    _ = _ := by nlinarith [Real.sq_sqrt h]

def information_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {T : ℕ} (A : Policy ι Ω T) p, GoodP p → ∀ J, grid J ≤ p*T →
    (∑ j ∈ range (J+1), grid j * -Real.log (error A p (tilt j))) ≤ 31*p*T

/-- The sharper geometric sum gives the constant 31 in Theorem 1. -/
theorem information : information_stmt := by
  intro ι Ω it ie ot T A p hp J hJ
  have h := rootPayment p T (mul_nonneg hp.1.le (by positivity)) J hJ
  have h1 := costAll A p hp (J+1)
  refine le_trans ?_ (le_trans (add_le_add h h1) (le_of_eq (by ring)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have h2 := (testing A p hp _ (gridFacts j).2.1.le).2
  linarith [mul_le_mul_of_nonneg_left h2 (gridFacts j).1.le]

/-! ## From a finite budget to an impossibility with any polynomial prefactor -/

def scaleGap_stmt : Prop := ∀ j, 0 < gap (tilt j) ∧ gap (tilt j) < 1/2 ∧
    1/16 ≤ grid j * gap (tilt j)^2

theorem scaleGap : scaleGap_stmt := by
  intro j
  obtain ⟨hg, ht, hu, he, _⟩ := gridFacts j
  obtain ⟨h1, h2⟩ := gapPos (tilt j) ht hu
  refine ⟨by linarith, h2, ?_⟩
  have h3 : (tilt j / 4)^2 ≤ gap (tilt j)^2 := by
    gcongr
  linarith [mul_le_mul_of_nonneg_left h3 hg.le]

def witness_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] {T : ℕ}
    (A : Policy ι Ω T) p, GoodP p → ∀ J, grid J ≤ p*T →
    ∃ j ≤ J, 0 < error A p (tilt j) ∧
      ((J:ℝ)+1) * -Real.log (error A p (tilt j)) ≤ 496*p*T*gap (tilt j)^2

theorem witness : witness_stmt := by
  intro ι Ω it ie ot T A p hp J hJ
  have hi := information A p hp J hJ
  have e : ∃ j ≤ J, grid j * -Real.log (error A p (tilt j)) ≤ 31*p*T / ((J:ℝ)+1) := by
    by_contra! h
    have hsum := sum_lt_sum_of_nonempty (s := range (J+1))
      (nonempty_range_iff.mpr (Nat.succ_ne_zero J))
      (fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ (show (J:ℝ)+1 ≠ 0 by positivity)] at hsum
    exact (not_lt_of_ge hi) hsum
  obtain ⟨j, hj, h⟩ := e
  refine ⟨j, hj, (testing A p hp _ (gridFacts j).2.1.le).1, ?_⟩
  apply le_of_mul_le_mul_left _ (gridFacts j).1
  have hl := (le_div_iff₀ (show 0 < (J:ℝ)+1 by positivity)).mp h
  have h2 := mul_le_mul_of_nonneg_left (scaleGap j).2.2
    (mul_nonneg hp.1.le (Nat.cast_nonneg (α := ℝ) T))
  linarith

def largeWitness_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {T : ℕ} (A : Policy ι Ω T) p, GoodP p → ∀ J, grid J ^ 2 ≤ p*T →
    ∃ j ≤ J, 0 < error A p (tilt j) ∧
      ((J:ℝ)+1) * -Real.log (error A p (tilt j)) ≤ 496*p*T*gap (tilt j)^2 ∧
      Real.sqrt (p*T)/16 ≤ p*T*gap (tilt j)^2

theorem largeWitness : largeWitness_stmt := by
  intro ι Ω it ie ot T A p hp J hJ
  have h1 : 1 ≤ grid J := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨j, hj, h, h0⟩ := witness A p hp J (by nlinarith)
  refine ⟨j, hj, h, h0, ?_⟩
  have h2 := mul_nonneg hp.1.le (Nat.cast_nonneg (α := ℝ) T)
  have h3 := le_trans (gridMono j J hj) ((Real.le_sqrt (gridFacts J).1.le h2).mpr hJ)
  have h4 : 1/16 ≤ Real.sqrt (p*T) * gap (tilt j)^2 :=
    le_trans (scaleGap j).2.2 (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (p*T))
  rw [← mul_assoc (Real.sqrt (p*T)) (Real.sqrt (p*T)), Real.mul_self_sqrt h2] at h5
  linarith

def absorb_stmt : Prop := ∀ C a : ℝ, 0 < C → 0 < a → ∀ d : ℕ, ∃ N : ℕ,
    ∀ T : ℕ, N ≤ T → 0 < T ∧ Real.log (C*(T:ℝ)^d) < a*T

theorem absorb : absorb_stmt := by
  intro C a hC ha d
  obtain ⟨N, hN⟩ := exists_nat_gt ((2*C + 4*(d:ℝ)^2/a) / a)
  refine ⟨N, ?_⟩
  intro T hT
  have h0 := lt_of_lt_of_le hN (Nat.cast_le.mpr hT)
  have ht : 0 < (T:ℝ) := lt_trans (by positivity) h0
  refine ⟨by exact_mod_cast ht, ?_⟩
  rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]
  have hb := (div_lt_iff₀ ha).mp h0
  have hd := (div_lt_iff₀ ha).mp
    (show 4*(d:ℝ)^2/a < (T:ℝ)*a-2*C by linarith)
  have hl : Real.log T ≤ 2*Real.sqrt T :=
    le_trans (Real.log_le_log ht (by linarith : (T:ℝ) ≤ 1+T)) (logRoot T ht.le)
  have h1 : C + (d:ℝ)*(2*Real.sqrt T) < a*T := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith [sq_nonneg (a*Real.sqrt T-2*d), congrArg (fun x : ℝ => a^2*x) (Real.sq_sqrt ht.le)]
  linarith [Real.log_le_sub_one_of_pos hC, mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) d)]

def gapUniform_stmt : Prop := ∀ J j, j ≤ J → 1 ≤ 16*grid J*gap (tilt j)^2

theorem gapUniform : gapUniform_stmt := by
  intro J j hj
  linarith [(scaleGap j).2.2, mul_le_mul_of_nonneg_right (gridMono j J hj)
    (sq_nonneg (gap (tilt j)))]

def hardPrefix_stmt : Prop := ∀ p c C, GoodP p → 0 < c → 0 < C → ∀ d : ℕ,
    ∃ J N : ℕ, ∀ T : ℕ, N ≤ T → 0 < T ∧
      ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (A : Policy ι Ω T),
      ∃ j ≤ J, C * (T:ℝ)^d * Real.exp (-c * (T:ℝ) * p * gap (tilt j)^2)
        < error A p (tilt j)

theorem hardPrefix : hardPrefix_stmt := by
  intro p c C hp hc hC d
  have hp0 := hp.1
  obtain ⟨J, hJ⟩ := exists_nat_gt (992 / c)
  have hg := (gridFacts J).1
  obtain ⟨n, hn⟩ := absorb C (c*p/(32 * grid J)) hC (by positivity) d
  obtain ⟨m, hm⟩ := exists_nat_gt (grid J / p)
  refine ⟨J, max n m, ?_⟩
  intro T hT
  obtain ⟨ht, hb⟩ := hn T ((le_max_left n m).trans hT)
  refine ⟨ht, ?_⟩
  intro ι Ω it ie ot A
  have h0 := lt_of_lt_of_le hm (Nat.cast_le.mpr ((le_max_right n m).trans hT))
  have h1 : grid J ≤ p*(T:ℝ) := by linarith [(div_lt_iff₀ hp0).mp h0]
  obtain ⟨j,hj,hpos,hw⟩ := witness A p hp J h1
  refine ⟨j, hj, ?_⟩
  have h2 : -Real.log (error A p (tilt j)) ≤ c/2 * p*T * gap (tilt j)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (J:ℝ)+1)
    have h3 : 496 ≤ ((J:ℝ)+1)*(c/2) := by linarith [(div_lt_iff₀ hc).mp hJ]
    linarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ p*T*gap (tilt j)^2 by positivity)]
  have h3 : c*p/(32*grid J) ≤ c/2 * p * gap (tilt j)^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (gapUniform J j hj) (show 0 ≤ c*p by positivity)]
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have h4 := mul_le_mul_of_nonneg_right h3 ht'.le
  apply (Real.log_lt_log_iff (by positivity) hpos).mp
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  linarith

def no_log_free_stmt : Prop := ∀ p c C, GoodP p → 0 < c → 0 < C →
    ∃ J N : ℕ, ∀ T : ℕ, N ≤ T → 0 < T ∧
      ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (A : Policy ι Ω T),
      ∃ j ≤ J, C * Real.log (Real.exp 1 * (T:ℝ)) *
        Real.exp (-c * (T:ℝ) * p * gap (tilt j)^2) < error A p (tilt j)

/-- For every proposed pair of constants a fixed finite family suffices,
and every sufficiently large budget has a counterexample in that family. -/
theorem no_log_free : no_log_free_stmt := by
  intro p c C hp hc hC
  obtain ⟨J,N,h⟩ := hardPrefix p c C hp hc hC 1
  refine ⟨J,N,fun T hT => ⟨(h T hT).1, ?_⟩⟩
  intro ι Ω it ie ot A
  obtain ⟨j,hj,hb⟩ := (h T hT).2 A
  refine ⟨j,hj,lt_of_le_of_lt ?_ hb⟩
  have ht : 0 < (T:ℝ) := by exact_mod_cast (h T hT).1
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp, pow_one]
  linarith [Real.log_le_sub_one_of_pos ht]

/-! ## Simultaneous and eventual profiles -/

def probability_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {T : ℕ} (A : Policy ι Ω T) p, GoodP p → ∀ t, 0 ≤ t → error A p t ∈ Set.Ioc 0 1

theorem probability : probability_stmt := by
  intro ι Ω it ie ot T A p hp t ht
  refine ⟨(testing A p hp t ht).1, ?_⟩
  have hc : ∀ u : ι → Option Bool, ∀ {n} (a : Plan ι n), conditional t u a ≤ 1 := by
    intro u n a
    induction a with
    | leaf i =>
      rw [conditional, miss]
      split <;> norm_num
    | ask i yes no hy hn =>
      obtain ⟨hy', hn', he⟩ := (bernoulli t).2.2.2 (u i)
      rw [conditional]
      linarith [mul_le_mul_of_nonneg_left hy hy'.le, mul_le_mul_of_nonneg_left hn hn'.le]
  have hsum : (∑ u : ι → Option Bool, ∏ i, mass p (u i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : ι) (b : Option Bool) => mass p b)]
    simp [(prior p hp).2]
  refine le_trans ?_ (le_of_eq hsum)
  apply sum_le_sum
  intro u _
  have h0 := prod_nonneg (s := univ) (f := fun i => mass p (u i))
    (fun i _ => ((prior p hp).1 (u i)).le)
  apply mul_le_of_le_one_right h0
  refine le_trans ?_ (le_of_eq A.total)
  exact sum_le_sum fun o _ => mul_le_of_le_one_right (A.nonneg o) (hc u (A.play o))

def profile_stmt : Prop := ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {T : ℕ} (A : Policy ι Ω T) p, GoodP p → ∀ J, grid J ≤ p*T →
    ∀ r : ℕ → ℝ, (∀ j ≤ J, 0 ≤ r j) →
    (∀ j ≤ J, r j * (p*T*gap (tilt j)^2) ≤ -Real.log (error A p (tilt j))) →
    ∑ j ∈ range (J+1), r j ≤ 496

theorem profile : profile_stmt := by
  intro ι Ω it ie ot T A p hp J hg r hr he
  have h0 : 0 < p*T/16 := div_pos (lt_of_lt_of_le (gridFacts J).1 hg) (by norm_num)
  apply le_of_mul_le_mul_right _ h0
  rw [sum_mul]
  refine le_trans ?_ (le_trans (information A p hp J hg) (le_of_eq (by ring)))
  apply sum_le_sum
  intro j hj
  have hl := Nat.le_of_lt_succ (mem_range.mp hj)
  have h1 := mul_le_mul_of_nonneg_left (he j hl) (gridFacts j).1.le
  have h2 := mul_le_mul_of_nonneg_left (scaleGap j).2.2
    (mul_nonneg (hr j hl) (mul_nonneg hp.1.le (Nat.cast_nonneg (α := ℝ) T)))
  linarith

/-- Each budget may have different label and seed counts. -/
structure Strategy where
  labels : ℕ → ℕ
  seeds : ℕ → ℕ
  rule : ∀ T, Policy (Fin (labels T)) (Fin (seeds T)) T

def eventual (A : Strategy) (p : ℝ) (r : ℕ → ℝ) :=
  ∀ j, ∃ N : ℕ, ∀ T ≥ N,
    r j * (p*T*gap (tilt j)^2) ≤ -Real.log (error (A.rule T) p (tilt j))

def eventualBound_stmt : Prop := ∀ (A : Strategy) p, GoodP p → ∀ r,
    (∀ j, 0 ≤ r j) → eventual A p r → ∀ J, ∑ j ∈ range J, r j ≤ 496

theorem eventualBound : eventualBound_stmt := by
  intro A p hp r hr h J
  cases J with
  | zero => norm_num
  | succ j =>
    let N := fun i => Classical.choose (h i)
    obtain ⟨m, hm⟩ := exists_nat_gt (grid j / p)
    let T := m + ∑ i ∈ range (j+1), N i
    have hm' : (m:ℝ) ≤ T := Nat.cast_le.mpr (Nat.le_add_right _ _)
    have hg : grid j ≤ p*(T:ℝ) := by
      linarith [(div_lt_iff₀ hp.1).mp (lt_of_lt_of_le hm hm')]
    apply profile (A.rule T) p hp j hg r (fun i _ => hr i)
    intro i hi
    have h1 : N i ≤ ∑ a ∈ range (j+1), N a :=
      single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi))
    exact Classical.choose_spec (h i) T (le_trans h1 (Nat.le_add_left _ _))

def block_stmt : Prop := ∀ (r : ℕ → ℝ) c, 0 < c → (∀ j : ℕ, c / (j+1:ℝ) ≤ r j) →
    ∀ b : ℕ, (b:ℝ)*(c/2) ≤ ∑ j ∈ range (2^b), r j

theorem block : block_stmt := by
  intro r c hc h b
  induction b with
  | zero =>
    norm_num
    linarith [h 0]
  | succ b ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add]
    have h1 : (2:ℕ)^b ≠ 0 := by positivity
    have h2 : (∑ _j ∈ range (2^b), c / (2*(2:ℝ)^b)) = c/2 := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    have h3 : c/2 ≤ ∑ j ∈ range (2^b), r (2^b+j) := by
      rw [← h2]
      apply sum_le_sum
      intro i hi
      refine le_trans ?_ (h _)
      have h4 : ((i+1 : ℕ):ℝ) ≤ ((2^b : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hi))
      push_cast at h4 ⊢
      exact div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
    push_cast
    linarith

def critical_stmt : Prop := ∀ (A : Strategy) p, GoodP p → ∀ c : ℝ, 0 < c →
    ¬eventual A p (fun j => c / (j+1:ℝ))

theorem critical : critical_stmt := by
  intro A p hp c hc he
  obtain ⟨b, hb⟩ := exists_nat_gt (496/(c/2))
  have h := eventualBound A p hp _ (fun j => by positivity) he (2^b)
  have h1 := block (fun j => c / (j+1:ℝ)) c hc (fun _ => le_rfl) b
  linarith [(div_lt_iff₀ (show 0 < c/2 by positivity)).mp hb]

/-!
## Auxiliary results for the constructive direction
A noisy vote has a signed count. In its marginal experiment a conditional
probability q of an adverse step may depend on the entire past sequence.
-/

def vote (q : List Bool → ℝ) : ℕ → List Bool → ℝ → ℝ
  | 0, _, s => if s ≤ 0 then 1 else 0
  | n+1, l, s => q l * vote q n (false :: l) (s-1) +
      (1 - q l) * vote q n (true :: l) (s+1)

def adverse_stmt : Prop := 1/8 + 2 * Real.exp (-8) ≤ (1/4 : ℝ)

theorem adverse : adverse_stmt := by
  unfold adverse_stmt
  have h1 := Real.add_one_le_exp 4
  rw [Real.exp_neg, show (8:ℝ) = 4+4 by norm_num, Real.exp_add]
  have h2 : (Real.exp 4 * Real.exp 4)⁻¹ ≤ 1/16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

def voteStep_stmt : Prop := ∀ p s : ℝ, p ≤ 1/4 →
    p * Real.exp (-(s-1) * Real.log 2) + (1-p) * Real.exp (-(s+1) * Real.log 2) ≤
    Real.exp (-s * Real.log 2) * (7/8)

theorem voteStep : voteStep_stmt := by
  intro p s hp
  rw [show -(s-1)*Real.log 2 = -s * Real.log 2 + Real.log 2 by ring,
      show -(s+1)*Real.log 2 = -s * Real.log 2 - Real.log 2 by ring,
      Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right hp (Real.exp_pos (-s * Real.log 2)).le]

def votePotential_stmt : Prop := ∀ q, (∀ l, 0 ≤ q l ∧ q l ≤ 1/4) →
    ∀ n l s, vote q n l s ≤ Real.exp (-s * Real.log 2) * (7/8)^n

theorem votePotential : votePotential_stmt := by
  intro q h n
  induction n with
  | zero =>
    intro l s
    rw [vote, pow_zero, mul_one]
    split
    · apply Real.one_le_exp_iff.mpr
      exact mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
    · exact (Real.exp_pos _).le
  | succ n ih =>
    intro l s
    rw [vote, pow_succ']
    obtain ⟨hl, hu⟩ := h l
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih _ _) hl)
      (mul_le_mul_of_nonneg_left (ih _ _) (by linarith))) ?_
    linarith [mul_le_mul_of_nonneg_right (voteStep _ s hu) (show 0 ≤ (7/8:ℝ)^n by positivity)]

def voteBound_stmt : Prop := ∀ q, (∀ l, 0 ≤ q l ∧ q l ≤ 1/8 + 2*Real.exp (-8)) →
    ∀ n, vote q n [] 0 ≤ Real.exp (-(n:ℝ)/8)

theorem voteBound : voteBound_stmt := by
  intro q h n
  have h1 := votePotential q (fun l => ⟨(h l).1, (h l).2.trans adverse⟩) n [] 0
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h1
  rw [show -(n:ℝ)/8 = (n:ℝ)*(-1/8) by ring, Real.exp_nat_mul]
  exact h1.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1/8)]) _)

/-- Cost of the knockout bracket per entering arm. The factor two
charges the fresh samples on both sides of each comparison. -/
def bracket (g : ℝ) (d : ℕ) :=
  ∑ i ∈ range d, 2 * (⌈64*((i:ℝ)+1)/g^2⌉₊ : ℝ) / (2:ℝ)^(i+1)

def roundCost_stmt : Prop := ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ i : ℕ,
    2 * (⌈64*((i:ℝ)+1)/g^2⌉₊ : ℝ) / (2:ℝ)^(i+1) ≤
    (128*(i:ℝ)+130) / (2:ℝ)^(i+1) / g^2

theorem roundCost : roundCost_stmt := by
  intro g hg hu i
  have h := Nat.ceil_lt_add_one (show 0 ≤ 64*((i:ℝ)+1)/g^2 by positivity)
  have h1 := (lt_div_iff₀ (by positivity : 0 < g^2)).mp
    (show (⌈64*((i:ℝ)+1)/g^2⌉₊ : ℝ) - 1 < 64*((i:ℝ)+1)/g^2 by linarith)
  rw [div_right_comm _ (2 ^ (i+1) : ℝ) (g^2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

def rounds_stmt : Prop := ∀ d : ℕ,
    (∑ i ∈ range d, (128*(i:ℝ)+130) / (2:ℝ)^(i+1)) + (128*(d:ℝ)+258)/(2:ℝ)^d = 258

theorem rounds : rounds_stmt := by
  intro d
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, pow_succ, Nat.cast_add, Nat.cast_one]
    have h : (128*(d:ℝ)+130) / (2^d*2) + (128*((d:ℝ)+1)+258)/(2^d*2) =
        (128*(d:ℝ)+258)/(2:ℝ)^d := by
      field_simp
      ring
    linarith

def bracketBudget_stmt : Prop := ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ d : ℕ,
    bracket g d ≤ 258/g^2

theorem bracketBudget : bracketBudget_stmt := by
  intro g hg hu d
  refine le_trans (sum_le_sum fun i _ => roundCost g hg hu i) ?_
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [rounds d, show 0 ≤ (128*(d:ℝ)+258)/(2:ℝ)^d by positivity]

def listCosts (g : ℝ) (d : ℕ) := ∑ i ∈ range (d+1),
  (2 * (2:ℝ)^i * (⌈64/g^2⌉₊ : ℝ) + 2 * (⌈(2:ℝ)^i/g^2⌉₊ : ℝ))

def listStep_stmt : Prop := ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ i : ℕ,
    2 * (2:ℝ)^i * (⌈64/g^2⌉₊ : ℝ) + 2 * (⌈(2:ℝ)^i/g^2⌉₊ : ℝ)
    ≤ 2^i * (134/g^2)

theorem listStep : listStep_stmt := by
  intro g hg hu i
  have h2 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have h : 1 ≤ 1/g^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have e : (⌈64/g^2⌉₊:ℝ) ≤ 65/g^2 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 64/g^2 by positivity)
    rw [show 65/g^2 = 64/g^2+1/g^2 by ring]
    linarith
  have e' : (⌈(2:ℝ)^i/g^2⌉₊ : ℝ) ≤ 2 * (2:ℝ)^i/g^2 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^i/g^2 by positivity)
    have h3 : 1 ≤ (2:ℝ)^i/g^2 := le_trans h (div_le_div_of_nonneg_right h2 (by positivity))
    rw [mul_div_assoc]
    linarith
  simp only [div_eq_mul_inv] at e e' ⊢
  linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ (2:ℝ)^i by positivity)]

def listBudget_stmt : Prop := ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ d : ℕ,
    listCosts g d ≤ 268 * 2^d/g^2

theorem listBudget : listBudget_stmt := by
  intro g hg hu d
  refine le_trans (sum_le_sum fun i _ => listStep g hg hu i) ?_
  rw [← sum_mul]
  have h := mul_le_mul_of_nonneg_right (rootSeries d) (show 0 ≤ 134/g^2 by positivity)
  simp only [div_eq_mul_inv] at h ⊢
  linarith

/-- This charges a full list of comparisons at each level and a validation
even at the singleton, so it dominates the implementation's pull count. -/
def deterministicBudget_stmt : Prop := ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ d : ℕ,
    2^d + 2^d*bracket g d + listCosts g d ≤ 527 * 2^d/g^2

theorem deterministicBudget : deterministicBudget_stmt := by
  intro g hg hu d
  have h : (2:ℝ)^d ≤ 2^d/g^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  have h1 := mul_le_mul_of_nonneg_left (bracketBudget g hg hu d) (show 0 ≤ (2:ℝ)^d by positivity)
  have h2 := listBudget g hg hu d
  simp only [div_eq_mul_inv] at h h1 h2 ⊢
  linarith

/-! The two-point divergence in the earlier single-resolution comparison.
These estimates are independent of the simultaneous lower bound above. -/

def bernKL (x y : ℝ) := x * Real.log (x/y) + (1-x) * Real.log ((1-x)/(1-y))

def symmetricKL_stmt : Prop := ∀ d : ℝ, 0 < d → d ≤ 1/4 →
    bernKL (1/2-d) (1/2+d) = 2*d * (Real.log (1/2+d) - Real.log (1/2-d))

theorem symmetricKL : symmetricKL_stmt := by
  intro d hd hu
  have ha : 0 < 1/2-d := by linarith
  have hb : 0 < 1/2+d := by linarith
  rw [bernKL, show 1-(1/2-d) = 1/2+d by ring, show 1-(1/2+d) = 1/2-d by ring,
    Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
  ring

def priorCheck_stmt : Prop := ∀ d : ℝ, 0 < d → d ≤ 1/4 →
    d^2/16 < bernKL (1/2-d) (1/2+d) ∧ bernKL (1/2-d) (1/2+d) ≤ 16*d^2

theorem priorCheck : priorCheck_stmt := by
  intro d hd hu
  have ha : 0 < 1/2-d := by linarith
  have hb : 0 < 1/2+d := by linarith
  have h : 0 < Real.log (1/2+d) - Real.log (1/2-d) :=
    sub_pos.mpr (Real.log_lt_log ha (by linarith))
  have hl : 2*d ≤ Real.log (1/2+d) - Real.log (1/2-d) := by
    nlinarith [tangent _ _ ha hb]
  have hr : Real.log (1/2+d) - Real.log (1/2-d) ≤ 8*d := by
    nlinarith [tangent _ _ hb ha]
  rw [symmetricKL d hd hu]
  constructor <;> nlinarith

/-!
## The comparison walk with fresh challengers

A finite law over incumbent types suffices for the two-mean case.
The drift d is the incumbent's mean minus the mean of a new arm.
Only the random sign is used by the decision rule.
-/

def freshDrift_stmt : Prop := ∀ {α β : Type} (P : Law α) (Q : Law β)
    (x : α → ℝ) (y : β → ℝ),
    P.E (fun i => Q.E (fun j => (1+x i-y j)/2)) = (1+P.E x-Q.E y)/2

theorem freshDrift : freshDrift_stmt := by
  intro α β P Q x y
  have h : ∀ i, Q.E (fun j => (1+x i-y j)/2) = (1/2)*(1+x i-Q.E y) := by
    intro i
    have e : (fun j => (1+x i-y j)/2) = (fun j => 1/2 * ((1+x i)-y j)) :=
      funext fun j => by ring
    rw [e, Q.scale, expectSub, Q.const]
  simp_rw [h]
  rw [P.scale, expectSub, P.add, P.const, P.const]
  ring

def inRange_stmt : Prop := ∀ x y : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
    (1+x-y)/2 ∈ Set.Icc (0:ℝ) 1

theorem inRange : inRange_stmt := by
  rintro x y ⟨h1,h2⟩ ⟨h3,h4⟩
  constructor <;> linarith

def penalty (d : ℝ) : ℝ := if d ≤ 0 then 1 else 0

/-- A failed incumbent is replaced only if at least one toss remains. -/
def afterDown {α : Type} (P : Law α) (r : α → ℕ → ℝ) (n : ℕ) (i : α) (s : ℕ) :=
  if s = 0 then (if n = 0 then r i 0 else P.E (fun j => r j 0)) else r i (s-1)

def walk {α : Type} (P : Law α) (d : α → ℝ) : ℕ → α → ℕ → ℝ
  | 0, i, _ => penalty (d i)
  | n+1, i, s => (1 + d i) / 2 * walk P d n i (s+1) +
      (1 - d i) / 2 * afterDown P (walk P d n) n i s

def rate (b : ℝ) := 1-b^2/2
def height (d : ℝ) (s : ℕ) := (1-d)^(s+1)

def localStep_stmt : Prop := ∀ d : ℝ, ∀ s : ℕ,
    (1+d)/2 * height d (s+1) + (1-d)/2 * (1-d)^s = rate d * height d s

theorem localStep : localStep_stmt := by
  intro d s
  simp only [height, rate, pow_succ]
  ring

def reset_stmt : Prop := ∀ {α : Type} (P : Law α) (d : α → ℝ),
    P.E d = 0 → P.E (fun i => height (d i) 0) = 1

theorem reset : reset_stmt := by
  intro α P d h
  simp only [height, zero_add, pow_one]
  rw [expectSub, P.const, h, sub_zero]

def terminal_stmt : Prop := ∀ d : ℝ, d ≤ 1 → ∀ s : ℕ, penalty d ≤ height d s

theorem terminal : terminal_stmt := by
  intro d h s
  unfold penalty height
  split
  · exact one_le_pow₀ (by linarith)
  · exact pow_nonneg (by linarith) _

def downControl_stmt : Prop := ∀ {α : Type} (P : Law α) (d : α → ℝ), P.E d = 0 →
    ∀ b n, (∀ i s, walk P d n i s ≤ rate b ^ n * height (d i) s) →
    ∀ i s, afterDown P (walk P d n) n i s ≤ rate b ^ n * (1-d i)^s

theorem downControl : downControl_stmt := by
  intro α P d h b n ih i s
  cases s with
  | zero =>
    simp only [afterDown, if_true, pow_zero, mul_one]
    split
    · rename_i he
      rw [he, pow_zero, walk, penalty]
      split <;> norm_num
    · have h1 := P.mono _ _ (fun j => ih j 0)
      rw [P.scale, reset P d h, mul_one] at h1
      exact h1
  | succ k =>
    simpa [afterDown, height] using ih i k

def walkControl_stmt : Prop := ∀ {α : Type} (P : Law α) (d : α → ℝ), P.E d = 0 →
    ∀ b : ℝ, b^2 ≤ 1 →
    (∀ i, -1 ≤ d i ∧ d i ≤ 1 ∧ b^2 ≤ (d i)^2) →
    ∀ n i s, walk P d n i s ≤ rate b ^ n * height (d i) s

theorem walkControl : walkControl_stmt := by
  intro α P d h b hb hd n
  induction n with
  | zero =>
    intro i s
    rw [walk, pow_zero, one_mul]
    exact terminal (d i) (hd i).2.1 s
  | succ n ih =>
    intro i s
    obtain ⟨hl,hu,hs⟩ := hd i
    rw [walk]
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih i (s+1)) (by linarith))
      (mul_le_mul_of_nonneg_left (downControl P d h b n ih i s) (by linarith))) ?_
    rw [pow_succ]
    have hp : 0 ≤ rate b ^ n * height (d i) s :=
      mul_nonneg (pow_nonneg (by unfold rate; linarith) _)
        (pow_nonneg (by linarith) _)
    have h1 : rate (d i) ≤ rate b := by unfold rate; linarith
    linarith [mul_le_mul_of_nonneg_right h1 hp, congrArg (fun x => rate b^n * x)
      (localStep (d i) s)]

def walkBound_stmt : Prop := ∀ {α : Type} (P : Law α) (d : α → ℝ), P.E d = 0 →
    ∀ b : ℝ, b^2 ≤ 1 →
    (∀ i, -1 ≤ d i ∧ d i ≤ 1 ∧ b^2 ≤ (d i)^2) →
    ∀ n, P.E (fun i => walk P d n i 0) ≤ Real.exp (-(n:ℝ)*b^2/2)

theorem walkBound : walkBound_stmt := by
  intro α P d h b hb hd n
  have h1 := P.mono _ _ (fun i => walkControl P d h b hb hd n i 0)
  rw [P.scale, reset P d h, mul_one] at h1
  rw [show -(n:ℝ)*b^2/2 = n * (-(b^2)/2) by ring, Real.exp_nat_mul]
  exact h1.trans (pow_le_pow_left₀ (by unfold rate; linarith)
    (by unfold rate; linarith [Real.add_one_le_exp (-(b^2)/2)]) _)

def two (p : ℝ) (hp : 0 < p) (hu : p < 1) : Law Bool where
  E f := p*f true + (1-p)*f false
  const _ := by ring
  mono f g h := add_le_add (mul_le_mul_of_nonneg_left (h true) hp.le)
    (mul_le_mul_of_nonneg_left (h false) (by linarith))
  add _ _ := by ring
  scale _ _ := by ring

def drift (p z : ℝ) (i : Bool) := if i then (1-p)*z else -p*z

def freshMean_stmt : Prop := ∀ p : ℝ, ∀ (hp : 0 < p) (hu : p < 1) (x y : ℝ) (i : Bool),
    (if i then x else y) - (two p hp hu).E (fun j => if j then x else y) =
      drift p (x-y) i

theorem freshMean : freshMean_stmt := by
  intro p hp hu x y i
  cases i <;> simp [two, drift] <;> ring

def twoSigns_stmt : Prop := ∀ p z : ℝ, 0 < p → p < 1 → 0 < z →
    ∀ i : Bool, penalty (drift p z i) = if i then 0 else 1

theorem twoSigns : twoSigns_stmt := by
  intro p z hp hu hz i
  cases i
  · simp [penalty, drift]
    exact mul_nonneg hp.le hz.le
  · have h : ¬(1-p)*z ≤ 0 := not_le.mpr (mul_pos (by linarith) hz)
    simp [penalty, drift, h]

def rangeDrift_stmt : Prop := ∀ p z : ℝ, 0 < p → p < 1 → 0 < z → z ≤ 1 →
    (min p (1-p)*z)^2 ≤ 1 ∧
    ∀ i, -1 ≤ drift p z i ∧ drift p z i ≤ 1 ∧
      (min p (1-p)*z)^2 ≤ (drift p z i)^2

theorem rangeDrift : rangeDrift_stmt := by
  intro p z hp hu hz hb
  have h0 : 0 ≤ min p (1-p)*z :=
    mul_nonneg (le_min hp.le (by linarith)) hz.le
  have h1 := mul_le_mul_of_nonneg_right (min_le_left p (1-p)) hz.le
  have h2 := mul_le_mul_of_nonneg_right (min_le_right p (1-p)) hz.le
  have h3 : p*z ≤ 1 := by nlinarith
  have h4 : (1-p)*z ≤ 1 := by nlinarith
  constructor
  · nlinarith
  · intro i
    cases i <;> simp only [drift, Bool.false_eq_true, if_false, if_true] <;>
      constructor
    all_goals first | constructor <;> nlinarith | nlinarith

/-- Probability of reporting the lower mean. The step count n corresponds
to 2n pulls and the output at n > 0 is the arm used for the final toss. -/
def twoMeans_stmt : Prop := ∀ p : ℝ, ∀ (hp : 0 < p) (hu : p < 1) (z : ℝ), 0 < z → z ≤ 1 →
    ∀ n, (two p hp hu).E (fun i => walk (two p hp hu) (drift p z) n i 0) ≤
    Real.exp (-(n:ℝ)*(min p (1-p)*z)^2/2)

theorem twoMeans : twoMeans_stmt := by
  intro p hp hu z hz hb n
  obtain ⟨ht,hd⟩ := rangeDrift p z hp hu hz hb
  apply walkBound _ _ _ _ ht hd
  simp [two, drift]
  ring

/-! A policy with a fixed label witnesses nonemptiness at every horizon. -/

def fixed : (n : ℕ) → Plan Unit n
  | 0 => .leaf ()
  | n+1 => .ask () (fixed n) (fixed n)

def fixedRule (n : ℕ) : Policy Unit Unit n where
  w _ := 1
  nonneg _ := zero_le_one
  total := by simp
  play _ := fixed n

def fixedError_stmt : Prop := ∀ n p t, error (fixedRule n) p t = 1-p

theorem fixedError : fixedError_stmt := by
  intro n p t
  have h : ∀ u : Unit → Option Bool, conditional t u (fixed n) = miss (u ()) := by
    intro u
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [fixed, conditional, ih]
      linear_combination miss (u ())/2 * ((bernoulli t).2.2.2 (u ())).2.2
  have hh : error (fixedRule n) p t =
      ∑ u : Unit → Option Bool, ∏ i, mass p (u i) * miss (u i) := by
    simp [error, fixedRule, h]
  rw [hh, ← Fintype.prod_sum (fun (_ : Unit) (b : Option Bool) => mass p b * miss b)]
  simp [Fintype.sum_option, mass, miss]
  ring

end

end Reservoir

-- Public statement comparisons and dependency reports.
example : Reservoir.grow_stmt := Reservoir.grow
#print axioms Reservoir.grow
example : Reservoir.sinh_low_stmt := Reservoir.sinh_low
#print axioms Reservoir.sinh_low
example : Reservoir.sinh_high_stmt := Reservoir.sinh_high
#print axioms Reservoir.sinh_high
example : Reservoir.lcUpper_stmt := Reservoir.lcUpper
#print axioms Reservoir.lcUpper
example : Reservoir.tangent_stmt := Reservoir.tangent
#print axioms Reservoir.tangent
example : Reservoir.cosh_low_stmt := Reservoir.cosh_low
#print axioms Reservoir.cosh_low
example : Reservoir.lcLower_stmt := Reservoir.lcLower
#print axioms Reservoir.lcLower
example : Reservoir.mixLog_stmt := Reservoir.mixLog
#print axioms Reservoir.mixLog
example : Reservoir.gapPos_stmt := Reservoir.gapPos
#print axioms Reservoir.gapPos
example : Reservoir.stoppedMean_stmt := Reservoir.stoppedMean
#print axioms Reservoir.stoppedMean
example : Reservoir.prior_stmt := Reservoir.prior
#print axioms Reservoir.prior
example : Reservoir.bernoulli_stmt := Reservoir.bernoulli
#print axioms Reservoir.bernoulli
example : Reservoir.startLike_stmt := Reservoir.startLike
#print axioms Reservoir.startLike
example : Reservoir.likeStep_stmt := Reservoir.likeStep
#print axioms Reservoir.likeStep
example : Reservoir.ratioStart_stmt := Reservoir.ratioStart
#print axioms Reservoir.ratioStart
example : Reservoir.ratioMean_stmt := Reservoir.ratioMean
#print axioms Reservoir.ratioMean
example : Reservoir.ratioForm_stmt := Reservoir.ratioForm
#print axioms Reservoir.ratioForm
example : Reservoir.altPos_stmt := Reservoir.altPos
#print axioms Reservoir.altPos
example : Reservoir.ratioPositive_stmt := Reservoir.ratioPositive
#print axioms Reservoir.ratioPositive
example : Reservoir.ratioFloor_stmt := Reservoir.ratioFloor
#print axioms Reservoir.ratioFloor
example : Reservoir.priorCost_stmt := Reservoir.priorCost
#print axioms Reservoir.priorCost
example : Reservoir.rawLog_stmt := Reservoir.rawLog
#print axioms Reservoir.rawLog
example : Reservoir.preCap_stmt := Reservoir.preCap
#print axioms Reservoir.preCap
example : Reservoir.capPoly_stmt := Reservoir.capPoly
#print axioms Reservoir.capPoly
example : Reservoir.cover_stmt := Reservoir.cover
#print axioms Reservoir.cover
example : Reservoir.expectSub_stmt := Reservoir.expectSub
#print axioms Reservoir.expectSub
example : Reservoir.expectNeg_stmt := Reservoir.expectNeg
#print axioms Reservoir.expectNeg
example : Reservoir.expectSum_stmt := Reservoir.expectSum
#print axioms Reservoir.expectSum
example : Reservoir.expectLog_stmt := Reservoir.expectLog
#print axioms Reservoir.expectLog
example : Reservoir.fairMean_stmt := Reservoir.fairMean
#print axioms Reservoir.fairMean
example : Reservoir.countStep_stmt := Reservoir.countStep
#print axioms Reservoir.countStep
example : Reservoir.fairBudget_stmt := Reservoir.fairBudget
#print axioms Reservoir.fairBudget
example : Reservoir.optional_stmt := Reservoir.optional
#print axioms Reservoir.optional
example : Reservoir.budget_stmt := Reservoir.budget
#print axioms Reservoir.budget
example : Reservoir.singletonProd_stmt := Reservoir.singletonProd
#print axioms Reservoir.singletonProd
example : Reservoir.pathStep_stmt := Reservoir.pathStep
#print axioms Reservoir.pathStep
example : Reservoir.fairTransform_stmt := Reservoir.fairTransform
#print axioms Reservoir.fairTransform
example : Reservoir.transform_stmt := Reservoir.transform
#print axioms Reservoir.transform
example : Reservoir.actualError_stmt := Reservoir.actualError
#print axioms Reservoir.actualError
example : Reservoir.retainedProduct_stmt := Reservoir.retainedProduct
#print axioms Reservoir.retainedProduct
example : Reservoir.retainedMass_stmt := Reservoir.retainedMass
#print axioms Reservoir.retainedMass
example : Reservoir.retainedLower_stmt := Reservoir.retainedLower
#print axioms Reservoir.retainedLower
example : Reservoir.lowerPos_stmt := Reservoir.lowerPos
#print axioms Reservoir.lowerPos
example : Reservoir.logLower_stmt := Reservoir.logLower
#print axioms Reservoir.logLower
example : Reservoir.selectionPointwise_stmt := Reservoir.selectionPointwise
#print axioms Reservoir.selectionPointwise
example : Reservoir.selection_stmt := Reservoir.selection
#print axioms Reservoir.selection
example : Reservoir.logRoot_stmt := Reservoir.logRoot
#print axioms Reservoir.logRoot
example : Reservoir.testing_stmt := Reservoir.testing
#print axioms Reservoir.testing
example : Reservoir.gridFacts_stmt := Reservoir.gridFacts
#print axioms Reservoir.gridFacts
example : Reservoir.gridNext_stmt := Reservoir.gridNext
#print axioms Reservoir.gridNext
example : Reservoir.smallResolution_stmt := Reservoir.smallResolution
#print axioms Reservoir.smallResolution
example : Reservoir.largeResolution_stmt := Reservoir.largeResolution
#print axioms Reservoir.largeResolution
example : Reservoir.transition_stmt := Reservoir.transition
#print axioms Reservoir.transition
example : Reservoir.gridSeries_stmt := Reservoir.gridSeries
#print axioms Reservoir.gridSeries
example : Reservoir.scaleSum_stmt := Reservoir.scaleSum
#print axioms Reservoir.scaleSum
example : Reservoir.weightedStep_stmt := Reservoir.weightedStep
#print axioms Reservoir.weightedStep
example : Reservoir.expectedStep_stmt := Reservoir.expectedStep
#print axioms Reservoir.expectedStep
example : Reservoir.costOne_stmt := Reservoir.costOne
#print axioms Reservoir.costOne
example : Reservoir.costAll_stmt := Reservoir.costAll
#print axioms Reservoir.costAll
example : Reservoir.rootGrid_stmt := Reservoir.rootGrid
#print axioms Reservoir.rootGrid
example : Reservoir.gridMono_stmt := Reservoir.gridMono
#print axioms Reservoir.gridMono
example : Reservoir.rootSeries_stmt := Reservoir.rootSeries
#print axioms Reservoir.rootSeries
example : Reservoir.rootFactor_stmt := Reservoir.rootFactor
#print axioms Reservoir.rootFactor
example : Reservoir.rootPayment_stmt := Reservoir.rootPayment
#print axioms Reservoir.rootPayment
example : Reservoir.information_stmt := Reservoir.information
#print axioms Reservoir.information
example : Reservoir.scaleGap_stmt := Reservoir.scaleGap
#print axioms Reservoir.scaleGap
example : Reservoir.witness_stmt := Reservoir.witness
#print axioms Reservoir.witness
example : Reservoir.largeWitness_stmt := Reservoir.largeWitness
#print axioms Reservoir.largeWitness
example : Reservoir.absorb_stmt := Reservoir.absorb
#print axioms Reservoir.absorb
example : Reservoir.gapUniform_stmt := Reservoir.gapUniform
#print axioms Reservoir.gapUniform
example : Reservoir.hardPrefix_stmt := Reservoir.hardPrefix
#print axioms Reservoir.hardPrefix
example : Reservoir.no_log_free_stmt := Reservoir.no_log_free
#print axioms Reservoir.no_log_free
example : Reservoir.probability_stmt := Reservoir.probability
#print axioms Reservoir.probability
example : Reservoir.profile_stmt := Reservoir.profile
#print axioms Reservoir.profile
example : Reservoir.eventualBound_stmt := Reservoir.eventualBound
#print axioms Reservoir.eventualBound
example : Reservoir.block_stmt := Reservoir.block
#print axioms Reservoir.block
example : Reservoir.critical_stmt := Reservoir.critical
#print axioms Reservoir.critical
example : Reservoir.adverse_stmt := Reservoir.adverse
#print axioms Reservoir.adverse
example : Reservoir.voteStep_stmt := Reservoir.voteStep
#print axioms Reservoir.voteStep
example : Reservoir.votePotential_stmt := Reservoir.votePotential
#print axioms Reservoir.votePotential
example : Reservoir.voteBound_stmt := Reservoir.voteBound
#print axioms Reservoir.voteBound
example : Reservoir.roundCost_stmt := Reservoir.roundCost
#print axioms Reservoir.roundCost
example : Reservoir.rounds_stmt := Reservoir.rounds
#print axioms Reservoir.rounds
example : Reservoir.bracketBudget_stmt := Reservoir.bracketBudget
#print axioms Reservoir.bracketBudget
example : Reservoir.listStep_stmt := Reservoir.listStep
#print axioms Reservoir.listStep
example : Reservoir.listBudget_stmt := Reservoir.listBudget
#print axioms Reservoir.listBudget
example : Reservoir.deterministicBudget_stmt := Reservoir.deterministicBudget
#print axioms Reservoir.deterministicBudget
example : Reservoir.symmetricKL_stmt := Reservoir.symmetricKL
#print axioms Reservoir.symmetricKL
example : Reservoir.priorCheck_stmt := Reservoir.priorCheck
#print axioms Reservoir.priorCheck
example : Reservoir.freshDrift_stmt := Reservoir.freshDrift
#print axioms Reservoir.freshDrift
example : Reservoir.inRange_stmt := Reservoir.inRange
#print axioms Reservoir.inRange
example : Reservoir.localStep_stmt := Reservoir.localStep
#print axioms Reservoir.localStep
example : Reservoir.reset_stmt := Reservoir.reset
#print axioms Reservoir.reset
example : Reservoir.terminal_stmt := Reservoir.terminal
#print axioms Reservoir.terminal
example : Reservoir.downControl_stmt := Reservoir.downControl
#print axioms Reservoir.downControl
example : Reservoir.walkControl_stmt := Reservoir.walkControl
#print axioms Reservoir.walkControl
example : Reservoir.walkBound_stmt := Reservoir.walkBound
#print axioms Reservoir.walkBound
example : Reservoir.freshMean_stmt := Reservoir.freshMean
#print axioms Reservoir.freshMean
example : Reservoir.twoSigns_stmt := Reservoir.twoSigns
#print axioms Reservoir.twoSigns
example : Reservoir.rangeDrift_stmt := Reservoir.rangeDrift
#print axioms Reservoir.rangeDrift
example : Reservoir.twoMeans_stmt := Reservoir.twoMeans
#print axioms Reservoir.twoMeans
example : Reservoir.fixedError_stmt := Reservoir.fixedError
#print axioms Reservoir.fixedError

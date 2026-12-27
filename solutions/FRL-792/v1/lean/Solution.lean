import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.IntervalCases

/-! Finite-width SGD, ordered TD residuals and Boltzmann policy feedback. -/

open Finset
open scoped Classical
open Filter Topology

namespace Collapse
noncomputable section

def tied (w y : ℝ) := w + (y - w^2)*w/2
def curvature (w y : ℝ) := 6*w^2 - 2*y
def ggn (w : ℝ) := 4*w^2
def label (y : ℝ) := 99/100 ≤ y ∧ y ≤ 101/100

def tied_derivatives_stmt : Prop :=
  ∀ w y : ℝ, HasDerivAt (fun v => (v^2-y)^2/2) (4*(w-tied w y)) w ∧
    HasDerivAt (fun v => 4*(v-tied v y)) (curvature w y) w ∧
    (deriv (fun v : ℝ => v^2) w)^2 = ggn w

theorem tied_derivatives : tied_derivatives_stmt := by
  intro w y
  have h : HasDerivAt (fun v : ℝ => v^2) (2*w) w := by
    convert (hasDerivAt_id' w).pow 2 using 1
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · convert (((h.sub_const y).pow 2).div_const 2) using 1
    unfold tied
    ring
  · have a := (((h.sub_const y).mul (hasDerivAt_id' w)).const_mul 2)
    convert a using 1
    · ext z
      simp only [tied, Pi.mul_apply]
      ring
    · unfold curvature
      ring
  · rw [h.deriv, ggn]
    ring

def fast_return_stmt : Prop :=
  ∀ a b y : ℝ, label a → label b → label y →
    let w := tied (tied (1/2) a) b
    |curvature (1/2) y| < 3/2 ∧ ggn (1/2) < 3/2 ∧
    3/2 < curvature w y ∧ curvature w y < 13/2 ∧
    3/2 < ggn w ∧ ggn w < 13/2 ∧
    (1 - curvature w y / 4)^2 < 25/64 ∧ (1 - ggn w / 4)^2 < 25/64

theorem fast_return : fast_return_stmt := by
  intro a b y ha hb hy
  obtain ⟨h₁,h₂⟩ := ha
  obtain ⟨h₃,h₄⟩ := hb
  obtain ⟨h₅,h₆⟩ := hy
  let u := tied (1/2) a
  let w := tied u b
  have p : 68/100 < u := by unfold u tied; linarith
  have q : u < 70/100 := by unfold u tied; linarith
  have z : 0 < u := by linarith
  have quad : u^2 ≤ b := by nlinarith [mul_nonneg z.le (sub_nonneg.mpr q.le)]
  have i : 68/100 + (99/100-(70/100)^2)*(68/100)/2 < w := by
    unfold w tied
    have l : (68:ℝ)/100 + (99/100-(70/100)^2)*(68/100)/2 ≤
        68/100 + (b-u^2)*u/2 := by gcongr; norm_num; assumption
    linarith
  have j : w < 70/100 + (101/100-(68/100)^2)*(70/100)/2 := by
    unfold w tied
    have l : (b-u^2)*u ≤ (101/100-(68/100)^2)*(70/100) := by
      gcongr
    linarith
  have l : (84:ℝ)/100 < w := by linarith
  have m : w < (90:ℝ)/100 := by linarith
  have r : (84/100:ℝ)^2 < w^2 := by gcongr
  have t : w^2 < (90/100:ℝ)^2 := by gcongr
  have fast (v : ℝ) (hv : 3/2 < v) (hv' : v < 13/2) : (1-v/4)^2 < 25/64 := by
    nlinarith [mul_pos (sub_pos.mpr hv) (sub_pos.mpr hv')]
  have c : 3/2 < curvature w y := by unfold curvature; linarith
  have d : curvature w y < 13/2 := by unfold curvature; linarith
  have e : 3/2 < ggn w := by unfold ggn; linarith
  have f : ggn w < 13/2 := by unfold ggn; linarith
  exact ⟨abs_lt.mpr (by unfold curvature; constructor <;> linarith), by norm_num [ggn],
    c, d, e, f, fast _ c d, fast _ e f⟩

def sig (z : ℝ) := 1 / (1 + Real.exp (-z))
def drive (z : ℝ) := sig z * (1 - sig z)^2
def gauss (s : ℝ) := s^2*(1-s)^2
def hess (s : ℝ) := s*(3*s-1)*(1-s)^2

lemma sig_range (z : ℝ) : 0 < sig z ∧ sig z < 1 := by
  exact ⟨by unfold sig; positivity, (div_lt_one (by positivity)).mpr
    (by linarith [Real.exp_pos (-z)])⟩

lemma sig_le_sig {x y : ℝ} (h : x ≤ y) : sig x ≤ sig y := by
  unfold sig
  gcongr

lemma sig_deriv (z : ℝ) : HasDerivAt sig (sig z*(1-sig z)) z := by
  have h := (((hasDerivAt_id' z).neg.exp).const_add 1).inv
    (show 1 + Real.exp (-z) ≠ 0 by positivity)
  convert h using 1
  · ext x
    simp only [sig, one_div, Pi.inv_apply, Pi.neg_apply]
  · simp only [sig, Pi.neg_apply]
    field_simp
    ring

def sigmoid_dynamics_stmt : Prop :=
  ∀ z : ℝ, HasDerivAt (fun t => (1-sig t)^2/2) (-drive z) z ∧
    HasDerivAt (fun t => -drive t) (hess (sig z)) z ∧
    (deriv sig z)^2 = gauss (sig z)

theorem sigmoid_dynamics : sigmoid_dynamics_stmt := by
  intro z
  have h := sig_deriv z
  have f := (h.const_sub 1).pow 2
  refine ⟨?_, ?_, ?_⟩
  · convert f.div_const 2 using 1
    norm_num [drive]
    ring
  · convert (h.mul f).neg using 1
    norm_num [hess]
    ring
  · rw [h.deriv, gauss]
    ring

lemma drive_pos (z : ℝ) : 0 < drive z :=
  mul_pos (sig_range z).1 (pow_pos (sub_pos.mpr (sig_range z).2) 2)

def tail_coefficients_stmt : Prop :=
  ∀ x y : ℝ, 3/4 ≤ x → x ≤ y → y < 1 →
    0 < gauss y ∧ gauss y ≤ gauss x ∧ 0 < hess y ∧ hess y ≤ hess x

theorem tail_coefficients : tail_coefficients_stmt := by
  intro x y hx hxy hy
  have h : 0 < y := by linarith
  have j : 0 < 3*y-1 := by linarith
  have k : 0 < 1-y := by linarith
  have l : y*(1-y) ≤ x*(1-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y-1 by linarith)]
  have m : (3*y-1)*(1-y) ≤ (3*x-1)*(1-x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 3*x+3*y-4 by linarith)]
  refine ⟨by unfold gauss; positivity, ?_, by unfold hess; positivity, ?_⟩
  · rw [gauss, gauss, ← mul_pow, ← mul_pow]
    gcongr
  · have v := mul_le_mul l m (by positivity)
      (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ 1-x))
    unfold hess
    linarith

def sigmoid_tail_stmt : Prop :=
  ∀ x y : ℝ, Real.log 3 ≤ x → x ≤ y →
    gauss (sig y) ≤ gauss (sig x) ∧ hess (sig y) ≤ hess (sig x) ∧
    gauss (sig y) ≤ Real.exp (-(2*y)) ∧ hess (sig y) ≤ 2*gauss (sig y)

theorem sigmoid_tail : sigmoid_tail_stmt := by
  intro x y hx hxy
  have he := sig_le_sig hx
  have h : sig (Real.log 3) = 3/4 := by
    rw [sig, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [h] at he
  have a := tail_coefficients _ _ he (sig_le_sig hxy) (sig_range y).2
  have p := (sig_range y).1
  have q := (sig_range y).2
  have k : 0 < 1-sig y := sub_pos.mpr q
  refine ⟨a.2.1,a.2.2.2,?_,?_⟩
  · have h' : 1-sig y = sig y * Real.exp (-y) := by
      unfold sig
      field_simp
      ring
    rw [gauss, h', show -(2*y) = -y + -y by ring, Real.exp_add]
    have v : sig y^2 ≤ 1 := by nlinarith
    rw [mul_pow, ← sq (Real.exp (-y))]
    exact (mul_le_of_le_one_left (by positivity) v).trans
      (mul_le_of_le_one_left (by positivity) v)
  · unfold hess gauss
    have z := mul_le_mul_of_nonneg_right
      (show sig y*(3*sig y-1) ≤ 2*sig y^2 by nlinarith) (sq_nonneg (1-sig y))
    linarith

lemma drive_scale (z : ℝ) : Real.exp (2*z) * drive z = sig z ^ 3 := by
  have a : 1-sig z = sig z*Real.exp (-z) := by
    rw [sig]
    field_simp
    ring
  rw [drive, a, Real.exp_neg, two_mul, Real.exp_add]
  field_simp

def saturation_step_stmt : Prop :=
  ∀ z z' a : ℝ, 0 ≤ a → a * drive z ≤ z' - z →
    z ≤ z' ∧ 2*a*sig z^3 ≤ Real.exp (2*z') - Real.exp (2*z)

theorem saturation_step : saturation_step_stmt := by
  intro z z' a ha h
  refine ⟨by linarith [mul_nonneg ha (drive_pos z).le],?_⟩
  have k : 1+2*a*drive z ≤ Real.exp (2*(z'-z)) := by
    linarith [Real.add_one_le_exp (2*(z'-z))]
  have i := mul_le_mul_of_nonneg_left k (Real.exp_pos (2*z)).le
  rw [← Real.exp_add, show 2*z+2*(z'-z)=2*z' by ring] at i
  rw [← drive_scale]
  linarith

section Rows
variable {I : Type} [Fintype I]

structure Stream (I : Type) [Fintype I] where
  z : ℕ → I → ℝ
  b : ℕ → I → ℝ
  gram : I → I → ℝ
  eta : ℝ
  pos : 0 < eta
  nn : ∀ t i, 0 ≤ b t i
  acute : ∀ i j, 0 ≤ gram i j
  diag : ∀ i, 0 < gram i i
  sgd : ∀ t i, z (t+1) i - z t i =
    ∑ j, eta * gram i j * b t j * drive (z t j)

def amount (F : Stream I) (i : I) (t : ℕ) := ∑ k ∈ range t, F.b k i

def scale (F : Stream I) (i : I) :=
  2*F.eta*F.gram i i * sig (F.z 0 i)^3

lemma scale_pos (F : Stream I) (i : I) : 0 < scale F i :=
  mul_pos (mul_pos (mul_pos (by norm_num) F.pos) (F.diag i))
    (pow_pos (sig_range _).1 _)

lemma row_increment (F : Stream I) (i : I) (t : ℕ) :
    F.z t i ≤ F.z (t+1) i ∧ 2 * (F.eta*F.gram i i*F.b t i) * sig (F.z t i)^3 ≤
      Real.exp (2*F.z (t+1) i) - Real.exp (2*F.z t i) := by
  apply saturation_step
  · exact mul_nonneg (mul_pos F.pos (F.diag i)).le (F.nn t i)
  rw [F.sgd]
  exact single_le_sum (f := fun j => F.eta * F.gram i j * F.b t j * drive (F.z t j))
    (fun j _ => mul_nonneg (mul_nonneg (mul_nonneg F.pos.le (F.acute i j))
      (F.nn t j)) (drive_pos _).le) (mem_univ i)

def row_monotone_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Stream I) (i : I), Monotone fun t => F.z t i

theorem row_monotone : row_monotone_stmt := by
  intro I _ F i
  exact monotone_nat_of_le_succ fun t => (row_increment F i t).1

def exponential_clock_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Stream I) (i : I) (n : ℕ),
    Real.exp (2*F.z 0 i) + scale F i * amount F i n ≤ Real.exp (2*F.z n i)

theorem exponential_clock : exponential_clock_stmt := by
  intro I _ F i n
  induction n with
  | zero => simp [amount]
  | succ n ih =>
    have k := (row_increment F i n).2
    have e := sig_le_sig (row_monotone _ F i (Nat.zero_le n))
    have p : sig (F.z 0 i)^3 ≤ sig (F.z n i)^3 :=
      pow_le_pow_left₀ (sig_range _).1.le e _
    have q := mul_le_mul_of_nonneg_left p
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
        (mul_nonneg (mul_pos F.pos (F.diag i)).le (F.nn n i)))
    simp only [amount, sum_range_succ] at ih ⊢
    unfold scale at ih ⊢
    linarith

end Rows

section Quadratic

variable {I : Type} [Fintype I]

def form (c v : I → ℝ) := ∑ i, c i * (v i)^2

def onPath (F : Stream I) (c : I → ℝ) (funct : ℝ → ℝ) (n : ℕ) :=
  fun i => c i * funct (sig (F.z n i))

def watched (F : Stream I) (c : I → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ ∀ i, Real.log 3 ≤ F.z 0 i

lemma form_le {c d : I → ℝ} (v : I → ℝ) (h : ∀ i, c i ≤ d i) : form c v ≤ form d v :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

lemma path_decay {F : Stream I} {c : I → ℝ} (h : watched F c) (i : I)
    {m n : ℕ} (hm : m ≤ n) :
    onPath F c gauss n i ≤ onPath F c gauss m i ∧
    onPath F c hess n i ≤ onPath F c hess m i := by
  have a := row_monotone I F i
  have s := sigmoid_tail _ _ ((h.2 i).trans (a (Nat.zero_le m))) (a hm)
  exact ⟨mul_le_mul_of_nonneg_left s.1 (h.1 i), mul_le_mul_of_nonneg_left s.2.1 (h.1 i)⟩

def loewner_path_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Stream I) (c : I → ℝ), watched F c →
    ∀ (v : I → ℝ) (m n : ℕ), m ≤ n →
    form (onPath F c gauss n) v ≤ form (onPath F c gauss m) v ∧
    form (onPath F c hess n) v ≤ form (onPath F c hess m) v

theorem loewner_path : loewner_path_stmt := by
  intro I _ F c hc v m n h
  exact ⟨form_le v fun i => (path_decay hc i h).1,
    form_le v fun i => (path_decay hc i h).2⟩

def row_bound_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Stream I) (i : I) (n : ℕ),
    Real.log 3 ≤ F.z 0 i →
    let d := Real.exp (2*F.z 0 i) + scale F i * amount F i n
    0 < d ∧ gauss (sig (F.z n i)) ≤ 1/d ∧ hess (sig (F.z n i)) ≤ 2/d

theorem row_bound : row_bound_stmt := by
  intro I _ F i n h
  let d := Real.exp (2*F.z 0 i) + scale F i * amount F i n
  have ha : 0 ≤ amount F i n := sum_nonneg fun k _ => F.nn k i
  have hd : 0 < d := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (mul_nonneg (scale_pos F i).le ha)
  have v := sigmoid_tail _ _ h (row_monotone I F i (Nat.zero_le n))
  have b := v.2.2.1
  rw [Real.exp_neg, ← one_div] at b
  have r : gauss (sig (F.z n i)) ≤ 1/d :=
    b.trans (one_div_le_one_div_of_le hd (exponential_clock _ F i n))
  exact ⟨hd, r, v.2.2.2.trans (by rw [div_eq_mul_one_div 2]; gcongr)⟩

def sufficient_visits_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Stream I) (c : I → ℝ), watched F c →
    ∀ (v : I → ℝ) (n : ℕ) (ε : ℝ), 0 < ε →
    (∀ i, 2*c i ≤ ε * scale F i * amount F i n) →
    form (onPath F c gauss n) v ≤ ε * ∑ i, (v i)^2 ∧
    form (onPath F c hess n) v ≤ ε * ∑ i, (v i)^2

theorem sufficient_visits : sufficient_visits_stmt := by
  intro I _ F c hc v n ε he hv
  have g (i : I) : onPath F c gauss n i ≤ ε ∧ onPath F c hess n i ≤ ε := by
    obtain ⟨hp,ha,hb⟩ := row_bound I F i n (hc.2 i)
    have h := hc.1 i
    have a := mul_le_mul_of_nonneg_left ha h
    have b := mul_le_mul_of_nonneg_left hb h
    refine ⟨a.trans ?_, b.trans ?_⟩ <;>
      rw [← mul_div_assoc, div_le_iff₀ hp] <;>
      linarith [hv i, mul_pos he (Real.exp_pos (2*F.z 0 i))]
  have e : form (fun _ : I => ε) v = ε * ∑ i, (v i)^2 := by
    rw [form, mul_sum]
  rw [← e]
  exact ⟨form_le v fun i => (g i).1, form_le v fun i => (g i).2⟩

def directional_collapse_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (F : Stream I) (c : I → ℝ), watched F c →
    (∀ i, Tendsto (amount F i) atTop atTop) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ v : I → ℝ,
    form (onPath F c gauss n) v ≤ ε * ∑ i, (v i)^2 ∧
    form (onPath F c hess n) v ≤ ε * ∑ i, (v i)^2

theorem directional_collapse : directional_collapse_stmt := by
  intro I _ F c hc hv ε he
  have h : ∀ᶠ n in atTop, ∀ i, 2*c i ≤ ε * scale F i * amount F i n := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(hv i).eventually (eventually_ge_atTop (2*c i/(ε*scale F i)))] with n hn
    rw [mul_comm (ε*scale F i)]
    exact (div_le_iff₀ (mul_pos he (scale_pos F i))).mp hn
  filter_upwards [h] with n hn v
  exact sufficient_visits _ F c hc v n ε he hn

end Quadratic

def reversal (a z : ℝ) := z - a * sig z^2 * (1-sig z)
def reverse_gain (a z : ℝ) := Real.exp z - Real.exp (reversal a z)
def floor_gain (a r : ℝ) := a * sig r^3 / (1+a*(1-sig r))

def reversal_derivative_stmt : Prop :=
  ∀ z : ℝ, HasDerivAt (fun t => sig t ^ 2 / 2) (sig z^2 * (1-sig z)) z

theorem reversal_derivative : reversal_derivative_stmt := by
  intro z
  convert ((sig_deriv z).pow 2).div_const 2 using 1
  norm_num
  ring

lemma sig_scale (z : ℝ) : Real.exp z * (1 - sig z) = sig z := by
  unfold sig
  rw [Real.exp_neg]
  field_simp
  ring

lemma sig_cubic (z : ℝ) : sig z^3 ≤ 1 := by
  simpa using pow_le_pow_left₀ (sig_range z).1.le (sig_range z).2.le 3

def reversal_gain_stmt : Prop :=
  ∀ a r z : ℝ, 0 < a → r ≤ z →
    0 < floor_gain a r ∧ floor_gain a r ≤ reverse_gain a z ∧ reverse_gain a z ≤ a

theorem reversal_gain : reversal_gain_stmt := by
  intro a r z ha hz
  let u := a * sig z^2 * (1-sig z)
  have p := (sig_range z).1
  have q := (sig_range z).2
  have v := (sig_range r).1
  have k := sub_pos.mpr (sig_range r).2
  have d : 0 < u := mul_pos (mul_pos ha (sq_pos_of_pos p)) (sub_pos.mpr q)
  have l : 0 < 1+u := by positivity
  have t : Real.exp z * u = a * sig z^3 := by
    unfold u
    linear_combination a*sig z^2 * sig_scale z
  have b : reverse_gain a z = Real.exp z * (1 - Real.exp (-u)) := by
    change Real.exp z - Real.exp (z-u) = _
    rw [sub_eq_add_neg z, Real.exp_add]
    ring
  rw [b]
  refine ⟨by unfold floor_gain; positivity, ?_, ?_⟩
  · have h : Real.exp (-u) ≤ 1/(1+u) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le l (by linarith [Real.add_one_le_exp u])
    have m : u ≤ a*(1-sig r) := by
      have e : sig z^2 ≤ 1 := by nlinarith
      have f := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right ha.le e) (sub_pos.mpr q).le
      exact f.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (sig_le_sig hz) 1) ha.le)
    calc
      floor_gain a r ≤ a*sig z^3/(1+u) := by
        unfold floor_gain
        gcongr
        exact sig_le_sig hz
      _ = Real.exp z * (1 - 1/(1+u)) := by
        rw [← t]
        field_simp
        ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ Real.exp z * u :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)]) (Real.exp_pos _).le
      _ = a * sig z^3 := t
      _ ≤ a := mul_le_of_le_one_right ha.le (sig_cubic z)

def reversal_window_stmt : Prop :=
  ∀ (z : ℕ → ℝ) (a r : ℝ) (n : ℕ), 0 < a →
    (∀ k < n, z (k+1) = reversal a (z k)) →
    (∀ k < n, r ≤ z k) →
    n * floor_gain a r ≤ Real.exp (z 0) - Real.exp (z n) ∧
    Real.exp (z 0) - Real.exp (z n) ≤ n * a

theorem reversal_window : reversal_window_stmt := by
  intro z a r n ha h hz
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨p,q⟩ := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
      (fun k hk => hz k (Nat.lt_succ_of_lt hk))
    obtain ⟨_,b,c⟩ := reversal_gain a r (z n) ha (hz n (Nat.lt_succ_self _))
    unfold reverse_gain at b c
    rw [h n (Nat.lt_succ_self _), Nat.cast_succ]
    constructor <;> linarith

def reversal_passage_stmt : Prop :=
  ∀ (z : ℕ → ℝ) (a r : ℝ), 0 < a →
    (∀ k, z (k+1) = reversal a (z k)) →
    ∃ n : ℕ, z n < r ∧ (∀ k < n, r ≤ z k) ∧
      Real.exp (z 0) - Real.exp r < n*a ∧ n*floor_gain a r < Real.exp (z 0)

theorem reversal_passage : reversal_passage_stmt := by
  intro z a r ha h
  have ex : ∃ n, z n < r := by
    by_contra! he
    have b := (reversal_gain a r r ha le_rfl).1
    obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (z 0) / floor_gain a r)
    have c := (reversal_window z a r n ha (fun k _ => h k) (fun k _ => he k)).1
    linarith [(div_lt_iff₀ b).mp hn, Real.exp_pos (z n)]
  let n := Nat.find ex
  have u : z n < r := Nat.find_spec ex
  have p : ∀ k < n, r ≤ z k := fun k hk => le_of_not_gt (Nat.find_min ex hk)
  obtain ⟨e,f⟩ := reversal_window z a r n ha (fun k _ => h k) p
  exact ⟨n, u, p, by linarith [Real.exp_lt_exp.mpr u], by linarith [Real.exp_pos (z n)]⟩

def firstBelow (z : ℕ → ℝ) (r : ℝ) (n : ℕ) : Prop :=
  z n < r ∧ ∀ k < n, r ≤ z k

lemma pass_bounds (z : ℕ → ℝ) (a r : ℝ) (n : ℕ) (ha : 0 < a)
    (h : ∀ k, z (k+1) = reversal a (z k)) (p : firstBelow z r n) :
    Real.exp (z 0) - Real.exp r < n*a ∧ n*floor_gain a r < Real.exp (z 0) := by
  obtain ⟨e,f⟩ := reversal_window z a r n ha (fun k _ => h k) p.2
  exact ⟨by linarith [Real.exp_lt_exp.mpr p.1], by linarith [Real.exp_pos (z n)]⟩

def passage_split_stmt : Prop :=
  ∀ (z : ℕ → ℝ) (a r s : ℝ) (n : ℕ), 0 < a → r ≤ s →
    (∀ k, z (k+1) = reversal a (z k)) → firstBelow z r n →
    n * a ≤ a / floor_gain a s * Real.exp (z 0) + a * Real.exp s / floor_gain a r

theorem passage_split : passage_split_stmt := by
  intro z a r s n ha hrs h p
  obtain ⟨m,hm,hpre,_,hm'⟩ := reversal_passage z a s ha h
  have mn : m ≤ n := by
    by_contra! hn
    exact (not_le.mpr (p.1.trans_le hrs)) (hpre n hn)
  let y := fun t => z (m+t)
  have q : firstBelow y r (n-m) := by
    constructor
    · simpa [y, Nat.add_sub_of_le mn] using p.1
    · exact fun k hk => p.2 (m+k) (by omega)
  have h' : ∀ k, y (k+1) = reversal a (y k) := fun k => h (m+k)
  have u := (pass_bounds y a r _ ha h' q).2
  change ↑(n-m) * floor_gain a r < Real.exp (z m) at u
  rw [Nat.cast_sub mn] at u
  have i := mul_le_mul_of_nonneg_right
    ((lt_div_iff₀ (reversal_gain a s s ha le_rfl).1).mpr hm').le ha.le
  have j := mul_le_mul_of_nonneg_right
    ((lt_div_iff₀ (reversal_gain a r r ha le_rfl).1).mpr
      (u.trans (Real.exp_lt_exp.mpr hm))).le ha.le
  calc
    _ ≤ Real.exp (z 0)/floor_gain a s*a + Real.exp s/floor_gain a r*a := by linarith
    _ = _ := by ring

lemma sig_limit : Tendsto sig atTop (𝓝 1) := by
  have h : Tendsto (fun z : ℝ => Real.exp (-z)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have l := (tendsto_const_nhds (x := (1:ℝ))).div (h.const_add 1)
    (by norm_num : (1:ℝ)+0 ≠ 0)
  simpa [sig] using l

def floor_limit_stmt : Prop :=
  ∀ a : ℝ, Tendsto (floor_gain a) atTop (𝓝 a)

theorem floor_limit : floor_limit_stmt := by
  intro a
  have v := ((sig_limit.pow 3).const_mul a).div
    (((sig_limit.const_sub 1).const_mul a).const_add 1) (by norm_num)
  simpa [floor_gain] using v

def reversal_asymptotic_stmt : Prop :=
  ∀ (z : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (a r : ℝ), 0 < a →
    (∀ i k, z i (k+1) = reversal a (z i k)) →
    (∀ i, firstBelow (z i) r (n i)) →
    Tendsto (fun i => z i 0) atTop atTop →
    Tendsto (fun i => (n i : ℝ)*a / Real.exp (z i 0)) atTop (𝓝 1)

theorem reversal_asymptotic : reversal_asymptotic_stmt := by
  intro z n a r ha h p ht
  have hv : Tendsto (fun i => Real.exp (z i 0)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ht
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have q := ((tendsto_const_nhds (x := Real.exp r)).div_atTop hv).const_sub (1:ℝ)
    filter_upwards [q.eventually (lt_mem_nhds (show x < 1 - 0 by linarith))] with i hi
    apply lt_trans hi
    dsimp
    rw [← div_self (Real.exp_pos (z i 0)).ne', ← sub_div]
    exact div_lt_div_of_pos_right (pass_bounds _ _ _ _ ha (h i) (p i)).1 (Real.exp_pos _)
  · intro x hx
    have q := (tendsto_const_nhds (x := a)).div (floor_limit a) ha.ne'
    rw [div_self ha.ne'] at q
    obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop r).and
      (q.eventually (gt_mem_nhds hx))).exists
    have v := ((tendsto_const_nhds (x := a * Real.exp s / floor_gain a r)).div_atTop hv).const_add
      (a / floor_gain a s)
    filter_upwards [v.eventually (gt_mem_nhds (show a/floor_gain a s + 0 < x by
      simpa using hs'))] with i hi
    refine lt_of_le_of_lt ?_ hi
    dsimp
    rw [div_le_iff₀ (Real.exp_pos (z i 0)), add_mul, div_mul_cancel₀ _ (Real.exp_pos _).ne']
    exact passage_split _ a r s _ ha hs (h i) (p i)

def tail_constants_stmt : Prop :=
  Tendsto (fun z => Real.exp (2*z) * gauss (sig z)) atTop (𝓝 1) ∧
  Tendsto (fun z => Real.exp (2*z) * hess (sig z)) atTop (𝓝 2)

theorem tail_constants : tail_constants_stmt := by
  have h (z : ℝ) : Real.exp (2*z) * gauss (sig z) = sig z^4 := by
    calc
      _ = Real.exp (2*z) * drive z * sig z := by unfold gauss drive; ring
      _ = _ := by rw [drive_scale]; ring
  have g (z : ℝ) : Real.exp (2*z) * hess (sig z) = sig z^3 * (3*sig z-1) := by
    calc
      _ = Real.exp (2*z) * drive z * (3*sig z-1) := by unfold hess drive; ring
      _ = _ := by rw [drive_scale]
  unfold tail_constants_stmt
  simp_rw [h, g]
  exact ⟨by simpa using sig_limit.pow 4,
    by simpa [show (3:ℝ)-1=2 by norm_num] using ((sig_limit.pow 3).mul ((sig_limit.const_mul 3).sub_const 1))⟩

def isolated_upper_stmt : Prop :=
  ∀ z a : ℝ, 0 ≤ a →
    Real.exp (2*(z+a*drive z)) - Real.exp (2*z) ≤ 2*a*Real.exp (2*a*drive z)

theorem isolated_upper : isolated_upper_stmt := by
  intro z a ha
  have i := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*a*drive z)))
    (Real.exp_pos (2*(z+a*drive z))).le
  rw [← Real.exp_add, show 2*(z+a*drive z) + -(2*a*drive z) = 2*z by ring,
    show 2*(z+a*drive z) = 2*z + 2*a*drive z by ring, Real.exp_add] at i
  have t := mul_le_mul_of_nonneg_right (sig_cubic z)
    (show 0 ≤ 2*a*Real.exp (2*a*drive z) by positivity)
  rw [← drive_scale] at t
  rw [show 2*(z+a*drive z) = 2*z + 2*a*drive z by ring, Real.exp_add]
  linarith

lemma clock_lower (x b lo : ℕ → ℝ) (c : ℝ)
    (step : ∀ n, lo n * (b (n+1)-b n) ≤ x (n+1)-x n)
    (hb : ∀ n, b n ≤ b (n+1)) (ht : Tendsto b atTop atTop)
    (hl : Tendsto lo atTop (𝓝 c)) :
    ∀ a < c, ∀ᶠ n in atTop, a < x n / b n := by
  intro a ha
  obtain ⟨u,hau,huc⟩ := exists_between ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds huc))
  have tail (n : ℕ) (hn : N ≤ n) : x N + u*(b n-b N) ≤ x n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      linarith [step k, mul_le_mul_of_nonneg_right (hN _ hk).le (sub_nonneg.mpr (hb k))]
  have g := (tendsto_const_nhds (x := x N-u*b N)).div_atTop ht
  filter_upwards [eventually_ge_atTop N, ht.eventually (eventually_gt_atTop 0),
    g.eventually (lt_mem_nhds (show a - u < 0 by linarith))] with n hn hp h
  exact (lt_div_iff₀ hp).mpr (by linarith [tail n hn, (lt_div_iff₀ hp).mp h])

def clock_squeeze_stmt : Prop :=
  ∀ (x b lo hi : ℕ → ℝ) (c : ℝ),
    (∀ n, lo n * (b (n+1)-b n) ≤ x (n+1)-x n ∧
      x (n+1)-x n ≤ hi n * (b (n+1)-b n)) →
    (∀ n, b n ≤ b (n+1)) → Tendsto b atTop atTop →
    Tendsto lo atTop (𝓝 c) → Tendsto hi atTop (𝓝 c) →
    Tendsto (fun n => x n / b n) atTop (𝓝 c)

theorem clock_squeeze : clock_squeeze_stmt := by
  intro x b lo hi c step hb ht hl hh
  apply tendsto_order.mpr
  refine ⟨clock_lower x b lo c (fun n => (step n).1) hb ht hl, ?_⟩
  intro a ha
  have h := clock_lower (fun n => -x n) b (fun n => -hi n) (-c)
    (fun n => by dsimp; linarith [(step n).2]) hb ht hh.neg (-a) (neg_lt_neg ha)
  simpa only [neg_div, neg_lt_neg_iff] using h

structure ScalarPath where
  z : ℕ → ℝ
  b : ℕ → ℝ
  B : ℕ → ℝ
  a : ℝ
  cap : ℝ
  apos : 0 < a
  pos : ∀ n, 0 ≤ b n
  bounded : ∀ n, b n ≤ cap
  next : ∀ n, B (n+1) = B n + b n
  diverge : Tendsto B atTop atTop
  step : ∀ n, z (n+1) = z n + a * b n * drive (z n)

lemma isolated_lower (P : ScalarPath) (n : ℕ) : P.z n ≤ P.z (n+1) ∧
    2*P.a*P.b n*sig (P.z n)^3 ≤ Real.exp (2*P.z (n+1)) - Real.exp (2*P.z n) := by
  rw [mul_assoc 2 P.a]
  exact saturation_step _ _ _ (mul_nonneg P.apos.le (P.pos n)) (by rw [P.step]; linarith)

def isolated_limit_stmt : Prop :=
  ∀ P : ScalarPath, Tendsto P.z atTop atTop

theorem isolated_limit : isolated_limit_stmt := by
  intro P
  have h := monotone_nat_of_le_succ fun n => (isolated_lower P n).1
  let u := 2*P.a*sig (P.z 0)^3
  have up : 0 < u := mul_pos (mul_pos (by norm_num) P.apos) (pow_pos (sig_range _).1 3)
  have b (n : ℕ) : u * (P.B n-P.B 0) ≤ Real.exp (2*P.z n) := by
    induction n with
    | zero => simpa using (Real.exp_pos (2*P.z 0)).le
    | succ n ih =>
      have r := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sig_range (P.z 0)).1.le (sig_le_sig (h (Nat.zero_le n))) 3)
        (mul_nonneg (mul_pos (by norm_num : (0:ℝ)<2) P.apos).le (P.pos n))
      rw [P.next]
      unfold u at *
      linarith [(isolated_lower P n).2]
  apply tendsto_atTop.2
  intro r
  filter_upwards [P.diverge.eventually (eventually_ge_atTop (P.B 0+Real.exp (2*r)/u))]
    with n hn
  have v := (div_le_iff₀ up).mp (show Real.exp (2*r)/u ≤ P.B n-P.B 0 by linarith)
  have e : Real.exp (2*r) ≤ Real.exp (2*P.z n) := by linarith [b n]
  linarith [Real.exp_le_exp.mp e]

def isolated_clock_stmt : Prop :=
  ∀ P : ScalarPath, Tendsto (fun n => Real.exp (2*P.z n) / P.B n) atTop (𝓝 (2*P.a))

theorem isolated_clock : isolated_clock_stmt := by
  intro P
  have h := isolated_limit P
  have s : Tendsto (fun n => sig (P.z n)) atTop (𝓝 1) := sig_limit.comp h
  have d : Tendsto (fun n => drive (P.z n)) atTop (𝓝 0) := by
    simpa [drive] using s.mul ((s.const_sub 1).pow 2)
  apply clock_squeeze (fun n => Real.exp (2*P.z n)) P.B
    (fun n => 2*P.a*sig (P.z n)^3)
    (fun n => 2*P.a*Real.exp (2*P.a*P.cap*drive (P.z n)))
  · intro n
    rw [P.next, add_sub_cancel_left]
    constructor
    · linarith [(isolated_lower P n).2]
    · rw [P.step]
      apply (isolated_upper _ _ (mul_nonneg P.apos.le (P.pos n))).trans
      rw [← mul_assoc 2 P.a, mul_right_comm (2*P.a) (P.b n)]
      have a := P.apos
      have b := P.pos n
      have l := drive_pos (P.z n)
      gcongr
      exact P.bounded n
  · intro n
    rw [P.next]
    exact le_add_of_nonneg_right (P.pos n)
  · exact P.diverge
  · simpa using (s.pow 3).const_mul (2*P.a)
  · simpa using ((d.const_mul (2*P.a*P.cap)).rexp).const_mul (2*P.a)

def isolated_curvature_stmt : Prop :=
  ∀ P : ScalarPath, Tendsto (fun n => P.B n * gauss (sig (P.z n))) atTop (𝓝 (1/(2*P.a))) ∧
    Tendsto (fun n => P.B n * hess (sig (P.z n))) atTop (𝓝 (1/P.a))

theorem isolated_curvature : isolated_curvature_stmt := by
  intro P
  have z := isolated_limit P
  have a := P.apos
  have u := (tail_constants.1.comp z).div (isolated_clock P) (by positivity)
  have v := (tail_constants.2.comp z).div (isolated_clock P) (by positivity)
  simp only [Function.comp_def] at u v
  rw [show 2/(2*P.a) = 1/P.a by field_simp] at v
  constructor
  · apply u.congr'
    filter_upwards [P.diverge.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Pi.div_apply]
    field_simp
  · apply v.congr'
    filter_upwards [P.diverge.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Pi.div_apply]
    field_simp

section Temporal
variable {Q P : Type} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

def tdFactor (A : Q →ₗ[ℝ] Q) (J : P →ₗ[ℝ] Q) (U : Q →ₗ[ℝ] P) :=
  LinearMap.id - (A.comp (J.comp U))

def tdShift (A : Q →ₗ[ℝ] Q) (J : P →ₗ[ℝ] Q) (e : P) (T T' : Q → Q) (q' : Q) :=
  A (J e) + (T q' - T' q')

def residual_step_stmt : Prop :=
  ∀ (Q P : Type) [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]
    (A : Q →ₗ[ℝ] Q) (J : P →ₗ[ℝ] Q) (U : Q →ₗ[ℝ] P)
    (T T' : Q → Q) (q q' : Q) (e dp : P),
    dp = e - U (q - T q) → q' - q = J dp →
    (q'-T q') - (q-T q) = A (q'-q) →
    q' - T' q' = tdFactor A J U (q - T q) + tdShift A J e T T' q'

theorem residual_step : residual_step_stmt := by
  intro Q P _ _ _ _ A J U T T' q q' e dp hp hj ha
  rw [hj, hp, map_sub J, map_sub A] at ha
  simp only [tdFactor, tdShift, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  calc
    _ = (q'-T q'-(q-T q)) + (q-T q) + (T q' - T' q') := by abel
    _ = _ := by rw [ha]; abel

def factors (R : ℕ → Q →ₗ[ℝ] Q) (i : ℕ) : ℕ → Q →ₗ[ℝ] Q
  | 0 => LinearMap.id
  | n+1 => if i ≤ n then (R n).comp (factors R i n) else LinearMap.id

lemma factors_empty (R : ℕ → Q →ₗ[ℝ] Q) (n : ℕ) : factors R n n = LinearMap.id := by
  cases n with
  | zero => rfl
  | succ n => simp [factors]

def impulse (R : ℕ → Q →ₗ[ℝ] Q) (b : ℕ → Q) (n : ℕ) :=
  ∑ i ∈ range n, factors R (i+1) n (b i)

lemma impulse_step (R : ℕ → Q →ₗ[ℝ] Q) (b : ℕ → Q) (n : ℕ) :
    impulse R b (n+1) = R n (impulse R b n) + b n := by
  rw [impulse, sum_range_succ, factors_empty, LinearMap.id_apply, impulse, map_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [factors, if_pos (Nat.succ_le_of_lt (mem_range.mp hi)), LinearMap.comp_apply]

def ordered_product_stmt : Prop :=
  ∀ (Q : Type) [AddCommGroup Q] [Module ℝ Q]
    (R : ℕ → Q →ₗ[ℝ] Q) (b x : ℕ → Q),
    (∀ k, x (k+1) = R k (x k) + b k) →
    ∀ n, x n = factors R 0 n (x 0) + ∑ i ∈ range n, factors R (i+1) n (b i)

theorem ordered_product : ordered_product_stmt := by
  intro Q _ _ R b x h n
  change x n = factors R 0 n (x 0) + impulse R b n
  induction n with
  | zero => simp [factors, impulse]
  | succ n ih =>
    rw [h n, ih, map_add, impulse_step, factors, if_pos (Nat.zero_le _),
      LinearMap.comp_apply, add_assoc]

def nonlinear_td_window_stmt : Prop :=
  ∀ (Q P : Type) [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]
    (A : ℕ → Q →ₗ[ℝ] Q) (J : ℕ → P →ₗ[ℝ] Q) (U : ℕ → Q →ₗ[ℝ] P)
    (T : ℕ → Q → Q) (q : ℕ → Q) (e dp : ℕ → P),
    (∀ k, dp k = e k - U k (q k - T k (q k))) →
    (∀ k, q (k+1) - q k = J k (dp k)) →
    (∀ k, (q (k+1) - T k (q (k+1))) - (q k - T k (q k)) = A k (q (k+1) - q k)) →
    let R := fun k => tdFactor (A k) (J k) (U k)
    let b := fun k => tdShift (A k) (J k) (e k) (T k) (T (k+1)) (q (k+1))
    ∀ n, q n - T n (q n) = factors R 0 n (q 0 - T 0 (q 0)) + impulse R b n

theorem nonlinear_td_window : nonlinear_td_window_stmt := by
  intro Q P _ _ _ _ A J U T q e dp hp hj ha R b n
  exact ordered_product Q R b (fun k => q k - T k (q k))
    (fun k => residual_step Q P (A k) (J k) (U k) (T k) (T (k+1)) (q k) (q (k+1))
      (e k) (dp k) (hp k) (hj k) (ha k)) n

end Temporal

section Singular
variable {I : Type} [Fintype I]

def massOn (U : Finset I) (x : I → ℝ) := ∑ i ∈ U, (x i)^2

def slow (s : I → ℝ) (γ : ℝ) := univ.filter (fun i => γ < s i)
def out (s x b : I → ℝ) := fun i => s i * x i + b i

omit [Fintype I] in
lemma mass_nn (U : Finset I) (x : I → ℝ) : 0 ≤ massOn U x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma mass_sub (U : Finset I) (x : I → ℝ) : massOn U x ≤ massOn univ x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => sq_nonneg _)

def shifted_criterion_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (s x b : I → ℝ) (c υ : ℝ), (∀ i, 0 < s i) →
    ((c^2 + massOn univ (out s x b))/2 ≤ υ ↔
    c^2 + ∑ i, (s i)^2 * (x i + b i / s i)^2 ≤ 2*υ)

theorem shifted_criterion : shifted_criterion_stmt := by
  intro I _ s x b c υ hs
  have u : massOn univ (out s x b) = ∑ i, (s i)^2 * (x i + b i / s i)^2 := by
    apply sum_congr rfl
    intro i _
    rw [← mul_pow, mul_add, mul_div_cancel₀ _ (hs i).ne']
    rfl
  rw [u]
  constructor <;> intro h <;> linarith

def singular_slow_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (s x : I → ℝ) (γ : ℝ), 0 ≤ γ →
    γ^2 * massOn (slow s γ) x ≤ massOn univ (fun i => s i * x i)

theorem singular_slow : singular_slow_stmt := by
  intro I _ s x γ hg
  apply le_trans _ (mass_sub (slow s γ) _)
  rw [massOn, mul_sum]
  apply sum_le_sum
  intro i hi
  have h := (mem_filter.mp hi).2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg h.le 2) (sq_nonneg _)

def singular_fast_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (s x : I → ℝ) (γ : ℝ), (∀ i, 0 ≤ s i) →
    massOn (slow s γ)ᶜ (fun i => s i*x i) ≤ γ^2 * massOn (slow s γ)ᶜ x

theorem singular_fast : singular_fast_stmt := by
  intro I _ s x γ hs
  rw [massOn, massOn, mul_sum]
  apply sum_le_sum
  intro i hi
  have h : s i ≤ γ := by simpa [slow] using hi
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs i) h 2) (sq_nonneg _)

lemma weighted_triangle (r d x y : ℝ) :
    r*d*(x-y)^2 ≤ (r+d)*(d*x^2+r*y^2) := by
  linarith only [sq_nonneg (d*x+r*y)]

lemma expanded_budget (s x b : I → ℝ) (r d : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hy : massOn univ (out s x b) ≤ r^2)
    (hb : massOn univ b ≤ d^2) :
    massOn univ (fun i => s i*x i) ≤ (r+d)^2 := by
  apply le_of_mul_le_mul_left _ (mul_pos hr hd)
  calc
    _ ≤ (r+d)*(d * massOn univ (out s x b) + r * massOn univ b) := by
      simp only [massOn, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have z := weighted_triangle r d (out s x b i) (b i)
      simpa only [out, add_sub_cancel_right] using z
    _ ≤ (r+d)*(d * r^2 + r * d^2) := by gcongr
    _ = _ := by ring

lemma zero_budget (v : I → ℝ) (hv : massOn univ v ≤ 0^2) (i : I) : v i = 0 := by
  have z : v i ^ 2 ≤ massOn univ v := single_le_sum (f := fun j => (v j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

def drift_budget_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (s x b : I → ℝ) (r d : ℝ), 0 ≤ r → 0 ≤ d →
    massOn univ (out s x b) ≤ r^2 → massOn univ b ≤ d^2 →
    massOn univ (fun i => s i*x i) ≤ (r+d)^2

theorem drift_budget : drift_budget_stmt := by
  intro I _ s x b r d hr hd hy hb
  rcases hr.eq_or_lt with h|h
  · subst r
    have a : (fun i => s i*x i) = fun i => -b i := by
      ext i
      exact eq_neg_of_add_eq_zero_left (zero_budget _ hy i)
    rw [a]
    simpa [massOn] using hb
  rcases hd.eq_or_lt with g|g
  · subst d
    have a : b = fun _ => 0 := funext (zero_budget _ hb)
    subst b
    simpa [massOn, out] using hy
  exact expanded_budget _ _ _ _ _ h g hy hb

def projection_threshold_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (s x b : I → ℝ) (r d γ c : ℝ), 0 ≤ r → 0 ≤ d → 0 < γ →
    c^2 + massOn univ (out s x b) ≤ r^2 → massOn univ b ≤ d^2 →
    γ^2 * massOn (slow s γ) x ≤ (r+d)^2 ∧
    massOn univ x - (r+d)^2/γ^2 ≤ massOn (slow s γ)ᶜ x

theorem projection_threshold : projection_threshold_stmt := by
  intro I _ s x b r d γ c hr hd hg hy hb
  have a := (singular_slow I s x γ hg.le).trans (drift_budget I s x b r d hr hd
    (by linarith [sq_nonneg c]) hb)
  have v : massOn (slow s γ) x + massOn (slow s γ)ᶜ x = massOn univ x :=
    sum_add_sum_compl _ _
  have u := (le_div_iff₀ (sq_pos_of_pos hg)).mpr (by rw [mul_comm]; exact a :
    massOn (slow s γ) x * γ^2 ≤ (r+d)^2)
  exact ⟨a,by linarith⟩

end Singular

section Prediction
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Forecast (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  actual : ℕ → V
  predicted : ℕ → V
  R : ℕ → V →ₗ[ℝ] V
  S : ℕ → V →ₗ[ℝ] V
  offset : ℕ → V
  nominal : ℕ → V
  gain : ℕ → ℝ
  gap : ℕ → ℝ
  change : ℕ → ℝ
  start : actual 0 = predicted 0
  update : ∀ i, actual (i+1) = R i (actual i) + offset i
  forecast : ∀ i, predicted (i+1) = S i (predicted i) + nominal i
  pos : ∀ i, 0 ≤ gain i + gap i
  control : ∀ i x, ‖S i x‖ ≤ gain i*‖x‖
  radius : ∀ i x, ‖R i x - S i x‖ ≤ gap i*‖x‖
  bias : ∀ i, ‖offset i - nominal i‖ ≤ change i

def envelope (F : Forecast V) : ℕ → ℝ
  | 0 => 0
  | n+1 => (F.gain n+F.gap n)*envelope F n + F.gap n*‖F.predicted n‖ + F.change n

def tube_bound_stmt : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (F : Forecast V) (n : ℕ),
    ‖F.actual n - F.predicted n‖ ≤ envelope F n

theorem tube_bound : tube_bound_stmt := by
  intro V _ _ F n
  induction n with
  | zero => simp [envelope,F.start]
  | succ n ih =>
    let u := F.actual n - F.predicted n
    let v := F.predicted n
    have r : ‖F.R n u‖ ≤ (F.gain n+F.gap n)*envelope F n := by
      have w : ‖F.R n u‖ ≤ (F.gain n+F.gap n)*‖u‖ := by
        linarith only [norm_sub_norm_le (F.R n u) (F.S n u), F.radius n u, F.control n u]
      exact w.trans (mul_le_mul_of_nonneg_left ih (F.pos n))
    have eq : F.actual (n+1) - F.predicted (n+1) =
        (F.R n u + (F.R n v-F.S n v)) + (F.offset n-F.nominal n) := by
      rw [F.update, F.forecast]
      unfold u v
      rw [map_sub]
      abel
    rw [eq, envelope]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add r (F.radius n v))) (F.bias n))

def two_sided_test_stmt : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Forecast V) (A : V →ₗ[ℝ] W) (a r : ℝ) (n : ℕ),
    0 ≤ a → (∀ x, ‖A x‖ ≤ a*‖x‖) →
    (‖A (F.actual n)‖ ≤ r → ‖A (F.predicted n)‖ ≤ r+a*envelope F n) ∧
    (‖A (F.predicted n)‖ ≤ r-a*envelope F n → ‖A (F.actual n)‖ ≤ r)

theorem two_sided_test : two_sided_test_stmt := by
  intro V W _ _ _ _ F A a r n ha h
  have v := abs_norm_sub_norm_le (A (F.actual n)) (A (F.predicted n))
  rw [← map_sub] at v
  have b := abs_le.mp (v.trans ((h _).trans
    (mul_le_mul_of_nonneg_left (tube_bound V F n) ha)))
  constructor <;> intro k <;> linarith

end Prediction

def nonnormal_witness_stmt : Prop :=
  ∀ x y : ℝ,
    (4/5*x)^2 + (4/5*x)^2 ≤ 32/25*(x^2+y^2) ∧
    (4/5:ℝ)^2+(4/5:ℝ)^2 > 1 ∧
    (∀ ev : ℝ, x^2+y^2 > 0 → 4/5*x = ev*x → 4/5*x = ev*y →
      ev = 0 ∨ ev = 4/5)

theorem nonnormal_witness : nonnormal_witness_stmt := by
  intro x y
  refine ⟨by nlinarith [sq_nonneg y], by norm_num, ?_⟩
  intro t h a b
  by_cases hx : x = 0
  · subst x
    have k : y ≠ 0 := by intro z; rw [z] at h; norm_num at h
    exact Or.inl ((mul_eq_zero.mp (by linarith : t*y = 0)).resolve_right k)
  exact Or.inr (mul_right_cancel₀ hx a.symm)

section Repair
variable {I J : Type} [Fintype I] [Fintype J]

abbrev Need {N : Type} (d : N → ℝ) := {i // 0 < d i}

def meets (d : I → ℝ) (Z : (I → ℝ) →ₗ[ℝ] (J → ℝ)) : Prop :=
  ∀ v, form d v ≤ massOn univ (Z v)

def direction {N : Type} (i : N) : N → ℝ := fun j => if j = i then 1 else 0

def cost (Z : (I → ℝ) →ₗ[ℝ] (J → ℝ)) :=
  ∑ i : I, massOn univ (Z (direction i))

def fixGram {N : Type} (d : N → ℝ) : (N → ℝ) →ₗ[ℝ] (Need d → ℝ) where
  toFun v i := Real.sqrt (d i) * v i
  map_add' := by intro v w; ext i; simp [mul_add]
  map_smul' := by intro a v; ext i; simp [mul_left_comm]

def pad {N : Type} (d : N → ℝ) : (Need d → ℝ) →ₗ[ℝ] (N → ℝ) where
  toFun v i := if h : 0 < d i then v ⟨i,h⟩ else 0
  map_add' := by
    intro v w
    ext i
    by_cases hi : 0 < d i <;> simp [hi]
  map_smul' := by
    intro a v
    ext i
    by_cases hi : 0 < d i <;> simp [hi]

lemma axis_form (d : I → ℝ) (i : I) : form d (direction i) = d i := by
  simp [form, direction]

lemma positive_sum (d v : I → ℝ) :
    form (fun i => max (d i) 0) v = ∑ i : Need d, d i * v i ^ 2 := by
  rw [← sum_subtype (univ.filter (fun i => 0 < d i))
    (fun i => by simp : ∀ i, i ∈ univ.filter (fun j => 0 < d j) ↔ 0 < d i)
    (fun i => d i*v i^2), sum_filter, form]
  apply sum_congr rfl
  intro i _
  by_cases hi : 0 < d i
  · simp [hi,max_eq_left hi.le]
  · simp [hi,max_eq_right (le_of_not_gt hi)]

def repair_form_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (d v : I → ℝ),
    massOn univ (fixGram d v) = form (fun i => max (d i) 0) v

theorem repair_form : repair_form_stmt := by
  intro I _ d v
  rw [positive_sum, massOn]
  apply sum_congr rfl
  intro i _
  change (Real.sqrt (d i)*v i)^2 = _
  rw [mul_pow, Real.sq_sqrt i.property.le]

def repair_feasible_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (d : I → ℝ), meets d (fixGram d)

theorem repair_feasible : repair_feasible_stmt := by
  intro I _ d v
  rw [repair_form]
  exact form_le _ fun _ => le_max_left _ _

def repair_trace_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (d : I → ℝ), cost (fixGram d) = ∑ i, max (d i) 0

theorem repair_trace : repair_trace_stmt := by
  intro I _ d
  unfold cost
  apply sum_congr rfl
  intro i _
  rw [repair_form, axis_form]

def repair_min_cost_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (d : I → ℝ)
    (Z : (I → ℝ) →ₗ[ℝ] (J → ℝ)), meets d Z → cost (fixGram d) ≤ cost Z

theorem repair_min_cost : repair_min_cost_stmt := by
  intro I J _ _ d Z h
  rw [repair_trace, cost]
  apply sum_le_sum
  intro i _
  have u := h (direction i)
  rw [axis_form] at u
  exact max_le u (mass_nn _ _)

lemma pad_form (d : I → ℝ) (v : Need d → ℝ) :
    form d (pad d v) = ∑ i : Need d, d i * v i ^ 2 := by
  rw [form, ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < d i)]
  have h : (∑ i : {i // ¬0 < d i}, d i * pad d v i ^2) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [pad,i.property]
  rw [h, add_zero]
  apply sum_congr rfl
  intro i _
  simp [pad,i.property]

def repair_injective_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (d : I → ℝ)
    (Z : (I → ℝ) →ₗ[ℝ] (J → ℝ)), meets d Z → Function.Injective (Z.comp (pad d))

theorem repair_injective : repair_injective_stmt := by
  intro I J _ _ d Z h
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have x := h (pad d v)
  rw [pad_form, show Z (pad d v) = 0 from hv] at x
  simp only [massOn, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero] at x
  have p (i : Need d) (_ : i ∈ univ) := mul_nonneg i.property.le (sq_nonneg (v i))
  have s := (sum_eq_zero_iff_of_nonneg p).mp (le_antisymm x (sum_nonneg p))
  ext i
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (s i (mem_univ i))).resolve_left i.property.ne')

def repair_min_channels_stmt : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (d : I → ℝ)
    (Z : (I → ℝ) →ₗ[ℝ] (J → ℝ)), meets d Z → Fintype.card (Need d) ≤ Fintype.card J

theorem repair_min_channels : repair_min_channels_stmt := by
  intro I J _ _ d Z h
  have g := LinearMap.finrank_le_finrank_of_injective (repair_injective I J d Z h)
  simpa only [Module.finrank_pi] using g

end Repair

structure Design (V W U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] where
  A : V →ₗ[ℝ] W
  B : W →ₗ[ℝ] V
  J : U →ₗ[ℝ] W
  C : W →ₗ[ℝ] U
  design : ∀ v x, inner ℝ (A v) x = inner ℝ v (B x)
  target : ∀ u x, inner ℝ (J u) x = inner ℝ u (C x)

lemma real_cauchy {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V) :
    inner ℝ x y ≤ ‖x‖*‖y‖ :=
  (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x y)

lemma cancel_length {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < s) (h : a^2 ≤ b*c) (k : s*c ≤ a) : s*a ≤ b := by
  rcases ha.eq_or_lt with v|v
  · rw [← v, mul_zero]
    exact hb
  exact le_of_mul_le_mul_right (by
    linarith only [mul_le_mul_of_nonneg_left h hs.le, mul_le_mul_of_nonneg_left k hb]) v

def gram_image_stmt : Prop :=
  ∀ (V W U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (F : Design V W U) (s : ℝ), 0 < s →
    (∀ x, s*‖F.C x‖ ≤ ‖F.B x‖) →
    ∀ u, ∃ x, F.A (F.B x) = F.J u

theorem gram_image : gram_image_stmt := by
  intro V W U _ _ _ _ _ _ _ F s hs h u
  let L := LinearMap.range (F.A.comp F.B)
  suffices F.J u ∈ L from LinearMap.mem_range.mp this
  rw [← L.orthogonal_orthogonal, Submodule.mem_orthogonal']
  intro x hx
  have g := (L.mem_orthogonal x).mp hx (F.A (F.B x)) (LinearMap.mem_range.mpr ⟨x,rfl⟩)
  rw [F.design, real_inner_self_eq_norm_sq] at g
  have y := sq_eq_zero_iff.mp g
  have k : ‖F.C x‖ = 0 := by
    nlinarith [h x, norm_nonneg (F.C x)]
  rw [F.target, norm_eq_zero.mp k, inner_zero_right]

def exact_readout_stmt : Prop :=
  ∀ (V W U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (F : Design V W U) (s : ℝ), 0 < s →
    (∀ x, s*‖F.C x‖ ≤ ‖F.B x‖) →
    ∀ u, ∃ x, F.A (F.B x) = F.J u ∧ s*‖F.B x‖ ≤ ‖u‖ ∧
      ∀ v, F.A v = F.J u → ‖F.B x‖ ≤ ‖v‖

theorem exact_readout : exact_readout_stmt := by
  intro V W U _ _ _ _ _ _ _ F s hs h u
  obtain ⟨x,hx⟩ := gram_image V W U F s hs h u
  have eq : ‖F.B x‖^2 = inner ℝ (F.J u) x := by
    rw [← hx, F.design, real_inner_self_eq_norm_sq]
  have b : ‖F.B x‖^2 ≤ ‖u‖*‖F.C x‖ := by
    rw [eq, F.target]
    exact real_cauchy _ _
  refine ⟨x, hx, cancel_length (norm_nonneg _) (norm_nonneg _) hs b (h x), ?_⟩
  intro v hv
  have q : ‖F.B x‖^2 ≤ ‖v‖*‖F.B x‖ := by
    rw [eq, ← hv, F.design]
    exact real_cauchy _ _
  nlinarith [norm_nonneg (F.B x), norm_nonneg v]

def interpolation_iff_stmt : Prop :=
  ∀ (V W U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (F : Design V W U) (s : ℝ), 0 < s →
    ((∀ u, ∃ v, F.A v = F.J u ∧ s*‖v‖ ≤ ‖u‖) ↔
      (∀ x, s^2*‖F.C x‖^2 ≤ ‖F.B x‖^2))

theorem interpolation_iff : interpolation_iff_stmt := by
  intro V W U _ _ _ _ _ _ _ F s hs
  constructor
  · intro h x
    obtain ⟨v,hv,hb⟩ := h (F.C x)
    have q : ‖F.C x‖^2 ≤ ‖F.B x‖*‖v‖ := by
      rw [← real_inner_self_eq_norm_sq, ← F.target, ← hv, F.design, mul_comm]
      exact real_cauchy _ _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (cancel_length (norm_nonneg _) (norm_nonneg _) hs q hb) 2
  · intro h u
    have p (x : W) : s*‖F.C x‖ ≤ ‖F.B x‖ := by
      apply (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
      rw [mul_pow]
      exact h x
    obtain ⟨x,hx,b,_⟩ := exact_readout V W U F s hs p u
    exact ⟨F.B x, hx, b⟩

def mix (a x y : ℝ) := (1-a)*x+a*y

def mix_difference_stmt : Prop :=
  ∀ a x y u v r t : ℝ, 0 ≤ a → a ≤ 1 → |x-u| ≤ r → |y-v| ≤ t →
    |mix a x y - mix a u v| ≤ mix a r t

theorem mix_difference : mix_difference_stmt := by
  intro a x y u v r t ha hb hr ht
  rw [show mix a x y - mix a u v = (1-a)*(x-u)+a*(y-v) by unfold mix; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr hb)]
  exact add_le_add (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hb))
    (mul_le_mul_of_nonneg_left ht ha)

def target_residual_stmt : Prop :=
  ∀ (I : Type) (T T' : (I → ℝ) → I → ℝ) (q q' e : I → ℝ) (ω : ℝ → ℝ)
    (a r ε β ν : ℝ), 0 ≤ a → a ≤ 1 →
    (∀ i, |q i-T q i| ≤ r) → (∀ i, |e i| ≤ ε) →
    (∀ i, q' i = mix a (q i) (T q i) + e i) →
    (∀ t, (∀ i, |q i-q' i| ≤ t) → ∀ i, |T q i - T q' i| ≤ β*ω t) →
    (∀ i, |T q' i - T' q' i| ≤ ν) →
    ∀ i, |q' i-T' q' i| ≤ (1-a)*r+ε+β*ω (a*r+ε)+ν

theorem target_residual : target_residual_stmt := by
  intro I T T' q q' e ω a r ε β ν ha hb hq he hu ht hd i
  have h (j : I) : |q j-q' j| ≤ a*r+ε := by
    rw [hu, show q j - (mix a (q j) (T q j)+e j) = a*(q j-T q j)-e j by unfold mix; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg ha]
    exact add_le_add (mul_le_mul_of_nonneg_left (hq j) ha) (he j)
  have x : q' i-T' q' i = (1-a)*(q i-T q i)+e i+(T q i-T q' i)+(T q' i-T' q' i) := by
    rw [hu i, mix]
    ring
  rw [x]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hd i))
  refine (abs_add_le _ _).trans (add_le_add ?_ (ht _ h i))
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hb)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hq i) (sub_nonneg.mpr hb)) (he i)

def target_pair_stmt : Prop :=
  ∀ (I : Type) (T : (I → ℝ) → I → ℝ) (p q : I → ℝ) (ω : ℝ → ℝ)
    (a β t : ℝ), 0 ≤ a → a ≤ 1 → (∀ i, |q i-p i| ≤ t) →
    (∀ r, (∀ i, |q i-p i| ≤ r) → ∀ i, |T q i - T p i| ≤ β*ω r) →
    ∀ i, |mix a (q i) (T q i) - mix a (p i) (T p i)| ≤ mix a t (β*ω t)

theorem target_pair : target_pair_stmt := by
  intro I T p q ω a β t ha hb hq ht i
  exact mix_difference _ _ _ _ _ _ _ ha hb (hq i) (ht _ hq i)

def retention (a : ℕ → ℝ) (n : ℕ) := ∏ k ∈ range n, (1-a k)

def weighted_window_stmt : Prop :=
  ∀ (a x e : ℕ → ℝ) (t u : ℝ), x 0 ≤ t →
    (∀ k, 0 ≤ a k ∧ a k ≤ 1) →
    (∀ k, x (k+1) ≤ (1-a k)*x k + a k*(u + ∑ j ∈ range k, e j) + e k) →
    ∀ n, x n ≤ u + retention a n*(t-u) + ∑ j ∈ range n, e j

theorem weighted_window : weighted_window_stmt := by
  intro a x e t u h0 ha hx n
  induction n with
  | zero => simpa [retention] using h0
  | succ n ih =>
    have q := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (ha n).2)
    rw [show retention a (n+1) = retention a n * (1-a n) by
      simp only [retention,prod_range_succ], sum_range_succ]
    linarith only [q,hx n]

def coverage_window_stmt : Prop :=
  ∀ (I : Type) (a x : ℕ → I → ℝ) (e : ℕ → ℝ) (t u ζ : ℝ) (n : ℕ),
    u ≤ t → (∀ i, x 0 i ≤ t) → (∀ k i, 0 ≤ a k i ∧ a k i ≤ 1) →
    (∀ k i, x (k+1) i ≤ (1-a k i)*x k i + a k i*(u + ∑ j ∈ range k, e j) + e k) →
    (∀ i, ζ ≤ 1-retention (fun k => a k i) n) →
    ∀ i, x n i ≤ mix ζ t u + ∑ j ∈ range n, e j

theorem coverage_window : coverage_window_stmt := by
  intro I a x e t u ζ n ht h0 ha hx hz i
  have v := weighted_window (fun k => a k i) (fun k => x k i) e t u (h0 i)
    (fun k => ha k i) (fun k => hx k i) n
  apply v.trans
  unfold mix
  linarith only [mul_le_mul_of_nonneg_right (hz i) (sub_nonneg.mpr ht)]

def alternating_reward_stmt : Prop :=
  ∀ (β c : ℝ), 0 ≤ β → 0 < c →
    let a := c / (1+β)
    (-c) + β*a = -a ∧ c + β*(-a) = a ∧ |a-(-a)| = 2*c/(1+β)

theorem alternating_reward : alternating_reward_stmt := by
  intro β c hb hc a
  have h : 0 < a := by unfold a; positivity
  have g : c = a*(1+β) := by unfold a; field_simp
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_of_pos (by linarith : 0 < a- -a)]
  unfold a
  ring

def Peak (b C : ℝ) : Prop := 1 < C ∧ (C-1)*Real.exp (2*C) = b*(C+1)

lemma peak_ratio {b C : ℝ} (h : Peak b C) :
    b = (C-1)/(C+1)*Real.exp (2*C) := by
  have p : 0 < C+1 := by linarith [h.1]
  rw [div_mul_eq_mul_div, h.2, mul_div_cancel_right₀ _ p.ne']

def peak_existence_stmt : Prop := ∀ b : ℝ, 0 < b → ∃ C, Peak b C

theorem peak_existence : peak_existence_stmt := by
  intro b hb
  let f := fun c : ℝ => (c-1)*Real.exp (2*c) - b*(c+1)
  have hf : Continuous f :=
    ((continuous_id'.sub continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).sub
      (continuous_const.mul (continuous_id'.add continuous_const))
  have lo : f 1 ≤ 0 := by unfold f; linarith
  have hi : 0 ≤ f (b+2) := by
    have i := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(b+2))) (show 0 ≤ b+2-1 by linarith)
    unfold f
    nlinarith [sq_nonneg b]
  obtain ⟨C,hC,hg⟩ := intermediate_value_Icc (show 1 ≤ b+2 by linarith) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f (b+2)) from ⟨lo,hi⟩)
  unfold f at hg
  refine ⟨C, lt_of_le_of_ne hC.1 ?_, by linarith⟩
  intro z
  rw [← z] at hg
  linarith

def peak_order_stmt : Prop :=
  ∀ b c C D : ℝ, Peak b C → Peak c D → (C < D ↔ b < c)

theorem peak_order : peak_order_stmt := by
  have inc (b c C D : ℝ) (h : Peak b C) (k : Peak c D) (u : C < D) : b < c := by
    have hp : 0 < C-1 := by linarith [h.1]
    have hq : 0 < C+1 := by linarith
    have hd : 0 < D+1 := by linarith
    have hp' : 0 < D-1 := by linarith
    rw [peak_ratio h, peak_ratio k]
    exact mul_lt_mul_of_pos_of_nonneg' ((div_lt_div_iff₀ hq hd).2 (by nlinarith))
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _) (by positivity)
  intro b c C D h k
  refine ⟨inc _ _ _ _ h k,?_⟩
  intro u
  rcases lt_trichotomy C D with v|v|v
  · exact v
  · subst D
    linarith [peak_ratio h, peak_ratio k]
  · linarith [inc _ _ _ _ k h v]

def peak_unique_stmt : Prop := ∀ b : ℝ, 0 < b → ∃! C, Peak b C

theorem peak_unique : peak_unique_stmt := by
  intro b hb
  obtain ⟨C,hC⟩ := peak_existence b hb
  exact ⟨C,hC,fun D hD => le_antisymm
    (le_of_not_gt (fun i => (lt_irrefl b) ((peak_order _ _ _ _ hC hD).mp i)))
    (le_of_not_gt (fun i => (lt_irrefl b) ((peak_order _ _ _ _ hD hC).mp i)))⟩

def modelSlope (b p : ℝ) := 2*p-1 + 2*p*(1-p)*Real.log (b*p/(1-p))
def relOdds (C p : ℝ) := p*(C-1)/((1-p)*(C+1))

def slope_defect_stmt : Prop :=
  ∀ b C p : ℝ, Peak b C → 0 < p → p < 1 →
    C - modelSlope b p = (2*C*p-C-1)^2/(C+1) +
      2*p*(1-p)*(relOdds C p-1-Real.log (relOdds C p))

theorem slope_defect : slope_defect_stmt := by
  intro b C p h hp hq
  have a : 0 < C-1 := by linarith [h.1]
  have d : 0 < C+1 := by linarith
  have z : 0 < 1-p := by linarith
  have j : 0 < relOdds C p := by unfold relOdds; positivity
  have eq : b*p/(1-p) = Real.exp (2*C) * relOdds C p := by
    rw [peak_ratio h,relOdds]
    field_simp
  rw [modelSlope, eq, Real.log_mul (Real.exp_pos _).ne' j.ne', Real.log_exp]
  generalize Real.log (relOdds C p) = t
  unfold relOdds
  field_simp
  ring

def slope_cap_stmt : Prop :=
  ∀ b C p : ℝ, Peak b C → 0 < p → p < 1 →
    modelSlope b p ≤ C ∧ (modelSlope b p = C ↔ 2*C*p = C+1)

theorem slope_cap : slope_cap_stmt := by
  intro b C p h hp hq
  have a : 0 < C-1 := by linarith [h.1]
  have d : 0 < C+1 := by linarith
  have z : 0 < 1-p := by linarith
  have j : 0 < relOdds C p := by unfold relOdds; positivity
  have l := mul_nonneg (show 0 ≤ 2*p*(1-p) by positivity)
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos j))
  have e := slope_defect _ _ _ h hp hq
  have v := div_nonneg (sq_nonneg (2*C*p-C-1)) d.le
  refine ⟨by linarith,?_,?_⟩
  · intro i
    by_contra n
    have g := div_pos (sq_pos_of_ne_zero (by intro t; apply n; linarith : 2*C*p-C-1 ≠ 0)) d
    linarith
  · intro i
    have u : relOdds C p = 1 := (div_eq_one_iff_eq (by positivity :
        (1-p)*(C+1) ≠ 0)).mpr (by linarith)
    rw [u, Real.log_one, show 2*C*p-C-1 = 0 by linarith] at e
    simpa [sub_eq_zero,eq_comm] using e

section Softmax
variable {I : Type} [Fintype I] [Nonempty I]

def partition (q : I → ℝ) := ∑ i, Real.exp (q i)
def prob (q : I → ℝ) (i : I) := Real.exp (q i) / partition q
def share (q : I → ℝ) (S : Finset I) := ∑ i ∈ S, prob q i
def moment (q : I → ℝ) (S : Finset I) := ∑ i ∈ S, prob q i * q i
def boltz (q : I → ℝ) := moment q univ
def score (q : I → ℝ) (i : I) := prob q i * (1+q i-boltz q)

lemma partition_pos (q : I → ℝ) : 0 < partition q :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

lemma prob_pos (q : I → ℝ) (i : I) : 0 < prob q i :=
  div_pos (Real.exp_pos _) (partition_pos q)

lemma simplex (q : I → ℝ) : ∑ i, prob q i = 1 := by
  simp only [prob, ← sum_div]
  exact div_self (partition_pos q).ne'

lemma loc_support (q : I → ℝ) (S : Finset I) (h : S.Nonempty) : 0 < share q S :=
  sum_pos (fun i _ => prob_pos q i) h

lemma logits (q : I → ℝ) (i : I) :
    q i = Real.log (prob q i) + Real.log (partition q) := by
  rw [prob,Real.log_div (Real.exp_pos _).ne' (partition_pos _).ne',Real.log_exp]
  ring

def moment_ceiling_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I),
    moment q S ≤ share q S * (Real.log (share q S) + Real.log (partition q))

theorem moment_ceiling : moment_ceiling_stmt := by
  intro I _ _ q S
  let p := share q S
  change moment q S ≤ (∑ i ∈ S,prob q i) * (Real.log p + Real.log (partition q))
  rw [sum_mul, moment]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (prob_pos _ _).le
  have h : prob q i ≤ p :=
    single_le_sum (f := prob q) (fun j _ => (prob_pos q j).le) hi
  exact (logits q i).le.trans (add_le_add_right (Real.log_le_log (prob_pos _ _) h) _)

def moment_floor_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I) (b : ℝ),
    S.Nonempty → (S.card : ℝ) ≤ b →
    share q S*(Real.log (share q S / b)+Real.log (partition q)) ≤ moment q S

theorem moment_floor : moment_floor_stmt := by
  intro I _ _ q S b hS hb
  let p := share q S
  have hp : 0 < p := loc_support q S hS
  have hz : 0 < b := lt_of_lt_of_le (by exact_mod_cast card_pos.mpr hS) hb
  have hx : 0 < p/b := div_pos hp hz
  have h (i : I) : prob q i * (Real.log (p/b) + Real.log (partition q)) ≤
      prob q i * q i + (p/b-prob q i) := by
    have v := Real.log_le_sub_one_of_pos (div_pos hx (prob_pos q i))
    rw [Real.log_div hx.ne' (prob_pos q i).ne'] at v
    have u := mul_le_mul_of_nonneg_left v (prob_pos q i).le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (prob_pos q i).ne'] at u
    linarith only [u, congrArg (fun x => prob q i*x) (logits q i)]
  have l := sum_le_sum (s := S) (fun i _ => h i)
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at l
  have t := mul_le_mul_of_nonneg_right hb hx.le
  rw [mul_div_cancel₀ _ hz.ne'] at t
  change p * (Real.log (p/b)+Real.log (partition q)) ≤ moment q S
  change p * (Real.log (p/b)+Real.log (partition q)) ≤ moment q S + (S.card*(p/b)-p) at l
  linarith

end Softmax

section Corners
variable {I : Type} [Fintype I]

def corner (g : I → ℝ) (S : Finset I) := (∑ i ∈ S, g i) - ∑ i ∈ Sᶜ, g i
def ups (g : I → ℝ) := univ.filter (fun i => 0 ≤ g i)

def corner_dual_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (g : I → ℝ), corner g (ups g) = ∑ i, |g i|

theorem corner_dual : corner_dual_stmt := by
  intro I _ g
  rw [corner, ← sum_add_sum_compl (ups g) (fun i => |g i|), sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun i hi => (abs_of_nonneg (mem_filter.mp hi).2).symm
  · apply sum_congr rfl
    intro i hi
    exact (abs_of_neg (by simpa [ups] using hi : g i < 0)).symm

def corner_test_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (g v : I → ℝ) (C t : ℝ), 0 ≤ t →
    (∀ S, corner g S ≤ C) → (∀ i, |v i| ≤ t) → |∑ i, g i*v i| ≤ C*t

theorem corner_test : corner_test_stmt := by
  intro I _ g v C t ht hc hv
  have k := hc (ups g)
  rw [corner_dual] at k
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right k ht)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  gcongr
  exact hv i

variable [Nonempty I]

omit [Nonempty I] in
lemma partial_score (q : I → ℝ) (S : Finset I) :
    ∑ i ∈ S, score q i = share q S + moment q S - share q S * boltz q := by
  simp only [score, mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, moment, share]

lemma score_total (q : I → ℝ) : ∑ i, score q i = 1 := by
  rw [partial_score, show share q univ = 1 from simplex q, boltz]
  ring

lemma share_rest (q : I → ℝ) (S : Finset I) : share q Sᶜ = 1-share q S :=
  eq_sub_of_add_eq ((sum_compl_add_sum S (prob q)).trans (simplex q))

def score_split_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I),
    corner (score q) S = 2*share q S-1+
      2*((1-share q S)*moment q S-share q S*moment q Sᶜ)

theorem score_split : score_split_stmt := by
  intro I _ _ q S
  have u := sum_add_sum_compl S (score q)
  rw [score_total] at u
  have h : boltz q = moment q S + moment q Sᶜ :=
    (sum_add_sum_compl S (fun i => prob q i*q i)).symm
  have a := partial_score q S
  rw [h] at a
  unfold corner
  linarith

def corner_bound_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I) (b C : ℝ),
    Peak b C → S.Nonempty → Sᶜ.Nonempty → (Sᶜ.card : ℝ) ≤ b →
    corner (score q) S ≤ modelSlope b (share q S) ∧ modelSlope b (share q S) ≤ C

theorem corner_bound : corner_bound_stmt := by
  intro I _ _ q S b C h hs ht hb
  let p := share q S
  have hp : 0 < p := loc_support _ _ hs
  have hg : 0 < 1-p := by rw [← share_rest]; exact loc_support _ _ ht
  have hq : p < 1 := by linarith
  have hz : 0 < b := lt_of_lt_of_le (by exact_mod_cast card_pos.mpr ht) hb
  have t := moment_floor _ q _ b ht hb
  rw [share_rest] at t
  have u := moment_ceiling _ q S
  have r : Real.log (b*p/(1-p)) = Real.log p - Real.log ((1-p)/b) := by
    rw [← Real.log_div hp.ne' (div_pos hg hz).ne']
    congr 1
    field_simp
  refine ⟨?_, (slope_cap _ _ _ h hp hq).1⟩
  rw [score_split, modelSlope, r]
  linarith only [mul_le_mul_of_nonneg_left t hp.le, mul_le_mul_of_nonneg_left u hg.le]

def soft_gradient_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q v : I → ℝ) (C t : ℝ),
    Peak ((Fintype.card I:ℝ)-1) C → 0 ≤ t → (∀ i, |v i| ≤ t) →
    |∑ i, score q i*v i| ≤ C*t

theorem soft_gradient : soft_gradient_stmt := by
  intro I _ _ q v C t h ht hv
  apply corner_test _ _ _ _ _ ht _ hv
  intro S
  rcases S.eq_empty_or_nonempty with a|a
  · subst S
    simp only [corner, sum_empty, compl_empty, score_total]
    linarith [h.1]
  rcases Sᶜ.eq_empty_or_nonempty with b|b
  · rw [(compl_eq_empty_iff _).mp b]
    simp only [corner, score_total, compl_univ, sum_empty]
    linarith [h.1]
  have j : (Sᶜ.card : ℝ) ≤ (Fintype.card I:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show Sᶜ.card + 1 ≤ Fintype.card I by
      have := card_add_card_compl S
      have := card_pos.mpr a
      omega)
  exact le_trans (corner_bound _ q S _ _ h a b j).1 (corner_bound _ q S _ _ h a b j).2

end Corners

def line {I : Type} (q v : I → ℝ) (t : ℝ) := fun i => q i + t*v i

lemma line_zero {I : Type} (q v : I → ℝ) : line q v 0 = q := by
  ext
  simp [line]

lemma line_one {I : Type} (q r : I → ℝ) :
    line q (fun i => r i-q i) 1 = r := by
  ext
  simp [line]

lemma line_rate {I : Type} (q v : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun u => line q v u i) (v i) t := by
  simpa only [one_mul,line] using ((hasDerivAt_id' t).mul_const (v i)).const_add (q i)

def along {I : Type} [Fintype I] (q v : I → ℝ) := ∑ i, prob q i * v i
def sensitivity {I : Type} [Fintype I] (q v : I → ℝ) := ∑ i, score q i * v i

section Derivatives

variable {I : Type} [Fintype I] [Nonempty I]

lemma partition_rate (q v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun x => partition (line q v x)) (partition (line q v t)*along (line q v t) v) t := by
  have h : ∀ i ∈ (univ : Finset I),
      HasDerivAt (fun u => Real.exp (line q v u i)) (Real.exp (line q v t i)*v i) t :=
    fun i _ => (line_rate q v t i).exp
  convert HasDerivAt.sum h using 1
  · funext
    simp only [partition, sum_apply]
  · rw [along, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc, prob, mul_div_cancel₀ _ (partition_pos _).ne']

def policy_derivative_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q v : I → ℝ) (i : I) (t : ℝ),
    HasDerivAt (fun u => prob (line q v u) i)
      (prob (line q v t) i * (v i-along (line q v t) v)) t

theorem policy_derivative : policy_derivative_stmt := by
  intro I _ _ q v i t
  convert (line_rate q v t i).exp.fun_div (partition_rate q v t) (partition_pos _).ne' using 1
  unfold prob
  have z := partition_pos (line q v t)
  field_simp

omit [Nonempty I] in
lemma sensitivity_sum (q v : I → ℝ) :
    sensitivity q v =
    ∑ i, (prob q i*(v i-along q v)*q i + prob q i*v i) := by
  have h (i : I) : prob q i*(v i-along q v)*q i + prob q i*v i =
      score q i * v i + boltz q * (prob q i * v i) - along q v * (prob q i * q i) := by
    unfold score
    ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold sensitivity along boltz moment
  ring

def boltzmann_rate_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q v : I → ℝ) (t : ℝ),
    HasDerivAt (fun u => boltz (line q v u)) (sensitivity (line q v t) v) t

theorem boltzmann_rate : boltzmann_rate_stmt := by
  intro I _ _ q v t
  have a (i : I) (_ : i ∈ (univ : Finset I)) :=
    (policy_derivative I q v i t).fun_mul (line_rate q v t i)
  rw [sensitivity_sum]
  convert HasDerivAt.sum a using 1
  funext
  simp only [boltz, moment, sum_apply]

def soft_lipschitz_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (C : ℝ),
    Peak ((Fintype.card I:ℝ)-1) C →
    ∀ (q r : I → ℝ) (t : ℝ), 0 ≤ t → (∀ i, |r i-q i| ≤ t) →
      |boltz r-boltz q| ≤ C*t

theorem soft_lipschitz : soft_lipschitz_stmt := by
  intro I _ _ C hc q r t ht h
  let v := fun i => r i-q i
  have a := boltzmann_rate I q v
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope (fun u => boltz (line q v u))
    (fun u => sensitivity (line q v u) v) (by norm_num : (0:ℝ) < 1)
    (fun u _ => (a u).continuousAt.continuousWithinAt) (fun u _ => a u)
  rw [line_zero, show line q v 1 = r from line_one q r, sub_zero, div_one] at hx
  rw [← hx]
  exact soft_gradient _ _ _ _ _ hc ht h

end Derivatives

abbrev Actions (m : ℕ) := Option (Fin m)
def lead (m : ℕ) (z : ℝ) : Actions m → ℝ
  | none => z
  | some _ => 0
def switchSign (m : ℕ) : Actions m → ℝ
  | none => 1
  | some _ => -1

def peakProb (m : ℕ) (z : ℝ) := prob (lead m z) none
def curve (m : ℕ) (z t : ℝ) := boltz (line (lead m z) (switchSign m) t)

def extremal_probability_stmt : Prop :=
  ∀ (m : ℕ) (C : ℝ), Peak m C → 2*C*peakProb m (2*C) = C+1

theorem extremal_probability : extremal_probability_stmt := by
  intro m C h
  have j : partition (lead m (2*C)) = Real.exp (2*C)+m := by
    simp [partition,Fintype.sum_option,lead,add_comm]
  have r := partition_pos (lead m (2*C))
  rw [j] at r
  rw [peakProb, prob, lead, j]
  rw [← mul_div_assoc, div_eq_iff r.ne']
  linarith only [h.2]

def extremal_score_stmt : Prop :=
  ∀ (m : ℕ) (z : ℝ),
    sensitivity (lead m z) (switchSign m) =
      2 * peakProb m z-1 + 2*z*peakProb m z*(1-peakProb m z)

theorem extremal_score : extremal_score_stmt := by
  intro m z
  have e : boltz (lead m z) = peakProb m z * z := by
    simp [boltz,moment,Fintype.sum_option,lead,peakProb]
  have h := score_total (lead m z)
  rw [Fintype.sum_option] at h
  have u : sensitivity (lead m z) (switchSign m) = 2 * score (lead m z) none - 1 := by
    simp only [sensitivity,Fintype.sum_option,switchSign,mul_one,mul_neg,sum_neg_distrib]
    linarith
  rw [u,score,e,lead]
  unfold peakProb
  ring

def peak_curve_stmt : Prop :=
  ∀ (m : ℕ) (C : ℝ), Peak m C → HasDerivAt (curve m (2*C)) C 0

theorem peak_curve : peak_curve_stmt := by
  intro m C h
  have v := boltzmann_rate _ (lead m (2*C)) (switchSign m) 0
  rw [line_zero,extremal_score] at v
  have p := extremal_probability m C h
  convert v using 1
  linear_combination (2 * peakProb m (2*C)-1) * p

lemma positive_tangent (f : ℝ → ℝ) (C L : ℝ) (h : HasDerivAt f C 0) (k : L < C) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), L*t < f t-f 0 := by
  have a := h.tendsto_slope_zero_right.eventually_const_lt k
  filter_upwards [self_mem_nhdsWithin, a] with t ht hr
  have u : 0 < t := ht
  simp only [zero_add,smul_eq_mul,← div_eq_inv_mul] at hr
  exact (lt_div_iff₀ u).mp hr

def uniform_lip {I : Type} [Fintype I] (f : (I → ℝ) → ℝ) (L : ℝ) :=
  ∀ (q r : I → ℝ) (t : ℝ), 0 ≤ t → (∀ i, |r i-q i| ≤ t) → |f r-f q| ≤ L*t

def boltzmann_sharp_stmt : Prop :=
  ∀ (m : ℕ) (C L : ℝ), Peak m C →
    (uniform_lip (boltz (I := Actions m)) L ↔ C ≤ L)

theorem boltzmann_sharp : boltzmann_sharp_stmt := by
  intro m C L h
  constructor
  · intro k
    by_contra! e
    obtain ⟨t,ht,u⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (positive_tangent _ C L (peak_curve m C h) e)).exists
    have hp : 0 < t := ht
    let q := lead m (2*C)
    let v := switchSign m
    have b : ∀ i, |line q v t i - q i| ≤ t := by
      intro i
      cases i <;> simp [line,v,switchSign,abs_of_pos hp]
    have d := k _ _ _ hp.le b
    rw [curve,curve,line_zero] at u
    exact not_le.mpr u ((le_abs_self _).trans d)
  · intro e q r t ht hr
    have g : (Fintype.card (Actions m):ℝ) - 1 = m := by simp [Actions]
    have hc : Peak ((Fintype.card (Actions m):ℝ)-1) C := by rwa [g]
    exact (soft_lipschitz _ _ hc q r t ht hr).trans (mul_le_mul_of_nonneg_right e ht)

def calcMean (g : ℝ → ℝ) (d : ℝ) := (g d+g (-d))/2
def calcGap (g : ℝ → ℝ) (d : ℝ) := (g d-g (-d))/2

lemma gap_odd (g : ℝ → ℝ) (d : ℝ) : calcGap g (-d) = -calcGap g d := by
  rw [calcGap,calcGap,neg_neg]
  ring

lemma gap_zero (g : ℝ → ℝ) : calcGap g 0 = 0 := by simp [calcGap]

lemma mean_even (g : ℝ → ℝ) (d : ℝ) : calcMean g (-d) = calcMean g d := by
  rw [calcMean,calcMean,neg_neg,add_comm]

def gap_rate_stmt : Prop :=
  ∀ (g : ℝ → ℝ) (C : ℝ), HasDerivAt g C 0 → HasDerivAt (calcGap g) C 0

theorem gap_rate : gap_rate_stmt := by
  intro g C hg
  have hinv := hg.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have hd := (hg.sub hinv).div_const 2
  rw [show (C-C*(-1))/2 = C by ring] at hd
  exact hd

def gap_root_stmt : Prop :=
  ∀ (g : ℝ → ℝ) (C R β : ℝ), Continuous g → HasDerivAt g C 0 →
    (∀ d, |g d| ≤ R+|d|) → 0 < β → β < 1 → 1 < β*C →
    ∃ d : ℝ, 0 < d ∧ β*calcGap g d = d

theorem gap_root : gap_root_stmt := by
  intro g C R β h hg hr hb hb' he
  have hd := (gap_rate g C hg).const_mul β
  obtain ⟨d,hd0,hh⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (positive_tangent _ _ 1 hd he)).exists
  have pos : 0 < d := hd0
  simp only [gap_zero,mul_zero,sub_zero,one_mul] at hh
  have r : 0 ≤ R := by simpa using (abs_nonneg _).trans (hr 0)
  let B := d+β*R/(1-β)
  have e : 0 < 1-β := by linarith
  have j : d ≤ B := le_add_of_nonneg_right (by positivity)
  have bp := pos.trans_le j
  have k : calcGap g B ≤ R+B := by
    have p := (le_abs_self _).trans (hr B)
    have q := (neg_le_abs _).trans (hr (-B))
    rw [abs_neg,abs_of_pos bp] at q
    rw [abs_of_pos bp] at p
    unfold calcGap
    linarith
  have lo : β*calcGap g B ≤ B := by
    apply (mul_le_mul_of_nonneg_left k hb.le).trans
    have y : (B-d)*(1-β) = β*R := by
      unfold B
      rw [add_sub_cancel_left,div_mul_cancel₀ _ e.ne']
    linarith [mul_pos pos e]
  let f := fun t => t-β*calcGap g t
  have hc : Continuous f := continuous_id'.sub
    (continuous_const.mul ((h.sub (h.comp continuous_id'.neg)).div_const 2))
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc j hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f d) (f B) from ⟨sub_nonpos.mpr hh.le,sub_nonneg.mpr lo⟩)
  exact ⟨x,pos.trans_le hx.1,(sub_eq_zero.mp hg).symm⟩

def Shift {I : Type} (g : (I → ℝ) → ℝ) : Prop :=
  ∀ (q : I → ℝ) (c : ℝ), g (fun i => q i+c) = g q+c

def Averaging {I : Type} (g : (I → ℝ) → ℝ) : Prop :=
  ∀ (q : I → ℝ) (R : ℝ), (∀ i, |q i| ≤ R) → |g q| ≤ R

def soft_shift_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I], Shift (boltz (I := I))

theorem soft_shift : soft_shift_stmt := by
  intro I _ _ q c
  have den : partition (fun i => q i+c) = partition q*Real.exp c := by
    simp only [partition,Real.exp_add,sum_mul]
  have inv (i : I) : prob (fun i => q i+c) i = prob q i := by
    rw [prob,prob,den,Real.exp_add,mul_div_mul_right _ _ (Real.exp_pos c).ne']
  simp only [boltz,moment,inv,mul_add,sum_add_distrib,← sum_mul,simplex,one_mul]

def soft_average_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I], Averaging (boltz (I := I))

theorem soft_average : soft_average_stmt := by
  intro I _ _ q R hr
  unfold boltz moment
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, prob q i*R := sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_pos (prob_pos _ _)]
      exact mul_le_mul_of_nonneg_left (hr i) (prob_pos _ _).le
    _ = R := by rw [← sum_mul,simplex,one_mul]

section Twin

variable {I : Type}

def signs (p : I → Bool) (i : I) : ℝ := if p i then 1 else -1

def ray (g : (I → ℝ) → ℝ) (a : I → ℝ) (p : I → Bool) (d : ℝ) := g (line a (signs p) d)

def profile (a : I → ℝ) (p : I → Bool) (M d : ℝ) (s : Bool) :=
  fun i => line a (signs p) (if s then d else -d) i + M

def destination (same flip s : Bool) :=
  if flip then (if same then !s else s) else (if same then s else !s)

def twin (g : (I → ℝ) → ℝ) (a : I → ℝ) (p : I → Bool) (β : ℝ) (flip : Bool)
    (q : Bool → I → ℝ) (s : Bool) (i : I) :=
  a i + β*g (q (destination (p i) flip s))

def twin_step_stmt : Prop :=
  ∀ (I : Type) (g : (I → ℝ) → ℝ) (a : I → ℝ) (p : I → Bool)
    (β M d : ℝ) (flip : Bool), Shift g →
    twin g a p β flip (profile a p M d) =
      profile a p (β*(M+calcMean (ray g a p) d))
        (if flip then -(β*calcGap (ray g a p) d) else β*calcGap (ray g a p) d)

theorem twin_step : twin_step_stmt := by
  intro I g a p β M d flip hg
  have h (s : Bool) : g (profile a p M d s) = ray g a p (if s then d else -d) + M :=
    hg _ M
  funext s i
  rw [twin,h]
  cases flip <;> cases s <;> cases hi : p i <;>
    simp [destination,hi,profile,line,signs,calcMean,calcGap] <;> ring

def gap_identifiable_stmt : Prop :=
  ∀ (I : Type) [Nonempty I] (a : I → ℝ) (p : I → Bool) (M N d e : ℝ),
    profile a p M d = profile a p N e → d = e

theorem gap_identifiable : gap_identifiable_stmt := by
  intro I u a p M N d e h
  obtain ⟨i⟩ := u
  have x := congrFun (congrFun h true) i
  have y := congrFun (congrFun h false) i
  cases hi : p i <;> simp [profile,line,signs,hi] at x y <;> linarith

def stationaryMean (β : ℝ) (g : ℝ → ℝ) (d : ℝ) := β*calcMean g d/(1-β)

lemma mean_fixed (β : ℝ) (g : ℝ → ℝ) (d : ℝ) (h : β < 1) :
    β*(stationaryMean β g d+calcMean g d) = stationaryMean β g d := by
  have e : 0 < 1-β := by linarith
  unfold stationaryMean
  field_simp
  ring

def twins_unstable (g : (I → ℝ) → ℝ) (a : I → ℝ) (p : I → Bool) (β : ℝ) : Prop :=
  ∃ q r t : Bool → I → ℝ, q ≠ r ∧ r ≠ t ∧ q ≠ t ∧
    twin g a p β false q = q ∧ twin g a p β false r = r ∧ twin g a p β false t = t ∧
    twin g a p β true q = r ∧ twin g a p β true r = q

def pitchfork_stmt : Prop :=
  ∀ (I : Type) [Nonempty I] (g : (I → ℝ) → ℝ) (a : I → ℝ) (p : I → Bool)
    (β d : ℝ), β < 1 → Shift g → 0 < d → β*calcGap (ray g a p) d = d →
    twins_unstable g a p β

theorem pitchfork : pitchfork_stmt := by
  intro I _ g a p β d hb hs hd hr
  let M := stationaryMean β (ray g a p) d
  let N := stationaryMean β (ray g a p) 0
  have h := mean_fixed β (ray g a p) d hb
  have z := mean_fixed β (ray g a p) 0 hb
  refine ⟨profile a p M d,profile a p M (-d),profile a p N 0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    linarith [gap_identifiable _ _ _ _ _ _ _ t]
  · intro t
    linarith [gap_identifiable _ _ _ _ _ _ _ t]
  · intro t
    linarith [gap_identifiable _ _ _ _ _ _ _ t]
  · rw [twin_step _ _ _ _ _ _ _ _ hs, if_neg (by decide : ¬ false = true), hr]
    exact congrArg (fun x => profile a p x d) h
  · rw [twin_step _ _ _ _ _ _ _ _ hs, if_neg (by decide : ¬ false = true),
        mean_even, gap_odd, mul_neg, hr]
    exact congrArg (fun x => profile a p x (-d)) h
  · rw [twin_step _ _ _ _ _ _ _ _ hs, if_neg (by decide : ¬ false = true), gap_zero, mul_zero]
    exact congrArg (fun x => profile a p x 0) z
  · rw [twin_step _ _ _ _ _ _ _ _ hs, if_pos rfl, hr]
    exact congrArg (fun x => profile a p x (-d)) h
  · rw [twin_step _ _ _ _ _ _ _ _ hs, if_pos rfl, mean_even, gap_odd, mul_neg, hr, neg_neg]
    exact congrArg (fun x => profile a p x d) h

def unstable_feedback_stmt : Prop :=
  ∀ (I : Type) [Nonempty I] (g : (I → ℝ) → ℝ) (a : I → ℝ) (p : I → Bool)
    (β C R : ℝ), 0 < β → β < 1 → 1 < β*C → Shift g → Averaging g →
    (∀ i, |a i| ≤ R) → Continuous (ray g a p) → HasDerivAt (ray g a p) C 0 →
    twins_unstable g a p β

theorem unstable_feedback : unstable_feedback_stmt := by
  intro I _ g a p β C R hb hu e hs ha hr hc hd
  have b (t : ℝ) : |ray g a p t| ≤ R+|t| := by
    apply ha
    intro i
    apply (abs_add_le _ _).trans
    apply add_le_add (hr i)
    cases h : p i <;> simp [signs,h]
  obtain ⟨d,h,k⟩ := gap_root _ C R β hc hd b hb hu e
  exact pitchfork _ g a p β d hu hs h k

end Twin

def stayFirst (m : ℕ) : Actions m → Bool
  | none => true
  | some _ => false

def supercritical_stmt : Prop :=
  ∀ (m : ℕ) (β C : ℝ), Peak m C → 0 < β → β < 1 → 1 < β*C →
    twins_unstable boltz (lead m (2*C)) (stayFirst m) β

theorem supercritical : supercritical_stmt := by
  intro m β C h hb hu he
  have c : ray boltz (lead m (2*C)) (stayFirst m) = curve m (2*C) := by
    have e : signs (stayFirst m) = switchSign m := by
      funext i
      cases i <;> rfl
    unfold ray curve
    rw [e]
  apply unstable_feedback _ _ _ _ _ C |2*C| hb hu he (soft_shift _) (soft_average _)
  · intro i
    cases i <;> simp [lead]
  · rw [c]
    exact continuous_iff_continuousAt.2 fun t =>
      (boltzmann_rate _ (lead m (2*C)) (switchSign m) t).continuousAt
  · rw [c]
    exact peak_curve m C h

def AnalyticLines {I : Type} (g : (I → ℝ) → ℝ) : Prop :=
  ∀ q v : I → ℝ, AnalyticOnNhd ℝ (fun t => g (line q v t)) Set.univ

lemma line_analytic {I : Type} (q v : I → ℝ) (t : ℝ) (i : I) :
    AnalyticAt ℝ (fun s => line q v s i) t :=
  analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)

def soft_analytic_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I], AnalyticLines (boltz (I := I))

theorem soft_analytic : soft_analytic_stmt := by
  intro I _ _ q v t _
  have h : AnalyticAt ℝ (fun x => partition (line q v x)) t :=
    univ.analyticAt_fun_sum (fun i _ => (line_analytic q v t i).rexp')
  have k (i : I) : AnalyticAt ℝ (fun x => prob (line q v x) i) t :=
    (line_analytic q v t i).rexp'.fun_div h (partition_pos _).ne'
  exact univ.analyticAt_fun_sum (fun i _ => (k i).fun_mul (line_analytic q v t i))

def no_affine_extremum_stmt : Prop :=
  ∀ (f : ℝ → ℝ) (R t a : ℝ), AnalyticOnNhd ℝ f Set.univ →
    (∀ x, |f x| ≤ R + |x| * t) → t < a →
    (∀ x ∈ Set.Ioo (0:ℝ) 1, f x-f 0 ≤ a*x ∧ f 1-f x ≤ a*(1-x)) →
    f 1-f 0 < a

theorem no_affine_extremum : no_affine_extremum_stmt := by
  intro f R t a h hb ht hc
  by_contra! k
  let g := fun x => f 0+a*x
  have hg : AnalyticOnNhd ℝ g Set.univ := fun _ _ =>
    analyticAt_const.fun_add (analyticAt_const.fun_mul analyticAt_id)
  have e : f =ᶠ[𝓝 (1/2:ℝ)] g := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2 < 1)]
      with x hx
    unfold g
    linarith [(hc x hx).1,(hc x hx).2]
  let B := (R+|f 0|+1)/(a-t)
  have r : 0 ≤ R := by simpa using (abs_nonneg _).trans (hb 0)
  have j : 0 < a-t := sub_pos.mpr ht
  have bp : 0 < B := by unfold B; positivity
  have m := (le_abs_self _).trans (hb B)
  have z : f B = f 0+a*B := congrFun (h.eq_of_eventuallyEq hg e) B
  have l : B*(a-t) = R+|f 0|+1 := div_mul_cancel₀ _ j.ne'
  rw [abs_of_pos bp] at m
  linarith [neg_le_abs (f 0)]

def strict_feedback_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (g : (I → ℝ) → ℝ) (C : ℝ),
    1 < C → uniform_lip g C → AnalyticLines g → Averaging g →
    ∀ (q r : I → ℝ) (t : ℝ), 0 < t → (∀ i, |r i-q i| ≤ t) → |g r-g q| < C*t

theorem strict_feedback : strict_feedback_stmt := by
  intro I _ g C h hl ha hb q r t ht
  have pos : 0 < C := by linarith
  have sp (q r : I → ℝ) (hr : ∀ i, |r i-q i| ≤ t) : g r-g q < C*t := by
    let v := fun i => r i-q i
    let f := fun x => g (line q v x)
    have b (x : ℝ) : |f x| ≤ ‖q‖ + |x| * t := by
      apply hb
      intro i
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (by simpa using norm_le_pi_norm q i)
        (mul_le_mul_of_nonneg_left (hr i) (abs_nonneg x))
    have a (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
        f x-f 0 ≤ C*t*x ∧ f 1-f x ≤ C*t*(1-x) := by
      have xp := hx.1
      have xn := sub_pos.mpr hx.2
      have j (u w : ℝ) (e : 0 < u-w) : f u-f w ≤ C*t*(u-w) := by
        rw [mul_assoc]
        apply (le_abs_self _).trans
        apply hl _ _ _ (mul_pos ht e).le
        intro i
        rw [show line q v u i-line q v w i = v i*(u-w) by unfold line; ring,abs_mul,
          abs_of_pos e]
        exact mul_le_mul_of_nonneg_right (hr i) e.le
      exact ⟨by simpa using j x 0 (by simpa using xp), j 1 x xn⟩
    have k := no_affine_extremum f _ _ _ (ha q v) b (by nlinarith) a
    unfold f at k
    rwa [line_zero, show line q v 1 = r from line_one q r] at k
  intro hr
  have u := sp r q (fun i => by rw [abs_sub_comm]; exact hr i)
  exact abs_lt.mpr ⟨by linarith,sp q r hr⟩

def Shrinks {V : Type} [MetricSpace V] (f : V → V) : Prop :=
  ∀ x y, x ≠ y → dist (f x) (f y) < dist x y

def Stable {V : Type} [MetricSpace V] (f : V → V) : Prop :=
  ∃ z, f z = z ∧ (∀ y, f y = y → y = z) ∧ ∀ x, Tendsto (fun n => f^[n] x) atTop (𝓝 z)

lemma short_step {V : Type} [MetricSpace V] {f : V → V} (h : Shrinks f) (x y : V) :
    dist (f x) (f y) ≤ dist x y := by
  by_cases a : x = y
  · simp [a]
  · exact (h x y a).le

lemma short_continuous {V : Type} [MetricSpace V] {f : V → V} (h : Shrinks f) :
    Continuous f := by
  have l : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa using short_step h x y
  exact l.continuous

def minimal_residual_stmt : Prop :=
  ∀ (V : Type) [MetricSpace V] (f : V → V) (K : Set V), Shrinks f →
    IsCompact K → K.Nonempty → Set.MapsTo f K K → ∃! z, f z = z

theorem minimal_residual : minimal_residual_stmt := by
  intro V _ f K h hc hn hm
  obtain ⟨z,hz,he⟩ := hc.exists_isMinOn hn
    ((short_continuous h).dist continuous_id').continuousOn
  have fix : f z = z := by
    by_contra a
    exact (h (f z) z a).not_ge (he (hm hz))
  refine ⟨z,fix,?_⟩
  intro x hx
  by_contra a
  have e := h x z a
  rw [hx,fix] at e
  exact e.false

def strict_orbit_stmt : Prop :=
  ∀ (V : Type) [MetricSpace V] [ProperSpace V] (f : V → V) (z x : V),
    Shrinks f → f z = z → Tendsto (fun n => f^[n] x) atTop (𝓝 z)

theorem strict_orbit : strict_orbit_stmt := by
  intro V _ _ f z x h hz
  let u : ℕ → V := fun n => f^[n] x
  let a := fun n => dist (u n) z
  have step (n : ℕ) : u (n+1) = f (u n) := Function.iterate_succ_apply' f n x
  have ha : Antitone a := antitone_nat_of_succ_le fun n => by
    have r := short_step h (u n) z
    rw [hz,← step] at r
    exact r
  have hd := tendsto_atTop_ciInf ha (show BddBelow (Set.range a) by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact dist_nonneg)
  have mem : ∀ n, u n ∈ Metric.closedBall z (a 0) :=
    fun n => Metric.mem_closedBall.mpr (ha (Nat.zero_le n))
  obtain ⟨w,_,k,hk,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq mem
  have l : (⨅ n, a n) = dist w z := tendsto_nhds_unique (hd.comp hk.tendsto_atTop)
    (hw.dist (tendsto_const_nhds (x := z)))
  have r : (⨅ n, a n) = dist (f w) z := by
    have b := hd.comp ((tendsto_add_atTop_nat 1).comp hk.tendsto_atTop)
    apply tendsto_nhds_unique b
    change Tendsto (fun n => dist (u (k n + 1)) z) atTop (𝓝 (dist (f w) z))
    simp only [step]
    exact (((short_continuous h).tendsto w).comp hw).dist tendsto_const_nhds
  have eq : w = z := by
    by_contra ne
    have b := h w z ne
    rw [hz,← l,← r] at b
    exact b.false
  rw [eq,dist_self] at l
  rw [l] at hd
  exact tendsto_iff_dist_tendsto_zero.mpr hd

def strict_stability_stmt : Prop :=
  ∀ (V : Type) [MetricSpace V] [ProperSpace V] (f : V → V) (K : Set V),
    Shrinks f → IsCompact K → K.Nonempty → Set.MapsTo f K K → Stable f

theorem strict_stability : strict_stability_stmt := by
  intro V _ _ f K h hc hn hm
  obtain ⟨z,hz,u⟩ := minimal_residual _ _ _ h hc hn hm
  exact ⟨z,hz,u,fun x => strict_orbit _ _ _ x h hz⟩

structure Law (S I : Type) [Fintype S] where
  r : S → I → ℝ
  P : S → I → S → ℝ
  β : ℝ
  low : 0 ≤ β
  high : β < 1
  positive : ∀ s i j, 0 ≤ P s i j
  full : ∀ s i, ∑ j, P s i j = 1

section Controls

variable {S I : Type} [Fintype S]

def backup (D : Law S I) (g : (I → ℝ) → ℝ) (q : S → I → ℝ) (s : S) (i : I) :=
  D.r s i + D.β * ∑ j, D.P s i j*g (q j)

def iterateQ (D : Law S I) (g : (I → ℝ) → ℝ) (a : ℝ) (q : S → I → ℝ) (s : S) (i : I) :=
  mix a (q s i) (backup D g q s i)

lemma weighted_abs (D : Law S I) (s : S) (i : I) (f : S → ℝ) (t : ℝ)
    (h : ∀ j, |f j| ≤ t) : |∑ j, D.P s i j*f j| ≤ t := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, D.P s i j*t := sum_le_sum fun j _ => by
      rw [abs_mul,abs_of_nonneg (D.positive s i j)]
      exact mul_le_mul_of_nonneg_left (h j) (D.positive s i j)
    _ = t := by rw [← sum_mul,D.full,one_mul]

def stochastic_backup_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] (D : Law S I) (g : (I → ℝ) → ℝ) (q r : S → I → ℝ)
    (t : ℝ), (∀ j, |g (q j)-g (r j)| ≤ t) →
    ∀ s i, |backup D g q s i - backup D g r s i| ≤ D.β*t

theorem stochastic_backup : stochastic_backup_stmt := by
  intro S I _ D g q r t h s i
  simp only [backup,add_sub_add_left_eq_sub,← mul_sub,← sum_sub_distrib]
  rw [abs_mul,abs_of_nonneg D.low]
  exact mul_le_mul_of_nonneg_left
    (weighted_abs D s i (fun j => g (q j)-g (r j)) t h) D.low

end Controls

def control_invariant_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (D : Law S I) (g : (I → ℝ) → ℝ)
    (a V : ℝ), Averaging g → 0 ≤ a → a ≤ 1 → 0 ≤ V →
    (∀ s i, |D.r s i| ≤ (1-D.β)*V) →
    Set.MapsTo (iterateQ D g a) (Metric.closedBall 0 V) (Metric.closedBall 0 V)

theorem control_invariant : control_invariant_stmt := by
  intro S I _ _ D g a V hg ha ha' hv hr q hq
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hv] at hq ⊢
  have m (s : S) (i : I) : |q s i| ≤ V := by
    simpa using (norm_le_pi_norm _ i).trans (hq s)
  intro s
  rw [pi_norm_le_iff_of_nonneg hv]
  intro i
  have b : |backup D g q s i| ≤ V := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg D.low]
    have u := weighted_abs D s i (fun j => g (q j)) V (fun j => hg (q j) V (m j))
    linarith only [hr s i,mul_le_mul_of_nonneg_left u D.low]
  have h := mix_difference a (q s i) (backup D g q s i) 0 0 V V ha ha'
    (by simpa using m s i) (by simpa using b)
  rw [show mix a 0 0 = 0 by unfold mix; ring,sub_zero,show mix a V V = V by unfold mix; ring] at h
  exact h

def backup_distance_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (D : Law S I) (g : (I → ℝ) → ℝ)
    (q r : S → I → ℝ) (a t : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ t →
    (∀ j, |g (q j)-g (r j)| ≤ t) →
    dist (iterateQ D g a q) (iterateQ D g a r) ≤ mix a (dist q r) (D.β*t)

theorem backup_distance : backup_distance_stmt := by
  intro S I _ _ D g q r a t ha ha' ht h
  have z : 0 ≤ mix a (dist q r) (D.β*t) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ha') dist_nonneg)
      (mul_nonneg ha (mul_nonneg D.low ht))
  refine (dist_pi_le_iff z).mpr fun s => (dist_pi_le_iff z).mpr fun i => ?_
  rw [Real.dist_eq]
  have p := (dist_le_pi_dist (q s) (r s) i).trans (dist_le_pi_dist q r s)
  rw [Real.dist_eq] at p
  exact mix_difference _ _ _ _ _ _ _ ha ha' p (stochastic_backup _ _ _ _ _ _ _ h s i)

lemma row_le {S I : Type} [Fintype S] [Fintype I] (q r : S → I → ℝ) (j : S) (i : I) :
    |q j i-r j i| ≤ dist q r := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (q j) (r j) i).trans (dist_le_pi_dist q r j)

def stable_feedback_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] [Nonempty S] (D : Law S I)
    (g : (I → ℝ) → ℝ) (a C : ℝ), Averaging g → AnalyticLines g → uniform_lip g C →
    1 < C → D.β*C ≤ 1 → 0 < a → a ≤ 1 → Stable (iterateQ D g a)

theorem stable_feedback : stable_feedback_stmt := by
  intro S I _ _ _ D g a C hg hh hl hc he ha ho
  have sh : Shrinks (iterateQ D g a) := by
    intro q r ne
    have p := dist_pos.mpr ne
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => |g (q k)-g (r k)|) univ_nonempty
    let t := |g (q j)-g (r j)|
    have u : t < C*dist q r := strict_feedback _ _ _ hc hl hh hg (r j) (q j) _ p (row_le q r j)
    have b : D.β*t < dist q r := by
      rcases D.low.eq_or_lt with z|z
      · rw [← z,zero_mul]
        exact p
      have x := mul_lt_mul_of_pos_left u z
      linarith only [x,mul_le_mul_of_nonneg_right he p.le]
    apply (backup_distance _ _ D g q r a t ha.le ho (abs_nonneg _) (fun k => hj k (mem_univ k))).trans_lt
    unfold mix
    linarith only [mul_lt_mul_of_pos_left b ha]
  let V := ‖D.r‖/(1-D.β)
  have e := sub_pos.mpr D.high
  have hv : 0 ≤ V := div_nonneg (norm_nonneg _) e.le
  have h (s : S) (i : I) : |D.r s i| ≤ (1-D.β)*V := by
    unfold V
    rw [mul_div_cancel₀ _ e.ne']
    simpa using (norm_le_pi_norm (D.r s) i).trans (norm_le_pi_norm D.r s)
  exact strict_stability _ _ _ sh (isCompact_closedBall _ _)
    ⟨0,Metric.mem_closedBall_self hv⟩ (control_invariant _ _ _ _ _ _ hg ha.le ho hv h)

def critical_included_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] [Nonempty S] [Nonempty I] (D : Law S I)
    (a C : ℝ), Peak ((Fintype.card I : ℝ)-1) C → D.β*C ≤ 1 →
    0 < a → a ≤ 1 → Stable (iterateQ D boltz a)

theorem critical_included : critical_included_stmt := by
  intro S I _ _ _ _ D a C h
  exact stable_feedback S I D boltz a C (soft_average I) (soft_analytic I)
    (soft_lipschitz I C h) h.1

def synchronous_rate_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (D : Law S I) (g : (I → ℝ) → ℝ)
    (a C : ℝ), uniform_lip g C → 0 ≤ C → 0 ≤ a → a ≤ 1 →
    ∀ (q r : S → I → ℝ) (n : ℕ),
    dist ((iterateQ D g a)^[n] q) ((iterateQ D g a)^[n] r) ≤
      (1-a+a*D.β*C)^n * dist q r

theorem synchronous_rate : synchronous_rate_stmt := by
  intro S I _ _ D g a C h hc ha ho q r n
  let T := iterateQ D g a
  have step (x y : S → I → ℝ) :
      dist (T x) (T y) ≤ (1-a+a*D.β*C)*dist x y := by
    have b := backup_distance S I D g x y a (C*dist x y) ha ho
      (mul_nonneg hc dist_nonneg) (fun j => h _ _ _ dist_nonneg (row_le x y j))
    apply b.trans
    unfold mix
    exact le_of_eq (by ring)
  have p := add_nonneg (sub_nonneg.mpr ho) (mul_nonneg (mul_nonneg ha D.low) hc)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (step _ _).trans (mul_le_mul_of_nonneg_left ih p)

def testLaw {I : Type} (a : I → ℝ) (p : I → Bool) (β : ℝ) (flip : Bool)
    (lo : 0 ≤ β) (hi : β < 1) : Law Bool I where
  r := fun _ => a
  P := fun s i j => if j = destination (p i) flip s then 1 else 0
  β := β
  low := lo
  high := hi
  positive := by intro s i j; split <;> norm_num
  full := by intro s i; simp

def exact_two_state_stmt : Prop :=
  ∀ (I : Type) (a : I → ℝ) (p : I → Bool) (β : ℝ) (f : Bool)
    (lo : 0 ≤ β) (hi : β < 1) (g : (I → ℝ) → ℝ),
    iterateQ (testLaw a p β f lo hi) g 1 = twin g a p β f

theorem exact_two_state : exact_two_state_stmt := by
  intro I a p β f lo hi g
  funext q s i
  simp [iterateQ,mix,backup,twin,testLaw,ite_mul]

def Universal {I : Type} [Fintype I] (g : (I → ℝ) → ℝ) (β : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] [Nonempty S] (D : Law S I), D.β = β →
    ∀ a, 0 < a → a ≤ 1 → Stable (iterateQ D g a)

lemma unstable_not_universal {I : Type} [Fintype I] {g : (I → ℝ) → ℝ} {β : ℝ}
    (lo : 0 ≤ β) (hi : β < 1) {b : I → ℝ} {p : I → Bool}
    (e : twins_unstable g b p β) : ¬Universal g β := by
  intro h
  have v := h Bool (testLaw b p β false lo hi) rfl 1 one_pos le_rfl
  rw [exact_two_state] at v
  obtain ⟨z,_,hz,_⟩ := v
  obtain ⟨q,r,_,ne,_,_,a,c,_⟩ := e
  exact ne ((hz q a).trans (hz r c).symm)

def feedback_boundary_stmt : Prop :=
  ∀ (m : ℕ) (β C : ℝ), Peak m C → 0 ≤ β → β < 1 →
    (Universal (boltz (I := Actions m)) β ↔ β*C ≤ 1)

theorem feedback_boundary : feedback_boundary_stmt := by
  intro m β C h lo hi
  constructor
  · intro u
    by_contra! e
    have z : 0 < β := lt_of_le_of_ne lo (by intro b; rw [← b,zero_mul] at e; linarith)
    exact unstable_not_universal lo hi (supercritical m β C h z hi e) u
  · intro e S _ _ D hβ a ha ho
    have p : Peak ((Fintype.card (Actions m):ℝ)-1) C := by simpa [Actions] using h
    exact critical_included _ _ D a C p (by rwa [hβ]) ha ho

def within (ρ : ℝ) : Prop := 0 ≤ ρ ∧ ρ ≤ 1
def Band (m : ℕ) (ρ L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ (j : ℕ) (C : ℝ), 0 < j → j < m → Peak j C →
    mix ρ C (1-2*j/m) ≤ L

section Exploration
variable {I : Type} [Fintype I]

def uniformMean (q : I → ℝ) := (∑ i, q i)/(Fintype.card I : ℝ)
def explore (ρ : ℝ) (q : I → ℝ) := mix ρ (boltz q) (uniformMean q)
def mixedScore (ρ : ℝ) (q : I → ℝ) (i : I) :=
  (1-ρ)*score q i + ρ/(Fintype.card I : ℝ)

lemma cardPositive (I : Type) [Fintype I] [Nonempty I] : 0 < (Fintype.card I : ℝ) :=
  by exact_mod_cast Fintype.card_pos

lemma mean_shift [Nonempty I] : Shift (uniformMean (I := I)) := by
  intro q c
  rw [uniformMean,uniformMean,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
      add_div,mul_div_cancel_left₀ _ (cardPositive I).ne']

def mixed_shift_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ : ℝ), Shift (explore (I := I) ρ)

theorem mixed_shift : mixed_shift_stmt := by
  intro I _ _ ρ q c
  rw [explore,explore,soft_shift I q c,mean_shift q c]
  unfold mix
  ring

lemma mean_bound [Nonempty I] : Averaging (uniformMean (I := I)) := by
  intro q R h
  rw [uniformMean,abs_div,abs_of_pos (cardPositive I)]
  apply (div_le_iff₀ (cardPositive I)).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using (sum_le_sum (s := univ) (fun i _ => h i))

def mixed_average_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ : ℝ), within ρ → Averaging (explore (I := I) ρ)

theorem mixed_average : mixed_average_stmt := by
  intro I _ _ ρ h q R b
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg h.1]
  have u := mul_le_mul_of_nonneg_left (soft_average I q R b) (sub_nonneg.mpr h.2)
  have v := mul_le_mul_of_nonneg_left (mean_bound q R b) h.1
  linarith

def mixed_analytic_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ : ℝ), AnalyticLines (explore (I := I) ρ)

theorem mixed_analytic : mixed_analytic_stmt := by
  intro I _ _ ρ q v t ht
  have m : AnalyticAt ℝ (fun x => uniformMean (line q v x)) t :=
    (univ.analyticAt_fun_sum (fun i _ => line_analytic q v t i)).fun_div
      analyticAt_const (cardPositive I).ne'
  exact (analyticAt_const.fun_mul (soft_analytic I q v t ht)).fun_add
    (analyticAt_const.fun_mul m)

def mixed_sensitivity_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (ρ : ℝ) (q v : I → ℝ),
    ∑ i, mixedScore ρ q i*v i = mix ρ (sensitivity q v) (uniformMean v)

theorem mixed_sensitivity : mixed_sensitivity_stmt := by
  intro I _ ρ q v
  simp only [mixedScore,add_mul,mul_assoc,sum_add_distrib,← mul_sum,mix,sensitivity,uniformMean]
  ring

def mixed_derivative_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ : ℝ) (q v : I → ℝ) (t : ℝ),
    HasDerivAt (fun x => explore ρ (line q v x))
      (mix ρ (sensitivity (line q v t) v) (uniformMean v)) t

theorem mixed_derivative : mixed_derivative_stmt := by
  intro I _ _ ρ q v t
  have m : HasDerivAt (fun x => uniformMean (line q v x)) (uniformMean v) t :=
    (HasDerivAt.fun_sum (u := univ) (fun i _ => line_rate q v t i)).div_const _
  exact ((boltzmann_rate I q v t).const_mul (1-ρ)).add (m.const_mul ρ)

end Exploration

lemma uniform_corner {I : Type} [Fintype I] [Nonempty I] (S : Finset I) :
    ((S.card:ℝ)-Sᶜ.card)/Fintype.card I = 1-2*Sᶜ.card/Fintype.card I := by
  have e : (S.card:ℝ)+Sᶜ.card = Fintype.card I := by exact_mod_cast card_add_card_compl S
  have h := cardPositive I
  field_simp
  linarith

def mixed_corner_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I) (ρ : ℝ),
    corner (mixedScore ρ q) S =
    mix ρ (corner (score q) S) (1-2*Sᶜ.card/Fintype.card I)

theorem mixed_corner : mixed_corner_stmt := by
  intro I _ _ q S ρ
  rw [← uniform_corner S]
  simp only [corner,mixedScore,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mix]
  ring

def band_corners_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I) (ρ L : ℝ),
    within ρ → Band (Fintype.card I) ρ L → corner (mixedScore ρ q) S ≤ L

theorem band_corners : band_corners_stmt := by
  intro I _ _ q S ρ L h b
  rw [mixed_corner]
  rcases S.eq_empty_or_nonempty with e|e
  · subst S
    rw [← uniform_corner]
    simp only [corner,compl_empty,sum_empty,score_total,card_empty,Nat.cast_zero,card_univ,
      zero_sub,neg_div,div_self (cardPositive I).ne',mix]
    linarith only [b.1]
  rcases Sᶜ.eq_empty_or_nonempty with z|z
  · rw [(compl_eq_empty_iff _).mp z]
    simp only [corner,compl_univ,sum_empty,score_total,card_empty,Nat.cast_zero,
      sub_zero,mul_zero,zero_div,mix]
    linarith only [b.1]
  have v := card_pos.mpr z
  have u : Sᶜ.card < Fintype.card I := by
    have := card_add_card_compl S
    have := card_pos.mpr e
    omega
  obtain ⟨C,hc⟩ := peak_existence Sᶜ.card (by exact_mod_cast v)
  have g := corner_bound I q S _ _ hc e z le_rfl
  apply le_trans _ (b.2 _ _ v u hc)
  exact add_le_add (mul_le_mul_of_nonneg_left (g.1.trans g.2) (sub_nonneg.mpr h.2)) le_rfl

def band_lipschitz_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ L : ℝ), within ρ →
    Band (Fintype.card I) ρ L → uniform_lip (explore (I := I) ρ) L

theorem band_lipschitz : band_lipschitz_stmt := by
  intro I _ _ ρ L hw h q r t ht hv
  let v := fun i => r i-q i
  have a := mixed_derivative I ρ q v
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope (fun u => explore ρ (line q v u))
    (fun u => mix ρ (sensitivity (line q v u) v) (uniformMean v)) (by norm_num : (0:ℝ)<1)
    (fun u _ => (a u).continuousAt.continuousWithinAt) (fun u _ => a u)
  rw [line_zero,show line q v 1 = r from line_one q r,sub_zero,div_one] at hx
  rw [← hx,← mixed_sensitivity]
  exact corner_test _ _ _ _ _ ht (fun S => band_corners _ _ S _ _ hw h) hv

section ExtremalCorners
variable {I : Type} [Fintype I]

def mark (S : Finset I) := fun i => decide (i ∈ S)

lemma sign_sum (S : Finset I) (f : I → ℝ) :
    ∑ i, f i * signs (mark S) i = corner f S := by
  rw [← sum_add_sum_compl S,corner,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro i h
    simp [signs,mark,h]
  · apply sum_congr rfl
    intro i h
    simp [signs,mark,mem_compl.mp h]

def mixed_corner_derivative_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ : ℝ) (q : I → ℝ) (S : Finset I),
    HasDerivAt (ray (explore ρ) q (mark S)) (corner (mixedScore ρ q) S) 0

theorem mixed_corner_derivative : mixed_corner_derivative_stmt := by
  intro I _ _ ρ q S
  rw [← sign_sum, mixed_sensitivity]
  have h := mixed_derivative I ρ q (signs (mark S)) 0
  rwa [line_zero] at h

def forced_corner_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ L : ℝ),
    uniform_lip (explore (I := I) ρ) L →
    ∀ (q : I → ℝ) (S : Finset I), corner (mixedScore ρ q) S ≤ L

theorem forced_corner : forced_corner_stmt := by
  intro I _ _ ρ L h q S
  by_contra! e
  have d := mixed_corner_derivative I ρ q S
  obtain ⟨t,ht,b⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (positive_tangent _ _ _ d e)).exists
  have hp : 0 < t := ht
  have v (i : I) : |line q (signs (mark S)) t i-q i| ≤ t := by
    cases a : mark S i <;> simp [line,signs,a,abs_of_pos hp]
  rw [ray,ray,line_zero] at b
  exact b.not_ge ((le_abs_self _).trans (h _ _ t hp.le v))

def badRow (S : Finset I) (k : I) (z x : ℝ) (i : I) :=
  if i ∈ S then (if i = k then z else -x) else 0

lemma three_terms (S : Finset I) (k : I) (z x : ℝ) (hk : k ∈ S) (f : ℝ → ℝ) :
    ∑ i, f (badRow S k z x i) =
      f z + (S.erase k).card * f (-x) + Sᶜ.card * f 0 := by
  rw [← sum_add_sum_compl S,← add_sum_erase _ _ hk]
  have u : ∑ i ∈ S.erase k, f (badRow S k z x i) = (S.erase k).card * f (-x) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [badRow,(mem_erase.mp hi).1,(mem_erase.mp hi).2]
  have w : ∑ i ∈ Sᶜ, f (badRow S k z x i) = Sᶜ.card * f 0 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [badRow,mem_compl.mp hi]
  rw [u,w]
  simp [badRow,hk]

def sparse_partition_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (S : Finset I) (k : I) (z x : ℝ), k ∈ S →
    partition (badRow S k z x) =
    Real.exp z + (S.erase k).card*Real.exp (-x) + Sᶜ.card

theorem sparse_partition : sparse_partition_stmt := by
  intro I _ S k z x h
  simpa [partition] using three_terms S k z x h Real.exp

def sparse_moment_stmt : Prop :=
  ∀ (I : Type) [Fintype I] (S : Finset I) (k : I) (z x : ℝ), k ∈ S →
    boltz (badRow S k z x) =
    (Real.exp z*z - (S.erase k).card*(x*Real.exp (-x)))/partition (badRow S k z x)

theorem sparse_moment : sparse_moment_stmt := by
  intro I _ S k z x h
  simp only [boltz,moment,prob,div_mul_eq_mul_div,← sum_div]
  rw [three_terms S k z x h (fun a => Real.exp a*a)]
  ring

def sparse_corner_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (S : Finset I) (k : I) (z x : ℝ),
    let q := badRow S k z x
    corner (score q) S = 1 - 2*(Sᶜ.card/partition q)*(1-boltz q)

theorem sparse_corner : sparse_corner_stmt := by
  intro I _ _ S k z x q
  have v : (∑ i ∈ Sᶜ, score q i) = Sᶜ.card * ((1/partition q)*(1-boltz q)) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    have y : q i = 0 := by simp [q,badRow,mem_compl.mp hi]
    rw [score,prob,y,Real.exp_zero,add_zero]
  have a := sum_add_sum_compl S (score q)
  rw [score_total] at a
  unfold corner
  simp only [div_eq_mul_inv,one_mul] at v ⊢
  linarith

end ExtremalCorners

def sparse_limit_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (S : Finset I) (k : I) (C : ℝ),
    k ∈ S → Peak Sᶜ.card C →
    Tendsto (fun x => corner (score (badRow S k (2*C) x)) S) atTop (𝓝 C)

theorem sparse_limit : sparse_limit_stmt := by
  intro I _ _ S k C hk h
  let j := (Sᶜ.card:ℝ)
  let b := ((S.erase k).card:ℝ)
  let z := 2*C
  let d := Real.exp z + j
  have e : 0 < d := add_pos_of_pos_of_nonneg (Real.exp_pos _) (Nat.cast_nonneg _)
  have l : Tendsto (fun x => partition (badRow S k z x)) atTop (𝓝 d) := by
    simp only [sparse_partition I S k z _ hk]
    have ht := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul b).const_add (Real.exp z)).add_const j
    simpa [b,d,j] using ht
  have r : Tendsto (fun x => boltz (badRow S k z x)) atTop (𝓝 (Real.exp z*z/d)) := by
    have a := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have num : Tendsto (fun x => Real.exp z*z - b*(x*Real.exp (-x))) atTop (𝓝 (Real.exp z*z)) := by
      simpa using (tendsto_const_nhds (x := Real.exp z*z)).sub (a.const_mul b)
    simp only [sparse_moment I S k z _ hk]
    exact num.div l e.ne'
  have eq : Real.exp z*z/d = C+1 := by
    apply (div_eq_iff e.ne').mpr
    unfold d z j
    linarith only [h.2]
  have eq' : j/d*(2*C) = C-1 := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff e.ne').mpr
    unfold d z j
    linarith only [h.2]
  have y := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((((tendsto_const_nhds (x := j)).div l e.ne').const_mul 2).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub r))
  have q : 1-2*(j/d)*(1-Real.exp z*z/d) = C := by
    rw [eq]
    linarith only [eq']
  rw [q] at y
  simp only [sparse_corner I S k (2*C)]
  exact y

def reachable_band_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ C : ℝ) (j : ℕ),
    j < Fintype.card I → Peak j C →
    ∃ (S : Finset I) (q : ℝ → I → ℝ),
      Tendsto (fun x => corner (mixedScore ρ (q x)) S) atTop
        (𝓝 (mix ρ C (1-2*j/Fintype.card I)))

theorem reachable_band : reachable_band_stmt := by
  intro I _ _ ρ C j hj h
  obtain ⟨J,_,hJ⟩ := exists_subset_card_eq
    (s := (univ : Finset I)) (n := j) (by simpa using hj.le)
  let S := Jᶜ
  have a : Sᶜ.card = j := by simp [S,hJ]
  have v : 0 < S.card := by
    have := card_add_card_compl S
    omega
  obtain ⟨k,hk⟩ := card_pos.mp v
  have l := sparse_limit I S k C hk (by rwa [a])
  refine ⟨S,badRow S k (2*C),?_⟩
  simp only [mixed_corner I _ S ρ,a,mix]
  exact (l.const_mul (1-ρ)).add_const _

def band_equivalent_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ L : ℝ), within ρ →
    (uniform_lip (explore (I := I) ρ) L ↔ Band (Fintype.card I) ρ L)

theorem band_equivalent : band_equivalent_stmt := by
  intro I _ _ ρ L hw
  refine ⟨?_,band_lipschitz I ρ L hw⟩
  intro h
  have b := forced_corner I ρ L h
  constructor
  · have u := b 0 univ
    rw [mixed_corner] at u
    simp only [corner,score_total,compl_univ,card_empty,Nat.cast_zero,sum_empty,
      sub_zero,mul_zero,zero_div,mix] at u
    linarith
  · intro j C _ hj hc
    obtain ⟨S,q,l⟩ := reachable_band I ρ C j hj hc
    exact le_of_tendsto l (Eventually.of_forall fun x => b (q x) S)

def exploration_lower_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ β : ℝ),
    within ρ → 0 < β → β < 1 → Universal (explore (I := I) ρ) β →
    ∀ q S, corner (mixedScore (I := I) ρ q) S ≤ 1/β

theorem exploration_lower : exploration_lower_stmt := by
  intro I _ _ ρ β hw hb he h q S
  by_contra! e
  have v : 1 < β*corner (mixedScore ρ q) S := by
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp e
  have r := mixed_corner_derivative I ρ q S
  have b : ∀ i, |q i| ≤ ‖q‖ := fun i => by simpa using norm_le_pi_norm q i
  have hc : Continuous (ray (explore ρ) q (mark S)) :=
    continuous_iff_continuousAt.2 fun x =>
      (mixed_analytic I ρ q (signs (mark S)) x (Set.mem_univ x)).continuousAt
  exact unstable_not_universal hb.le he (unstable_feedback _ _ _ _ _ _ _ hb he v
    (mixed_shift I ρ) (mixed_average I ρ hw) b hc r) h

def exploration_threshold_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ β : ℝ),
    within ρ → 0 < β → β < 1 →
    (Universal (explore (I := I) ρ) β ↔ Band (Fintype.card I) ρ (1/β))

theorem exploration_threshold : exploration_threshold_stmt := by
  intro I _ _ ρ β hw hb he
  have p : 1 < 1/β := (lt_div_iff₀ hb).mpr (by simpa using he)
  constructor
  · intro h
    refine ⟨p.le,?_⟩
    intro j C _ hj hc
    obtain ⟨S,q,l⟩ := reachable_band I ρ C j hj hc
    exact le_of_tendsto l (Eventually.of_forall fun x =>
      exploration_lower I ρ β hw hb he h (q x) S)
  · intro b S _ _ D hu a ha ho
    have r : D.β*(1/β) ≤ 1 := by rw [hu,mul_div_cancel₀ _ hb.ne']
    exact stable_feedback S I D _ a _ (mixed_average I ρ hw) (mixed_analytic I ρ)
      (band_lipschitz I ρ _ hw b) p r ha ho

def effort (m j : ℕ) (β C : ℝ) :=
  max 0 (C-1/β) / (C-1 + 2*j/m)

def minimum_exploration_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (ρ β : ℝ),
    within ρ → 0 < β → β < 1 →
    (Universal (explore (I := I) ρ) β ↔
      ∀ (j : ℕ) (C : ℝ), 0 < j → j < Fintype.card I → Peak j C →
        effort (Fintype.card I) j β C ≤ ρ)

theorem minimum_exploration : minimum_exploration_stmt := by
  intro I _ _ ρ β hw hb he
  rw [exploration_threshold I ρ β hw hb he]
  have p : 1 ≤ 1/β := (le_div_iff₀ hb).mpr (by simpa using he.le)
  have e (j : ℕ) (C : ℝ) (h : Peak j C) :
      effort (Fintype.card I) j β C ≤ ρ ↔ mix ρ C (1-2*j/Fintype.card I) ≤ 1/β := by
    have v : 0 < C-1+2*j/Fintype.card I := add_pos_of_pos_of_nonneg (sub_pos.mpr h.1)
      (by positivity)
    rw [effort,div_le_iff₀ v,max_le_iff,and_iff_right (mul_nonneg hw.1 v.le),mix]
    constructor <;> intro k <;> linarith
  refine ⟨fun b j C hj hj' h => (e j C h).mpr (b.2 _ _ hj hj' h),?_⟩
  exact fun a => ⟨p,fun j C hj hj' h => (e j C h).mp (a j C hj hj' h)⟩

def excess (c x : ℝ) := Real.exp x*(x-c)

lemma excess_deriv (c x : ℝ) :
    HasDerivAt (excess c) (Real.exp x*(1+x-c)) x := by
  have t := (Real.hasDerivAt_exp x).fun_mul ((hasDerivAt_id' x).sub_const c)
  convert t using 1
  ring

lemma excess_slope (c x y : ℝ) (h : x < y) :
    ∃ z ∈ Set.Ioo x y, Real.exp z*(1+z-c)*(y-x) = excess c y-excess c x := by
  obtain ⟨z,hz,k⟩ := exists_hasDerivAt_eq_slope (excess c) (fun t => Real.exp t*(1+t-c)) h
    (fun t _ => (excess_deriv c t).continuousAt.continuousWithinAt)
    (fun t _ => excess_deriv c t)
  exact ⟨z,hz,(eq_div_iff (sub_pos.mpr h).ne').mp k⟩

def excess_endpoint_stmt : Prop :=
  ∀ (c x y t : ℝ), |y-x| ≤ t →
    excess c y ≤ excess c (x + t*(if c ≤ 1+y then 1 else -1))

theorem excess_endpoint : excess_endpoint_stmt := by
  intro c x y t h
  obtain ⟨a,b⟩ := abs_le.mp h
  split
  · rename_i e
    rw [mul_one]
    rcases (show y ≤ x+t by linarith).eq_or_lt with u|u
    · rw [u]
    obtain ⟨z,hz,k⟩ := excess_slope c y (x+t) u
    have s := mul_nonneg (mul_nonneg (Real.exp_pos z).le
      (show 0 ≤ 1+z-c by linarith [hz.1])) (sub_pos.mpr u).le
    linarith
  · rename_i e
    rw [mul_neg_one,← sub_eq_add_neg]
    rcases (show x-t ≤ y by linarith).eq_or_lt with u|u
    · rw [u]
    obtain ⟨z,hz,k⟩ := excess_slope c (x-t) y u
    have s := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos z).le
        (show 1+z-c ≤ 0 by linarith [hz.2])) (sub_pos.mpr u).le
    linarith

lemma excess_sum {I : Type} [Fintype I] [Nonempty I] (q : I → ℝ) (c : ℝ) :
    ∑ i, excess c (q i) = partition q*(boltz q-c) := by
  have e : partition q*boltz q = ∑ i, Real.exp (q i)*q i := by
    rw [boltz,moment,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc,prob,mul_div_cancel₀ _ (partition_pos _).ne']
  rw [mul_sub,e]
  simp only [excess,mul_sub,sum_sub_distrib,partition,sum_mul]

def finite_corner_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q r : I → ℝ) (t : ℝ),
    (∀ i, |r i-q i| ≤ t) →
    ∃ S : Finset I, boltz r ≤ boltz (line q (signs (mark S)) t)

theorem finite_corner : finite_corner_stmt := by
  intro I _ _ q r t hr
  let S := univ.filter (fun i => boltz r ≤ 1+r i)
  let y := line q (signs (mark S)) t
  refine ⟨S,?_⟩
  have e : ∑ i, excess (boltz r) (r i) ≤ ∑ i, excess (boltz r) (y i) := by
    apply sum_le_sum
    intro i _
    simpa [y,line,signs,mark,S] using excess_endpoint (boltz r) (q i) (r i) t (hr i)
  rw [excess_sum,excess_sum,sub_self,mul_zero] at e
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right e (partition_pos y))

section Logistic
variable {I : Type} [Fintype I]

def shifted (q : I → ℝ) (S : Finset I) (t : ℝ) := line q (signs (mark S)) t
def numerator (q : I → ℝ) (S : Finset I) := ∑ i ∈ S, Real.exp (q i)

lemma numer_plus (q : I → ℝ) (S : Finset I) (x : ℝ) :
    share (shifted q S x) S =
      numerator q S*Real.exp x/partition (shifted q S x) := by
  unfold share prob
  rw [← sum_div,numerator,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i h
  simp [shifted,line,signs,mark,h,Real.exp_add]

lemma numer_minus (q : I → ℝ) (S : Finset I) (x : ℝ) :
    share (shifted q S x) Sᶜ =
      numerator q Sᶜ*Real.exp (-x)/partition (shifted q S x) := by
  unfold share prob
  rw [← sum_div,numerator,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i h
  simp [shifted,line,signs,mark,mem_compl.mp h,Real.exp_add]

def logistic_move_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I) (x y : ℝ),
    let p := share (shifted q S x) S
    let r := share (shifted q S y) S
    r-p = (Real.exp (2*(y-x))-1)*p*(1-r)

theorem logistic_move : logistic_move_stmt := by
  intro I _ _ q S x y p r
  have e : r*(1-p) = Real.exp (2*(y-x))*p*(1-r) := by
    unfold p r
    rw [← share_rest,← share_rest,numer_plus,numer_plus,numer_minus,numer_minus]
    have k : Real.exp (2*(y-x))*Real.exp x*Real.exp (-y) =
        Real.exp y*Real.exp (-x) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    have a := partition_pos (shifted q S x)
    have b := partition_pos (shifted q S y)
    field_simp
    linear_combination -numerator q S*numerator q Sᶜ * k
  linarith only [e]

def logistic_separation_stmt : Prop :=
  ∀ (p r C t x y : ℝ), 1 < C → 0 < t → t ≤ 1 → t ≤ 2*(y-x) →
    r-p = (Real.exp (2*(y-x))-1)*p*(1-r) →
    (C-1)/32*t ≤ |2*C*p-C-1| ∨ (C-1)/32*t ≤ |2*C*r-C-1|

theorem logistic_separation : logistic_separation_stmt := by
  intro p r C t x y hc ht hu ha he
  by_contra! k
  obtain ⟨u,_⟩ := abs_lt.mp k.1
  obtain ⟨_,v⟩ := abs_lt.mp k.2
  have e : (C-1)/32*t ≤ (C-1)/32 := by nlinarith
  have a : 1/4 < p := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ C by linarith)]
  have b : (C-1)/2 ≤ 2*C*(1-r) := by linarith
  have w : 1-r > 0 := by
    by_contra! i
    nlinarith
  have j : t ≤ Real.exp (2*(y-x))-1 := by linarith [Real.add_one_le_exp (2*(y-x))]
  have z : t*(1/4)*((C-1)/2) ≤ 2*C*(r-p) := by
    rw [he,show 2*C*((Real.exp (2*(y-x))-1)*p*(1-r)) =
      (Real.exp (2*(y-x))-1)*p*(2*C*(1-r)) by ring]
    have l := ht.trans_le j
    have g : 0 < p := by linarith
    gcongr
    linarith
  linarith [mul_pos ht (sub_pos.mpr hc)]

end Logistic

def deficit (C t : ℝ) := ((C-1)/32*t)^2/(C+1)

lemma deficit_cap (C t : ℝ) (hc : 1 < C) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ deficit C t ∧ deficit C t ≤ C-1 := by
  have p : 0 < C+1 := by linarith
  refine ⟨div_nonneg (sq_nonneg _) p.le,(div_le_iff₀ p).mpr ?_⟩
  have l : ((C-1)/32*t)^2 ≤ (C-1)^2 := by
    have j : 0 ≤ C-1 := by linarith
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  nlinarith

def quadratic_score_deficit_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I) (C t : ℝ),
    Peak ((Fintype.card I:ℝ)-1) C → 0 ≤ t → t ≤ 1 →
    (C-1)/32*t ≤ |2*C*share q S-C-1| →
    corner (score q) S ≤ C-deficit C t

theorem quadratic_score_deficit : quadratic_score_deficit_stmt := by
  intro I _ _ q S C t h ht hu k
  have e := (deficit_cap C t h.1 ht hu).2
  rcases S.eq_empty_or_nonempty with a|a
  · subst S
    simp only [corner,compl_empty,sum_empty,score_total]
    linarith
  rcases Sᶜ.eq_empty_or_nonempty with b|b
  · rw [(compl_eq_empty_iff _).mp b]
    simp only [corner,compl_univ,sum_empty,score_total]
    linarith
  have j : (Sᶜ.card : ℝ) ≤ (Fintype.card I:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show Sᶜ.card + 1 ≤ Fintype.card I by
      have := card_add_card_compl S
      have := card_pos.mpr a
      omega)
  apply (corner_bound _ q S _ _ h a b j).1.trans
  let p := share q S
  have hp : 0 < p := loc_support _ _ a
  have hz : 0 < 1-p := by rw [← share_rest]; exact loc_support _ _ b
  have hy : p < 1 := by linarith
  have g : 0 < C-1 := sub_pos.mpr h.1
  have d : 0 < C+1 := by linarith
  have z : 0 < relOdds C p := by unfold relOdds; positivity
  have l := mul_nonneg (show 0 ≤ 2*p*(1-p) by positivity)
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos z))
  have v : deficit C t ≤ (2*C*p-C-1)^2/(C+1) := by
    have r := pow_le_pow_left₀ (by positivity) k 2
    rw [sq_abs] at r
    exact div_le_div_of_nonneg_right r d.le
  linarith only [v,l,slope_defect _ _ _ h hp hy]

lemma corner_gain {I : Type} [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I)
    (x y : ℝ) (h : x < y) :
    ∃ z ∈ Set.Ioo x y, corner (score (shifted q S z)) S * (y-x) =
      boltz (shifted q S y)-boltz (shifted q S x) := by
  have a := boltzmann_rate I q (signs (mark S))
  obtain ⟨z,hz,k⟩ := exists_hasDerivAt_eq_slope (fun t => boltz (shifted q S t))
    (fun t => sensitivity (shifted q S t) (signs (mark S))) h
    (fun t _ => (a t).continuousAt.continuousWithinAt) (fun t _ => a t)
  rw [sensitivity,sign_sum] at k
  exact ⟨z,hz,(eq_div_iff (sub_pos.mpr h).ne').mp k⟩

lemma corner_le_peak {I : Type} [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I)
    (C : ℝ) (h : Peak ((Fintype.card I:ℝ)-1) C) : corner (score q) S ≤ C := by
  have e := quadratic_score_deficit I q S C 0 h le_rfl zero_le_one
    (by rw [mul_zero]; exact abs_nonneg _)
  simpa [deficit] using e

def quarter_gain_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q : I → ℝ) (S : Finset I) (C t u : ℝ),
    Peak ((Fintype.card I:ℝ)-1) C → 0 < u → u ≤ 1 → u ≤ t →
    boltz (shifted q S t)-boltz q ≤ C*t-deficit C u*t/4

theorem quarter_gain : quarter_gain_stmt := by
  intro I _ _ q S C t u h hu hu' htu
  have ht := hu.trans_le htu
  obtain ⟨x,hx,ex⟩ := corner_gain q S 0 (t/4) (by linarith)
  obtain ⟨m,_,em⟩ := corner_gain q S (t/4) (3*t/4) (by linarith)
  obtain ⟨y,hy,ey⟩ := corner_gain q S (3*t/4) t (by linarith)
  rw [show shifted q S 0 = q from line_zero _ _] at ex
  have g := logistic_separation _ _ C u x y h.1 hu hu'
    (by linarith [hx.2,hy.1]) (logistic_move I q S x y)
  have b (z : ℝ) := mul_le_mul_of_nonneg_right (corner_le_peak (shifted q S z) S C h) ht.le
  rcases g with g|g
  · have v := mul_le_mul_of_nonneg_right
      (quadratic_score_deficit I (shifted q S x) S C u h hu.le hu' g) ht.le
    linarith only [ex,em,ey,v,b m,b y]
  · have v := mul_le_mul_of_nonneg_right
      (quadratic_score_deficit I (shifted q S y) S C u h hu.le hu' g) ht.le
    linarith only [ex,em,ey,v,b x,b m]

def soft_finite_radius_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (q r : I → ℝ) (C t u : ℝ),
    Peak ((Fintype.card I:ℝ)-1) C → 0 < u → u ≤ 1 → u ≤ t →
    (∀ i, |r i-q i| ≤ t) → |boltz r-boltz q| ≤ C*t-deficit C u*t/4

theorem soft_finite_radius : soft_finite_radius_stmt := by
  intro I _ _ q r C t u h hu hu' htu hr
  have bound (q r : I → ℝ) (a : ∀ i, |r i-q i| ≤ t) :
      boltz r-boltz q ≤ C*t-deficit C u*t/4 := by
    obtain ⟨S,v⟩ := finite_corner I q r t a
    exact (sub_le_sub v le_rfl).trans (quarter_gain I q S _ _ _ h hu hu' htu)
  have b := bound r q (fun i => by rw [abs_sub_comm]; exact hr i)
  exact abs_le.mpr ⟨by linarith,bound q r hr⟩

def damping (C β a R : ℝ) := a*β*((C-1)/32)^2/((C+1)*4*(1+R)^2)

def cubic_step_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] [Nonempty I] (D : Law S I)
    (a C R : ℝ), Peak ((Fintype.card I:ℝ)-1) C → D.β*C ≤ 1 → 0 ≤ a → a ≤ 1 →
    ∀ (q r : S → I → ℝ), dist q r ≤ R →
      dist (iterateQ D boltz a q) (iterateQ D boltz a r) ≤
        dist q r - damping C D.β a R * dist q r^3

theorem cubic_step : cubic_step_stmt := by
  intro S I _ _ _ D a C R h he ha ho q r hr
  by_cases eq : q = r
  · simp [eq]
  let t := dist q r
  have ht : 0 < t := dist_pos.mpr eq
  have e : 0 ≤ R := (dist_nonneg.trans hr)
  have v : 0 < 1+R := by linarith
  let u := t/(1+R)
  have hu : 0 < u := div_pos ht v
  have hu' : u ≤ 1 := (div_le_iff₀ v).mpr (by unfold t; linarith)
  have l : u ≤ t := (div_le_iff₀ v).mpr (by nlinarith)
  have low : 0 ≤ C*t-deficit C u*t/4 := by
    have b := mul_le_mul_of_nonneg_right (deficit_cap C u h.1 hu.le hu').2 ht.le
    nlinarith [h.1]
  have k (j : S) : |boltz (q j)-boltz (r j)| ≤ C*t-deficit C u*t/4 :=
    soft_finite_radius _ _ _ _ _ _ h hu hu' l (row_le q r j)
  apply (backup_distance S I D boltz q r a _ ha ho low k).trans
  change mix a t (D.β*(C*t-deficit C u*t/4)) ≤ t-damping C D.β a R*t^3
  have w : 0 < C+1 := by linarith [h.1]
  have d : a*D.β*deficit C u*t/4 = damping C D.β a R*t^3 := by
    unfold damping deficit u
    field_simp
  unfold mix
  linarith only [d,mul_le_mul_of_nonneg_right he (mul_nonneg ha ht.le)]

def inverse_square_stmt : Prop :=
  ∀ (d w k : ℝ), 0 ≤ d → 0 ≤ w → 0 ≤ k → w ≤ d-k*d^3 →
    w^2+2*k*d^2*w^2 ≤ d^2

theorem inverse_square : inverse_square_stmt := by
  intro d w k hd hw hk hb
  by_cases z : d = 0
  · subst d
    simp at hb
    rw [le_antisymm hb hw]
    norm_num
  have e := lt_of_le_of_ne hd (Ne.symm z)
  have r : k*d^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ e
    linarith
  have t := pow_le_pow_left₀ hw hb 2
  have v := mul_le_mul_of_nonneg_left t (show 0 ≤ 1+2*k*d^2 by positivity)
  have s := mul_nonneg (show 0 ≤ k^2*d^6 by positivity) (show 0 ≤ 3-2*k*d^2 by linarith)
  linarith only [v,s]

def algebraic_decay_stmt : Prop :=
  ∀ (d : ℕ → ℝ) (k : ℝ), (∀ n, 0 ≤ d n) → 0 ≤ k →
    (∀ n, d (n+1) ≤ d n-k*(d n)^3) →
    ∀ n : ℕ, (d n)^2 * (1+2*k*n*(d 0)^2) ≤ (d 0)^2

theorem algebraic_decay : algebraic_decay_stmt := by
  intro d k hd hk h n
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := h n
    rcases (hd n).eq_or_lt with e|e
    · rw [← e] at h'
      simp at h'
      rw [le_antisymm h' (hd _)]
      simp [sq_nonneg]
    have b := inverse_square _ _ _ (hd n) (hd (n+1)) hk h'
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos e)
    push_cast
    linarith only [mul_le_mul_of_nonneg_right ih (sq_nonneg (d (n+1))),
      mul_le_mul_of_nonneg_right b (sq_nonneg (d 0))]

def critical_rate_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] [Nonempty I] (D : Law S I)
    (a C : ℝ), Peak ((Fintype.card I:ℝ)-1) C → D.β*C ≤ 1 → 0 < D.β → 0 < a → a ≤ 1 →
    ∀ (q r : S → I → ℝ),
    let T := iterateQ D boltz a
    let k := damping C D.β a (dist q r)
    0 < k ∧ ∀ n : ℕ, (dist (T^[n] q) (T^[n] r))^2 *
      (1+2*k*n*(dist q r)^2) ≤ (dist q r)^2

theorem critical_rate : critical_rate_stmt := by
  intro S I _ _ _ D a C h he hp ha ho q r T k
  have w : 0 < C-1 := sub_pos.mpr h.1
  have v : 0 < C+1 := by linarith
  have z : 0 < k := by unfold k damping; positivity
  let d := fun n : ℕ => dist (T^[n] q) (T^[n] r)
  have step (n : ℕ) (hn : d n ≤ dist q r) : d (n+1) ≤ d n-k*(d n)^3 := by
    unfold d
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact cubic_step _ _ D a C _ h he ha.le ho _ _ hn
  have bound (n : ℕ) : d n ≤ dist q r := by
    induction n with
    | zero => exact le_rfl
    | succ j ih =>
      have l : 0 ≤ d j := dist_nonneg
      exact (step j ih).trans ((sub_le_self _ (by positivity)).trans ih)
  exact ⟨z,algebraic_decay d k (fun _ => dist_nonneg) z.le (fun j => step j (bound j))⟩

def cubic_residual_stmt : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] [Nonempty I] (D : Law S I)
    (a C R : ℝ), Peak ((Fintype.card I:ℝ)-1) C → D.β*C ≤ 1 → 0 ≤ a → a ≤ 1 →
    ∀ (q r : S → I → ℝ), dist q r ≤ R →
    damping C D.β a R * (dist q r)^3 ≤
      dist q (iterateQ D boltz a q) + dist r (iterateQ D boltz a r)

theorem cubic_residual : cubic_residual_stmt := by
  intro S I _ _ _ D a C R h he ha ho q r hr
  let T := iterateQ D boltz a
  have b := cubic_step _ _ D a C R h he ha ho q r hr
  have u := dist_triangle q (T q) r
  have v := dist_triangle (T q) (T r) r
  rw [dist_comm (T r) r] at v
  unfold T at u v
  linarith

def leadMass (m : ℕ) (z t : ℝ) := prob (line (lead m z) (switchSign m) t) none

def tangent (m : ℕ) (z t : ℝ) :=
  let p := leadMass m z t
  2*p-1 + 2*(z+2*t)*p*(1-p)

def bending (m : ℕ) (z t : ℝ) :=
  let p := leadMass m z t
  4*p*(1-p)*(2-(z+2*t)*(2*p-1))

lemma switch_sum (m : ℕ) (g : Actions m → ℝ) :
    ∑ i, g i*switchSign m i = 2*g none - ∑ i, g i := by
  simp only [Fintype.sum_option,switchSign,mul_one,mul_neg,sum_neg_distrib]
  ring

def lead_rate_stmt : Prop :=
  ∀ (m : ℕ) (z t : ℝ),
    HasDerivAt (leadMass m z) (2*leadMass m z t*(1-leadMass m z t)) t

theorem lead_rate : lead_rate_stmt := by
  intro m z t
  have h := policy_derivative _ (lead m z) (switchSign m) none t
  rw [along,switch_sum,simplex,switchSign] at h
  convert h using 1
  unfold leadMass
  ring

def lead_bounds_stmt : Prop :=
  ∀ (m : ℕ) (z t : ℝ), 0 < leadMass m z t ∧ leadMass m z t ≤ 1 ∧
    4*leadMass m z t*(1-leadMass m z t) ≤ 1

theorem lead_bounds : lead_bounds_stmt := by
  intro m z t
  let q := line (lead m z) (switchSign m) t
  have s : prob q none ≤ 1 :=
    (single_le_sum (s := univ) (f := prob q) (fun i _ => (prob_pos q i).le)
      (mem_univ none)).trans_eq (simplex q)
  exact ⟨prob_pos _ _,s,by nlinarith [sq_nonneg (2*leadMass m z t-1)]⟩

def tangent_rate_stmt : Prop :=
  ∀ (m : ℕ) (z t : ℝ), HasDerivAt (curve m z) (tangent m z t) t

theorem tangent_rate : tangent_rate_stmt := by
  intro m z t
  let q := line (lead m z) (switchSign m) t
  have e : boltz q = prob q none*(z+2*t)-t := by
    have b : boltz q = ∑ i, prob q i*lead m z i + t*(∑ i, prob q i*switchSign m i) := by
      simp only [boltz,moment,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [q,line]
      ring
    rw [b,switch_sum,simplex]
    simp [Fintype.sum_option,lead]
    ring
  have u : sensitivity q (switchSign m) = tangent m z t := by
    rw [sensitivity,switch_sum,score_total,score,e]
    change 2*(prob q none*(1+(z+t*1)-(prob q none*(z+2*t)-t)))-1 =
      2*prob q none-1+2*(z+2*t)*prob q none*(1-prob q none)
    ring
  rw [← u]
  exact boltzmann_rate _ _ _ _

def bending_rate_stmt : Prop :=
  ∀ (m : ℕ) (z t : ℝ), HasDerivAt (tangent m z) (bending m z t) t

theorem bending_rate : bending_rate_stmt := by
  intro m z t
  have h := lead_rate m z t
  have u := ((hasDerivAt_id' t).const_mul 2).const_add z
  have r := ((h.const_mul 2).sub_const 1).add
    ((((u.const_mul 2).mul h).mul (h.const_sub 1)))
  convert r using 1
  unfold bending
  simp only [Pi.mul_apply]
  ring

lemma intermediate_abs (f f' : ℝ → ℝ) (h : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
    ∃ s, |s| ≤ |t| ∧ |f t-f 0| = |f' s| * |t| := by
  have v (x y : ℝ) (u : x < y) :
      ∃ z ∈ Set.Ioo x y, |f y-f x| = |f' z| * |y-x| := by
    obtain ⟨z,hz,b⟩ := exists_hasDerivAt_eq_slope f f' u
      (fun r _ => (h r).continuousAt.continuousWithinAt) (fun r _ => h r)
    exact ⟨z,hz,by rw [← (eq_div_iff (sub_pos.mpr u).ne').mp b,abs_mul]⟩
  rcases lt_trichotomy t 0 with a|a|a
  · obtain ⟨s,hs,e⟩ := v t 0 a
    rw [abs_sub_comm,zero_sub,abs_neg] at e
    exact ⟨s,by rw [abs_of_neg hs.2,abs_of_neg a]; linarith [hs.1],e⟩
  · exact ⟨0,by simp [a]⟩
  · obtain ⟨s,hs,e⟩ := v 0 t a
    rw [sub_zero] at e
    exact ⟨s,by rw [abs_of_pos hs.1,abs_of_pos a]; exact hs.2.le,e⟩

def probability_lip_stmt : Prop :=
  ∀ (m : ℕ) (z t : ℝ), |leadMass m z t-peakProb m z| ≤ |t|/2

theorem probability_lip : probability_lip_stmt := by
  intro m z t
  obtain ⟨s,_,u⟩ := intermediate_abs _ _ (lead_rate m z) t
  obtain ⟨a,b,c⟩ := lead_bounds m z s
  have y : leadMass m z 0 = peakProb m z := by rw [leadMass,line_zero,peakProb]
  rw [← y,u,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr b))]
  linarith only [mul_le_mul_of_nonneg_right c (abs_nonneg t)]

def bending_limit_stmt : Prop :=
  ∀ (m : ℕ) (C t : ℝ), Peak m C → |bending m (2*C) t| ≤ (2*C+2)*|t|

theorem bending_limit : bending_limit_stmt := by
  intro m C t h
  let p := leadMass m (2*C) t
  let p₀ := peakProb m (2*C)
  obtain ⟨a,b,c⟩ := lead_bounds m (2*C) t
  have u : 0 < C := by linarith [h.1]
  have e : 2-(2*C+2*t)*(2*p-1) = -4*C*(p-p₀)-2*t*(2*p-1) := by
    unfold p₀
    linarith only [extremal_probability m C h]
  have l : |2*p-1| ≤ 1 := abs_le.mpr ⟨by unfold p; linarith,by unfold p; linarith⟩
  have v := probability_lip m (2*C) t
  change |4*p*(1-p)*(2-(2*C+2*t)*(2*p-1))| ≤ _
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by unfold p; positivity) (sub_nonneg.mpr b))]
  apply (mul_le_of_le_one_left (abs_nonneg _) c).trans
  rw [e]
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_neg,abs_of_pos u,abs_of_pos (show (0:ℝ)<4 by norm_num),
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  change |p-p₀| ≤ _ at v
  linarith only [mul_le_mul_of_nonneg_left l (abs_nonneg t),
    mul_le_mul_of_nonneg_left v u.le]

def tangent_deficit_stmt : Prop :=
  ∀ (m : ℕ) (C t : ℝ), Peak m C → |tangent m (2*C) t-C| ≤ (2*C+2)*|t|^2

theorem tangent_deficit : tangent_deficit_stmt := by
  intro m C t h
  have z := (tangent_rate m (2*C) 0).unique (peak_curve m C h)
  obtain ⟨s,hs,e⟩ := intermediate_abs _ _ (bending_rate m (2*C)) t
  rw [z] at e
  rw [e,pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((bending_limit m C s h).trans
    (mul_le_mul_of_nonneg_left hs (by linarith [h.1]))) (abs_nonneg t)

def near_peak_stmt : Prop :=
  ∀ (m : ℕ) (C t : ℝ), Peak m C →
    |curve m (2*C) t-curve m (2*C) 0-C*t| ≤ (2*C+2)*|t|^3

theorem near_peak : near_peak_stmt := by
  intro m C t h
  let f := curve m (2*C)
  have a (x : ℝ) : HasDerivAt (fun u => f u-C*u) (tangent m (2*C) x-C) x := by
    have k := (tangent_rate m (2*C) x).sub ((hasDerivAt_id' x).const_mul C)
    rw [mul_one] at k
    exact k
  obtain ⟨s,hs,e⟩ := intermediate_abs _ _ a t
  simp only [mul_zero,sub_zero] at e
  rw [sub_right_comm,show curve m (2*C) t-C*t-curve m (2*C) 0 =
    (f t-C*t)-f 0 from rfl,e,pow_succ _ 2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((tangent_deficit m C s h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs 2)
      (by linarith [h.1]))) (abs_nonneg t)

def critical_defect_stmt : Prop :=
  ∀ (m : ℕ) (β C t : ℝ), Peak m C → 0 < β → β*C = 1 →
    |β*calcGap (curve m (2*C)) t-t| ≤ β*(2*C+2)*|t|^3

theorem critical_defect : critical_defect_stmt := by
  intro m β C t h hb he
  have x := near_peak m C t h
  have y := near_peak m C (-t) h
  rw [abs_neg] at y
  obtain ⟨p,q⟩ := abs_le.mp x
  obtain ⟨r,s⟩ := abs_le.mp y
  have z := congrArg (fun u => u*t) he
  change β*C*t = 1*t at z
  rw [abs_le,calcGap]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p hb.le,mul_le_mul_of_nonneg_left s hb.le,z]
  · linarith only [mul_le_mul_of_nonneg_left q hb.le,mul_le_mul_of_nonneg_left r hb.le,z]

def critical_gap_stmt : Prop :=
  ∀ (m : ℕ) (β C t : ℝ), Peak m C → 0 < β → β*C = 1 →
    |β*calcGap (curve m (2*C)) t| ≤ |t|

theorem critical_gap : critical_gap_stmt := by
  intro m β C t h hb he
  have hl := (boltzmann_sharp m C C h).mpr le_rfl
  let q := lead m (2*C)
  let v := switchSign m
  have a := hl (line q v (-t)) (line q v t) (2*|t|) (by positivity) (by
    intro i
    rw [show line q v t i-line q v (-t) i = 2*t*v i by unfold line; ring]
    cases i <;> simp [v,switchSign,abs_mul])
  change |curve m (2*C) t-curve m (2*C) (-t)| ≤ _ at a
  rw [abs_mul,abs_of_pos hb,calcGap,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left a hb.le,congrArg (fun x => x*|t|) he]

lemma peak_ray (m : ℕ) (C : ℝ) :
    ray boltz (lead m (2*C)) (stayFirst m) = curve m (2*C) := by
  have e : signs (stayFirst m) = switchSign m := by
    funext i
    cases i <;> rfl
  unfold ray curve
  rw [e]

def profile_separation_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (a : I → ℝ) (p : I → Bool) (M N d e : ℝ),
    |d-e| ≤ dist (profile a p M d) (profile a p N e)

theorem profile_separation : profile_separation_stmt := by
  intro I _ u a p M N d e
  obtain ⟨i⟩ := u
  have x := abs_le.mp (row_le (profile a p M d) (profile a p N e) true i)
  have y := abs_le.mp (row_le (profile a p M d) (profile a p N e) false i)
  cases hi : p i <;> simp only [profile,line,signs,hi,Bool.false_eq_true,if_true,if_false] at x y <;>
    rw [abs_le] <;> constructor <;> linarith

def profile_exact_stmt : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (a : I → ℝ) (p : I → Bool) (M d e : ℝ),
    dist (profile a p M d) (profile a p M e) = |d-e|

theorem profile_exact : profile_exact_stmt := by
  intro I _ _ a p M d e
  refine le_antisymm ?_ (profile_separation _ _ _ _ _ _ _)
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro s
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro i
  rw [Real.dist_eq]
  cases s <;> cases x : p i <;> simp [profile,line,signs,x] <;>
    rw [show -d+e = -(d-e) by ring,abs_neg]

def sharp_residual_stmt : Prop :=
  ∀ (m : ℕ) (β C : ℝ), Peak m C → 0 < β → β*C = 1 →
    ∃ (D : Law Bool (Actions m)) (z : Bool → Actions m → ℝ),
      D.β = β ∧ iterateQ D boltz 1 z = z ∧
      ∀ d : ℝ, 0 < d → ∃ q, d ≤ dist q z ∧
        dist (iterateQ D boltz 1 q) q ≤ β*(2*C+2)*d^3

theorem sharp_residual : sharp_residual_stmt := by
  intro m β C h hb he
  let a := lead m (2*C)
  let p := stayFirst m
  let g := curve m (2*C)
  let M := stationaryMean β g
  have hi : β < 1 := by nlinarith [h.1]
  let D := testLaw a p β false hb.le hi
  have v (d : ℝ) : iterateQ D boltz 1 (profile a p (M d) d) =
      profile a p (M d) (β*calcGap g d) := by
    unfold D
    rw [exact_two_state,twin_step _ _ _ _ _ _ _ _ (soft_shift _),if_neg (by decide : ¬ false = true)]
    rw [show ray boltz a p = g from peak_ray m C,mean_fixed β g d hi]
  refine ⟨D,profile a p (M 0) 0,rfl,?_,?_⟩
  · rw [v,gap_zero,mul_zero]
  intro d hd
  refine ⟨profile a p (M d) d,?_,?_⟩
  · simpa only [sub_zero,abs_of_pos hd] using profile_separation _ a p (M d) (M 0) d 0
  · rw [v,profile_exact]
    simpa only [abs_of_pos hd] using critical_defect m β C d h hb he

def slow_step_stmt : Prop :=
  ∀ d w k : ℝ, 0 ≤ k → k*|d|^2 ≤ 1/2 → |w| ≤ |d| →
    |w+d| ≤ k*|d|^3 → |d| ≤ |w-d| ∧ |d|^2 ≤ |w|^2 + 8*k*|w|^2*|d|^2

theorem slow_step : slow_step_stmt := by
  intro d w k hk hd hw he
  have u : |w+d| ≤ |d|/2 := by
    apply he.trans
    linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg d)]
  have l := abs_sub (w+d) (w-d)
  rw [show w+d-(w-d) = 2*d by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at l
  refine ⟨by linarith [abs_nonneg d],?_⟩
  have v : |d| ≤ |w+d|+|w| := by
    have a := abs_sub (w+d) w
    rwa [add_sub_cancel_left] at a
  have x : |d|^2 ≤ 4*|w|^2 := by nlinarith [abs_nonneg d]
  have j : |d|-|w| ≤ k*|d|^3 := by linarith
  have ab := mul_le_mul j (show |d|+|w| ≤ 2*|d| by linarith)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  linarith only [ab,mul_le_mul_of_nonneg_left x (show 0 ≤ k*|d|^2 by positivity)]

lemma slow_next (d w k b n : ℝ) (hd : 0 ≤ d)
    (a : d^2 ≤ w^2 + 8*k*w^2*d^2) (c : b^2 ≤ d^2*(1+8*k*n*b^2)) :
    b^2 ≤ w^2*(1+8*k*(n+1)*b^2) := by
  rcases hd.eq_or_lt with z|z
  · rw [← z] at c
    have t : b = 0 := by nlinarith [sq_nonneg b]
    simp [t,sq_nonneg]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos z)
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg b),
    mul_le_mul_of_nonneg_right c (sq_nonneg w)]

def sharp_critical_rate_stmt : Prop :=
  ∀ (m : ℕ) (β C : ℝ), Peak m C → 0 < β → β*C = 1 →
    ∃ (D : Law Bool (Actions m)) (q : Bool → Actions m → ℝ) (b : ℝ),
      D.β = β ∧ 0 < b ∧ ∀ n : ℕ, let T := iterateQ D boltz 1
      b^2 ≤ (dist (T^[n+1] q) (T^[n] q))^2 * (1+8*(β*(2*C+2))*n*b^2)

theorem sharp_critical_rate : sharp_critical_rate_stmt := by
  intro m β C h hb he
  let k := β*(2*C+2)
  have hk : 0 < k := mul_pos hb (by linarith [h.1])
  let b := 1/(2*k+1)
  have bp : 0 < b := by unfold b; positivity
  have small : k*b^2 ≤ 1/2 := by
    have v : 0 < 2*k+1 := by positivity
    unfold b
    field_simp
    nlinarith [sq_nonneg k]
  let a := lead m (2*C)
  let p := stayFirst m
  let g := curve m (2*C)
  have hi : β < 1 := by nlinarith [h.1]
  let D := testLaw a p β true hb.le hi
  let T := iterateQ D boltz 1
  let q := profile a p 0 b
  let next := fun d => -(β*calcGap g d)
  have t (M d : ℝ) : T (profile a p M d) =
      profile a p (β*(M+calcMean g d)) (next d) := by
    unfold T D
    rw [exact_two_state,twin_step _ _ _ _ _ _ _ _ (soft_shift _),if_pos rfl]
    rw [show ray boltz a p = g from peak_ray m C]
  have x (d : ℝ) : |next d| ≤ |d| := by
    rw [show next d = -(β*calcGap (curve m (2*C)) d) from rfl,abs_neg]
    exact critical_gap m β C d h hb he
  have y (d : ℝ) (hd : |d| ≤ b) :
      |d| ≤ |next d-d| ∧ |d|^2 ≤ |next d|^2+8*k*|next d|^2*|d|^2 := by
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg d) hd 2) hk.le
    apply slow_step d _ k hk.le (e.trans small) (x d)
    rw [show next d+d = -(β*calcGap g d-d) by unfold next; ring,abs_neg]
    exact critical_defect m β C d h hb he
  have traj (n : ℕ) : ∃ M d : ℝ, T^[n] q = profile a p M d ∧ |d| ≤ b ∧
      b^2 ≤ |d|^2*(1+8*k*n*b^2) := by
    induction n with
    | zero => exact ⟨0,b,rfl,by simp [abs_of_pos bp]⟩
    | succ n ih =>
      obtain ⟨M,d,e,hd,hs⟩ := ih
      refine ⟨β*(M+calcMean g d),next d,?_,(x d).trans hd,?_⟩
      · rw [Function.iterate_succ_apply',e,t]
      · rw [Nat.cast_succ]
        exact slow_next _ _ _ _ _ (abs_nonneg d) (y d hd).2 hs
  refine ⟨D,q,b,rfl,bp,?_⟩
  intro n
  obtain ⟨M,d,e,hd,hs⟩ := traj n
  change b^2 ≤ dist (T^[n+1] q) (T^[n] q)^2 * (1+8*k*n*b^2)
  rw [Function.iterate_succ_apply',e,t]
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (abs_nonneg d)
    ((y d hd).1.trans (profile_separation _ _ _ _ _ _ _)) _

end

end Collapse

-- Public statement comparisons and dependency reports.
example : Collapse.tied_derivatives_stmt := Collapse.tied_derivatives
#print axioms Collapse.tied_derivatives
example : Collapse.fast_return_stmt := Collapse.fast_return
#print axioms Collapse.fast_return
example : Collapse.sigmoid_dynamics_stmt := Collapse.sigmoid_dynamics
#print axioms Collapse.sigmoid_dynamics
example : Collapse.tail_coefficients_stmt := Collapse.tail_coefficients
#print axioms Collapse.tail_coefficients
example : Collapse.sigmoid_tail_stmt := Collapse.sigmoid_tail
#print axioms Collapse.sigmoid_tail
example : Collapse.saturation_step_stmt := Collapse.saturation_step
#print axioms Collapse.saturation_step
example : Collapse.row_monotone_stmt := Collapse.row_monotone
#print axioms Collapse.row_monotone
example : Collapse.exponential_clock_stmt := Collapse.exponential_clock
#print axioms Collapse.exponential_clock
example : Collapse.loewner_path_stmt := Collapse.loewner_path
#print axioms Collapse.loewner_path
example : Collapse.row_bound_stmt := Collapse.row_bound
#print axioms Collapse.row_bound
example : Collapse.sufficient_visits_stmt := Collapse.sufficient_visits
#print axioms Collapse.sufficient_visits
example : Collapse.directional_collapse_stmt := Collapse.directional_collapse
#print axioms Collapse.directional_collapse
example : Collapse.reversal_derivative_stmt := Collapse.reversal_derivative
#print axioms Collapse.reversal_derivative
example : Collapse.reversal_gain_stmt := Collapse.reversal_gain
#print axioms Collapse.reversal_gain
example : Collapse.reversal_window_stmt := Collapse.reversal_window
#print axioms Collapse.reversal_window
example : Collapse.reversal_passage_stmt := Collapse.reversal_passage
#print axioms Collapse.reversal_passage
example : Collapse.passage_split_stmt := Collapse.passage_split
#print axioms Collapse.passage_split
example : Collapse.floor_limit_stmt := Collapse.floor_limit
#print axioms Collapse.floor_limit
example : Collapse.reversal_asymptotic_stmt := Collapse.reversal_asymptotic
#print axioms Collapse.reversal_asymptotic
example : Collapse.tail_constants_stmt := Collapse.tail_constants
#print axioms Collapse.tail_constants
example : Collapse.isolated_upper_stmt := Collapse.isolated_upper
#print axioms Collapse.isolated_upper
example : Collapse.clock_squeeze_stmt := Collapse.clock_squeeze
#print axioms Collapse.clock_squeeze
example : Collapse.isolated_limit_stmt := Collapse.isolated_limit
#print axioms Collapse.isolated_limit
example : Collapse.isolated_clock_stmt := Collapse.isolated_clock
#print axioms Collapse.isolated_clock
example : Collapse.isolated_curvature_stmt := Collapse.isolated_curvature
#print axioms Collapse.isolated_curvature
example : Collapse.residual_step_stmt := Collapse.residual_step
#print axioms Collapse.residual_step
example : Collapse.ordered_product_stmt := Collapse.ordered_product
#print axioms Collapse.ordered_product
example : Collapse.nonlinear_td_window_stmt := Collapse.nonlinear_td_window
#print axioms Collapse.nonlinear_td_window
example : Collapse.shifted_criterion_stmt := Collapse.shifted_criterion
#print axioms Collapse.shifted_criterion
example : Collapse.singular_slow_stmt := Collapse.singular_slow
#print axioms Collapse.singular_slow
example : Collapse.singular_fast_stmt := Collapse.singular_fast
#print axioms Collapse.singular_fast
example : Collapse.drift_budget_stmt := Collapse.drift_budget
#print axioms Collapse.drift_budget
example : Collapse.projection_threshold_stmt := Collapse.projection_threshold
#print axioms Collapse.projection_threshold
example : Collapse.tube_bound_stmt := Collapse.tube_bound
#print axioms Collapse.tube_bound
example : Collapse.two_sided_test_stmt := Collapse.two_sided_test
#print axioms Collapse.two_sided_test
example : Collapse.nonnormal_witness_stmt := Collapse.nonnormal_witness
#print axioms Collapse.nonnormal_witness
example : Collapse.repair_form_stmt := Collapse.repair_form
#print axioms Collapse.repair_form
example : Collapse.repair_feasible_stmt := Collapse.repair_feasible
#print axioms Collapse.repair_feasible
example : Collapse.repair_trace_stmt := Collapse.repair_trace
#print axioms Collapse.repair_trace
example : Collapse.repair_min_cost_stmt := Collapse.repair_min_cost
#print axioms Collapse.repair_min_cost
example : Collapse.repair_injective_stmt := Collapse.repair_injective
#print axioms Collapse.repair_injective
example : Collapse.repair_min_channels_stmt := Collapse.repair_min_channels
#print axioms Collapse.repair_min_channels
example : Collapse.gram_image_stmt := Collapse.gram_image
#print axioms Collapse.gram_image
example : Collapse.exact_readout_stmt := Collapse.exact_readout
#print axioms Collapse.exact_readout
example : Collapse.interpolation_iff_stmt := Collapse.interpolation_iff
#print axioms Collapse.interpolation_iff
example : Collapse.mix_difference_stmt := Collapse.mix_difference
#print axioms Collapse.mix_difference
example : Collapse.target_residual_stmt := Collapse.target_residual
#print axioms Collapse.target_residual
example : Collapse.target_pair_stmt := Collapse.target_pair
#print axioms Collapse.target_pair
example : Collapse.weighted_window_stmt := Collapse.weighted_window
#print axioms Collapse.weighted_window
example : Collapse.coverage_window_stmt := Collapse.coverage_window
#print axioms Collapse.coverage_window
example : Collapse.alternating_reward_stmt := Collapse.alternating_reward
#print axioms Collapse.alternating_reward
example : Collapse.peak_existence_stmt := Collapse.peak_existence
#print axioms Collapse.peak_existence
example : Collapse.peak_order_stmt := Collapse.peak_order
#print axioms Collapse.peak_order
example : Collapse.peak_unique_stmt := Collapse.peak_unique
#print axioms Collapse.peak_unique
example : Collapse.slope_defect_stmt := Collapse.slope_defect
#print axioms Collapse.slope_defect
example : Collapse.slope_cap_stmt := Collapse.slope_cap
#print axioms Collapse.slope_cap
example : Collapse.moment_ceiling_stmt := Collapse.moment_ceiling
#print axioms Collapse.moment_ceiling
example : Collapse.moment_floor_stmt := Collapse.moment_floor
#print axioms Collapse.moment_floor
example : Collapse.corner_dual_stmt := Collapse.corner_dual
#print axioms Collapse.corner_dual
example : Collapse.corner_test_stmt := Collapse.corner_test
#print axioms Collapse.corner_test
example : Collapse.score_split_stmt := Collapse.score_split
#print axioms Collapse.score_split
example : Collapse.corner_bound_stmt := Collapse.corner_bound
#print axioms Collapse.corner_bound
example : Collapse.soft_gradient_stmt := Collapse.soft_gradient
#print axioms Collapse.soft_gradient
example : Collapse.policy_derivative_stmt := Collapse.policy_derivative
#print axioms Collapse.policy_derivative
example : Collapse.boltzmann_rate_stmt := Collapse.boltzmann_rate
#print axioms Collapse.boltzmann_rate
example : Collapse.soft_lipschitz_stmt := Collapse.soft_lipschitz
#print axioms Collapse.soft_lipschitz
example : Collapse.extremal_probability_stmt := Collapse.extremal_probability
#print axioms Collapse.extremal_probability
example : Collapse.extremal_score_stmt := Collapse.extremal_score
#print axioms Collapse.extremal_score
example : Collapse.peak_curve_stmt := Collapse.peak_curve
#print axioms Collapse.peak_curve
example : Collapse.boltzmann_sharp_stmt := Collapse.boltzmann_sharp
#print axioms Collapse.boltzmann_sharp
example : Collapse.gap_rate_stmt := Collapse.gap_rate
#print axioms Collapse.gap_rate
example : Collapse.gap_root_stmt := Collapse.gap_root
#print axioms Collapse.gap_root
example : Collapse.soft_shift_stmt := Collapse.soft_shift
#print axioms Collapse.soft_shift
example : Collapse.soft_average_stmt := Collapse.soft_average
#print axioms Collapse.soft_average
example : Collapse.twin_step_stmt := Collapse.twin_step
#print axioms Collapse.twin_step
example : Collapse.gap_identifiable_stmt := Collapse.gap_identifiable
#print axioms Collapse.gap_identifiable
example : Collapse.pitchfork_stmt := Collapse.pitchfork
#print axioms Collapse.pitchfork
example : Collapse.unstable_feedback_stmt := Collapse.unstable_feedback
#print axioms Collapse.unstable_feedback
example : Collapse.supercritical_stmt := Collapse.supercritical
#print axioms Collapse.supercritical
example : Collapse.soft_analytic_stmt := Collapse.soft_analytic
#print axioms Collapse.soft_analytic
example : Collapse.no_affine_extremum_stmt := Collapse.no_affine_extremum
#print axioms Collapse.no_affine_extremum
example : Collapse.strict_feedback_stmt := Collapse.strict_feedback
#print axioms Collapse.strict_feedback
example : Collapse.minimal_residual_stmt := Collapse.minimal_residual
#print axioms Collapse.minimal_residual
example : Collapse.strict_orbit_stmt := Collapse.strict_orbit
#print axioms Collapse.strict_orbit
example : Collapse.strict_stability_stmt := Collapse.strict_stability
#print axioms Collapse.strict_stability
example : Collapse.stochastic_backup_stmt := Collapse.stochastic_backup
#print axioms Collapse.stochastic_backup
example : Collapse.control_invariant_stmt := Collapse.control_invariant
#print axioms Collapse.control_invariant
example : Collapse.backup_distance_stmt := Collapse.backup_distance
#print axioms Collapse.backup_distance
example : Collapse.stable_feedback_stmt := Collapse.stable_feedback
#print axioms Collapse.stable_feedback
example : Collapse.critical_included_stmt := Collapse.critical_included
#print axioms Collapse.critical_included
example : Collapse.synchronous_rate_stmt := Collapse.synchronous_rate
#print axioms Collapse.synchronous_rate
example : Collapse.exact_two_state_stmt := Collapse.exact_two_state
#print axioms Collapse.exact_two_state
example : Collapse.feedback_boundary_stmt := Collapse.feedback_boundary
#print axioms Collapse.feedback_boundary
example : Collapse.mixed_shift_stmt := Collapse.mixed_shift
#print axioms Collapse.mixed_shift
example : Collapse.mixed_average_stmt := Collapse.mixed_average
#print axioms Collapse.mixed_average
example : Collapse.mixed_analytic_stmt := Collapse.mixed_analytic
#print axioms Collapse.mixed_analytic
example : Collapse.mixed_sensitivity_stmt := Collapse.mixed_sensitivity
#print axioms Collapse.mixed_sensitivity
example : Collapse.mixed_derivative_stmt := Collapse.mixed_derivative
#print axioms Collapse.mixed_derivative
example : Collapse.mixed_corner_stmt := Collapse.mixed_corner
#print axioms Collapse.mixed_corner
example : Collapse.band_corners_stmt := Collapse.band_corners
#print axioms Collapse.band_corners
example : Collapse.band_lipschitz_stmt := Collapse.band_lipschitz
#print axioms Collapse.band_lipschitz
example : Collapse.mixed_corner_derivative_stmt := Collapse.mixed_corner_derivative
#print axioms Collapse.mixed_corner_derivative
example : Collapse.forced_corner_stmt := Collapse.forced_corner
#print axioms Collapse.forced_corner
example : Collapse.sparse_partition_stmt := Collapse.sparse_partition
#print axioms Collapse.sparse_partition
example : Collapse.sparse_moment_stmt := Collapse.sparse_moment
#print axioms Collapse.sparse_moment
example : Collapse.sparse_corner_stmt := Collapse.sparse_corner
#print axioms Collapse.sparse_corner
example : Collapse.sparse_limit_stmt := Collapse.sparse_limit
#print axioms Collapse.sparse_limit
example : Collapse.reachable_band_stmt := Collapse.reachable_band
#print axioms Collapse.reachable_band
example : Collapse.band_equivalent_stmt := Collapse.band_equivalent
#print axioms Collapse.band_equivalent
example : Collapse.exploration_lower_stmt := Collapse.exploration_lower
#print axioms Collapse.exploration_lower
example : Collapse.exploration_threshold_stmt := Collapse.exploration_threshold
#print axioms Collapse.exploration_threshold
example : Collapse.minimum_exploration_stmt := Collapse.minimum_exploration
#print axioms Collapse.minimum_exploration
example : Collapse.excess_endpoint_stmt := Collapse.excess_endpoint
#print axioms Collapse.excess_endpoint
example : Collapse.finite_corner_stmt := Collapse.finite_corner
#print axioms Collapse.finite_corner
example : Collapse.logistic_move_stmt := Collapse.logistic_move
#print axioms Collapse.logistic_move
example : Collapse.logistic_separation_stmt := Collapse.logistic_separation
#print axioms Collapse.logistic_separation
example : Collapse.quadratic_score_deficit_stmt := Collapse.quadratic_score_deficit
#print axioms Collapse.quadratic_score_deficit
example : Collapse.quarter_gain_stmt := Collapse.quarter_gain
#print axioms Collapse.quarter_gain
example : Collapse.soft_finite_radius_stmt := Collapse.soft_finite_radius
#print axioms Collapse.soft_finite_radius
example : Collapse.cubic_step_stmt := Collapse.cubic_step
#print axioms Collapse.cubic_step
example : Collapse.inverse_square_stmt := Collapse.inverse_square
#print axioms Collapse.inverse_square
example : Collapse.algebraic_decay_stmt := Collapse.algebraic_decay
#print axioms Collapse.algebraic_decay
example : Collapse.critical_rate_stmt := Collapse.critical_rate
#print axioms Collapse.critical_rate
example : Collapse.cubic_residual_stmt := Collapse.cubic_residual
#print axioms Collapse.cubic_residual
example : Collapse.lead_rate_stmt := Collapse.lead_rate
#print axioms Collapse.lead_rate
example : Collapse.lead_bounds_stmt := Collapse.lead_bounds
#print axioms Collapse.lead_bounds
example : Collapse.tangent_rate_stmt := Collapse.tangent_rate
#print axioms Collapse.tangent_rate
example : Collapse.bending_rate_stmt := Collapse.bending_rate
#print axioms Collapse.bending_rate
example : Collapse.probability_lip_stmt := Collapse.probability_lip
#print axioms Collapse.probability_lip
example : Collapse.bending_limit_stmt := Collapse.bending_limit
#print axioms Collapse.bending_limit
example : Collapse.tangent_deficit_stmt := Collapse.tangent_deficit
#print axioms Collapse.tangent_deficit
example : Collapse.near_peak_stmt := Collapse.near_peak
#print axioms Collapse.near_peak
example : Collapse.critical_defect_stmt := Collapse.critical_defect
#print axioms Collapse.critical_defect
example : Collapse.critical_gap_stmt := Collapse.critical_gap
#print axioms Collapse.critical_gap
example : Collapse.profile_separation_stmt := Collapse.profile_separation
#print axioms Collapse.profile_separation
example : Collapse.profile_exact_stmt := Collapse.profile_exact
#print axioms Collapse.profile_exact
example : Collapse.sharp_residual_stmt := Collapse.sharp_residual
#print axioms Collapse.sharp_residual
example : Collapse.slow_step_stmt := Collapse.slow_step
#print axioms Collapse.slow_step
example : Collapse.sharp_critical_rate_stmt := Collapse.sharp_critical_rate
#print axioms Collapse.sharp_critical_rate

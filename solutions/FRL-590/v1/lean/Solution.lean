import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import Mathlib.Analysis.SpecialFunctions.Exponential

set_option autoImplicit false
namespace FrontierRL.HiddenRank

open Real
noncomputable section

-- The trial counts and reports have the original Poisson and binary laws.
def mass (r : ℝ) (k : ℕ) := Real.exp (-r) * (r^k / (k.factorial : ℝ))

def repeatMass (r : ℝ) := Real.exp (-r) * (r^2/2)

theorem mass_two (r : ℝ) : mass r 2 = repeatMass r := by
  norm_num [mass, repeatMass, Nat.factorial]

theorem mass_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ mass r k := by
  unfold mass
  positivity

def binary (m : ℝ) (f : ℝ → ℝ) := (1+m)/2*f 1 + (1-m)/2*f (-1)

def readPair (r m : ℝ) (f : ℝ → ℝ) :=
  ∑' n : ℕ, mass r n *
    if n = 2 then binary m (fun a => binary m fun b => f (a*b)) else f 0

theorem mass_sum (r : ℝ) : HasSum (mass r) 1 := by
  have hx := NormedSpace.expSeries_div_hasSum_exp ℝ r
  rw [← Real.exp_eq_exp_ℝ] at hx
  have h := hx.mul_left (Real.exp (-r))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

theorem repeat_le {r : ℝ} (hr : 0 ≤ r) : repeatMass r ≤ 1 := by
  have h := mass_sum r
  rw [← mass_two]
  exact (h.summable.le_tsum 2 (fun n _ => mass_nonneg hr n)).trans_eq h.tsum_eq

theorem repeat_positive {r : ℝ} (hr : 0 < r) : 0 < repeatMass r := by
  unfold repeatMass
  positivity

theorem repeat_lower {r : ℝ} (hr : r ≤ 1) : r^2/6 ≤ repeatMass r := by
  have h : 5/6 ≤ Real.exp (-r/6) := by linarith [Real.add_one_le_exp (-r/6)]
  have he := pow_le_pow_left₀ (by norm_num) h 6
  rw [← Real.exp_nat_mul, show (↑(6:ℕ) : ℝ)*(-r/6) = -r by norm_num; ring] at he
  unfold repeatMass
  have hb : 1/3 ≤ Real.exp (-r) := by linarith
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg r)]

theorem readPair_eq (r m : ℝ) (f : ℝ → ℝ) :
    readPair r m f = (1-repeatMass r)*f 0 + repeatMass r*binary (m^2) f := by
  have hx := ((mass_sum r).mul_right (f 0)).add
    (hasSum_ite_eq (2:ℕ) (mass r 2*(binary (m^2) f-f 0)))
  have he : 1*f 0+mass r 2*(binary (m^2) f-f 0) =
      (1-repeatMass r)*f 0+repeatMass r*binary (m^2) f := by rw [mass_two]; ring
  rw [he] at hx
  apply HasSum.tsum_eq
  apply hx.congr_fun
  intro n
  by_cases hn : n = 2
  · subst n
    simp only [if_true, binary, one_mul, neg_mul, mul_one, neg_neg]
    ring
  simp [hn]

-- Expectations of the finite-valued statistics retained after reading counts.
structure Law where
  eval : (ℝ → ℝ) → ℝ
  const : ∀ c, eval (fun _ => c) = c
  linear : ∀ (a b : ℝ) (f g : ℝ → ℝ),
    eval (fun x => a*f x+b*g x) = a*eval f+b*eval g
  mono : ∀ {f g : ℝ → ℝ}, (∀ x, f x ≤ g x) → eval f ≤ eval g

def mean (A : Law) := A.eval fun x => x
def variance (A : Law) := A.eval (fun x => x^2) - (mean A)^2

theorem eval_add (A : Law) (f g : ℝ → ℝ) :
    A.eval (fun x => f x+g x) = A.eval f + A.eval g := by
  simpa using A.linear 1 1 f g

theorem eval_mul (A : Law) (c : ℝ) (f : ℝ → ℝ) :
    A.eval (fun x => c*f x) = c*A.eval f := by
  simpa using A.linear c 0 f f

theorem eval_id_mul (A : Law) (c : ℝ) :
    A.eval (HMul.hMul c : ℝ → ℝ) = c*A.eval (fun x => x) := eval_mul A c (fun x => x)

theorem center_variance (A : Law) :
    A.eval (fun x => (x-mean A)^2) = variance A := by
  have hi (x : ℝ) : (x-mean A)^2 = x^2 + (-2*mean A)*x + (mean A)^2 := by ring
  simp only [hi, eval_add, eval_id_mul, A.const, variance]
  unfold mean
  ring

theorem variance_nonneg (A : Law) : 0 ≤ variance A := by
  rw [← center_variance]
  exact le_trans (A.const 0).symm.le (A.mono (fun _ => sq_nonneg _))

def constant : Law where
  eval f := f 0
  const _ := rfl
  linear _ _ _ _ := rfl
  mono h := h 0

def combine (A B : Law) (c : ℝ) : Law where
  eval f := A.eval (fun x => B.eval fun y => f (x+c*y))
  const t := by simp only [B.const, A.const]
  linear a b f g := by simp only [B.linear, A.linear]
  mono h := A.mono (fun _ => B.mono (fun _ => h _))

theorem combine_mean (A B : Law) (c : ℝ) :
    mean (combine A B c) = mean A+c*mean B := by
  simp only [mean, combine, eval_add, eval_id_mul, A.const, B.const]

theorem combine_variance (A B : Law) (c : ℝ) :
    variance (combine A B c) = variance A+c^2*variance B := by
  have he (x y : ℝ) : (x+c*y)^2 = x^2 + (2*c*x)*y + c^2*y^2 := by ring
  unfold variance
  rw [combine_mean]
  simp only [combine, he, eval_add, eval_mul, eval_id_mul, A.const, B.const]
  have hi (x : ℝ) : 2*c*x*B.eval (fun y => y) = (2*c*mean B)*x := by unfold mean; ring
  simp only [hi, eval_id_mul, mean]
  ring

theorem binary_mono {m : ℝ} (hm : m^2 ≤ 1) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    binary (m^2) f ≤ binary (m^2) g := by
  unfold binary
  exact add_le_add (mul_le_mul_of_nonneg_left (h 1) (by positivity))
    (mul_le_mul_of_nonneg_left (h (-1)) (by linarith))

def cell {r : ℝ} (hr : 0 < r) (m : ℝ) (hm : m^2 ≤ 1) : Law where
  eval := readPair r m
  const t := by rw [readPair_eq]; unfold binary; ring
  linear a b f g := by simp only [readPair_eq, binary]; ring
  mono h := by
    rw [readPair_eq, readPair_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.mpr (repeat_le hr.le)))
      (mul_le_mul_of_nonneg_left (binary_mono hm h) (repeat_positive hr).le)

theorem cell_mean {r : ℝ} (hr : 0 < r) (m : ℝ) (hm : m^2 ≤ 1) :
    mean (cell hr m hm) = repeatMass r * m^2 := by
  simp only [mean, cell, readPair_eq, binary]
  ring

theorem cell_variance {r : ℝ} (hr : 0 < r) (m : ℝ) (hm : m^2 ≤ 1) :
    variance (cell hr m hm) ≤ repeatMass r := by
  have he : (cell hr m hm).eval (fun x => x^2) = repeatMass r := by
    simp only [cell, readPair_eq, binary]
    ring
  unfold variance
  rw [he]
  exact sub_le_self _ (sq_nonneg _)

structure Item where
  a : ℝ
  b : ℝ
  truth : ℝ
  a0 : 0 ≤ a
  a1 : a ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1
  sign : truth^2 = 1

theorem row_bound {a t : ℝ} (ht : t^2 = 1) (ha : 0 ≤ a) (hu : a ≤ 1) :
    (t*a)^2 ≤ 1 := by
  rw [mul_pow, ht, one_mul]
  nlinarith

def trial {r : ℝ} (hr : 0 < r) (i : Item) :=
  combine (cell hr (i.truth*i.a) (row_bound i.sign i.a0 i.a1))
    (cell hr (i.truth*i.b) (row_bound i.sign i.b0 i.b1)) (-1)

theorem trial_mean {r : ℝ} (hr : 0 < r) (i : Item) :
    mean (trial hr i) = repeatMass r*(i.a^2-i.b^2) := by
  rw [trial, combine_mean, cell_mean, cell_mean, mul_pow, mul_pow, i.sign]
  ring

theorem trial_variance {r : ℝ} (hr : 0 < r) (i : Item) :
    variance (trial hr i) ≤ 2*repeatMass r := by
  rw [trial, combine_variance]
  norm_num
  exact (add_le_add (cell_variance _ _ _) (cell_variance _ _ _)).trans_eq (two_mul _).symm

def experiment {r : ℝ} (hr : 0 < r) : List Item → Law
  | [] => constant
  | i::t => combine (trial hr i) (experiment hr t) 1

def distance : List Item → ℝ
  | [] => 0
  | i::t => (i.a-i.b)^2 + distance t

def direction : List Item → ℝ
  | [] => 0
  | i::t => (i.a^2-i.b^2) + direction t

theorem experiment_mean {r : ℝ} (hr : 0 < r) (t : List Item) :
    mean (experiment hr t) = repeatMass r * direction t := by
  induction t with
  | nil => simp [experiment, mean, constant, direction]
  | cons i t ih =>
    rw [experiment, combine_mean, trial_mean, ih, direction]
    ring

theorem experiment_variance {r : ℝ} (hr : 0 < r) (t : List Item) :
    variance (experiment hr t) ≤ 2*repeatMass r*t.length := by
  induction t with
  | nil => simp [experiment, variance, mean, constant]
  | cons i t ih =>
    rw [experiment, combine_variance, List.length_cons, Nat.cast_succ]
    linarith only [trial_variance hr i, ih]

theorem distance_nonnegative (t : List Item) : 0 ≤ distance t := by
  induction t with
  | nil => exact le_rfl
  | cons i t ih => exact add_nonneg (sq_nonneg _) ih

def first (t : List Item) := ∀ i ∈ t, i.b ≤ i.a
def second (t : List Item) := ∀ i ∈ t, i.a ≤ i.b

theorem first_direction {t : List Item} (h : first t) : distance t ≤ direction t := by
  induction t with
  | nil => exact le_rfl
  | cons i t ih =>
    have hi := h i (by simp)
    have hm := mul_nonneg i.b0 (sub_nonneg.mpr hi)
    exact add_le_add (show (i.a-i.b)^2 ≤ i.a^2-i.b^2 by linarith only [hm])
      (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem second_direction {t : List Item} (h : second t) : distance t ≤ -direction t := by
  induction t with
  | nil => simp [distance, direction]
  | cons i t ih =>
    have hi := h i (by simp)
    have hm := mul_nonneg i.a0 (sub_nonneg.mpr hi)
    rw [direction, neg_add]
    exact add_le_add (show (i.a-i.b)^2 ≤ -(i.a^2-i.b^2) by linarith only [hm])
      (ih fun j hj => h j (List.mem_cons_of_mem i hj))

-- The decision uses only the observed difference in the two sums of products.
def pickFirst (z : ℝ) : Bool := decide (0 ≤ z)

def loss (t : List Item) (z : ℝ) :=
  if pickFirst z = pickFirst (direction t) then 0 else 2*distance t

theorem loss_first {t : List Item} (h : first t) (z : ℝ) :
    loss t z = if 0 ≤ z then 0 else 2*distance t := by
  have hh := (distance_nonnegative t).trans (first_direction h)
  simp [loss, pickFirst, hh]

theorem loss_second {t : List Item} (h : second t) (z : ℝ) :
    loss t z = if 0 ≤ z then 2*distance t else 0 := by
  have hd := distance_nonnegative t
  have he := second_direction h
  by_cases ht : 0 ≤ direction t
  · have hu : distance t = 0 := by linarith
    simp [loss, hu]
  simp [loss, pickFirst, ht]
  split_ifs <;> linarith

theorem loss_deviation {r : ℝ} (hr : 0 < r) {t : List Item} (h : first t ∨ second t)
    (z : ℝ) : repeatMass r * loss t z ≤ 2*|z-mean (experiment hr t)| := by
  rw [experiment_mean]
  have hp := (repeat_positive hr).le
  rcases h with hf | hs
  · rw [loss_first hf]
    split
    · rw [mul_zero]; positivity
    · linarith [mul_le_mul_of_nonneg_left (first_direction hf) hp,
        neg_le_abs (z-repeatMass r*direction t)]
  · rw [loss_second hs]
    split
    · linarith [mul_le_mul_of_nonneg_left (second_direction hs) hp,
        le_abs_self (z-repeatMass r*direction t)]
    · rw [mul_zero]; positivity

theorem square_mean (A : Law) (f : ℝ → ℝ) :
    (A.eval f)^2 ≤ A.eval (fun z => (f z)^2) := by
  have h (z : ℝ) : 2*A.eval f*f z ≤ (f z)^2+(A.eval f)^2 := by
    linarith [sq_nonneg (f z-A.eval f)]
  have he := A.mono h
  rw [eval_mul, eval_add, A.const] at he
  linarith only [he]

def risk {r : ℝ} (hr : 0 < r) (t : List Item) :=
  (experiment hr t).eval (loss t)

theorem risk_moment {r : ℝ} (hr : 0 < r) {t : List Item} (h : first t ∨ second t) :
    repeatMass r * (risk hr t)^2 ≤ 8*t.length := by
  have hp := repeat_positive hr
  have hm (z : ℝ) : (repeatMass r)^2 * (loss t z)^2 ≤
      4 * (z-mean (experiment hr t))^2 := by
    have hg : 0 ≤ loss t z := by
      unfold loss
      split
      · exact le_rfl
      exact mul_nonneg (by norm_num) (distance_nonnegative t)
    have hs := pow_le_pow_left₀ (mul_nonneg hp.le hg) (loss_deviation hr h z) 2
    rw [mul_pow, mul_pow (2:ℝ), sq_abs] at hs
    linarith only [hs]
  have hE := (experiment hr t).mono hm
  rw [eval_mul, eval_mul, center_variance] at hE
  have he := mul_le_mul_of_nonneg_left (square_mean (experiment hr t) (loss t))
    (sq_nonneg (repeatMass r))
  unfold risk
  apply le_of_mul_le_mul_left _ hp
  linarith only [hE, he, experiment_variance hr t]

theorem sparse_risk {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) {t : List Item}
    (h : first t ∨ second t) :
    (r*risk hr t)^2 ≤ 48*t.length := by
  have he := mul_le_mul_of_nonneg_right (repeat_lower hu) (sq_nonneg (risk hr t))
  linarith only [he, risk_moment hr h]

theorem sparse_rate {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) {t : List Item}
    (h : first t ∨ second t) :
    risk hr t ≤ √(48*t.length)/r := by
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  exact (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sparse_risk hr hu h))

-- For every fixed positive intensity, a single data-only decision rule
-- satisfies a uniform little-o bound over all ordered rows and all signs.
theorem uniform_sublinear {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t : List Item, N ≤ t.length → (first t ∨ second t) →
      risk hr t < ε*t.length := by
  have hp := repeat_positive hr
  obtain ⟨N, hN⟩ := exists_nat_gt (8/(repeatMass r * ε^2))
  refine ⟨N, fun t ht h => ?_⟩
  have hg := hN.trans_le (show (N:ℝ) ≤ t.length by exact_mod_cast ht)
  have ht0 := lt_trans (by positivity : (0:ℝ) < 8/(repeatMass r * ε^2)) hg
  have hb := (div_lt_iff₀ (show 0 < repeatMass r * ε^2 by positivity)).mp hg
  have hs := mul_lt_mul_of_pos_right hb ht0
  have hu := risk_moment hr h
  by_contra! he
  have hf := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ε*t.length) he 2
  linarith only [hs, hu, mul_le_mul_of_nonneg_left hf hp.le]

theorem sparse_small_ratio {r ε : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hε : 0 < ε)
    {t : List Item} (h : first t ∨ second t)
    (hsize : 48 < r^2*ε^2*t.length) : risk hr t < ε*t.length := by
  have ht : 0 < (t.length : ℝ) := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ r^2*ε^2) he]
  by_contra! he
  have hv := mul_le_mul_of_nonneg_left he hr.le
  have hf := pow_le_pow_left₀ (by positivity) hv 2
  linarith only [hf, mul_lt_mul_of_pos_right hsize ht, sparse_risk hr hu h]

-- A lower bound for tests allowed to use the entire binary report history.
-- The count is the length of a cell's response word. A true bit denotes +1.
abbrev Word := List Bool

def fair : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (fair n (fun w => f (true::w)) + fair n (fun w => f (false::w)))/2

def odds (m : ℝ) : Word → ℝ
  | [] => 1
  | true::w => (1+m)*odds m w
  | false::w => (1-m)*odds m w

def mixed (z : ℝ) (w : Word) := (odds z w + odds (-z) w)/2

theorem fair_mono (n : ℕ) {f g : Word → ℝ} (h : ∀ x, f x ≤ g x) :
    fair n f ≤ fair n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [fair, fair]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih (fun _ => h _)) (ih (fun _ => h _))) (by norm_num)

theorem fair_const (n : ℕ) (c : ℝ) : fair n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fair, ih]; ring

theorem fair_add (n : ℕ) (f g : Word → ℝ) :
    fair n (fun w => f w+g w) = fair n f + fair n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [fair, ih]; ring

theorem fair_scale (n : ℕ) (c : ℝ) (f : Word → ℝ) :
    fair n (fun w => c*f w) = c*fair n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [fair, ih]; ring

theorem odds_nonneg {m : ℝ} (hl : -1 ≤ m) (hu : m ≤ 1) (w : Word) :
    0 ≤ odds m w := by
  induction w with
  | nil => exact zero_le_one
  | cons b w ih =>
    cases b <;> exact mul_nonneg (by linarith) ih

theorem mixed_nonneg {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (w : Word) : 0 ≤ mixed z w := by
  exact div_nonneg (add_nonneg (odds_nonneg (by linarith) hu w)
    (odds_nonneg (by linarith) (by linarith) w)) (by norm_num)

theorem fair_odds (n : ℕ) (z : ℝ) : fair n (odds z) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fair, odds, fair_scale, ih]; ring

theorem fair_mixed (n : ℕ) (z : ℝ) : fair n (mixed z) = 1 := by
  have he : mixed z = fun w => (1/2)*(odds z w+odds (-z) w) := by
    funext w; unfold mixed; ring
  rw [he, fair_scale, fair_add, fair_odds, fair_odds]
  norm_num

theorem fair_product (n : ℕ) (z y : ℝ) :
    fair n (fun w => odds z w * odds y w) = (1+z*y)^n := by
  induction n with
  | zero => simp [fair, odds]
  | succ n ih =>
    have he (c d : ℝ) (w : Word) :
        c*odds z w*(d*odds y w) = (c*d)*(odds z w*odds y w) := by ring
    simp only [fair, odds, he, fair_scale, ih]
    rw [pow_succ]
    ring

theorem fair_square (n : ℕ) (z : ℝ) :
    fair n (fun w => mixed z w ^ 2) = (1/2)*((1+z^2)^n+(1-z^2)^n) := by
  have he (w : Word) : mixed z w ^ 2 =
      (1/4)*((odds z w * odds z w + odds (-z) w * odds (-z) w) +
        2*(odds z w * odds (-z) w)) := by
    unfold mixed; ring
  simp only [he, fair_scale, fair_add, fair_product, mul_neg]
  rw [← pow_two, ← sub_eq_add_neg]
  ring

def average (r : ℝ) (g : Word → ℝ) := ∑' n : ℕ, mass r n * fair n g

theorem poisson_power (r z : ℝ) :
    HasSum (fun n : ℕ => mass r n*(1+z)^n) (Real.exp (r*z)) := by
  have hx := NormedSpace.expSeries_div_hasSum_exp ℝ (r*(1+z))
  rw [← Real.exp_eq_exp_ℝ] at hx
  have h := hx.mul_left (Real.exp (-r))
  rw [← Real.exp_add, show -r+r*(1+z)=r*z by ring] at h
  apply h.congr_fun
  intro n
  rw [mass, mul_pow]
  ring

theorem poisson_second (r z : ℝ) :
    HasSum (fun n => mass r n*fair n (fun w => mixed z w ^ 2)) (cosh (r*z^2)) := by
  have h := ((poisson_power r (z^2)).add (poisson_power r (-(z^2)))).mul_left (1/2)
  rw [cosh_eq]
  rw [mul_neg] at h
  rw [show (Real.exp (r*z^2)+Real.exp (-(r*z^2)))/2 =
    1/2*(Real.exp (r*z^2)+Real.exp (-(r*z^2))) by ring]
  apply h.congr_fun
  intro n
  rw [fair_square, sub_eq_add_neg]
  ring

def quadratic (a b c t : ℝ) := a*t^2+b*t+c

theorem quad_sum (r z a b c : ℝ) :
    HasSum (fun n => mass r n*fair n (fun w => quadratic a b c (mixed z w)))
      (a*cosh (r*z^2) + b + c) := by
  have h := (((poisson_second r z).mul_left a).add ((mass_sum r).mul_left b)).add
    ((mass_sum r).mul_left c)
  simp only [mul_one] at h
  apply h.congr_fun
  intro n
  simp only [quadratic, fair_add, fair_scale, fair_const, fair_mixed]
  ring

theorem compare_average {r z p q a b c : ℝ} (hr : 0 ≤ r) (g : Word → ℝ)
    (hn : ∀ w, 0 ≤ g w)
    (hl : ∀ w, quadratic a b c (mixed z w) ≤ g w)
    (hu : ∀ w, g w ≤ p * mixed z w + q) :
    0 ≤ average r g ∧ average r g ≤ p+q ∧
      a*cosh (r*z^2)+b+c ≤ average r g := by
  have hx : HasSum (fun n => mass r n*fair n (fun w => p*mixed z w + q)) (p+q) := by
    have h := (mass_sum r).mul_right (p+q)
    rw [one_mul] at h
    simpa only [fair_add, fair_scale, fair_const, fair_mixed, mul_one] using h
  have h0 (n : ℕ) : 0 ≤ mass r n*fair n g :=
    mul_nonneg (mass_nonneg hr _) (le_trans (fair_const n 0).symm.le (fair_mono n hn))
  have he (n : ℕ) :
      mass r n*fair n g ≤ mass r n*fair n (fun w => p*mixed z w+q) :=
    mul_le_mul_of_nonneg_left (fair_mono n hu) (mass_nonneg hr _)
  have hg := Summable.of_nonneg_of_le h0 he hx.summable
  have hq := quad_sum r z a b c
  unfold average
  refine ⟨tsum_nonneg h0, (hg.tsum_le_tsum he hx.summable).trans_eq hx.tsum_eq, ?_⟩
  exact hq.tsum_eq.symm.trans_le (hq.summable.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (fair_mono n hl) (mass_nonneg hr n)) hg)

-- The sum of the two testing errors from a state with unnormalized
-- hypothesis weights p and q. A and B control future second moments.
def envelope (A B p q : ℝ) := (p+q)/2 - (1+A*p^2+B*q^2-2*p*q)/4

def bounds (A B p q x : ℝ) := 0 ≤ x ∧ x ≤ p+q ∧ envelope A B p q ≤ x

theorem bounds_swap {A B p q x : ℝ} (h : bounds A B p q x) :
    bounds B A q p x := by
  unfold bounds envelope at *
  exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

theorem integrate_bound {r z A B p q : ℝ} (hr : 0 ≤ r) (g : Word → ℝ)
    (h : ∀ w, bounds A B (p*mixed z w) q (g w)) :
    bounds (A*cosh (r*z^2)) B p q (average r g) := by
  let a := -(A*p^2)/4
  let b := (p+p*q)/2
  let c := q/2-(1+B*q^2)/4
  have hl (w : Word) : quadratic a b c (mixed z w) ≤ g w := by
    refine le_trans (le_of_eq ?_) (h w).2.2
    unfold quadratic envelope a b c
    ring
  have he := compare_average hr g (fun w => (h w).1) hl (fun w => (h w).2.1)
  refine ⟨he.1, he.2.1, le_trans (le_of_eq ?_) he.2.2⟩
  unfold envelope a b c
  ring

theorem terminal_bound {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t) (hu : t ≤ 1) :
    bounds 1 1 p q (p*t+q*(1-t)) := by
  have he : 0 ≤ 1-t := by linarith
  unfold bounds envelope
  refine ⟨by positivity, ?_, ?_⟩
  · linarith only [mul_nonneg hp he, mul_nonneg hq ht]
  · have h1 := mul_nonneg ht (sq_nonneg (p-q+1))
    have h2 := mul_nonneg he (sq_nonneg (p-q-1))
    linarith only [h1, h2]

-- e(data) is the probability of choosing the second row. With the first row
-- active the error is e, with the second row active it is 1-e. In each pair,
-- the uninformed row is independent of the shared truth sign and the other row.
abbrev Data := List (Word × Word)

def errors (r z : ℝ) : ℕ → (Data → ℝ) → ℝ → ℝ → ℝ
  | 0, e, p, q => p*e [] + q*(1-e [])
  | d+1, e, p, q =>
      average r fun a => average r fun b =>
        errors r z d (fun l => e ((a,b)::l)) (p*mixed z a) (q*mixed z b)

theorem testing_bound {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (hu : z ≤ 1)
    (d : ℕ) (e : Data → ℝ) (he : ∀ l, 0 ≤ e l ∧ e l ≤ 1)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    bounds (cosh (r*z^2)^d) (cosh (r*z^2)^d) p q (errors r z d e p q) := by
  induction d generalizing e p q with
  | zero =>
    rw [pow_zero, errors]
    exact terminal_bound hp hq (he _).1 (he _).2
  | succ d ih =>
    rw [pow_succ, errors]
    apply integrate_bound hr
    intro a
    apply bounds_swap
    apply integrate_bound hr
    intro b
    apply bounds_swap
    exact ih _ (fun l => he ((a,b)::l)) (mul_nonneg hp (mixed_nonneg hz hu a))
      (mul_nonneg hq (mixed_nonneg hz hu b))

theorem equal_prior_errors {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) (hu : z ≤ 1)
    (d : ℕ) (e : Data → ℝ) (he : ∀ l, 0 ≤ e l ∧ e l ≤ 1)
    (hF : cosh (r*z^2)^d ≤ 4/3) :
    1/4 ≤ errors r z d e 1 1 / 2 := by
  have hh := (testing_bound hr hz hu d e he (p := 1) (q := 1)
    (by norm_num) (by norm_num)).2.2
  unfold envelope at hh
  linarith only [hh, hF]

theorem cosh_factor {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1-x^2)*cosh x ≤ 1 := by
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  have hq := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hp
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hq
  rw [Real.cosh_eq]
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hq (show 0 ≤ 1+x by linarith)]

theorem moment_budget {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x)
    (h : (d:ℝ)*x^2 ≤ 1/4) : cosh x^d ≤ 4/3 := by
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hx1 : x^2 ≤ 1/4 :=
    (le_mul_of_one_le_left (sq_nonneg x) hd1).trans h
  have hy := cosh_factor hx (by nlinarith)
  have hp := pow_le_pow_left₀
    (mul_nonneg (by linarith : 0 ≤ 1-x^2) (Real.cosh_pos x).le) hy d
  rw [mul_pow, one_pow] at hp
  have hl : 3/4 ≤ (1-x^2)^d := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith) d)
  linarith only [hp, mul_le_mul_of_nonneg_right hl (pow_nonneg (Real.cosh_pos x).le d)]

def bayesLoss (r z : ℝ) (d : ℕ) (e : Data → ℝ) :=
  2*d*z^2 * (errors r z d e 1 1 / 2)

theorem rank_floor {d : ℕ} (hd : 1 ≤ d) {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hu : z ≤ 1) (h : (d:ℝ)*(r*z^2)^2 ≤ 1/4)
    (e : Data → ℝ) (he : ∀ l, 0 ≤ e l ∧ e l ≤ 1) :
    d*z^2/2 ≤ bayesLoss r z d e := by
  have hT := equal_prior_errors hr hz hu d e he (moment_budget hd (by positivity) h)
  unfold bayesLoss
  linarith only [mul_le_mul_of_nonneg_left hT (show 0 ≤ 2*(d:ℝ)*z^2 by positivity)]

-- The same prior works against every randomized decision rule,
-- including rules that see every repetition and each cell count.
theorem poisson_lower {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧
      ∀ e : Data → ℝ, (∀ l, 0 ≤ e l ∧ e l ≤ 1) →
        min (d:ℝ) (√d/r)/4 ≤ bayesLoss r z d e := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  let D := min (d:ℝ) (√d/r)
  have hD : 0 < D := lt_min hp (by positivity)
  have h1 : D ≤ d := min_le_left _ _
  have h2 : D*r ≤ √d := (le_div_iff₀ hr).mp (min_le_right _ _)
  let z := √(D/(2*d))
  have hz : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have he : 2*d*z^2 = D := by
    unfold z
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hu : z ≤ 1 := by
    have hf : z^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*(d:ℝ) by positivity)
      linarith only [he, h1, hp]
    nlinarith
  have hb : (d:ℝ)*(r*z^2)^2 ≤ 1/4 := by
    rw [← he] at h2
    have hi := pow_le_pow_left₀ (by positivity) h2 2
    rw [Real.sq_sqrt hp.le] at hi
    apply le_of_mul_le_mul_left _ hp
    linarith only [hi]
  refine ⟨z, hz, hu, fun e he' => ?_⟩
  change D/4 ≤ _
  linarith only [he, rank_floor hd hr.le hz.le hu hb e he']

theorem trivial_cap {r : ℝ} (hr : 0 < r) (t : List Item) :
    risk hr t ≤ 2*t.length := by
  have hD (l : List Item) : distance l ≤ l.length := by
    induction l with
    | nil => simp [distance]
    | cons i l ih =>
      rw [distance, List.length_cons, Nat.cast_succ]
      have hl : -1 ≤ i.a-i.b := by linarith [i.a0,i.b1]
      have hu : i.a-i.b ≤ 1 := by linarith [i.a1,i.b0]
      nlinarith
  unfold risk
  refine le_trans ((experiment hr t).mono (g := fun _ => 2*t.length) ?_) ((experiment hr t).const _).le
  intro z
  unfold loss
  split
  · positivity
  linarith only [hD t]

-- Link the likelihood experiment to the raw responses.
def responses (m : ℝ) : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => (1+m)/2 * responses m k (fun w => f (true::w)) +
      (1-m)/2 * responses m k (fun w => f (false::w))

theorem word_likelihood (k : ℕ) (m : ℝ) (f : Word → ℝ) :
    responses m k f = fair k (fun w => odds m w * f w) := by
  induction k generalizing f with
  | zero => simp [responses, fair, odds]
  | succ k ih =>
    have hx (a b c : ℝ) : a*b*c = a*(b*c) := mul_assoc _ _ _
    simp only [responses, ih, fair, odds]
    simp only [hx, fair_scale]
    ring

theorem hidden_sign_likelihood (k : ℕ) (z : ℝ) (f : Word → ℝ) :
    (responses z k f + responses (-z) k f)/2 =
      fair k (fun w => mixed z w * f w) := by
  have he (w : Word) : mixed z w * f w =
      (1/2)*(odds z w*f w + odds (-z) w*f w) := by unfold mixed; ring
  simp only [word_likelihood, he, fair_scale, fair_add]
  ring

theorem uninformative_row (k : ℕ) (f : Word → ℝ) : responses 0 k f = fair k f := by
  have he (w : Word) : odds 0 w = 1 := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [odds, ih]
  simp only [word_likelihood, he, one_mul]

end

-- Target comparisons and dependency checks.
example : ∀ (r : ℝ), mass r 2 = repeatMass r := FrontierRL.HiddenRank.mass_two
#print axioms FrontierRL.HiddenRank.mass_two
example : ∀ {r : ℝ} (_hr : 0 ≤ r) (k : ℕ), 0 ≤ mass r k := FrontierRL.HiddenRank.mass_nonneg
#print axioms FrontierRL.HiddenRank.mass_nonneg
example : ∀ (r : ℝ), HasSum (mass r) 1 := FrontierRL.HiddenRank.mass_sum
#print axioms FrontierRL.HiddenRank.mass_sum
example : ∀ {r : ℝ} (_hr : 0 ≤ r), repeatMass r ≤ 1 := FrontierRL.HiddenRank.repeat_le
#print axioms FrontierRL.HiddenRank.repeat_le
example : ∀ {r : ℝ} (_hr : 0 < r), 0 < repeatMass r := FrontierRL.HiddenRank.repeat_positive
#print axioms FrontierRL.HiddenRank.repeat_positive
example : ∀ {r : ℝ} (_hr : r ≤ 1), r^2/6 ≤ repeatMass r := FrontierRL.HiddenRank.repeat_lower
#print axioms FrontierRL.HiddenRank.repeat_lower
example : ∀ (r m : ℝ) (f : ℝ → ℝ), readPair r m f = (1-repeatMass r)*f 0 + repeatMass r*binary (m^2) f := FrontierRL.HiddenRank.readPair_eq
#print axioms FrontierRL.HiddenRank.readPair_eq
example : ∀ (A : Law) (f g : ℝ → ℝ), A.eval (fun x => f x+g x) = A.eval f + A.eval g := FrontierRL.HiddenRank.eval_add
#print axioms FrontierRL.HiddenRank.eval_add
example : ∀ (A : Law) (c : ℝ) (f : ℝ → ℝ), A.eval (fun x => c*f x) = c*A.eval f := FrontierRL.HiddenRank.eval_mul
#print axioms FrontierRL.HiddenRank.eval_mul
example : ∀ (A : Law) (c : ℝ), A.eval (HMul.hMul c : ℝ → ℝ) = c*A.eval (fun x => x) := FrontierRL.HiddenRank.eval_id_mul
#print axioms FrontierRL.HiddenRank.eval_id_mul
example : ∀ (A : Law), A.eval (fun x => (x-mean A)^2) = variance A := FrontierRL.HiddenRank.center_variance
#print axioms FrontierRL.HiddenRank.center_variance
example : ∀ (A : Law), 0 ≤ variance A := FrontierRL.HiddenRank.variance_nonneg
#print axioms FrontierRL.HiddenRank.variance_nonneg
example : ∀ (A B : Law) (c : ℝ), mean (combine A B c) = mean A+c*mean B := FrontierRL.HiddenRank.combine_mean
#print axioms FrontierRL.HiddenRank.combine_mean
example : ∀ (A B : Law) (c : ℝ), variance (combine A B c) = variance A+c^2*variance B := FrontierRL.HiddenRank.combine_variance
#print axioms FrontierRL.HiddenRank.combine_variance
example : ∀ {m : ℝ} (_hm : m^2 ≤ 1) {f g : ℝ → ℝ} (_h : ∀ x, f x ≤ g x), binary (m^2) f ≤ binary (m^2) g := FrontierRL.HiddenRank.binary_mono
#print axioms FrontierRL.HiddenRank.binary_mono
example : ∀ {r : ℝ} (hr : 0 < r) (m : ℝ) (hm : m^2 ≤ 1), mean (cell hr m hm) = repeatMass r * m^2 := FrontierRL.HiddenRank.cell_mean
#print axioms FrontierRL.HiddenRank.cell_mean
example : ∀ {r : ℝ} (hr : 0 < r) (m : ℝ) (hm : m^2 ≤ 1), variance (cell hr m hm) ≤ repeatMass r := FrontierRL.HiddenRank.cell_variance
#print axioms FrontierRL.HiddenRank.cell_variance
example : ∀ {a t : ℝ} (_ht : t^2 = 1) (_ha : 0 ≤ a) (_hu : a ≤ 1), (t*a)^2 ≤ 1 := FrontierRL.HiddenRank.row_bound
#print axioms FrontierRL.HiddenRank.row_bound
example : ∀ {r : ℝ} (hr : 0 < r) (i : Item), mean (trial hr i) = repeatMass r*(i.a^2-i.b^2) := FrontierRL.HiddenRank.trial_mean
#print axioms FrontierRL.HiddenRank.trial_mean
example : ∀ {r : ℝ} (hr : 0 < r) (i : Item), variance (trial hr i) ≤ 2*repeatMass r := FrontierRL.HiddenRank.trial_variance
#print axioms FrontierRL.HiddenRank.trial_variance
example : ∀ {r : ℝ} (hr : 0 < r) (t : List Item), mean (experiment hr t) = repeatMass r * direction t := FrontierRL.HiddenRank.experiment_mean
#print axioms FrontierRL.HiddenRank.experiment_mean
example : ∀ {r : ℝ} (hr : 0 < r) (t : List Item), variance (experiment hr t) ≤ 2*repeatMass r*t.length := FrontierRL.HiddenRank.experiment_variance
#print axioms FrontierRL.HiddenRank.experiment_variance
example : ∀ (t : List Item), 0 ≤ distance t := FrontierRL.HiddenRank.distance_nonnegative
#print axioms FrontierRL.HiddenRank.distance_nonnegative
example : ∀ {t : List Item} (_h : first t), distance t ≤ direction t := FrontierRL.HiddenRank.first_direction
#print axioms FrontierRL.HiddenRank.first_direction
example : ∀ {t : List Item} (_h : second t), distance t ≤ -direction t := FrontierRL.HiddenRank.second_direction
#print axioms FrontierRL.HiddenRank.second_direction
example : ∀ {t : List Item} (_h : first t) (z : ℝ), loss t z = if 0 ≤ z then 0 else 2*distance t := FrontierRL.HiddenRank.loss_first
#print axioms FrontierRL.HiddenRank.loss_first
example : ∀ {t : List Item} (_h : second t) (z : ℝ), loss t z = if 0 ≤ z then 2*distance t else 0 := FrontierRL.HiddenRank.loss_second
#print axioms FrontierRL.HiddenRank.loss_second
example : ∀ {r : ℝ} (hr : 0 < r) {t : List Item} (_h : first t ∨ second t) (z : ℝ), repeatMass r * loss t z ≤ 2*|z-mean (experiment hr t)| := FrontierRL.HiddenRank.loss_deviation
#print axioms FrontierRL.HiddenRank.loss_deviation
example : ∀ (A : Law) (f : ℝ → ℝ), (A.eval f)^2 ≤ A.eval (fun z => (f z)^2) := FrontierRL.HiddenRank.square_mean
#print axioms FrontierRL.HiddenRank.square_mean
example : ∀ {r : ℝ} (hr : 0 < r) {t : List Item} (_h : first t ∨ second t), repeatMass r * (risk hr t)^2 ≤ 8*t.length := FrontierRL.HiddenRank.risk_moment
#print axioms FrontierRL.HiddenRank.risk_moment
example : ∀ {r : ℝ} (hr : 0 < r) (_hu : r ≤ 1) {t : List Item} (_h : first t ∨ second t), (r*risk hr t)^2 ≤ 48*t.length := FrontierRL.HiddenRank.sparse_risk
#print axioms FrontierRL.HiddenRank.sparse_risk
example : ∀ {r : ℝ} (hr : 0 < r) (_hu : r ≤ 1) {t : List Item} (_h : first t ∨ second t), risk hr t ≤ √(48*t.length)/r := FrontierRL.HiddenRank.sparse_rate
#print axioms FrontierRL.HiddenRank.sparse_rate
example : ∀ {r : ℝ} (hr : 0 < r) {ε : ℝ} (_hε : 0 < ε), ∃ N : ℕ, ∀ t : List Item, N ≤ t.length → (first t ∨ second t) → risk hr t < ε*t.length := FrontierRL.HiddenRank.uniform_sublinear
#print axioms FrontierRL.HiddenRank.uniform_sublinear
example : ∀ {r ε : ℝ} (hr : 0 < r) (_hu : r ≤ 1) (_hε : 0 < ε) {t : List Item} (_h : first t ∨ second t) (_hsize : 48 < r^2*ε^2*t.length), risk hr t < ε*t.length := FrontierRL.HiddenRank.sparse_small_ratio
#print axioms FrontierRL.HiddenRank.sparse_small_ratio
example : ∀ (n : ℕ) {f g : Word → ℝ} (_h : ∀ x, f x ≤ g x), fair n f ≤ fair n g := FrontierRL.HiddenRank.fair_mono
#print axioms FrontierRL.HiddenRank.fair_mono
example : ∀ (n : ℕ) (c : ℝ), fair n (fun _ => c) = c := FrontierRL.HiddenRank.fair_const
#print axioms FrontierRL.HiddenRank.fair_const
example : ∀ (n : ℕ) (f g : Word → ℝ), fair n (fun w => f w+g w) = fair n f + fair n g := FrontierRL.HiddenRank.fair_add
#print axioms FrontierRL.HiddenRank.fair_add
example : ∀ (n : ℕ) (c : ℝ) (f : Word → ℝ), fair n (fun w => c*f w) = c*fair n f := FrontierRL.HiddenRank.fair_scale
#print axioms FrontierRL.HiddenRank.fair_scale
example : ∀ {m : ℝ} (_hl : -1 ≤ m) (_hu : m ≤ 1) (w : Word), 0 ≤ odds m w := FrontierRL.HiddenRank.odds_nonneg
#print axioms FrontierRL.HiddenRank.odds_nonneg
example : ∀ {z : ℝ} (_hz : 0 ≤ z) (_hu : z ≤ 1) (w : Word), 0 ≤ mixed z w := FrontierRL.HiddenRank.mixed_nonneg
#print axioms FrontierRL.HiddenRank.mixed_nonneg
example : ∀ (n : ℕ) (z : ℝ), fair n (odds z) = 1 := FrontierRL.HiddenRank.fair_odds
#print axioms FrontierRL.HiddenRank.fair_odds
example : ∀ (n : ℕ) (z : ℝ), fair n (mixed z) = 1 := FrontierRL.HiddenRank.fair_mixed
#print axioms FrontierRL.HiddenRank.fair_mixed
example : ∀ (n : ℕ) (z y : ℝ), fair n (fun w => odds z w * odds y w) = (1+z*y)^n := FrontierRL.HiddenRank.fair_product
#print axioms FrontierRL.HiddenRank.fair_product
example : ∀ (n : ℕ) (z : ℝ), fair n (fun w => mixed z w ^ 2) = (1/2)*((1+z^2)^n+(1-z^2)^n) := FrontierRL.HiddenRank.fair_square
#print axioms FrontierRL.HiddenRank.fair_square
example : ∀ (r z : ℝ), HasSum (fun n : ℕ => mass r n*(1+z)^n) (Real.exp (r*z)) := FrontierRL.HiddenRank.poisson_power
#print axioms FrontierRL.HiddenRank.poisson_power
example : ∀ (r z : ℝ), HasSum (fun n => mass r n*fair n (fun w => mixed z w ^ 2)) (cosh (r*z^2)) := FrontierRL.HiddenRank.poisson_second
#print axioms FrontierRL.HiddenRank.poisson_second
example : ∀ (r z a b c : ℝ), HasSum (fun n => mass r n*fair n (fun w => quadratic a b c (mixed z w))) (a*cosh (r*z^2) + b + c) := FrontierRL.HiddenRank.quad_sum
#print axioms FrontierRL.HiddenRank.quad_sum
example : ∀ {r z p q a b c : ℝ} (_hr : 0 ≤ r) (g : Word → ℝ) (_hn : ∀ w, 0 ≤ g w) (_hl : ∀ w, quadratic a b c (mixed z w) ≤ g w) (_hu : ∀ w, g w ≤ p * mixed z w + q), 0 ≤ average r g ∧ average r g ≤ p+q ∧ a*cosh (r*z^2)+b+c ≤ average r g := FrontierRL.HiddenRank.compare_average
#print axioms FrontierRL.HiddenRank.compare_average
example : ∀ {A B p q x : ℝ} (_h : bounds A B p q x), bounds B A q p x := FrontierRL.HiddenRank.bounds_swap
#print axioms FrontierRL.HiddenRank.bounds_swap
example : ∀ {r z A B p q : ℝ} (_hr : 0 ≤ r) (g : Word → ℝ) (_h : ∀ w, bounds A B (p*mixed z w) q (g w)), bounds (A*cosh (r*z^2)) B p q (average r g) := FrontierRL.HiddenRank.integrate_bound
#print axioms FrontierRL.HiddenRank.integrate_bound
example : ∀ {p q t : ℝ} (_hp : 0 ≤ p) (_hq : 0 ≤ q) (_ht : 0 ≤ t) (_hu : t ≤ 1), bounds 1 1 p q (p*t+q*(1-t)) := FrontierRL.HiddenRank.terminal_bound
#print axioms FrontierRL.HiddenRank.terminal_bound
example : ∀ {r z : ℝ} (_hr : 0 ≤ r) (_hz : 0 ≤ z) (_hu : z ≤ 1) (d : ℕ) (e : Data → ℝ) (_he : ∀ l, 0 ≤ e l ∧ e l ≤ 1) {p q : ℝ} (_hp : 0 ≤ p) (_hq : 0 ≤ q), bounds (cosh (r*z^2)^d) (cosh (r*z^2)^d) p q (errors r z d e p q) := FrontierRL.HiddenRank.testing_bound
#print axioms FrontierRL.HiddenRank.testing_bound
example : ∀ {r z : ℝ} (_hr : 0 ≤ r) (_hz : 0 ≤ z) (_hu : z ≤ 1) (d : ℕ) (e : Data → ℝ) (_he : ∀ l, 0 ≤ e l ∧ e l ≤ 1) (_hF : cosh (r*z^2)^d ≤ 4/3), 1/4 ≤ errors r z d e 1 1 / 2 := FrontierRL.HiddenRank.equal_prior_errors
#print axioms FrontierRL.HiddenRank.equal_prior_errors
example : ∀ {x : ℝ} (_hx : 0 ≤ x) (_hu : x ≤ 1), (1-x^2)*cosh x ≤ 1 := FrontierRL.HiddenRank.cosh_factor
#print axioms FrontierRL.HiddenRank.cosh_factor
example : ∀ {d : ℕ} (_hd : 1 ≤ d) {x : ℝ} (_hx : 0 ≤ x) (_h : (d:ℝ)*x^2 ≤ 1/4), cosh x^d ≤ 4/3 := FrontierRL.HiddenRank.moment_budget
#print axioms FrontierRL.HiddenRank.moment_budget
example : ∀ {d : ℕ} (_hd : 1 ≤ d) {r z : ℝ} (_hr : 0 ≤ r) (_hz : 0 ≤ z) (_hu : z ≤ 1) (_h : (d:ℝ)*(r*z^2)^2 ≤ 1/4) (e : Data → ℝ) (_he : ∀ l, 0 ≤ e l ∧ e l ≤ 1), d*z^2/2 ≤ bayesLoss r z d e := FrontierRL.HiddenRank.rank_floor
#print axioms FrontierRL.HiddenRank.rank_floor
example : ∀ {d : ℕ} (_hd : 1 ≤ d) {r : ℝ} (_hr : 0 < r), ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ e : Data → ℝ, (∀ l, 0 ≤ e l ∧ e l ≤ 1) → min (d:ℝ) (√d/r)/4 ≤ bayesLoss r z d e := FrontierRL.HiddenRank.poisson_lower
#print axioms FrontierRL.HiddenRank.poisson_lower
example : ∀ {r : ℝ} (hr : 0 < r) (t : List Item), risk hr t ≤ 2*t.length := FrontierRL.HiddenRank.trivial_cap
#print axioms FrontierRL.HiddenRank.trivial_cap
example : ∀ (k : ℕ) (m : ℝ) (f : Word → ℝ), responses m k f = fair k (fun w => odds m w * f w) := FrontierRL.HiddenRank.word_likelihood
#print axioms FrontierRL.HiddenRank.word_likelihood
example : ∀ (k : ℕ) (z : ℝ) (f : Word → ℝ), (responses z k f + responses (-z) k f)/2 = fair k (fun w => mixed z w * f w) := FrontierRL.HiddenRank.hidden_sign_likelihood
#print axioms FrontierRL.HiddenRank.hidden_sign_likelihood
example : ∀ (k : ℕ) (f : Word → ℝ), responses 0 k f = fair k f := FrontierRL.HiddenRank.uninformative_row
#print axioms FrontierRL.HiddenRank.uninformative_row

end FrontierRL.HiddenRank

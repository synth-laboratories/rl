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


/-! Multinomial resampling on a tree with one persistent class label.
The independent draws below are evaluated as finite sums by recursion.
The count j records proposals in the class. The signed count z gives
their total excess weight z/2. -/

open Finset
open scoped Classical

namespace ParticleBias
noncomputable section

def Prob (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

def Region (n : ℕ) (j z : ℝ) : Prop :=
  0 ≤ j ∧ j ≤ n ∧ -j ≤ z ∧ z ≤ j

abbrev Payoff := ℝ → ℝ → ℝ

def draw (p : ℝ) : ℕ → Payoff → ℝ
  | 0, f => f 0 0
  | n+1, f => draw p n (fun j z =>
      (1-p)*f j z + p/2*f (j+1) (z+1) + p/2*f (j+1) (z-1))

def draw_const_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ) (a : ℝ), draw p n (fun _ _ => a) = a

theorem draw_const : draw_const_stmt := by
  intro p n a
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [draw]
    simp only [show (1-p)*a+p/2*a+p/2*a = a by ring]
    exact ih

def draw_add_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ) (f g : Payoff),
    draw p n (fun j z => f j z + g j z) = draw p n f + draw p n g

theorem draw_add : draw_add_stmt := by
  intro p n f g
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [draw]
    rw [← ih]
    congr 1
    funext j z
    ring

def draw_scale_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ) (a : ℝ) (f : Payoff),
    draw p n (fun j z => a * f j z) = a * draw p n f

theorem draw_scale : draw_scale_stmt := by
  intro p n a f
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draw]
    rw [← ih]
    congr 1
    funext j z
    ring

def draw_affine_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ) (a b c : ℝ) (f g : Payoff),
    draw p n (fun j z => a * f j z + b * g j z + c) =
      a * draw p n f + b * draw p n g + c

theorem draw_affine : draw_affine_stmt := by
  intro p n a b c f g
  rw [draw_add, draw_add, draw_scale, draw_scale, draw_const]

def draw_mono_stmt : Prop :=
  ∀ {p : ℝ}, Prob p → ∀ (n : ℕ) (f g : Payoff),
    (∀ j z, Region n j z → f j z ≤ g j z) → draw p n f ≤ draw p n g

theorem draw_mono : draw_mono_stmt := by
  intro p hp n f g h
  induction n generalizing f g with
  | zero =>
    exact h 0 0 (by simp [Region])
  | succ n ih =>
    rw [draw, draw]
    apply ih
    intro j z hz
    rcases hz with ⟨hj, hjn, hm, hl⟩
    have ha : 0 ≤ 1-p := sub_nonneg.mpr hp.2
    have hb : 0 ≤ p/2 := div_nonneg hp.1 (by norm_num)
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h j z ?_) ha)
      (mul_le_mul_of_nonneg_left (h (j+1) (z+1) ?_) hb))
      (mul_le_mul_of_nonneg_left (h (j+1) (z-1) ?_) hb)
    all_goals unfold Region; push_cast; refine ⟨?_, ?_, ?_, ?_⟩
    all_goals linarith

def count_mean_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (fun j _ => j) = n*p

theorem count_mean : count_mean_stmt := by
  intro p n
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    have e : draw p (n+1) (fun j _ => j) =
        draw p n (fun j z => 1 * (j) + (0) * (j) + (p)) := by
      rw [draw]
      congr 1
      funext j z
      ring
    rw [e, draw_affine p n 1 (0) (p) (fun j _ => j) (fun j _ => j), ih]
    push_cast
    ring

def count_second_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (fun j _ => j^2) = n*p + n*((n:ℝ)-1)*p^2

theorem count_second : count_second_stmt := by
  intro p n
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    have e : draw p (n+1) (fun j _ => j^2) =
        draw p n (fun j z => 1 * (j^2) + (2*p) * (j) + (p)) := by
      rw [draw]
      congr 1
      funext j z
      ring
    rw [e, draw_affine p n 1 (2*p) (p) (fun j _ => j^2) (fun j _ => j), ih, count_mean]
    push_cast
    ring

def sign_mean_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (fun _ z => z) = 0

theorem sign_mean : sign_mean_stmt := by
  intro p n
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    have e : draw p (n+1) (fun _ z => z) =
        draw p n (fun j z => 1 * (z) + (0) * (j) + (0)) := by
      rw [draw]
      congr 1
      funext j z
      ring
    rw [e, draw_affine p n 1 (0) (0) (fun _ z => z) (fun j _ => j), ih]
    ring

def sign_second_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (fun _ z => z^2) = n*p

theorem sign_second : sign_second_stmt := by
  intro p n
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    have e : draw p (n+1) (fun _ z => z^2) =
        draw p n (fun j z => 1 * (z^2) + (0) * (j) + (p)) := by
      rw [draw]
      congr 1
      funext j z
      ring
    rw [e, draw_affine p n 1 (0) (p) (fun _ z => z^2) (fun j _ => j), ih]
    push_cast
    ring

def cross_mean_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (fun j z => j*z) = 0

theorem cross_mean : cross_mean_stmt := by
  intro p n
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    have e : draw p (n+1) (fun j z => j*z) =
        draw p n (fun j z => 1 * (j*z) + (p) * (z) + (0)) := by
      rw [draw]
      congr 1
      funext j z
      ring
    rw [e, draw_affine p n 1 (p) (0) (fun j z => j*z) (fun _ z => z), ih, sign_mean]
    ring

def two_means_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (fun j z => j + z^2) = 2*n*p

theorem two_means : two_means_stmt := by
  intro p n
  rw [draw_add, count_mean, sign_second]
  ring

def cross_second_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (fun j z => j*z^2) = n*p+n*((n:ℝ)-1)*p^2

theorem cross_second : cross_second_stmt := by
  intro p n
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    have e : draw p (n+1) (fun j z => j*z^2) =
        draw p n (fun j z => 1 * (j*z^2) + (p) * (j+z^2) + (p)) := by
      rw [draw]
      congr 1
      funext j z
      ring
    rw [e, draw_affine p n 1 (p) (p) (fun j z => j*z^2) (fun j z => j+z^2), ih, two_means]
    push_cast
    ring

def assigned (n : ℕ) (j z : ℝ) : ℝ := (2*j+z)/(2*n+z)

def assigned_valid_stmt : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {j z : ℝ}, Region n j z → Prob (assigned n j z)

theorem assigned_valid : assigned_valid_stmt := by
  intro n hn j z h
  obtain ⟨hj,hjn,hm,hl⟩ := h
  have hb : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2*(n:ℝ)+z := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩

def assigned_error_stmt : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {j z : ℝ}, Region n j z →
    |assigned n j z - j / n| ≤ |z| / n

theorem assigned_error : assigned_error_stmt := by
  intro n hn j z h
  obtain ⟨hj,hjn,hm,hl⟩ := h
  have hb : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hd : 0 < 2*(n:ℝ)+z := by linarith
  have step : assigned n j z - j/n =
      ((n:ℝ)-j)/(2*n+z) * (z/n) := by
    unfold assigned
    field_simp
    ring
  rw [step, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hjn) hd.le),
    abs_div, abs_of_pos hn']
  apply mul_le_of_le_one_left (by positivity)
  exact (div_le_one hd).mpr (by linarith)

def correction (n : ℕ) (j z : ℝ) :=
  j/n - assigned n j z + ((n:ℝ)-j)*z/(2*(n:ℝ)^2)

def residual (n : ℕ) (j z : ℝ) := ((n:ℝ)-j)*z^2

def correction_bounds_stmt : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {j z : ℝ}, Region n j z →
    (1/(6*(n:ℝ)^3))*residual n j z ≤ correction n j z ∧
    correction n j z ≤ (1/(2*(n:ℝ)^3))*residual n j z

theorem correction_bounds : correction_bounds_stmt := by
  intro n hn j z h
  obtain ⟨hj,hjn,hm,hl⟩ := h
  have hb : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hd : 0 < 2*(n:ℝ)+z := by linarith
  have hr : 0 ≤ residual n j z := mul_nonneg (sub_nonneg.mpr hjn) (sq_nonneg z)
  have step : correction n j z =
      (1/(2*(n:ℝ)^2*(2*n+z))) * residual n j z := by
    unfold correction assigned residual
    generalize eqx : 2*(n:ℝ)+z = x at hd ⊢
    field_simp
    rw [← eqx]
    ring
  have low : 2*(n:ℝ)^3 ≤ 2*(n:ℝ)^2*(2*n+z) := by
    nlinarith only [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*n+z by linarith)
      (sq_nonneg (n:ℝ))]
  have high : 2*(n:ℝ)^2*(2*n+z) ≤ 6*(n:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show 2*(n:ℝ)+z ≤ 3*n by linarith)
      (sq_nonneg (n:ℝ))]
  rw [step]
  exact ⟨mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) high) hr,
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) low) hr⟩

def mean_residual_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (residual n) = n*((n:ℝ)-1)*p*(1-p)

theorem mean_residual : mean_residual_stmt := by
  intro p n
  have e : residual n = fun j z => (n:ℝ)*z^2 + (-1)*(j*z^2) + 0 := by
    funext j z
    unfold residual
    ring
  rw [e, draw_affine p n n (-1) 0 (fun _ z => z^2) (fun j z => j*z^2),
    sign_second, cross_second]
  ring

def spread (p : ℝ) : ℝ := p*(1-p)

def spread_valid_stmt : Prop := ∀ {p : ℝ}, Prob p → Prob (spread p)

theorem spread_valid : spread_valid_stmt := by
  intro p h
  exact ⟨mul_nonneg h.1 (sub_nonneg.mpr h.2),
    (mul_le_of_le_one_right h.1 (sub_le_self _ h.1)).trans h.2⟩

def correction_mean_stmt : Prop :=
  ∀ (p : ℝ) {n : ℕ}, 1 ≤ n → draw p n (correction n) = p - draw p n (assigned n)

theorem correction_mean : correction_mean_stmt := by
  intro p n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have e : correction n =
      fun j z => (1/(n:ℝ))*j + (-1)*assigned n j z + 0 +
        ((1/(2*(n:ℝ)))*z + (-1/(2*(n:ℝ)^2))*(j*z) + 0) := by
    funext j z
    unfold correction
    field_simp
    ring
  rw [e, draw_add, draw_affine p n _ _ _ (fun j _ => j) (assigned n),
    draw_affine p n _ _ _ (fun _ z => z) (fun j z => j*z),
    count_mean, sign_mean, cross_mean]
  field_simp
  ring

def one_drift_stmt : Prop :=
  ∀ {p : ℝ}, Prob p → ∀ {n : ℕ}, 2 ≤ n →
    spread p/(12*n) ≤ p - draw p n (assigned n) ∧
    p - draw p n (assigned n) ≤ 1/(2*(n:ℝ))

theorem one_drift : one_drift_stmt := by
  intro p hp n hn
  have hn' : 1 ≤ n := Nat.le_trans (by decide) hn
  have hb : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have low := draw_mono hp n (fun j z => (1/(6*(n:ℝ)^3))*residual n j z)
    (correction n) (fun _ _ h => (correction_bounds hn' h).1)
  have high := draw_mono hp n (correction n)
    (fun j z => (1/(2*(n:ℝ)^3))*residual n j z)
    (fun _ _ h => (correction_bounds hn' h).2)
  rw [draw_scale, mean_residual, correction_mean p hn'] at low high
  have he : (n:ℝ)*((n:ℝ)-1)*p*(1-p) = n*((n:ℝ)-1)*spread p := by
    unfold spread
    ring
  rw [he] at low high
  obtain ⟨hs,hs'⟩ := spread_valid hp
  constructor
  · apply le_trans _ low
    field_simp
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hb)]
  · apply le_trans high
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hs' hnpos.le, hs]

def sample_variance_stmt : Prop :=
  ∀ (p : ℝ) (n : ℕ), draw p n (fun j _ => (j-n*p)^2) = n*spread p

theorem sample_variance : sample_variance_stmt := by
  intro p n
  have he : (fun (j _ : ℝ) => (j-n*p)^2) =
      (fun (j _ : ℝ) => 1*j^2 + (-2*n*p)*j + (n*p)^2) := by
    funext j z
    ring
  rw [he, draw_affine p n _ _ _ (fun j _ => j^2) (fun j _ => j),
    count_second, count_mean]
  unfold spread
  ring

def one_square_stmt : Prop :=
  ∀ {p : ℝ}, Prob p → ∀ {n : ℕ}, 1 ≤ n →
    draw p n (fun j z => (assigned n j z-p)^2) ≤ 4/(n:ℝ)

theorem one_square : one_square_stmt := by
  intro p hp n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let g : Payoff := fun j z =>
    (2/(n:ℝ)^2)*(j-n*p)^2 + (2/(n:ℝ)^2)*z^2 + 0
  have point (j z : ℝ) (h : Region n j z) :
      (assigned n j z-p)^2 ≤ g j z := by
    have e := pow_le_pow_left₀ (abs_nonneg _) (assigned_error hn h) 2
    rw [sq_abs, div_pow, sq_abs] at e
    have t : (j/(n:ℝ)-p)^2 = (j-n*p)^2/(n:ℝ)^2 := by field_simp
    unfold g
    rw [show 2/(n:ℝ)^2 * (j-n*p)^2 = 2*((j-n*p)^2/(n:ℝ)^2) by ring, ← t,
      show 2/(n:ℝ)^2*z^2 = 2*(z^2/(n:ℝ)^2) by ring]
    nlinarith only [e, sq_nonneg (assigned n j z - 2*(j/n) + p)]
  apply le_trans (draw_mono hp n _ g point)
  unfold g
  rw [draw_affine p n _ _ _ (fun j _ => (j-n*p)^2) (fun _ z => z^2),
    sample_variance, sign_second]
  field_simp
  linarith only [hp.2,(spread_valid hp).2]

def spread_loss_stmt : Prop :=
  ∀ {p : ℝ}, Prob p → ∀ {n : ℕ}, 2 ≤ n →
    spread p - 5/n ≤ draw p n (fun j z => spread (assigned n j z))

theorem spread_loss : spread_loss_stmt := by
  intro p hp n hn
  have hn' : 1 ≤ n := Nat.le_trans (by decide) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn'
  have he : (fun j z => spread (assigned n j z)) =
      (fun j z => (1-2*p)*assigned n j z +
        (-1)*(assigned n j z-p)^2 + p^2) := by
    funext j z
    unfold spread
    ring
  rw [he, draw_affine p n _ _ _ (assigned n) (fun j z => (assigned n j z-p)^2)]
  obtain ⟨hl,hu⟩ := one_drift hp hn
  have hi : 0 ≤ p - draw p n (assigned n) :=
    (div_nonneg (spread_valid hp).1 (by positivity)).trans hl
  have hmul := mul_nonneg hp.1 hi
  have he' : 1/(2*(n:ℝ)) = (1/2)/(n:ℝ) := by ring
  rw [he'] at hu
  unfold spread
  have hsmall : 0 ≤ 1/(n:ℝ) := by positivity
  have hv := one_square hp hn'
  simp only [div_eq_mul_inv] at hv hu hsmall ⊢
  linarith only [hu,hv,hmul,hsmall]

/-- Expected final class frequency from current class probability p. -/
def run (n : ℕ) : ℕ → ℝ → ℝ
  | 0, p => p
  | t+1, p => draw p n (fun j z => run n t (assigned n j z))

def run_step_stmt : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (t : ℕ) {p : ℝ}, Prob p → run n (t+1) p ≤ run n t p

theorem run_step : run_step_stmt := by
  intro n hn t
  have hn' : 1 ≤ n := Nat.le_trans (by decide) hn
  induction t with
  | zero =>
    intro p hp
    have step := (one_drift hp hn).1
    have hnon : 0 ≤ spread p / (12*(n:ℝ)) := div_nonneg (spread_valid hp).1 (by positivity)
    exact sub_nonneg.mp (hnon.trans step)
  | succ t ih =>
    intro p hp
    conv_lhs => rw [run]
    conv_rhs => rw [run]
    exact draw_mono hp n _ _ (fun _ _ h => ih (assigned_valid hn' h))

def run_anti_stmt : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℝ}, Prob p → Antitone (fun t => run n t p)

theorem run_anti : run_anti_stmt := by
  intro n hn p hp
  exact antitone_nat_of_succ_le (fun t => run_step hn t hp)

def cumulative_drift_stmt : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (t : ℕ) {p : ℝ}, Prob p →
    run n t p ≤ p + (-(t:ℝ)/(12*n))*spread p + 5*t*((t:ℝ)-1)/(24*(n:ℝ)^2)

theorem cumulative_drift : cumulative_drift_stmt := by
  intro n hn t
  have hn' : 1 ≤ n := Nat.le_trans (by decide) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn'
  induction t with
  | zero => intro p _; simp [run]
  | succ t ih =>
    intro p hp
    let a := -(t:ℝ)/(12*n)
    let b := 5*t*((t:ℝ)-1)/(24*(n:ℝ)^2)
    have f : run n (t+1) p ≤ draw p n (fun j z =>
        1*assigned n j z + a * spread (assigned n j z) + b) := by
      rw [run]
      apply draw_mono hp
      intro j z h
      rw [one_mul]
      exact ih (assigned_valid hn' h)
    rw [draw_affine p n 1 a b (assigned n) (fun j z => spread (assigned n j z)), one_mul] at f
    have ha : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    have hs := mul_le_mul_of_nonpos_left (spread_loss hp hn) ha
    have hd := (one_drift hp hn).1
    apply le_trans (b := p - spread p/(12*n) + a*(spread p-5/n) + b)
    · linarith only [f,hs,hd]
    · unfold a b
      push_cast
      apply le_of_eq
      field_simp
      ring

def short_bias_stmt : Prop :=
  ∀ {n t : ℕ}, 2 ≤ n → 20*t ≤ n+20 →
    (t:ℝ)/(96*n) ≤ 1/2 - run n t (1/2)

theorem short_bias : short_bias_stmt := by
  intro n t hn ht
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htn : 20*(t:ℝ) ≤ n+20 := by exact_mod_cast ht
  have hp : Prob (1/2) := by norm_num [Prob]
  have hr := cumulative_drift hn t hp
  unfold spread at hr
  rw [le_sub_comm]
  apply hr.trans
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left htn (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

/-- An explicit finite-horizon deficit on the first-label event. -/
def persistent_bias_stmt : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ t : ℕ,
    min (1:ℝ) ((t:ℝ)/n)/1920 ≤ 1/2 - run n t (1/2)

theorem persistent_bias : persistent_bias_stmt := by
  intro n hn t
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : Prob (1/2) := by norm_num [Prob]
  by_cases h : 20*t ≤ n+20
  · apply le_trans _ (short_bias hn h)
    have hu := min_le_right (1:ℝ) ((t:ℝ)/n)
    apply le_trans (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 1920))
    field_simp
    linarith only [Nat.cast_nonneg t (α := ℝ)]
  · let k := n/20+1
    have hsmall : 20*k ≤ n+20 := by unfold k; omega
    have hlarge : (n:ℝ) ≤ 20*k := by exact_mod_cast (show n ≤ 20*k by unfold k; omega)
    have step := run_anti hn hp (show k ≤ t by unfold k; omega)
    have gap := short_bias hn hsmall
    have hu := min_le_left (1:ℝ) ((t:ℝ)/n)
    apply le_trans (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 1920))
    have hl : (1:ℝ)/1920 ≤ (k:ℝ)/(96*n) := by
      field_simp
      linarith only [hlarge]
    exact hl.trans (gap.trans (sub_le_sub_left step _))

def no_population_growth_stmt : Prop :=
  ∀ {n t : ℕ}, 2 ≤ n → n ≤ t → run n t (1/2) ≤ 1/2 - 1/1920

theorem no_population_growth : no_population_growth_stmt := by
  intro n t hn ht
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : (1:ℝ) ≤ (t:ℝ)/n := (one_le_div hn').mpr (by exact_mod_cast ht)
  have hs := persistent_bias hn t
  rw [min_eq_left hu] at hs
  linarith only [hs]

/- A finite proposal distribution acts on statistics by expectation. The
following interface also works for more general positive linear functionals
when those functionals are defined on every test used here. -/
structure Mean (X : Type) where
  avg : (X → ℝ) → ℝ
  const : ∀ a, avg (fun _ => a) = a
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ a f, avg (fun x => a * f x) = a * avg f
  mono : ∀ f g, (∀ x, f x ≤ g x) → avg f ≤ avg g

def finiteMean {X : Type} [Fintype X] (p : X → ℝ) (hn : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) : Mean X where
  avg f := ∑ x, p x * f x
  const a := by rw [← sum_mul, ht, one_mul]
  add f g := by simp only [mul_add, sum_add_distrib]
  scale a f := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  mono f g h := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hn x))

def point {X : Type} (x : X) : Mean X where
  avg f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono _ _ h := h x

def compose {X Y Z : Type} (a : Mean X) (b : Mean Y) (g : X → Y → Z) :
    Mean Z where
  avg f := a.avg (fun x => b.avg (fun y => f (g x y)))
  const c := by simp only [b.const, a.const]
  add f k := by simp only [b.add, a.add]
  scale t f := by simp only [b.scale, a.scale]
  mono f k h := a.mono _ _ (fun x => b.mono _ _ (fun y => h (g x y)))

def batch {X : Type} (a : Mean X) : (n : ℕ) → Mean (Fin n → X)
  | 0 => point Fin.elim0
  | n+1 => compose a (batch a n) (fun x y => Fin.cons x y)

def total {X : Type} {n : ℕ} (f : X → ℝ) (v : Fin n → X) : ℝ :=
  ∑ i, f (v i)

def iid_mean_stmt : Prop :=
  ∀ {X : Type} (a : Mean X) (f : X → ℝ) (n : ℕ),
    (batch a n).avg (total f) = n * a.avg f

theorem iid_mean : iid_mean_stmt := by
  intro X a f n
  induction n with
  | zero => simp [batch, point, total]
  | succ n ih =>
    change a.avg (fun x => (batch a n).avg (fun y => total f (Fin.cons x y))) = _
    have step (x : X) (y : Fin n → X) :
        total f (Fin.cons x y) = f x + total f y := by
      simp [total, Fin.sum_univ_succ]
    simp only [step, (batch a n).add, (batch a n).const, ih, a.add, a.const]
    push_cast
    ring

def centered_total_stmt : Prop :=
  ∀ {X : Type} (a : Mean X) (f : X → ℝ), a.avg f = 0 → ∀ n : ℕ,
    (batch a n).avg (fun v => (total f v)^2) = n * a.avg (fun x => f x ^ 2)

theorem centered_total : centered_total_stmt := by
  intro X a f hf n
  induction n with
  | zero => simp [batch, point, total]
  | succ n ih =>
    change a.avg (fun x => (batch a n).avg (fun y => (total f (Fin.cons x y))^2)) = _
    have step (x : X) (y : Fin n → X) :
        (total f (Fin.cons x y))^2 =
          (f x)^2 + (2*f x)*total f y + (total f y)^2 := by
      simp [total, Fin.sum_univ_succ]
      ring
    simp only [step, (batch a n).add, (batch a n).const, (batch a n).scale,
      iid_mean a f n, hf, mul_zero, add_zero, ih, a.add, a.const]
    push_cast
    ring

def mean_abs_stmt : Prop :=
  ∀ {X : Type} (a : Mean X) (f g : X → ℝ),
    (∀ x, |f x| ≤ g x) → |a.avg f| ≤ a.avg g

theorem mean_abs : mean_abs_stmt := by
  intro X a f g h
  have h₁ := a.mono f g (fun x => (le_abs_self _).trans (h x))
  have h₂ := a.mono (fun x => (-1)*f x) g (by
    intro x
    simpa only [neg_one_mul] using (neg_le_abs (f x)).trans (h x))
  rw [a.scale] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], h₁⟩

def center {X : Type} (a : Mean X) (f : X → ℝ) (x : X) := f x - a.avg f

def sum_center_stmt : Prop :=
  ∀ {X : Type} (a : Mean X) (f : X → ℝ) {n : ℕ} (v : Fin n → X),
    total (center a f) v = total f v - n * a.avg f

theorem sum_center : sum_center_stmt := by
  intro X a f n v
  simp [center, total, sum_sub_distrib]

def center_zero_stmt : Prop :=
  ∀ {X : Type} (a : Mean X) (f : X → ℝ), a.avg (center a f) = 0

theorem center_zero : center_zero_stmt := by
  intro X a f
  unfold center
  simp only [sub_eq_add_neg, a.add, a.const, add_neg_cancel]

def total_variance_stmt : Prop :=
  ∀ {X : Type} (a : Mean X) (f : X → ℝ) (n : ℕ),
    (∀ x, 0 ≤ f x ∧ f x ≤ 2) →
      (batch a n).avg (fun v => (total (center a f) v)^2) ≤ 4*n

theorem total_variance : total_variance_stmt := by
  intro X a f n hf
  rw [centered_total a _ (center_zero a f)]
  have lo := a.mono (fun _ => 0) f (fun x => (hf x).1)
  have hi := a.mono f (fun _ => 2) (fun x => (hf x).2)
  rw [a.const] at lo hi
  have he := a.mono (fun x => center a f x ^ 2) (fun _ => 4) (by
    intro x
    unfold center
    have bound : |f x - a.avg f| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith only [lo,hi,(hf x).1,(hf x).2]
    nlinarith only [sq_abs (f x - a.avg f), bound, abs_nonneg (f x - a.avg f)])
  rw [a.const] at he
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

def ratio_remainder_stmt : Prop :=
  ∀ (n p u v r : ℝ), Prob r → n*(r-p) = v-u*r →
    |n^2*r + (-n)*v + (n*p)*u + (-(n^2)*p)| ≤ (3/2)*u^2 + (1/2)*v^2

theorem ratio_remainder : ratio_remainder_stmt := by
  intro n p u v r h hr
  have he : n^2*r + (-n)*v + (n*p)*u + (-(n^2)*p) = u^2*r-u*v := by
    linear_combination (n-u)*hr
  rw [he, abs_le]
  have hl := mul_nonneg (sq_nonneg u) h.1
  have hu := mul_le_mul_of_nonneg_left h.2 (sq_nonneg u)
  constructor
  · nlinarith only [hl,sq_nonneg (u-v),sq_nonneg u]
  · nlinarith only [hu,sq_nonneg (u+v)]

def single_upper_stmt : Prop :=
  ∀ {X : Type} (a : Mean X) (w y : X → ℝ) {n : ℕ}, 1 ≤ n →
    a.avg w = 1 → (∀ x, 0 ≤ y x ∧ y x ≤ w x ∧ w x ≤ 2) →
    ∀ (r : (Fin n → X) → ℝ), (∀ v, Prob (r v)) →
    (∀ v, total w v * r v = total y v) →
    |(batch a n).avg r - a.avg y| ≤ 8/n

theorem single_upper : single_upper_stmt := by
  intro X a w y n hn hw hxy r hr hratio
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let b := batch a n
  let u := @total X n (center a w)
  let v := @total X n (center a y)
  have uw : b.avg u = 0 := by
    unfold b u
    rw [iid_mean, center_zero, mul_zero]
  have vy : b.avg v = 0 := by
    unfold b v
    rw [iid_mean, center_zero, mul_zero]
  have ui : b.avg (fun d => (u d)^2) ≤ 4*n :=
    total_variance a w n (fun x => ⟨(hxy x).1.trans (hxy x).2.1, (hxy x).2.2⟩)
  have vi : b.avg (fun d => (v d)^2) ≤ 4*n :=
    total_variance a y n (fun x => ⟨(hxy x).1, (hxy x).2.1.trans (hxy x).2.2⟩)
  let p := a.avg y
  have hj (d : Fin n → X) : (n:ℝ)*(r d-p) = v d - u d*r d := by
    unfold u v p
    rw [sum_center, sum_center, hw]
    linear_combination hratio d
  have e := mean_abs b
    (fun d => (n:ℝ)^2*r d + (-(n:ℝ))*v d + (n*p)*u d + (-((n:ℝ)^2)*p))
    (fun d => (3/2)*(u d)^2 + (1/2)*(v d)^2)
    (fun d => ratio_remainder n p (u d) (v d) (r d) (hr d) (hj d))
  rw [b.add, b.add, b.add, b.scale, b.scale, b.scale, b.const,
    b.add, b.scale, b.scale, uw, vy, mul_zero, mul_zero, add_zero, add_zero] at e
  rw [show (n:ℝ)^2*b.avg r + -((n:ℝ)^2)*p =
        (n:ℝ)^2*(b.avg r-p) by ring, abs_mul, abs_of_nonneg (sq_nonneg _)] at e
  have ek : (n:ℝ)^2 * |b.avg r-p| ≤ 8*(n:ℝ) := by linarith only [e,ui,vi]
  change |b.avg r-p| ≤ 8/(n:ℝ)
  rw [le_div_iff₀ hnpos]
  apply le_of_mul_le_mul_left _ hnpos
  nlinarith only [ek]

/-- A state can store the entire weighted cloud, all prefixes and the time.
A test records its ideal continuation probability. The balance identity
also permits arbitrary fallback on a zero-weight cloud. -/
structure ExactFilter (S X : Type) (n : ℕ) where
  law : S → Mean X
  weight : S → X → ℝ
  rewardMass : S → X → ℝ
  child : S → (Fin n → X) → S
  test : S → ℝ
  valid : ∀ s, Prob (test s)
  covered : ∀ s x, 0 ≤ rewardMass s x ∧ rewardMass s x ≤ weight s x ∧ weight s x ≤ 2
  normalized : ∀ s, (law s).avg (weight s) = 1
  target : ∀ s, (law s).avg (rewardMass s) = test s
  balance : ∀ s d, total (weight s) d * test (child s d) = total (rewardMass s) d

def returned {S X : Type} {n : ℕ} (a : ExactFilter S X n) : ℕ → S → ℝ
  | 0, s => a.test s
  | t+1, s => (batch (a.law s) n).avg (fun d => returned a t (a.child s d))

def exact_upper_stmt : Prop :=
  ∀ {S X : Type} {n : ℕ}, 1 ≤ n → ∀ (a : ExactFilter S X n) (t : ℕ) (s : S),
    |returned a t s - a.test s| ≤ 8*t/n

theorem exact_upper : exact_upper_stmt := by
  intro S X n hn a t
  induction t with
  | zero => intro s; simp [returned]
  | succ t ih =>
    intro s
    let b := batch (a.law s) n
    let f := fun d => returned a t (a.child s d)
    let g := fun d => a.test (a.child s d)
    have hstep := single_upper (a.law s) (a.weight s) (a.rewardMass s) hn
      (a.normalized s) (a.covered s) g (fun d => a.valid (a.child s d)) (a.balance s)
    rw [a.target] at hstep
    have h := mean_abs b (fun d => f d + (-1)*g d) (fun _ => 8*t/n) (by
      intro d
      simpa only [neg_one_mul, sub_eq_add_neg] using ih (a.child s d))
    rw [b.add, b.scale, neg_one_mul, ← sub_eq_add_neg, b.const] at h
    change |b.avg f - a.test s| ≤ _
    apply le_trans (abs_sub_le (b.avg f) (b.avg g) (a.test s))
    apply le_trans (add_le_add h hstep)
    push_cast
    exact le_of_eq (by ring)

abbrev Coin := Option Bool

def flag : Coin → ℝ
  | none => 0
  | some _ => 1

def sign : Coin → ℝ
  | none => 0
  | some true => 1
  | some false => -1

def proposalWeight (x : Coin) := 1 + sign x / 2
def classWeight (x : Coin) := flag x + sign x / 2

abbrev Frequency := {p : ℝ // Prob p}

def coins (p : Frequency) : Mean Coin where
  avg f := (1-p.val)*f none + p.val/2*f (some true) + p.val/2*f (some false)
  const _ := by ring
  add _ _ := by ring
  scale _ _ := by ring
  mono _ _ h := by
    have hu := sub_nonneg.mpr p.property.2
    have hv : 0 ≤ p.val/2 := div_nonneg p.property.1 (by norm_num)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h none) hu)
      (mul_le_mul_of_nonneg_left (h (some true)) hv))
      (mul_le_mul_of_nonneg_left (h (some false)) hv)

def sums_valid_stmt : Prop :=
  ∀ {n : ℕ} (v : Fin n → Coin), Region n (total flag v) (total sign v)

theorem sums_valid : sums_valid_stmt := by
  intro n v
  have h (i : Fin n) :
      0 ≤ flag (v i) ∧ flag (v i) ≤ 1 ∧ -flag (v i) ≤ sign (v i) ∧ sign (v i) ≤ flag (v i) := by
    cases v i with
    | none => norm_num [flag, sign]
    | some b => cases b <;> norm_num [flag, sign]
  unfold total
  refine ⟨sum_nonneg (fun i _ => (h i).1), ?_, ?_, ?_⟩
  · simpa using (sum_le_sum (s := univ) (fun i _ => (h i).2.1))
  · rw [← sum_neg_distrib]
    exact sum_le_sum (fun i _ => (h i).2.2.1)
  · exact sum_le_sum (fun i _ => (h i).2.2.2)

def coin_frequency {n : ℕ} (hn : 1 ≤ n) (v : Fin n → Coin) : Frequency :=
  ⟨assigned n (total flag v) (total sign v), assigned_valid hn (sums_valid v)⟩

def coin_balance_stmt : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (v : Fin n → Coin),
    total proposalWeight v * (coin_frequency hn v).val = total classWeight v

theorem coin_balance : coin_balance_stmt := by
  intro n hn v
  have e : total proposalWeight v = (n:ℝ) + total sign v / 2 := by
    simp [total, proposalWeight, sum_add_distrib, sum_div]
  have f : total classWeight v = total flag v + total sign v / 2 := by
    simp [total, classWeight, sum_add_distrib, sum_div]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨_,hj,hm,_⟩ := sums_valid v
  have hd : 0 < 2*(n:ℝ) + total sign v := by linarith
  rw [e,f]
  change _ * assigned _ _ _ = _
  unfold assigned
  generalize eqx : 2*(n:ℝ) + total sign v = x at hd ⊢
  field_simp
  rw [← eqx]
  ring

def exampleFilter {n : ℕ} (hn : 1 ≤ n) : ExactFilter Frequency Coin n where
  law := coins
  weight _ := proposalWeight
  rewardMass _ := classWeight
  child _ := coin_frequency hn
  test p := p.val
  valid p := p.property
  covered _ x := by
    cases x with
    | none => norm_num [proposalWeight,classWeight,sign,flag]
    | some b => cases b <;> norm_num [proposalWeight,classWeight,sign,flag]
  normalized p := by simp [coins,proposalWeight,sign]; ring
  target p := by simp [coins,classWeight,sign,flag]; ring
  balance _ := coin_balance hn

def coin_batch_stmt : Prop :=
  ∀ (p : Frequency) (n : ℕ) (f : Payoff),
    (batch (coins p) n).avg (fun v => f (total flag v) (total sign v)) = draw p.val n f

theorem coin_batch : coin_batch_stmt := by
  intro p n f
  induction n generalizing f with
  | zero => simp [batch, point, total, draw]
  | succ n ih =>
    let b := batch (coins p) n
    change (coins p).avg (fun x => b.avg (fun v =>
      f (total flag (Fin.cons x v)) (total sign (Fin.cons x v)))) = _
    have step (g : Coin → ℝ) (x : Coin) (v : Fin n → Coin) :
        total g (Fin.cons x v) = total g v + g x := by
      simp [total, Fin.sum_univ_succ, add_comm]
    rw [draw, ← ih]
    change _ = b.avg _
    rw [b.add, b.add, b.scale, b.scale, b.scale]
    simp only [coins, step, flag, sign, add_zero, sub_eq_add_neg]

def example_run_stmt : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (p : Frequency),
    returned (exampleFilter hn) t p = run n t p.val

theorem example_run : example_run_stmt := by
  intro n hn t
  induction t with
  | zero => intro p; rfl
  | succ t ih =>
    intro p
    rw [returned, run, ← coin_batch]
    change (batch (coins p) n).avg (fun v => returned (exampleFilter hn) t (coin_frequency hn v)) = _
    simp only [ih]
    rfl

def fair : Frequency := ⟨1/2, by norm_num [Prob]⟩

/-- The same mean-one, action-covered filter has both bounds for every
population size at least two and every horizon, including after fixation. -/
def matched_exact_bias_stmt : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (t : ℕ),
    let actual := returned (exampleFilter (n := n) (by omega)) t fair
    min (1:ℝ) ((t:ℝ)/n)/1920 ≤ 1/2-actual ∧ 1/2-actual ≤ 8*t/n

theorem matched_exact_bias : matched_exact_bias_stmt := by
  intro n hn t
  have hn' : 1 ≤ n := by omega
  dsimp only
  constructor
  · rw [example_run]
    exact persistent_bias hn t
  · have he := exact_upper hn' (exampleFilter hn') t fair
    rw [abs_sub_comm] at he
    exact (le_abs_self _).trans he

/-! A hidden-word test for arbitrary myopic rules.
For a fixed random seed and all other words held fixed, a correct prefix
must be among the at most n retained possibilities before the next word
is revealed. The lists can depend arbitrarily on all preceding words. -/

abbrev Tape (W : Type) (k : ℕ) := Fin k → W

def PrefixLists {W : Type} (n : ℕ) : (k : ℕ) → (Tape W k → ℝ) → Prop
  | 0, f => ∀ v, f v ≤ 1
  | k+1, f => ∃ s : Finset W, s.card ≤ n ∧
      (∀ w ∉ s, ∀ v : Tape W k, f (Fin.cons w v) = 0) ∧
      ∀ w ∈ s, PrefixLists n k (fun v => f (Fin.cons w v))

def word_count_stmt : Prop :=
  ∀ {W : Type} [Fintype W] (n k : ℕ) (f : Tape W k → ℝ),
    PrefixLists n k f → ∑ v, f v ≤ (n:ℝ)^k

theorem word_count : word_count_stmt := by
  intro W _ n k f h
  induction k with
  | zero =>
    have he := sum_le_sum (s := univ) (fun v _ => (show f v ≤ 1 by exact h v))
    simpa [Tape] using he
  | succ k ih =>
    rw [PrefixLists] at h
    obtain ⟨s,hs,ho,hy⟩ := h
    let e := Fin.consEquiv (n := k) (fun _ => W)
    rw [← e.sum_comp f, Fintype.sum_prod_type]
    change ∑ w, ∑ v : Tape W k, f (Fin.cons w v) ≤ _
    have cut : ∑ w ∈ s, ∑ v : Tape W k, f (Fin.cons w v) =
        ∑ w, ∑ v : Tape W k, f (Fin.cons w v) := by
      apply sum_subset (subset_univ s)
      intro w _ hw
      exact sum_eq_zero (fun v _ => ho w hw v)
    rw [← cut]
    refine le_trans (sum_le_sum (fun w hw => ih _ (hy w hw))) ?_
    rw [sum_const, nsmul_eq_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

def exchange {I V : Type} [DecidableEq I] (i : I) (z : (I → V) × V) :
    (I → V) × V := (Function.update z.1 i z.2, z.1 i)

def exchange_invol_stmt : Prop :=
  ∀ {I V : Type} [DecidableEq I] (i : I), Function.Involutive (@exchange I V _ i)

theorem exchange_invol : exchange_invol_stmt := by
  intro I V _ i z
  simp [exchange, Function.update_idem, Function.update_eq_self]

def tag_swap_stmt : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] (i : I) (f : (I → V) → ℝ),
    ∑ z, ∑ v : V, f (Function.update z i v) = (Fintype.card V : ℝ)*∑ z, f z

theorem tag_swap : tag_swap_stmt := by
  intro I V _ _ _ i f
  let e : ((I → V) × V) ≃ ((I → V) × V) :=
    ⟨exchange i, exchange i, exchange_invol i, exchange_invol i⟩
  have h := e.sum_comp (fun z => f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa [e, exchange, mul_sum] using h

abbrev World (I W : Type) (k : ℕ) := I → Tape W k

def per_tag_bound_stmt : Prop :=
  ∀ {I W : Type} [Fintype I] [Fintype W] [Nonempty W] [DecidableEq I]
    (n k : ℕ) (i : I) (f : World I W k → ℝ),
    (∀ z, PrefixLists n k (fun v => f (Function.update z i v))) →
    ∑ z, f z ≤ (Fintype.card (World I W k) : ℝ) * ((n:ℝ)/Fintype.card W)^k

theorem per_tag_bound : per_tag_bound_stmt := by
  intro I W _ _ _ _ n k i f h
  have cut := sum_le_sum (s := univ) (fun z _ => word_count n k _ (h z))
  change ∑ z, ∑ v, f (Function.update z i v) ≤ ∑ _ : World I W k, (n:ℝ)^k at cut
  rw [tag_swap, sum_const, card_univ, nsmul_eq_mul] at cut
  have sz : (Fintype.card (Tape W k) : ℝ) = (Fintype.card W : ℝ)^k := by
    simp [Tape]
  rw [sz] at cut
  have hw : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
  exact cut

def mean_sum_stmt : Prop :=
  ∀ {I X : Type} (a : Mean X) (s : Finset I) (f : I → X → ℝ),
    a.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, a.avg (f i)

theorem mean_sum : mean_sum_stmt := by
  intro I X a s f
  induction s using Finset.induction_on with
  | empty => simp [a.const]
  | @insert i s hi ih =>
    simp only [sum_insert hi, a.add, ih]

/-- Each tag may see every hidden word on every other tag. A law of
random seeds can correlate the strategies on all tags. -/
def hidden_word_bound_stmt : Prop :=
  ∀ {I W X : Type} [Fintype I] [Fintype W] [Nonempty W] [DecidableEq I]
    (n k : ℕ) (a : Mean X) (hit : I → World I W k → X → ℝ),
    (∀ i z x, PrefixLists n k (fun v => hit i (Function.update z i v) x)) →
    ∃ z, a.avg (fun x => ∑ i, hit i z x) ≤ (Fintype.card I : ℝ)*((n:ℝ)/Fintype.card W)^k

theorem hidden_word_bound : hidden_word_bound_stmt := by
  intro I W X _ _ _ _ n k a hit h
  let β := ((n:ℝ)/Fintype.card W)^k
  have hp (i : I) :
      ∑ z, a.avg (hit i z) ≤ (Fintype.card (World I W k) : ℝ)*β := by
    rw [← mean_sum a univ (hit i)]
    apply le_trans (a.mono _ (fun _ => (Fintype.card (World I W k) : ℝ)*β)
      (fun x => per_tag_bound n k i (fun z => hit i z x) (fun z => h i z x)))
    rw [a.const]
  have hs : ∑ z, a.avg (fun x => ∑ i, hit i z x) ≤
      ∑ _ : World I W k, (Fintype.card I : ℝ)*β := by
    have hc (z : World I W k) :
        a.avg (fun x => ∑ i, hit i z x) = ∑ i, a.avg (hit i z) :=
      mean_sum a univ (fun i => hit i z)
    simp only [hc]
    rw [sum_comm]
    apply le_trans (sum_le_sum (fun i _ => hp i))
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨z,_,hz⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨z,hz⟩

/-- Index the staggered layer by the number of bits left in the word. -/
def allowance : ℕ → ℝ
  | 0 => 1/8
  | 1 => 1/8
  | t+2 => (1/2) * allowance t

def pressure (t : ℕ) := (1/2:ℝ)^t / allowance t

def allowance_pos_stmt : Prop := ∀ t, 0 < allowance t

theorem allowance_pos : allowance_pos_stmt := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 => norm_num [allowance]
    | 1 => norm_num [allowance]
    | t+2 =>
      rw [allowance]
      exact mul_pos (by norm_num) (ih t (by omega))

def pressure_step_stmt : Prop := ∀ t, pressure (t+2) = (1/2) * pressure t

theorem pressure_step : pressure_step_stmt := by
  intro t
  unfold pressure
  rw [pow_add, allowance, div_mul_eq_div_div_swap]
  ring

def pairs_sum_stmt : Prop :=
  ∀ (a : ℕ → ℝ), 0 ≤ a 0 → 0 ≤ a 1 → (∀ i, a (i+2) = (1/2)*a i) →
    ∀ m, ∑ i ∈ range m, a i ≤ 2*(a 0 + a 1)

theorem pairs_sum : pairs_sum_stmt := by
  intro a h₀ h₁ step m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp only [range_zero, sum_empty]; linarith
    | 1 => simp only [sum_range_one]; linarith
    | t+2 =>
      have hi := ih t (by omega)
      rw [sum_range_succ', sum_range_succ']
      simp only [show ∀ i, a (i+1+1) = (1/2)*a i from step, ← mul_sum]
      linarith

def stagger_budget_stmt : Prop :=
  ∀ (m : ℕ) (s : Finset ℕ), s ⊆ range m →
    ∑ i ∈ s, allowance i ≤ 1/2 ∧ ∑ i ∈ s, pressure i ≤ 24

theorem stagger_budget : stagger_budget_stmt := by
  intro m s hs
  constructor
  · apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (allowance_pos i).le))
    have h := pairs_sum allowance (allowance_pos 0).le (allowance_pos 1).le
      (fun i => by rw [allowance]) m
    norm_num [allowance] at h
    exact h
  · have nn (i : ℕ) : 0 ≤ pressure i := div_nonneg (by positivity) (allowance_pos i).le
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => nn i))
    have h := pairs_sum pressure (nn 0) (nn 1) pressure_step m
    have e₀ : pressure 0 = 8 := by norm_num [pressure, allowance]
    have e₁ : pressure 1 = 4 := by norm_num [pressure, allowance]
    rw [e₀,e₁] at h
    linarith

def average_coverage_stmt : Prop :=
  ∀ (m : ℕ) (s : Finset ℕ), s ⊆ range m → ∀ (b c : ℝ), Prob b →
    0 ≤ c → c ≤ 1/4096 →
    (b + ∑ i ∈ s, allowance i)*(b + c * ∑ i ∈ s, pressure i) - 1 ≤ 3

theorem average_coverage : average_coverage_stmt := by
  intro m s hs b c hb hc hu
  obtain ⟨h₁,h₂⟩ := stagger_budget m s hs
  have h₃ : 0 ≤ ∑ i ∈ s, pressure i :=
    sum_nonneg (fun i _ => div_nonneg (by positivity) (allowance_pos i).le)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hc
  have h₅ : b + ∑ i ∈ s, allowance i ≤ 3/2 := by linarith only [hb.2,h₁]
  have h₆ : b + c * ∑ i ∈ s, pressure i ≤ 2 := by linarith only [hu,hb.2,h₄]
  have h₇ := mul_le_mul h₅ h₆ (add_nonneg hb.1 (mul_nonneg hc h₃)) (by norm_num)
  linarith only [h₇]

def survival_power_stmt : Prop :=
  ∀ (m : ℕ) (K N q : ℝ), 0 ≤ N → 256 ≤ K → 256*N ≤ K → K = 2^m →
    0 < q → q^2 = K → (N/K)^m ≤ (1/(64*q))/2

theorem survival_power : survival_power_stmt := by
  intro m K N q hn hk hnk he hq hqk
  have hp : 0 < K := by linarith
  have hu : N/K ≤ (1/2:ℝ)^2 := (div_le_iff₀ hp).mpr (by linarith)
  have hc := pow_le_pow_left₀ (div_nonneg hn hp.le) hu m
  rw [← pow_mul, Nat.mul_comm, pow_mul, one_div, inv_pow, ← he] at hc
  have hqle : q ≤ K := by nlinarith [sq_nonneg (q-1)]
  have ht : 128*q ≤ K^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) hp.le]
  apply hc.trans
  field_simp
  linarith only [ht]

def hidden_deficit_stmt : Prop :=
  ∀ {I W X : Type} [Fintype I] [Fintype W] [Nonempty W] [DecidableEq I]
    (n m : ℕ) (a : Mean X) (hit : I → World I W m → X → ℝ) (q : ℝ),
    256 ≤ Fintype.card W → 256*n ≤ Fintype.card W → Fintype.card W = 2^m →
    0 < q → q^2 = Fintype.card W →
    (∀ i z x, PrefixLists n m (fun v => hit i (Function.update z i v) x)) →
    ∃ z, (Fintype.card I : ℝ)/(128*q) ≤ (Fintype.card I : ℝ)/(64*q) -
      a.avg (fun x => ∑ i, hit i z x)

theorem hidden_deficit : hidden_deficit_stmt := by
  intro I W X _ _ _ _ n m a hit q hk hn he hq hh h
  obtain ⟨z,hz⟩ := hidden_word_bound n m a hit h
  have he' := survival_power m (Fintype.card W) n q (by positivity)
    (by exact_mod_cast hk) (by exact_mod_cast hn) (by exact_mod_cast he) hq hh
  have hu := hz.trans (mul_le_mul_of_nonneg_left he' (by positivity))
  refine ⟨z, ?_⟩
  rw [le_sub_comm]
  apply hu.trans
  exact le_of_eq (by ring)

def group_failure_stmt : Prop :=
  ∀ k : ℕ, (3/4:ℝ)^k ≤ (1+(1/2:ℝ)^k)/2

theorem group_failure : group_failure_stmt := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hi : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_succ, pow_succ]
    linarith only [ih,hi]

def grouped_misses_stmt : Prop :=
  ∀ {I : Type} (s : Finset I) (size : I → ℕ),
    (3/4:ℝ)^(∑ i ∈ s, size i) ≤ ∏ i ∈ s, ((1+(1/2:ℝ)^(size i))/2)

theorem grouped_misses : grouped_misses_stmt := by
  intro I s size
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun i _ => by positivity) (fun i _ => group_failure (size i))

/- Jensen's step written directly under the original simulation law.
Here y is the probability of selecting the specified terminal output,
w is the accumulated normalizer, and p is the target mass. -/
def mass_floor_stmt : Prop :=
  ∀ {X : Type} (a : Mean X) (y w : X → ℝ) (p B : ℝ),
    0 < B → (∀ x, 0 ≤ y x) → a.avg (fun x => y x * w x) = p →
    a.avg (fun x => y x * w x ^ 2) ≤ p * B → p / B ≤ a.avg y

theorem mass_floor : mass_floor_stmt := by
  intro X a y w p B hb hy h₁ h₂
  have h := a.mono (fun _ => 0)
    (fun x => B^2*y x + (-2*B)*(y x*w x) + y x*w x^2) (by
      intro x
      nlinarith only [mul_nonneg (hy x) (sq_nonneg (B - w x))])
  rw [a.const, a.add, a.add, a.scale, a.scale, h₁] at h
  rw [div_le_iff₀ hb]
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [h,h₂]

def clipped_bias_stmt : Prop :=
  ∀ {I X : Type} [Fintype I] (a : Mean X) (y : I → X → ℝ) (w : X → ℝ)
    (p S : I → ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ S i) → (∀ i x, 0 ≤ y i x) →
    (∀ i, a.avg (fun x => y i x * w x) = p i) →
    (∀ i, a.avg (fun x => y i x * w x ^ 2) ≤ p i * (1 + S i)) →
    ∑ i, max (p i - a.avg (y i)) 0 ≤ ∑ i, p i * min 1 (S i)

theorem clipped_bias : clipped_bias_stmt := by
  intro I X _ a y w p S hp hs hy h₁ h₂
  apply sum_le_sum
  intro i _
  have hd : 0 < 1 + S i := by linarith only [hs i]
  have hf := mass_floor a (y i) w (p i) (1 + S i) hd (hy i) (h₁ i) (h₂ i)
  rw [mul_min_of_nonneg _ _ (hp i), mul_one]
  apply max_le
  · refine le_min ?_ ?_
    · linarith only [hf, div_nonneg (hp i) hd.le]
    · have haux : p i - p i * S i ≤ p i / (1 + S i) := by
        rw [le_div_iff₀ hd]
        nlinarith only [mul_nonneg (hp i) (sq_nonneg (S i))]
      linarith only [hf,haux]
  · exact le_min (hp i) (mul_nonneg (hp i) (hs i))

def clipped_discrepancy_stmt : Prop :=
  ∀ {I : Type} [Fintype I] (p A L S : I → ℝ) (N b : ℝ),
    0 < N → 0 < b → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ L i) →
    (∀ i, S i ≤ (2*A i/N) * Real.exp (L i)) →
    ∑ i, p i * min 1 (S i) ≤
      (2*Real.exp b/N)*(∑ i, p i*A i)+(1/b)*(∑ i, p i*L i)

theorem clipped_discrepancy : clipped_discrepancy_stmt := by
  intro I _ p A L S N b hn hb hp ha hl hs
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have bound : min 1 (S i) ≤ (2*A i/N)*Real.exp b + L i/b := by
    by_cases h : L i ≤ b
    · apply le_trans (min_le_right _ (S i))
      apply le_trans (hs i)
      apply le_add_of_le_of_nonneg _ (div_nonneg (hl i) hb.le)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h)
        (div_nonneg (mul_nonneg (by norm_num) (ha i)) hn.le)
    · apply le_trans (min_le_left _ (S i))
      apply le_add_of_nonneg_of_le (mul_nonneg
        (div_nonneg (mul_nonneg (by norm_num) (ha i)) hn.le) (Real.exp_pos b).le)
      exact (one_le_div hb).mpr (le_of_not_ge h)
  apply le_trans (mul_le_mul_of_nonneg_left bound (hp i))
  exact le_of_eq (by ring)

end

end ParticleBias

-- Public statement comparisons and dependency reports.
example : ParticleBias.draw_const_stmt := ParticleBias.draw_const
#print axioms ParticleBias.draw_const
example : ParticleBias.draw_add_stmt := ParticleBias.draw_add
#print axioms ParticleBias.draw_add
example : ParticleBias.draw_scale_stmt := ParticleBias.draw_scale
#print axioms ParticleBias.draw_scale
example : ParticleBias.draw_affine_stmt := ParticleBias.draw_affine
#print axioms ParticleBias.draw_affine
example : ParticleBias.draw_mono_stmt := ParticleBias.draw_mono
#print axioms ParticleBias.draw_mono
example : ParticleBias.count_mean_stmt := ParticleBias.count_mean
#print axioms ParticleBias.count_mean
example : ParticleBias.count_second_stmt := ParticleBias.count_second
#print axioms ParticleBias.count_second
example : ParticleBias.sign_mean_stmt := ParticleBias.sign_mean
#print axioms ParticleBias.sign_mean
example : ParticleBias.sign_second_stmt := ParticleBias.sign_second
#print axioms ParticleBias.sign_second
example : ParticleBias.cross_mean_stmt := ParticleBias.cross_mean
#print axioms ParticleBias.cross_mean
example : ParticleBias.two_means_stmt := ParticleBias.two_means
#print axioms ParticleBias.two_means
example : ParticleBias.cross_second_stmt := ParticleBias.cross_second
#print axioms ParticleBias.cross_second
example : ParticleBias.assigned_valid_stmt := ParticleBias.assigned_valid
#print axioms ParticleBias.assigned_valid
example : ParticleBias.assigned_error_stmt := ParticleBias.assigned_error
#print axioms ParticleBias.assigned_error
example : ParticleBias.correction_bounds_stmt := ParticleBias.correction_bounds
#print axioms ParticleBias.correction_bounds
example : ParticleBias.mean_residual_stmt := ParticleBias.mean_residual
#print axioms ParticleBias.mean_residual
example : ParticleBias.spread_valid_stmt := ParticleBias.spread_valid
#print axioms ParticleBias.spread_valid
example : ParticleBias.correction_mean_stmt := ParticleBias.correction_mean
#print axioms ParticleBias.correction_mean
example : ParticleBias.one_drift_stmt := ParticleBias.one_drift
#print axioms ParticleBias.one_drift
example : ParticleBias.sample_variance_stmt := ParticleBias.sample_variance
#print axioms ParticleBias.sample_variance
example : ParticleBias.one_square_stmt := ParticleBias.one_square
#print axioms ParticleBias.one_square
example : ParticleBias.spread_loss_stmt := ParticleBias.spread_loss
#print axioms ParticleBias.spread_loss
example : ParticleBias.run_step_stmt := ParticleBias.run_step
#print axioms ParticleBias.run_step
example : ParticleBias.run_anti_stmt := ParticleBias.run_anti
#print axioms ParticleBias.run_anti
example : ParticleBias.cumulative_drift_stmt := ParticleBias.cumulative_drift
#print axioms ParticleBias.cumulative_drift
example : ParticleBias.short_bias_stmt := ParticleBias.short_bias
#print axioms ParticleBias.short_bias
example : ParticleBias.persistent_bias_stmt := ParticleBias.persistent_bias
#print axioms ParticleBias.persistent_bias
example : ParticleBias.no_population_growth_stmt := ParticleBias.no_population_growth
#print axioms ParticleBias.no_population_growth
example : ParticleBias.iid_mean_stmt := ParticleBias.iid_mean
#print axioms ParticleBias.iid_mean
example : ParticleBias.centered_total_stmt := ParticleBias.centered_total
#print axioms ParticleBias.centered_total
example : ParticleBias.mean_abs_stmt := ParticleBias.mean_abs
#print axioms ParticleBias.mean_abs
example : ParticleBias.sum_center_stmt := ParticleBias.sum_center
#print axioms ParticleBias.sum_center
example : ParticleBias.center_zero_stmt := ParticleBias.center_zero
#print axioms ParticleBias.center_zero
example : ParticleBias.total_variance_stmt := ParticleBias.total_variance
#print axioms ParticleBias.total_variance
example : ParticleBias.ratio_remainder_stmt := ParticleBias.ratio_remainder
#print axioms ParticleBias.ratio_remainder
example : ParticleBias.single_upper_stmt := ParticleBias.single_upper
#print axioms ParticleBias.single_upper
example : ParticleBias.exact_upper_stmt := ParticleBias.exact_upper
#print axioms ParticleBias.exact_upper
example : ParticleBias.sums_valid_stmt := ParticleBias.sums_valid
#print axioms ParticleBias.sums_valid
example : ParticleBias.coin_balance_stmt := ParticleBias.coin_balance
#print axioms ParticleBias.coin_balance
example : ParticleBias.coin_batch_stmt := ParticleBias.coin_batch
#print axioms ParticleBias.coin_batch
example : ParticleBias.example_run_stmt := ParticleBias.example_run
#print axioms ParticleBias.example_run
example : ParticleBias.matched_exact_bias_stmt := ParticleBias.matched_exact_bias
#print axioms ParticleBias.matched_exact_bias
example : ParticleBias.word_count_stmt := ParticleBias.word_count
#print axioms ParticleBias.word_count
example : ParticleBias.exchange_invol_stmt := ParticleBias.exchange_invol
#print axioms ParticleBias.exchange_invol
example : ParticleBias.tag_swap_stmt := ParticleBias.tag_swap
#print axioms ParticleBias.tag_swap
example : ParticleBias.per_tag_bound_stmt := ParticleBias.per_tag_bound
#print axioms ParticleBias.per_tag_bound
example : ParticleBias.mean_sum_stmt := ParticleBias.mean_sum
#print axioms ParticleBias.mean_sum
example : ParticleBias.hidden_word_bound_stmt := ParticleBias.hidden_word_bound
#print axioms ParticleBias.hidden_word_bound
example : ParticleBias.allowance_pos_stmt := ParticleBias.allowance_pos
#print axioms ParticleBias.allowance_pos
example : ParticleBias.pressure_step_stmt := ParticleBias.pressure_step
#print axioms ParticleBias.pressure_step
example : ParticleBias.pairs_sum_stmt := ParticleBias.pairs_sum
#print axioms ParticleBias.pairs_sum
example : ParticleBias.stagger_budget_stmt := ParticleBias.stagger_budget
#print axioms ParticleBias.stagger_budget
example : ParticleBias.average_coverage_stmt := ParticleBias.average_coverage
#print axioms ParticleBias.average_coverage
example : ParticleBias.survival_power_stmt := ParticleBias.survival_power
#print axioms ParticleBias.survival_power
example : ParticleBias.hidden_deficit_stmt := ParticleBias.hidden_deficit
#print axioms ParticleBias.hidden_deficit
example : ParticleBias.group_failure_stmt := ParticleBias.group_failure
#print axioms ParticleBias.group_failure
example : ParticleBias.grouped_misses_stmt := ParticleBias.grouped_misses
#print axioms ParticleBias.grouped_misses
example : ParticleBias.mass_floor_stmt := ParticleBias.mass_floor
#print axioms ParticleBias.mass_floor
example : ParticleBias.clipped_bias_stmt := ParticleBias.clipped_bias
#print axioms ParticleBias.clipped_bias
example : ParticleBias.clipped_discrepancy_stmt := ParticleBias.clipped_discrepancy
#print axioms ParticleBias.clipped_discrepancy

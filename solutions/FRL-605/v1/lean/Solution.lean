import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr

/-!
# Grouped quadratic portfolio returns

The scalar history is in deviations from one. The list stores the reset
points in chronological order and the final point is a separate argument.
These lists are witnesses in the analysis, never runtime state.
-/

open Finset
namespace Grouped
noncomputable section

def avg : List ℝ → ℝ → ℝ
  | [], z => z
  | a :: r, z => (15*a + avg r z)/16

def moment : List ℝ → ℝ → ℝ
  | [], z => z^2
  | a :: r, z => (15*a^2 + moment r z)/16

def energy : List ℝ → ℝ → ℝ → ℝ
  | [], z, b => (z-b)^2
  | a :: r, z, b => (a-b)^2 + energy r z a / 16

def close : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], z, b, c => |z-b| ≤ c
  | a :: r, z, b, c => |a-b| ≤ c ∧ close r z a (6*c)

def initial (v : ℝ) := -(v-1) + (v-1)^2/8

def row : List ℝ → ℝ → ℝ
  | [], v => initial v
  | a :: r, v => initial v - 15/16 * (v-1-a)^2/8 + (row r v - initial v)/16

def rate (r : List ℝ) (z : ℝ) := 1 - avg r z / 4

def line (r : List ℝ) (z v : ℝ) :=
  -rate r z * (v-1) - moment r z / 8

def weight (r : List ℝ) : ℝ := (1/16:ℝ)^r.length

def row_identity_stmt : Prop :=
  ∀ (r : List ℝ) (z v : ℝ), row r v = line r z v + weight r * (v-1-z)^2/8

theorem row_identity : row_identity_stmt := by
  intro r z v
  induction r with
  | nil =>
    simp only [row, initial, line, rate, avg, moment, weight, List.length_nil, pow_zero]
    ring
  | cons a r ih =>
    rw [row, ih]
    simp only [line, rate, avg, moment, weight, List.length_cons, pow_succ, initial]
    ring

def tangent_contact_stmt : Prop :=
  ∀ (r : List ℝ) (z : ℝ),
    row r (1+z) = line r z (1+z) ∧ ∀ v, line r z v ≤ row r v

theorem tangent_contact : tangent_contact_stmt := by
  intro r z
  constructor
  · rw [row_identity r z]
    ring
  · intro v
    rw [row_identity r z]
    apply le_add_of_nonneg_right
    unfold weight
    positivity

def mean_square_stmt : Prop :=
  ∀ (r : List ℝ) (z : ℝ), (avg r z)^2 ≤ moment r z

theorem mean_square : mean_square_stmt := by
  intro r z
  induction r with
  | nil => simp [avg, moment]
  | cons a r ih =>
    rw [avg, moment]
    nlinarith only [ih, sq_nonneg (a - avg r z)]

def energy_control_stmt : Prop :=
  ∀ (r : List ℝ) (z b : ℝ), energy r z b ≤ 3 * moment r z + 2*b^2

theorem energy_control : energy_control_stmt := by
  intro r z b
  induction r generalizing b with
  | nil =>
    rw [energy, moment]
    nlinarith only [sq_nonneg (z+b), sq_nonneg z]
  | cons a r ih =>
    rw [energy, moment]
    nlinarith only [ih a, sq_nonneg (a+b), sq_nonneg a]

def drift_stmt : Prop :=
  ∀ (r : List ℝ) (z b c : ℝ), 0 ≤ c → close r z b c → |avg r z - b| ≤ 2*c

theorem drift : drift_stmt := by
  intro r z b c hc h
  induction r generalizing b c with
  | nil =>
    rw [avg]
    rw [close] at h
    linarith
  | cons a r ih =>
    rw [close] at h
    have h₁ := abs_le.mp h.1
    have h₂ := abs_le.mp (ih a (6*c) (by linarith) h.2)
    rw [avg, abs_le]
    constructor <;> linarith

/-! A logarithm bound using the tangent inequality at a square root. -/

def log_window_stmt : Prop :=
  ∀ (u : ℝ), u ≤ 1/8 → -u^2 ≤ Real.log (1-u) + u

theorem log_window : log_window_stmt := by
  intro u hu
  let y := Real.sqrt (1-u)
  have hs : y^2 = 1-u := Real.sq_sqrt (by linarith)
  have hp : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hn : 9/10 ≤ y := by nlinarith
  have hf : 0 ≤ y^3 + 2*y^2 - 2 := by
    have ha : 81/100 ≤ y^2 := by nlinarith
    nlinarith [mul_le_mul hn ha (by norm_num) hp.le]
  have hb : 2*y⁻¹ ≤ 2+u+u^2 := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, inv_mul_cancel₀ hp.ne']
    have hu' : u = 1-y^2 := by linarith
    rw [hu']
    nlinarith only [mul_nonneg (sq_nonneg (y-1)) hf]
  have ht := Real.one_sub_inv_le_log_of_pos hp
  have hl : Real.log y = Real.log (1-u) / 2 := Real.log_sqrt (by linarith)
  linarith

def log_support_stmt : Prop :=
  ∀ (χ v : ℝ), 0 < χ → 0 < v → 1 + Real.log χ - χ*v ≤ -Real.log v

theorem log_support : log_support_stmt := by
  intro χ v hc hv
  have h := Real.log_le_sub_one_of_pos (mul_pos hc hv)
  rw [Real.log_mul hc.ne' hv.ne'] at h
  linarith

def slope_bound_stmt : Prop :=
  ∀ (r : List ℝ) (z : ℝ), close r z 0 (1/128) →
    1/2 ≤ rate r z ∧ rate r z ≤ 2

theorem slope_bound : slope_bound_stmt := by
  intro r z h
  have ha := abs_le.mp (drift r z 0 (1/128) (by norm_num) h)
  unfold rate
  constructor <;> linarith

def line_credit_stmt : Prop :=
  ∀ (r : List ℝ) (z v : ℝ), close r z 0 (1/128) →
    line r z v + moment r z / 16 ≤ 1 + Real.log (rate r z) - rate r z * v

theorem line_credit : line_credit_stmt := by
  intro r z v h
  have ha := abs_le.mp (drift r z 0 (1/128) (by norm_num) h)
  have hl := log_window (avg r z/4) (by linarith)
  unfold line rate
  linarith only [hl, mean_square r z]

def bank_stmt : Prop :=
  ∀ (r : List ℝ) (z v : ℝ), close r z 0 (1/128) → 0 < v →
    line r z v + energy r z 0 / 48 ≤ -Real.log v

theorem bank : bank_stmt := by
  intro r z v h hv
  have hc : 0 < rate r z := by linarith [(slope_bound r z h).1]
  refine le_trans ?_ (log_support _ _ hc hv)
  linarith only [energy_control r z 0, line_credit r z v h]

def row_budget_stmt : Prop :=
  ∀ (r : List ℝ) (z : ℝ), close r z 0 (1/128) →
    rate r z * (1+z) ≤ 2 - row r (1+z)

theorem row_budget : row_budget_stmt := by
  intro r z h
  have hχ := slope_bound r z h
  have hχ' : 0 < rate r z := by linarith
  have hl := Real.log_le_sub_one_of_pos hχ'
  have hS : 0 ≤ moment r z := (sq_nonneg _).trans (mean_square r z)
  rw [(tangent_contact r z).1]
  linarith [line_credit r z (1+z) h]

/-! The ledger uses a moving lower bound given by the optimal objective
minus sixteen times the gap. A soft batch is one event. The discounted
groups are counted when their volume updates are serviced. -/

structure State where
  minimum : ℝ
  gap : ℝ
  nonneg : 0 ≤ gap

def balance (x : State) := x.minimum - 16*x.gap

inductive Move (c : ℝ) (x y : State) : ℕ → Prop
  | insert (j : ℝ) (hj : 0 ≤ j) (hm : y.minimum = x.minimum + j - x.gap)
      (hg : y.gap ≤ j / 32) : Move c x y 0
  | merge (hm : y.minimum = x.minimum) (hg : y.gap ≤ x.gap) : Move c x y 0
  | batch (hm : x.minimum - 15*x.gap ≤ y.minimum)
      (hg : y.gap ≤ x.gap/16) : Move c x y 0
  | volume (hm : x.minimum - c ≤ y.minimum)
      (hg : y.gap ≤ (x.gap + c)/16) : Move c x y 1

inductive Run (c : ℝ) (x : State) : State → ℕ → Prop
  | start : Run c x x 0
  | next {y z : State} {n k : ℕ} (past : Run c x y n)
      (step : Move c y z k) : Run c x z (n+k)

def change_stmt : Prop :=
  ∀ (c : ℝ) (x y : State) (k : ℕ), Move c x y k →
    balance x ≤ balance y + 2*c*k

theorem change : change_stmt := by
  intro c x y k hm
  unfold balance
  have hx := x.nonneg
  cases hm <;> norm_num <;> linarith

def telescope_stmt : Prop :=
  ∀ (c : ℝ) (x y : State) (n : ℕ), Run c x y n →
    balance x ≤ balance y + 2*c*n

theorem telescope : telescope_stmt := by
  intro c x y n h
  induction h with
  | start => simp
  | @next y z n k _ hmove ih =>
    rw [Nat.cast_add]
    linarith only [ih, change c y z k hmove]

def minimum_floor_stmt : Prop :=
  ∀ (c : ℝ) (x y : State) (n : ℕ), Run c x y n → x.gap = 0 →
    x.minimum - 2*c*n ≤ y.minimum

theorem minimum_floor : minimum_floor_stmt := by
  intro c x y n h hz
  have hl := telescope c x y n h
  unfold balance at hl
  linarith only [hl, hz, y.nonneg]

structure Sample where
  resets : List ℝ
  last : ℝ
  comparator : ℝ
  interior : 0 < comparator
  tracked : close resets last 0 (1/128)

def charge (s : Sample) := energy s.resets s.last 0

def tangent (s : Sample) := line s.resets s.last s.comparator

def tested_regret (s : Sample) := Real.log s.comparator

def portfolio_sum_stmt : Prop :=
  ∀ (n : ℕ) (samples : Fin n → Sample),
    (∑ i, tangent (samples i)) + (∑ i, charge (samples i)) / 48 ≤
      -(∑ i, tested_regret (samples i))

theorem portfolio_sum : portfolio_sum_stmt := by
  intro n samples
  rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum (fun i _ => bank _ _ _ (samples i).tracked (samples i).interior)

def portfolio_bound_stmt : Prop :=
  ∀ (n : ℕ) (samples : Fin n → Sample) (x y : State) (k : ℕ) (c budget : ℝ),
    Run c x y k → x.gap = 0 → 2*c ≤ (1/65536:ℝ)/48 →
    (k:ℝ)/65536 ≤ ∑ i, charge (samples i) →
    y.minimum ≤ (∑ i, tangent (samples i)) + budget →
    (∑ i, tested_regret (samples i)) ≤ budget - x.minimum

theorem portfolio_bound : portfolio_bound_stmt := by
  intro n samples x y k c budget hr hz hc he hb
  have hk := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)
  linarith only [minimum_floor c x y k hr hz, hk, he, hb, portfolio_sum n samples]

/-! Two proof obligations for operations on the determinant. The first
works with any function of a log scale, including a log determinant whose
other arguments vary with the state. The second handles all discounted
directions at once. -/

def repriced {I : Type} (F : I → ℝ → ℝ) (rate : ℝ) (i : I) (s : ℝ) :=
  F i s - rate*s

def discounted {I : Type} (F : I → ℝ → ℝ) (rate factor : ℝ) (i : I) (s : ℝ) :=
  F i (s + Real.log factor) - rate*s

def price_cap_stmt : Prop :=
  ∀ (I : Type) (F : I → ℝ → ℝ) (rate factor m : ℝ), 0 < factor → factor ≤ 1 →
    (∀ i s, s ≤ 0 → m ≤ repriced F rate i s) →
    ∀ i s, s ≤ 0 → m - rate*Real.log (1/factor) ≤ discounted F rate factor i s

theorem price_cap : price_cap_stmt := by
  intro I F rate factor m hf hf' hm i s hs
  have hlog : Real.log factor ≤ 0 := Real.log_nonpos hf.le hf'
  have h := hm i (s + Real.log factor) (by linarith)
  unfold repriced at h
  unfold discounted
  rw [one_div, Real.log_inv]
  linarith

def simultaneous_square_stmt : Prop :=
  ∀ (n : ℕ) (a w p : Fin n → ℝ),
    15/16 * (∑ i, (a i - p i)^2) ≤ (∑ i, (a i-w i)^2) + 15*(∑ i, (w i-p i)^2)

theorem simultaneous_square : simultaneous_square_stmt := by
  intro n a w p
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i _
  nlinarith only [sq_nonneg (a i - 16*w i + 15*p i)]

def batch_floor_stmt : Prop :=
  ∀ (n : ℕ) (a w p : Fin n → ℝ) (f m g : ℝ),
    m + (∑ i, (a i-w i)^2)/2 ≤ f →
    (∑ i, (w i-p i)^2)/2 ≤ g →
    m - 15*g ≤ f - (15/16)*(∑ i, (a i-p i)^2)/2

theorem batch_floor : batch_floor_stmt := by
  intro n a w p f m g hf hg
  linarith only [simultaneous_square n a w p, hf, hg]

def cost_strict_stmt : Prop :=
  ∀ (τ : ℝ), τ ≤ 2 / 2^60 →
    2 * (65536*τ*Real.log 16) ≤ (1/65536:ℝ)/48

theorem cost_strict : cost_strict_stmt := by
  intro τ ht
  have hl := Real.log_le_sub_one_of_pos (x := 16) (by norm_num)
  have hp := Real.log_nonneg (x := 16) (by norm_num)
  have h := mul_le_mul_of_nonneg_right ht hp
  linarith only [hl,h]

def ceiling_count_stmt : Prop :=
  ∀ (n d : ℕ) (τ : ℝ) (l : Fin n → ℝ),
    2 ≤ d → 8*2^60*d < n → (1:ℝ)/2^60 ≤ τ →
    (∀ i, 0 ≤ l i) → (∑ i, l i) ≤ (d:ℝ)-1 →
    ∃ i j, i ≠ j ∧ l i ≤ τ/4 ∧ l j ≤ τ/4

theorem ceiling_count : ceiling_count_stmt := by
  intro n d τ l hd hn ht hpos hsum
  have hsize : (8:ℝ)*2^60*d < n := by exact_mod_cast hn
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : 0 < (n:ℝ) := by linarith
  obtain ⟨i,hi⟩ : ∃ i, l i ≤ τ/4 := by
    by_contra! hh
    have hh' : ∑ _i : Fin n, (1:ℝ)/2^62 ≤ ∑ i, l i :=
      Finset.sum_le_sum (fun i _ => by linarith only [ht, hh i])
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh'
    linarith
  refine ⟨i, ?_⟩
  by_contra! h
  have he : ∑ _j ∈ (univ : Finset (Fin n)).erase i, (1:ℝ)/2^62 ≤
      ∑ j ∈ (univ : Finset (Fin n)).erase i, l j := by
    refine Finset.sum_le_sum ?_
    intro j hj
    have hne := (Finset.ne_of_mem_erase hj).symm
    linarith only [ht, h j hne hi]
  have hcard : 1 ≤ n := by omega
  rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_sub hcard, Nat.cast_one] at he
  rw [← add_sum_erase _ l (mem_univ i)] at hsum
  linarith [hpos i]

/-! Insertion. Dual lengths a,b,L denote portfolio gap square roots
and a squared inverse form. An arbitrarily small signal must afford the
entire correction. -/

def young_signal_stmt : Prop :=
  ∀ (e g L : ℝ), 0 ≤ e → 0 ≤ g → 0 ≤ L →
    5*Real.sqrt L*(Real.sqrt e + Real.sqrt g) ≤ (e+g)/2 + 25*L

theorem young_signal : young_signal_stmt := by
  intro e g L he hg hl
  nlinarith only [Real.sq_sqrt he,Real.sq_sqrt hg,Real.sq_sqrt hl,
    sq_nonneg (Real.sqrt e - 5*Real.sqrt L), sq_nonneg (Real.sqrt g - 5*Real.sqrt L)]

def log_price_stmt : Prop :=
  ∀ (x : ℝ), 0 ≤ x → x ≤ 1 → x/2 ≤ Real.log (1+x)

theorem log_price : log_price_stmt := by
  intro x hx hu
  have hp : 0 < 1+x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hp
  refine le_trans ?_ h
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul,inv_mul_cancel₀ hp.ne']
  nlinarith

def joint_gain_stmt : Prop :=
  ∀ (e g L l u : ℝ), 0 ≤ e → 0 ≤ g → 0 ≤ L → L/8 ≤ l → l ≤ 4 →
    u ≤ 5*Real.sqrt L*(Real.sqrt e + Real.sqrt g) →
    (e+g)/2 + 4096*l ≤ e - u + u^2/8 + 65536*Real.log (1+l/4) + g

theorem joint_gain : joint_gain_stmt := by
  intro e g L l u he hg hL hLl hl hu
  have hp := log_price (l/4) (by linarith) (by linarith)
  nlinarith only [young_signal e g L he hg hL, hp, hu, hLl, hL, sq_nonneg u]

def tiny_signal_stmt : Prop :=
  ∀ (e g l v J : ℝ), 0 ≤ e → 0 ≤ g → 0 ≤ l → 0 ≤ v → v ≤ 4*l →
    (e+g)/2+4096*l ≤ J →
    2*g + 65536*Real.log (1+v/4) ≤ 20*J

theorem tiny_signal : tiny_signal_stmt := by
  intro e g l v J he hg hl hv hv' hJ
  have hp := Real.log_le_sub_one_of_pos (x := 1+v/4) (by linarith)
  linarith

def at_play_stmt : Prop :=
  ∀ (d : ℕ) (p y : Fin d → ℝ), (∀ i, 0 ≤ p i * y i) →
    (∑ i, p i * y i) = 1 → (∑ i, p i ^ 2 * y i ^ 2) ≤ 1

theorem at_play : at_play_stmt := by
  intro d p y hp hs
  calc
    _ ≤ ∑ i, p i * y i := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have h : p i*y i ≤ 1 := (single_le_sum (f := fun j => p j*y j)
        (fun j _ => hp j) hi).trans_eq hs
      rw [← mul_pow]
      nlinarith only [h,hp i]
    _ = 1 := hs

/-! The perturbation avoids all resonances up to the group cap. The
count in a set of groups is an integer, including when the matrices have
rank greater than one. -/

def trace_distance_stmt : Prop :=
  ∀ (a d j k : ℕ), 2 ≤ a → 1 ≤ d → 1 ≤ j → j ≤ 8*a*d+1 →
    let ν : ℝ := 1/(100*(a:ℝ)^2*d)
    let τ : ℝ := 1/(a:ℝ) + ν
    (j:ℝ)*ν ≤ |(j:ℝ)*τ-k|

theorem trace_distance : trace_distance_stmt := by
  intro a d j k ha hd _ hj
  dsimp only
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (j:ℝ) ≤ 8*(a:ℝ)*d+1 := by exact_mod_cast hj
  have ha0 : (0:ℝ) < a := by linarith
  have hd0 : (0:ℝ) < d := by linarith
  have hjq : (j:ℝ)*(1/(a:ℝ)) = (j:ℝ)/a := by ring
  by_cases h : a*k ≤ j
  · apply le_trans _ (le_abs_self _)
    have h' : (a:ℝ)*k ≤ j := by exact_mod_cast h
    have h₁ : (k:ℝ) ≤ (j:ℝ)/a := (le_div_iff₀ ha0).2 (by linarith)
    rw [mul_add, hjq]
    linarith only [h₁]
  · apply le_trans _ (neg_le_abs _)
    have h' : (j:ℝ)+1 ≤ (a:ℝ)*k := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h)
    have h₁ : ((j:ℝ)+1)/a ≤ (k:ℝ) := (div_le_iff₀ ha0).2 (by linarith)
    have h₂ : 2*(j:ℝ)*(1/(100*(a:ℝ)^2*d)) ≤ 1/(a:ℝ) := by
      field_simp
      nlinarith [mul_le_mul ha' hd' (by norm_num) ha0.le]
    rw [add_div] at h₁
    rw [mul_add, hjq]
    linarith only [h₁,h₂]

def expect {n : ℕ} (p x : Fin n → ℝ) := ∑ i, p i * x i

def variance {n : ℕ} (p x : Fin n → ℝ) (m : ℝ) := ∑ i, p i * (x i-m)^2

lemma integer_sign (x k : ℕ) : 0 ≤ ((x:ℝ)-k)*((x:ℝ)-k-1) := by
  rcases le_or_gt x k with h|h
  · have h' : (x:ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : (k:ℝ)+1 ≤ x := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

def count_variance_stmt : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ) (x : Fin n → ℕ) (k : ℕ) (m : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    expect p (fun i => x i) = m →
    (m-k)*(1-(m-k)) ≤ variance p (fun i => x i) m

theorem count_variance : count_variance_stmt := by
  intro n p x k m hp ht hm
  have h :
      ∑ i, (p i * ((m-k)*(1-(m-k))) + (1-2*(m-k)) * (p i * x i - p i * m)) ≤
      ∑ i, p i * ((x i:ℝ)-m)^2 := by
    refine Finset.sum_le_sum ?_
    intro i _
    nlinarith only [mul_nonneg (hp i) (integer_sign (x i) k)]
  rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_sub_distrib, ← Finset.sum_mul, ht] at h
  unfold expect at hm
  unfold variance
  simp only [hm, one_mul, sub_self, mul_zero, add_zero] at h
  exact h

def cut_lower_stmt : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ) (x : Fin n → ℕ) (k : ℕ) (m target gap : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    expect p (fun i => x i) = m →
    (k:ℝ) ≤ m → m ≤ (k:ℝ)+1 → |m-target| ≤ gap/2 →
    gap ≤ |target-k| → gap ≤ |target-((k:ℝ)+1)| →
    gap/4 ≤ variance p (fun i => x i) m

theorem cut_lower : cut_lower_stmt := by
  intro n p x k m target gap hp ht hm hlo hhi hc hk hk'
  apply le_trans _ (count_variance n p x k m hp ht hm)
  have h₁ : gap/2 ≤ m-k := by
    have h := abs_sub_le target m k
    rw [abs_sub_comm target m, abs_of_nonneg (sub_nonneg.mpr hlo)] at h
    linarith
  have h₂ : gap/2 ≤ 1-(m-k) := by
    have h := abs_sub_le target m ((k:ℝ)+1)
    rw [abs_sub_comm target m, abs_of_nonpos (sub_nonpos.mpr hhi)] at h
    linarith
  rcases le_total (m-k) (1/2:ℝ) with h|h
  · nlinarith only [h, h₁, hlo]
  · nlinarith only [h, h₂, hhi]

/-! Layer bounds for the logarithmic coordinates. -/

def orderedWith {n : ℕ} (x y : Fin n → ℝ) :=
  ∀ i j, x i ≤ x j → y i ≤ y j

def lapPair {n : ℕ} (e : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :=
  ∑ i, ∑ j, e i j * ((x i - x j)*(y i-y j))

def layer_covariance_stmt : Prop :=
  ∀ (n : ℕ) (e : Fin n → Fin n → ℝ) (q x y : Fin n → ℝ),
    (∀ i j, 0 ≤ e i j) → orderedWith q x → orderedWith q y →
    0 ≤ lapPair e x y

theorem layer_covariance : layer_covariance_stmt := by
  intro n e q x y he hx hy
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  apply mul_nonneg (he i j)
  rcases le_total (q i) (q j) with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx i j h))
      (sub_nonpos.mpr (hy i j h))
  · exact mul_nonneg (sub_nonneg.mpr (hx j i h)) (sub_nonneg.mpr (hy j i h))

def layer_square_stmt : Prop :=
  ∀ (m n : ℕ) (layers : Fin m → Fin n → ℝ),
    (∑ i, (∑ j, layers j i)^2) ≤ (m:ℝ) * ∑ j, ∑ i, (layers j i)^2

theorem layer_square : layer_square_stmt := by
  intro m n layers
  rw [Finset.sum_comm (f := fun j i => (layers j i)^2), Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m))
    (fun _ => (1:ℝ)) (fun j => layers j i)

def layer_growth_stmt : Prop :=
  ∀ (n m k : ℕ) (small : Fin k → Fin n → ℝ) (large q : Fin n → ℝ) (B : ℝ),
    k ≤ 2*m → 0 ≤ B → (∑ j, ∑ i, (small j i)^2) ≤ B →
    (∑ i, (large i)^2) ≤ B^2 →
    (∀ i, q i = (∑ j, small j i) + large i) →
    (∑ i, (q i)^2) ≤ 4*(m:ℝ)*B + 2*B^2

theorem layer_growth : layer_growth_stmt := by
  intro n m k small large q B hk hb hs hl hq
  have hk' : (k:ℝ) ≤ 2*m := by exact_mod_cast hk
  have hc := (layer_square k n small).trans
    (mul_le_mul hk' hs (by positivity) (by positivity))
  calc
    _ ≤ ∑ i, (2*(∑ j, small j i)^2 + 2*(large i)^2) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hq i]
      nlinarith only [sq_nonneg ((∑ j, small j i)-large i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith

def spectral_split_stmt : Prop :=
  ∀ (j ν μ b δ cost : ℝ),
    0 ≤ μ → 0 ≤ ν → 0 ≤ j → 0 ≤ δ →
    (j*ν/2 ≤ b → μ*b*δ ≤ cost) →
    (b < j*ν/2 → μ*(j*ν/4)/81/2 * min (δ^2) δ ≤ cost) →
    μ/648 * j * ν * min (δ^2) δ ≤ cost

theorem spectral_split : spectral_split_stmt := by
  intro j ν μ b δ cost hm hv hj hd hlarge hsmall
  rcases le_or_gt (j*ν/2) b with h|h
  · apply le_trans _ (hlarge h)
    have h' : j*ν/648 ≤ b := by nlinarith only [h,mul_nonneg hj hv]
    have hb : 0 ≤ b := by linarith [mul_nonneg hj hv]
    have hx : (j*ν/648) * min (δ^2) δ ≤ b * δ :=
      mul_le_mul h' (min_le_right _ _) (le_min (sq_nonneg _) hd) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hx hm]
  · linarith only [hsmall h]

def fixed_ball_stmt : Prop :=
  ∀ (H g r : ℝ), 1 ≤ H → 0 ≤ g → g ≤ 1 → 0 ≤ r →
    min (r^2) r ≤ H^2*g → r^2 ≤ H^4*g

theorem fixed_ball : fixed_ball_stmt := by
  intro H g r hh hg hg' hr h
  rcases min_le_iff.mp h with ha|ha
  · have hb : H^2 ≤ H^4 := by nlinarith [sq_nonneg (H^2-1)]
    exact ha.trans (mul_le_mul_of_nonneg_right hb hg)
  · have hb := mul_le_mul ha ha hr (by positivity)
    have hc := mul_le_mul_of_nonneg_left (show g*g ≤ g by nlinarith) (show 0 ≤ H^4 by positivity)
    linarith only [hb,hc]

/-! Real multipliers are represented using products and divisions.
Only the analysis takes logarithms. -/

def fieldScale (r q : ℝ) (P : ℕ) := r * (1+q/(P:ℝ))^P

def multiplier_error_stmt : Prop :=
  ∀ (r q : ℝ) (P : ℕ), 0 < r → 0 < P → -(P:ℝ)/8 ≤ q →
    0 < fieldScale r q P ∧
    0 ≤ q - Real.log (fieldScale r q P / r) ∧
    q - Real.log (fieldScale r q P / r) ≤ q^2/(P:ℝ)

theorem multiplier_error : multiplier_error_stmt := by
  intro r q P hr hP hq
  have h : (0:ℝ) < P := by exact_mod_cast hP
  have hb : -(1/8:ℝ) ≤ q/P := (le_div_iff₀ h).2 (by linarith)
  have ha : 0 < 1 + q/P := by linarith
  have hl := Real.log_le_sub_one_of_pos ha
  have hlow := log_window (-(q/P)) (by linarith)
  rw [sub_neg_eq_add] at hlow
  have hq' : (P:ℝ)*(q/P) = q := by field_simp
  have hq'' : (P:ℝ)*(-(q/P))^2 = q^2/P := by field_simp
  unfold fieldScale
  refine ⟨mul_pos hr (pow_pos ha P),?_⟩
  rw [mul_div_cancel_left₀ _ hr.ne', Real.log_pow]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl h.le,hq']
  · linarith only [mul_le_mul_of_nonneg_left hlow h.le,hq',hq'']

def clipped_error_stmt : Prop :=
  ∀ (r b opt D ε : ℝ), 0 ≤ r → r/2 ≤ b → b ≤ r → opt ≤ r → opt ≤ D →
    0 ≤ ε → r-b ≤ ε*r^2 →
    0 ≤ opt-min opt b ∧ opt-min opt b ≤ 4*ε*D^2

theorem clipped_error : clipped_error_stmt := by
  intro r b opt D ε hr hb hb' ho hd he hm
  refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
  rcases le_total opt b with h|h
  · rw [min_eq_left h,sub_self]
    positivity
  · rw [min_eq_right h]
    have h₁ : r ≤ 2*D := by linarith
    have h₂ : r^2 ≤ 4*D^2 := by nlinarith
    linarith only [ho,hm,mul_le_mul_of_nonneg_left h₂ he]

def scaled_point_stmt : Prop :=
  ∀ (r q : ℝ) (P : ℕ), 0 < r → 0 < P → -(P:ℝ)/8 ≤ q →
    q ≤ -Real.log r → fieldScale r q P ≤ 1

theorem scaled_point : scaled_point_stmt := by
  intro r q P hr hP hq hc
  have h := multiplier_error r q P hr hP hq
  have hl := h.2.1
  rw [Real.log_div h.1.ne' hr.ne'] at hl
  exact (Real.log_le_log_iff h.1 zero_lt_one).mp (by rw [Real.log_one]; linarith)

def projection_scalar_stmt : Prop :=
  ∀ (v u b d : ℝ), u ≤ b →
    let z := min (v-d) b
    d*(z-u) ≤ ((v-u)^2 - (z-u)^2 - (z-v)^2)/2

theorem projection_scalar : projection_scalar_stmt := by
  intro v u b d hu
  dsimp only
  rcases le_total (v-d) b with h|h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

def projection_array_stmt : Prop :=
  ∀ (n : ℕ) (v u b d : Fin n → ℝ), (∀ i, u i ≤ b i) →
    let z := fun i => min (v i - d i) (b i)
    (∑ i, d i*(z i-u i)) ≤
      ((∑ i, (v i-u i)^2) - (∑ i, (z i-u i)^2) - (∑ i, (z i-v i)^2))/2

theorem projection_array : projection_array_stmt := by
  intro n v u b d hu
  dsimp only
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_le_sum (fun i _ => projection_scalar _ _ _ _ (hu i))

/-! In the scalar energy calculation, gx,gy,gn and gc are gaps.
dy is the gradient pairing with the momentum step, dc the pairing
with the comparator minus the old momentum, and dz is the computed
pairing with the new momentum minus the comparator. -/

def accelerated_step_stmt : Prop :=
  ∀ (s L gx gy gn gc dy dc dz r r' step ε : ℝ),
    1 ≤ s → 0 ≤ gx →
    s^2 * (gn-gy) ≤ s*dy + L*step/2 →
    s*gy + dc ≤ (s-1)*gx + gc →
    dy - dc ≤ dz + ε →
    s*dz ≤ L*(r-r'-step)/2 →
    s^2*gn + L*r'/2 ≤ (s-1/2)^2*gx + L*r/2 + s*(gc+ε)

theorem accelerated_step : accelerated_step_stmt := by
  intro s L gx gy gn gc dy dc dz r r' step ε hs hx hsm hco herr hpr
  have hp : 0 ≤ s := by linarith
  linarith only [hx,hsm,mul_le_mul_of_nonneg_left hco hp,
    mul_le_mul_of_nonneg_left herr hp,hpr]

def phase_prefix_stmt : Prop :=
  ∀ (n : ℕ) (energy : ℕ → ℝ) (s₀ g err : ℝ),
    energy 0 ≤ (1+2/(2:ℝ)^40)*s₀^2*g →
    (∀ k < n, energy (k+1) ≤ energy k + 5*s₀*err) →
    0 ≤ s₀ → 0 ≤ g → 0 ≤ err → (n:ℝ) ≤ 8*s₀ → err ≤ g/100 →
    energy n ≤ 2*s₀^2*g

theorem phase_prefix : phase_prefix_stmt := by
  intro n en a g err h0 hstep ha hg he hn herr
  have h : en n ≤ en 0 + (n:ℝ)*(5*a*err) := by
    clear hn
    induction n with
    | zero => simp
    | succ k ih =>
      have hh := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      rw [Nat.cast_succ]
      linarith only [hh,hstep k (Nat.lt_succ_self k)]
  have h₁ := mul_le_mul_of_nonneg_right hn (show 0 ≤ 5*a*err by positivity)
  have h₂ := mul_le_mul_of_nonneg_left herr (sq_nonneg a)
  linarith only [h,h0,h₁,h₂,mul_nonneg (sq_nonneg a) hg]

def phase_contraction_stmt : Prop :=
  ∀ (a g r x out : ℝ), 0 < a → 0 ≤ g → 0 ≤ r →
    (5*a)^2*x + r ≤ 2*a^2*g → out ≤ x + g/100 → out ≤ g/2

theorem phase_contraction : phase_contraction_stmt := by
  intro a g r x out ha hg hr hx ho
  have h : x ≤ (2/25)*g := by
    apply le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    linarith
  linarith

def geometric_phases_stmt : Prop :=
  ∀ (n : ℕ) (g : ℕ → ℝ),
    (∀ k < n, g (k+1) ≤ g k / 2) →
    2^n * g n ≤ g 0

theorem geometric_phases : geometric_phases_stmt := by
  intro n g hg
  induction n with
  | zero => simp
  | succ k ih =>
    have h := ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    have hi := mul_le_mul_of_nonneg_left (hg k (Nat.lt_succ_self k))
      (show 0 ≤ (2:ℝ)^k by positivity)
    rw [pow_succ]
    linarith only [h,hi]

def prefix_resets_stmt : Prop :=
  ∀ (r m n : ℕ), 16 ≤ r → n ≤ m*r →
    2^(r-1) ≤ (n:ℝ)^2/4 → (r:ℝ)^4 ≤ 2^r →
    2*(r:ℝ)^2 ≤ (m:ℝ)^2

theorem prefix_resets : prefix_resets_stmt := by
  intro r m n hr hn hmove hexp
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn' : (n:ℝ) ≤ m*(r:ℝ) := by exact_mod_cast hn
  have he : (2:ℝ)^r = 2^(r-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hsq := mul_le_mul hn' hn' (Nat.cast_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^2 by positivity)
  linarith only [he,hexp,hmove,hsq]

end

end Grouped

-- Public statement comparisons and dependency reports.
example : Grouped.row_identity_stmt := Grouped.row_identity
#print axioms Grouped.row_identity
example : Grouped.tangent_contact_stmt := Grouped.tangent_contact
#print axioms Grouped.tangent_contact
example : Grouped.mean_square_stmt := Grouped.mean_square
#print axioms Grouped.mean_square
example : Grouped.energy_control_stmt := Grouped.energy_control
#print axioms Grouped.energy_control
example : Grouped.drift_stmt := Grouped.drift
#print axioms Grouped.drift
example : Grouped.log_window_stmt := Grouped.log_window
#print axioms Grouped.log_window
example : Grouped.log_support_stmt := Grouped.log_support
#print axioms Grouped.log_support
example : Grouped.slope_bound_stmt := Grouped.slope_bound
#print axioms Grouped.slope_bound
example : Grouped.line_credit_stmt := Grouped.line_credit
#print axioms Grouped.line_credit
example : Grouped.bank_stmt := Grouped.bank
#print axioms Grouped.bank
example : Grouped.row_budget_stmt := Grouped.row_budget
#print axioms Grouped.row_budget
example : Grouped.change_stmt := Grouped.change
#print axioms Grouped.change
example : Grouped.telescope_stmt := Grouped.telescope
#print axioms Grouped.telescope
example : Grouped.minimum_floor_stmt := Grouped.minimum_floor
#print axioms Grouped.minimum_floor
example : Grouped.portfolio_sum_stmt := Grouped.portfolio_sum
#print axioms Grouped.portfolio_sum
example : Grouped.portfolio_bound_stmt := Grouped.portfolio_bound
#print axioms Grouped.portfolio_bound
example : Grouped.price_cap_stmt := Grouped.price_cap
#print axioms Grouped.price_cap
example : Grouped.simultaneous_square_stmt := Grouped.simultaneous_square
#print axioms Grouped.simultaneous_square
example : Grouped.batch_floor_stmt := Grouped.batch_floor
#print axioms Grouped.batch_floor
example : Grouped.cost_strict_stmt := Grouped.cost_strict
#print axioms Grouped.cost_strict
example : Grouped.ceiling_count_stmt := Grouped.ceiling_count
#print axioms Grouped.ceiling_count
example : Grouped.young_signal_stmt := Grouped.young_signal
#print axioms Grouped.young_signal
example : Grouped.log_price_stmt := Grouped.log_price
#print axioms Grouped.log_price
example : Grouped.joint_gain_stmt := Grouped.joint_gain
#print axioms Grouped.joint_gain
example : Grouped.tiny_signal_stmt := Grouped.tiny_signal
#print axioms Grouped.tiny_signal
example : Grouped.at_play_stmt := Grouped.at_play
#print axioms Grouped.at_play
example : Grouped.trace_distance_stmt := Grouped.trace_distance
#print axioms Grouped.trace_distance
example : Grouped.count_variance_stmt := Grouped.count_variance
#print axioms Grouped.count_variance
example : Grouped.cut_lower_stmt := Grouped.cut_lower
#print axioms Grouped.cut_lower
example : Grouped.layer_covariance_stmt := Grouped.layer_covariance
#print axioms Grouped.layer_covariance
example : Grouped.layer_square_stmt := Grouped.layer_square
#print axioms Grouped.layer_square
example : Grouped.layer_growth_stmt := Grouped.layer_growth
#print axioms Grouped.layer_growth
example : Grouped.spectral_split_stmt := Grouped.spectral_split
#print axioms Grouped.spectral_split
example : Grouped.fixed_ball_stmt := Grouped.fixed_ball
#print axioms Grouped.fixed_ball
example : Grouped.multiplier_error_stmt := Grouped.multiplier_error
#print axioms Grouped.multiplier_error
example : Grouped.clipped_error_stmt := Grouped.clipped_error
#print axioms Grouped.clipped_error
example : Grouped.scaled_point_stmt := Grouped.scaled_point
#print axioms Grouped.scaled_point
example : Grouped.projection_scalar_stmt := Grouped.projection_scalar
#print axioms Grouped.projection_scalar
example : Grouped.projection_array_stmt := Grouped.projection_array
#print axioms Grouped.projection_array
example : Grouped.accelerated_step_stmt := Grouped.accelerated_step
#print axioms Grouped.accelerated_step
example : Grouped.phase_prefix_stmt := Grouped.phase_prefix
#print axioms Grouped.phase_prefix
example : Grouped.phase_contraction_stmt := Grouped.phase_contraction
#print axioms Grouped.phase_contraction
example : Grouped.geometric_phases_stmt := Grouped.geometric_phases
#print axioms Grouped.geometric_phases
example : Grouped.prefix_resets_stmt := Grouped.prefix_resets
#print axioms Grouped.prefix_resets

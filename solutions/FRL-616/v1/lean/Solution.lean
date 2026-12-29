import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hidden paths and experiments with limited feedback

The path has k column positions. Position zero is a fixed anchor.
The first k rows take successive differences. The bit determines
whether the final payoff reads the mass left at the end of the path.

The experiment calculation uses binary trees. A fixed choice of hidden
labels, learner randomness and draws away from one cell leaves a binary
successor at the designated cell in each episode. Branches at visits
that did not occur may use an ignored fair coin.
-/

open Finset
namespace BatchPath
noncomputable section

def line (k : ℕ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 / (k : ℝ)
  | i+1 => y i

def top (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => max (top u i) (u i - u (i+1))

def best (k : ℕ) (b : Bool) (y : ℕ → ℝ) : ℝ :=
  max (top (line k y) k) (if b then line k y k else 0)

def price (k : ℕ) (b : Bool) : ℝ :=
  if b then 1 / ((k : ℝ) * ((k : ℝ) + 1)) else 0

def feasible (k : ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ i < k, 0 ≤ y i) ∧ (∑ i ∈ range k, y i) ≤ 1

def top_nonnegative_stmt : Prop :=
  ∀ (u : ℕ → ℝ) (k : ℕ), 0 ≤ top u k

theorem top_nonnegative : top_nonnegative_stmt := by
  intro u k
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

def top_control_stmt : Prop :=
  ∀ {u : ℕ → ℝ} {k : ℕ} {c : ℝ}, 0 ≤ c →
    (∀ i < k, u i - u (i+1) ≤ c) → top u k ≤ c

theorem top_control : top_control_stmt := by
  intro u k c hc hs
  induction k with
  | zero => exact hc
  | succ k ih =>
    exact max_le (ih fun i h => hs i (Nat.lt_succ_of_lt h)) (hs k (Nat.lt_succ_self k))

def telescoping_stmt : Prop :=
  ∀ (u : ℕ → ℝ) (k : ℕ), u 0 - u k ≤ (k : ℝ) * top u k

theorem telescoping : telescoping_stmt := by
  intro u k
  induction k with
  | zero => simp
  | succ k ih =>
    have a : top u k ≤ top u (k+1) := le_max_left _ _
    have b : u k - u (k+1) ≤ top u (k+1) := le_max_right _ _
    rw [Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) k)]

def row_bound_stmt : Prop :=
  ∀ (k : ℕ) (y : ℕ → ℝ) (b : Bool),
    1 / (k : ℝ) - line k y k ≤ (k : ℝ) * best k b y

theorem row_bound : row_bound_stmt := by
  intro k y b
  exact (telescoping (line k y) k).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg k))

def secure_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ b y, price k b ≤ best k b y

theorem secure : secure_stmt := by
  intro k hk b y
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  cases b with
  | false =>
    exact (top_nonnegative (line k y) k).trans (le_max_left _ _)
  | true =>
    have he : line k y k ≤ best k true y := le_max_right _ _
    have hs : 1 / (k : ℝ) ≤ ((k : ℝ) + 1) * best k true y := by
      linarith [row_bound k y true]
    change 1 / ((k : ℝ) * ((k : ℝ) + 1)) ≤ _
    apply (div_le_iff₀ (by positivity)).2
    have hm := (div_le_iff₀ hp).1 hs
    linarith

def equalMass (k : ℕ) (_i : ℕ) : ℝ := 1 / (k : ℝ)

def ramp (k : ℕ) (i : ℕ) : ℝ :=
  ((k : ℝ) - (i : ℝ)) / ((k : ℝ) * ((k : ℝ)+1))

def equal_feasible_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → feasible k (equalMass k)

theorem equal_feasible : equal_feasible_stmt := by
  intro k hk
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  · intro i _
    unfold equalMass
    positivity
  · simp only [equalMass, sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by field_simp)

def ramp_feasible_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → feasible k (ramp k)

theorem ramp_feasible : ramp_feasible_stmt := by
  intro k hk
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  constructor
  · intro i hi
    unfold ramp
    have hit : (i : ℝ) < k := by exact_mod_cast hi
    exact div_nonneg (sub_nonneg.mpr hit.le) (by positivity)
  · apply le_trans _ (equal_feasible hk).2
    apply sum_le_sum
    intro i _
    unfold ramp equalMass
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]

def on_equal_stmt : Prop :=
  ∀ (k i : ℕ), line k (equalMass k) i = 1 / (k : ℝ)

theorem on_equal : on_equal_stmt := by
  intro k i
  cases i <;> rfl

def on_ramp_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ i : ℕ,
    line k (ramp k) i = ((k : ℝ) + 1 - i) / ((k : ℝ) * ((k : ℝ)+1))

theorem on_ramp : on_ramp_stmt := by
  intro k hk i
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  cases i with
  | zero =>
    simp only [line, Nat.cast_zero, sub_zero]
    field_simp
  | succ n =>
    change ramp k n = _
    unfold ramp
    rw [Nat.cast_succ]
    ring

def low_witness_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → best k false (equalMass k) = price k false

theorem low_witness : low_witness_stmt := by
  intro k hk
  apply le_antisymm _ (secure hk false _)
  change max _ 0 ≤ (0 : ℝ)
  apply max_le _ le_rfl
  apply top_control le_rfl
  intro i _
  rw [on_equal, on_equal, sub_self]

def high_witness_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → best k true (ramp k) = price k true

theorem high_witness : high_witness_stmt := by
  intro k hk
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  apply le_antisymm _ (secure hk true _)
  change max _ (line k (ramp k) k) ≤ 1 / ((k : ℝ)*((k : ℝ)+1))
  apply max_le
  · apply top_control (by positivity)
    intro i _
    rw [on_ramp hk, on_ramp hk, Nat.cast_succ]
    exact le_of_eq (by ring)
  · rw [on_ramp hk]
    exact le_of_eq (by ring)

def path_value_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ b : Bool,
    IsLeast {v : ℝ | ∃ y, feasible k y ∧ v = best k b y} (price k b)

theorem path_value : path_value_stmt := by
  intro k hk b
  constructor
  · cases b
    · exact ⟨equalMass k, equal_feasible hk, (low_witness hk).symm⟩
    · exact ⟨ramp k, ramp_feasible hk, (high_witness hk).symm⟩
  · rintro _ ⟨y, _, rfl⟩
    exact secure hk b y

def decode (k : ℕ) (y : ℕ → ℝ) : Bool :=
  if line k y k < 3 / (4 * (k : ℝ)) then true else false

def loss (k : ℕ) (b : Bool) (y : ℕ → ℝ) := best k b y - price k b

def penalty (k : ℕ) := 1 / (4 * (k : ℝ)^2)

def penalty_pos_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → 0 < penalty k

theorem penalty_pos : penalty_pos_stmt := by
  intro k hk
  unfold penalty
  positivity

def false_error_stmt : Prop :=
  ∀ {k : ℕ} (y : ℕ → ℝ), 0 < k → decode k y = true →
    penalty k ≤ loss k false y

theorem false_error : false_error_stmt := by
  intro k y hk hd
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm : line k y k < 3 / (4 * (k : ℝ)) := by
    by_contra h
    simp [decode, h] at hd
  have h := row_bound k y false
  change 1 / (4 * (k : ℝ)^2) ≤ best k false y - 0
  have ha : 1 / (4 * (k : ℝ)^2) * (k : ℝ) =
      1 / (k : ℝ) - 3 / (4 * (k : ℝ)) := by
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hp
  linarith

def true_error_stmt : Prop :=
  ∀ {k : ℕ} (y : ℕ → ℝ), 0 < k → decode k y = false →
    penalty k ≤ loss k true y

theorem true_error : true_error_stmt := by
  intro k y hk hd
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have hm : 3 / (4 * (k : ℝ)) ≤ line k y k := by
    by_contra! h
    simp [decode, h] at hd
  have he : line k y k ≤ best k true y := le_max_right _ _
  have ha : penalty k + price k true ≤ 3 / (4 * (k : ℝ)) := by
    change 1 / (4 * (k : ℝ)^2) + 1 / ((k : ℝ) * ((k : ℝ)+1)) ≤ _
    field_simp
    nlinarith [sq_nonneg ((k : ℝ)-1)]
  unfold loss
  linarith

def charge_stmt : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ b y, (if decode k y = b then (0 : ℝ) else 1) *
    penalty k ≤ loss k b y

theorem charge : charge_stmt := by
  intro k hk b y
  by_cases h : decode k y = b
  · rw [if_pos h, zero_mul]
    exact sub_nonneg.mpr (secure hk b y)
  · rw [if_neg h, one_mul]
    cases b
    · exact false_error y hk (by simpa using h)
    · exact true_error y hk (by simpa using h)

/-! ## One binary observation -/

def mix (q a b : ℝ) : ℝ := q * a + (1-q)*b

def good (p : ℝ) : Prop := 0 < p ∧ p < 1

def kl (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1-q) * Real.log ((1-q) / (1-p))

def mix_mono_stmt : Prop :=
  ∀ {q a b c d : ℝ}, good q → a ≤ c → b ≤ d → mix q a b ≤ mix q c d

theorem mix_mono : mix_mono_stmt := by
  intro q a b c d h ha hb
  exact add_le_add (mul_le_mul_of_nonneg_left ha h.1.le)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h.2.le))

def mix_pos_stmt : Prop :=
  ∀ {q a b : ℝ}, good q → 0 < a → 0 < b → 0 < mix q a b

theorem mix_pos : mix_pos_stmt := by
  intro q a b h ha hb
  exact add_pos (mul_pos h.1 ha) (mul_pos (sub_pos.mpr h.2) hb)

def mix_affine_stmt : Prop :=
  ∀ q a b c d : ℝ,
    mix q (c+d*a) (c+d*b) = c+d*mix q a b

theorem mix_affine : mix_affine_stmt := by
  intro q a b c d
  unfold mix
  ring

def entropy_piece_stmt : Prop :=
  ∀ {p q a m : ℝ}, 0 < p → 0 < q → 0 < a → 0 < m →
    q * (Real.log a - Real.log m - Real.log (q / p)) ≤ p*a/m-q

theorem entropy_piece : entropy_piece_stmt := by
  intro p q a m hp hq ha hm
  have h := Real.log_le_sub_one_of_pos (show 0 < (a/m)/(q/p) by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_div ha.ne' hm.ne'] at h
  apply (mul_le_mul_of_nonneg_left h hq.le).trans
  exact le_of_eq (by field_simp)

def entropy_step_stmt : Prop :=
  ∀ {p q a b : ℝ}, good p → good q → 0 < a → 0 < b →
    mix q (Real.log a) (Real.log b) ≤ Real.log (mix p a b) + kl q p

theorem entropy_step : entropy_step_stmt := by
  intro p q a b hp hq ha hb
  have hm := mix_pos hp ha hb
  have l := entropy_piece hp.1 hq.1 ha hm
  have r := entropy_piece (sub_pos.mpr hp.2) (sub_pos.mpr hq.2) hb hm
  have gone : p*a/(mix p a b) + (1-p)*b/(mix p a b) = 1 := by
    rw [← add_div]
    exact div_self hm.ne'
  unfold kl
  change q * Real.log a + (1-q) * Real.log b ≤ _
  linarith

def bernoulli_bound_stmt : Prop :=
  ∀ {p q : ℝ}, good p → good q → kl q p ≤ (q-p)^2 / (p*(1-p))

theorem bernoulli_bound : bernoulli_bound_stmt := by
  intro p q hp hq
  have hp' := sub_pos.mpr hp.2
  have hq' := sub_pos.mpr hq.2
  have l := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq.1 hp.1)) hq.1.le
  have r := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq' hp')) hq'.le
  apply (add_le_add l r).trans
  have hh := hp.1
  exact le_of_eq (by field_simp; ring)

def local_cost_stmt : Prop :=
  ∀ {p q H : ℝ}, good p → good q → 1 ≤ (8*H)*(p*(1-p)) →
    kl q p ≤ 8 * H * (q-p)^2

theorem local_cost : local_cost_stmt := by
  intro p q H hp hq h
  apply (bernoulli_bound hp hq).trans
  apply (div_le_iff₀ (mul_pos hp.1 (sub_pos.mpr hp.2))).2
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (q-p))]

def observation_window_stmt : Prop :=
  ∀ {p H : ℝ}, 1 ≤ H → 1 / (4*H) ≤ p → p ≤ 3 / (4*H) →
    1 ≤ (8*H)*(p*(1-p))

theorem observation_window : observation_window_stmt := by
  intro p H hh hlo hhi
  have h : 0 < 4*H := by linarith
  have a := (div_le_iff₀ h).1 hlo
  have b := (le_div_iff₀ h).1 hhi
  have p0 : 0 < p := lt_of_lt_of_le (one_div_pos.mpr h) hlo
  have hH : 0 < H := by linarith
  have t : p ≤ 1 / 2 ∨ 1 / 2 ≤ p := le_total _ _
  rcases t with t | t
  · linarith only [a, mul_le_mul_of_nonneg_left t (show 0 ≤ 8*H*p by positivity)]
  · have u : p ≤ 3 / 4 := by nlinarith
    have v : 2 ≤ 4 * H * p := by nlinarith
    linarith only [v, mul_le_mul_of_nonneg_left u (show 0 ≤ 8*H*p by positivity)]

def log_spread_stmt : Prop :=
  1 / 16 ≤ Real.log (4/3) + Real.log (4/5)

theorem log_spread : log_spread_stmt := by
  unfold log_spread_stmt
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by norm_num))
  norm_num

/-! ## Adaptive experiments with binary successors -/

abbrev Tape := List Bool
abbrev Kernel := Tape → ℝ
def Interior (p : Kernel) := ∀ w, good (p w)

def readout (p f : Kernel) : ℕ → Tape → ℝ
  | 0, w => f w
  | n+1, w => mix (p w) (readout p f n (true::w)) (readout p f n (false::w))

def bill (q c : Kernel) : ℕ → Tape → ℝ
  | 0, _ => 0
  | n+1, w => c w + mix (q w) (bill q c n (true::w)) (bill q c n (false::w))

def constant_read_stmt : Prop :=
  ∀ (p : Kernel) (x : ℝ) (n : ℕ) (w : Tape), readout p (fun _ => x) n w = x

theorem constant_read : constant_read_stmt := by
  intro p x n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    rw [readout, ih, ih]
    unfold mix
    ring

def read_add_stmt : Prop :=
  ∀ (p f g : Kernel) (n : ℕ) (w : Tape),
    readout p (fun v => f v + g v) n w = readout p f n w + readout p g n w

theorem read_add : read_add_stmt := by
  intro p f g n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    simp only [readout, ih]
    unfold mix
    ring

def read_affine_stmt : Prop :=
  ∀ (p f : Kernel) (c d : ℝ) (n : ℕ) (w : Tape),
    readout p (fun v => c+d*f v) n w = c+d*readout p f n w

theorem read_affine : read_affine_stmt := by
  intro p f c d n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    simp only [readout, ih]
    unfold mix
    ring

def read_pos_stmt : Prop :=
  ∀ {p f : Kernel}, Interior p → (∀ w, 0 < f w) →
    ∀ n w, 0 < readout p f n w

theorem read_pos : read_pos_stmt := by
  intro p f hp hf n
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro w
    exact mix_pos (hp w) (ih _) (ih _)

def read_order_stmt : Prop :=
  ∀ {p : Kernel}, Interior p → ∀ {f g : Kernel}, (∀ w, f w ≤ g w) →
    ∀ n w, readout p f n w ≤ readout p g n w

theorem read_order : read_order_stmt := by
  intro p hp f g h n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro w
    exact mix_mono (hp w) (ih _) (ih _)

def bill_order_stmt : Prop :=
  ∀ {p : Kernel}, Interior p → ∀ {c d : Kernel}, (∀ w, c w ≤ d w) →
    ∀ n w, bill p c n w ≤ bill p d n w

theorem bill_order : bill_order_stmt := by
  intro p hp c d h n
  induction n with
  | zero => intro w; exact le_rfl
  | succ n ih =>
    intro w
    exact add_le_add (h w) (mix_mono (hp w) (ih _) (ih _))

def bill_scale_stmt : Prop :=
  ∀ (p c : Kernel) (r : ℝ) (n : ℕ) (w : Tape),
    bill p (fun v => r*c v) n w = r*bill p c n w

theorem bill_scale : bill_scale_stmt := by
  intro p c r n
  induction n with
  | zero => intro w; simp [bill]
  | succ n ih =>
    intro w
    simp only [bill, ih]
    unfold mix
    ring

def tree_entropy_stmt : Prop :=
  ∀ {p q : Kernel}, Interior p → Interior q →
    ∀ {c : Kernel}, (∀ w, 0 < c w) → ∀ n w,
    readout q (fun v => Real.log (c v)) n w ≤
      Real.log (readout p c n w) + bill q (fun v => kl (q v) (p v)) n w

theorem tree_entropy : tree_entropy_stmt := by
  intro p q hp hq c hc n
  induction n with
  | zero => intro w; simp [readout, bill]
  | succ n ih =>
    intro w
    simp only [readout, bill]
    have e := entropy_step (hp w) (hq w) (read_pos hp hc n (true::w))
      (read_pos hp hc n (false::w))
    apply (mix_mono (hq w) (ih (true::w)) (ih (false::w))).trans
    unfold mix at e ⊢
    linarith only [e]

def test_lift_stmt : Prop :=
  ∀ {p q : Kernel}, Interior p → Interior q →
    ∀ {c : Kernel}, (∀ w, 0 < c w) → ∀ n w,
    1 + readout q (fun v => Real.log (c v)) n w ≤
      readout p c n w + bill q (fun v => kl (q v) (p v)) n w

theorem test_lift : test_lift_stmt := by
  intro p q hp hq c hc n w
  have h := Real.log_le_sub_one_of_pos (read_pos hp hc n w)
  linarith only [h, tree_entropy hp hq hc n w]

def errorCost (q p : Kernel) (w : Tape) := (q w-p w)^2

def Sized (H : ℝ) (p : Kernel) : Prop :=
  Interior p ∧ ∀ w, 1 ≤ (8*H)*(p w*(1-p w))

def tree_cost_stmt : Prop :=
  ∀ {p q : Kernel} {H : ℝ}, Sized H p → Interior q → ∀ n w,
    bill q (fun v => kl (q v) (p v)) n w ≤ 8*H*bill q (errorCost q p) n w

theorem tree_cost : tree_cost_stmt := by
  intro p q H hp hq n w
  rw [← bill_scale]
  apply bill_order hq
  intro v
  exact local_cost (hp.1 v) (hq v) (hp.2 v)

def miss (d : Tape → Bool) (b : Bool) (w : Tape) : ℝ :=
  if d w = b then 0 else 1

def stake (d : Tape → Bool) (b : Bool) (w : Tape) :=
  4 / 5 + 8 / 15 * miss d b w

def stake_pos_stmt : Prop :=
  ∀ d b w, 0 < stake d b w

theorem stake_pos : stake_pos_stmt := by
  intro d b w
  unfold stake miss
  split <;> norm_num

def fair_logs_stmt : Prop :=
  ∀ (d : Tape → Bool) w,
    Real.log (stake d false w) + Real.log (stake d true w) =
      Real.log (4/3) + Real.log (4/5)

theorem fair_logs : fair_logs_stmt := by
  intro d w
  unfold stake miss
  cases d w <;> norm_num
  ring

def read_logs_stmt : Prop :=
  ∀ (q : Kernel) (d : Tape → Bool) n w,
    1/16 ≤ readout q (fun u => Real.log (stake d false u)) n w +
      readout q (fun u => Real.log (stake d true u)) n w

theorem read_logs : read_logs_stmt := by
  intro q d n w
  rw [← read_add]
  have h : (fun u => Real.log (stake d false u) + Real.log (stake d true u)) =
      fun _ => Real.log (4/3) + Real.log (4/5) := funext (fair_logs d)
  rw [h, constant_read]
  exact log_spread

def read_cost_stmt : Prop :=
  ∀ {p q : Kernel} {H : ℝ}, Sized H p → Interior q → ∀ d b n w,
    1 + readout q (fun u => Real.log (stake d b u)) n w ≤
    4/5 + 8/15*readout p (miss d b) n w + 8*H*bill q (errorCost q p) n w

theorem read_cost : read_cost_stmt := by
  intro p q H hp hq d b n w
  apply (test_lift hp.1 hq (stake_pos d b) n w).trans
  apply add_le_add _ (tree_cost hp hq n w)
  exact le_of_eq (read_affine p (miss d b) (4/5) (8/15) n w)

def errors (p : Bool → Kernel) (d : Tape → Bool) (n : ℕ) :=
  (readout (p false) (miss d false) n [] + readout (p true) (miss d true) n []) / 2

def expense (q : Kernel) (p : Bool → Kernel) (n : ℕ) :=
  (bill q (errorCost q (p false)) n [] + bill q (errorCost q (p true)) n []) / 2

def tradeoff_stmt : Prop :=
  ∀ {H : ℝ} {p : Bool → Kernel} {q : Kernel},
    (∀ b, Sized H (p b)) → Interior q → ∀ d n,
    37/160 ≤ (8/15)*errors p d n + 8*H*expense q p n

theorem tradeoff : tradeoff_stmt := by
  intro H p q hp hq d n
  unfold errors expense
  have a := read_cost (hp false) hq d false n []
  have b := read_cost (hp true) hq d true n []
  linarith only [a, b, read_logs q d n []]

def path_cost (k : ℕ) (p : Bool → Kernel) (y : Tape → ℕ → ℝ) (n : ℕ) :=
  (readout (p false) (fun w => loss k false (y w)) n [] +
    readout (p true) (fun w => loss k true (y w)) n []) / 2

def charged_tree_stmt : Prop :=
  ∀ {k : ℕ} {p : Kernel}, 0 < k → Interior p → ∀ (y : Tape → ℕ → ℝ) b n,
    penalty k * readout p (miss (fun w => decode k (y w)) b) n [] ≤
    readout p (fun w => loss k b (y w)) n []

theorem charged_tree : charged_tree_stmt := by
  intro k p h hp y b n
  rw [← zero_add (penalty k * _), ← read_affine]
  apply read_order hp
  intro w
  change 0 + penalty k * (if decode k (y w) = b then (0 : ℝ) else 1) ≤ _
  rw [zero_add, mul_comm]
  exact charge h b (y w)

def charged_test_stmt : Prop :=
  ∀ {k : ℕ} {p : Bool → Kernel}, 0 < k → (∀ b, Interior (p b)) →
    ∀ (y : Tape → ℕ → ℝ) n,
    penalty k * errors p (fun w => decode k (y w)) n ≤ path_cost k p y n

theorem charged_test : charged_test_stmt := by
  intro k p h hp y n
  unfold errors path_cost
  linarith only [charged_tree h (hp false) y false n, charged_tree h (hp true) y true n]

/-! ## A finite prior on experiments -/

def avg {X : Type} [Fintype X] (p f : X → ℝ) := ∑ i, p i * f i

structure Prior {X : Type} [Fintype X] (p : X → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def avg_cost_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ}, Prior p →
    ∀ {f g : X → ℝ}, (∀ i, f i ≤ g i) → avg p f ≤ avg p g

theorem avg_cost : avg_cost_stmt := by
  intro X ix p hp f g h
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.nonneg i)

def avg_const_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {p : X → ℝ}, Prior p →
    ∀ c : ℝ, avg p (fun _ => c) = c

theorem avg_const : avg_const_stmt := by
  intro X ix p hp c
  unfold avg
  rw [← sum_mul, hp.total, one_mul]

def avg_two_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f g : X → ℝ) (a b : ℝ),
    avg p (fun i => a*f i + b*g i) = a*avg p f + b*avg p g

theorem avg_two : avg_two_stmt := by
  intro X ix p f g a b
  unfold avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def avg_scale_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (p f : X → ℝ) (a : ℝ),
    avg p (fun i => a*f i) = a*avg p f

theorem avg_scale : avg_scale_stmt := by
  intro X ix p f a
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def split_risk_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {π : X → ℝ} {H : ℝ}
    (p : X → Bool → Kernel) (q : X → Kernel), Prior π →
    (∀ i b, Sized H (p i b)) → (∀ i, Interior (q i)) →
    ∀ (d : X → Tape → Bool) n,
    37/160 ≤ (8/15)*avg π (fun i => errors (p i) (d i) n) +
      (8*H)*avg π (fun i => expense (q i) (p i) n)

theorem split_risk : split_risk_stmt := by
  intro X ix π H p q hπ hp hq d n
  rw [← avg_two, ← avg_const hπ (37/160)]
  exact avg_cost hπ fun i => tradeoff (hp i) (hq i) (d i) n

def half_test_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {π : X → ℝ} {H : ℝ}
    (p : X → Bool → Kernel) (q : X → Kernel), Prior π →
    (∀ i b, Sized H (p i b)) → (∀ i, Interior (q i)) →
    ∀ (d : X → Tape → Bool) n,
    (8*H)*avg π (fun i => expense (q i) (p i) n) ≤ 1/32 →
    3/8 ≤ avg π (fun i => errors (p i) (d i) n)

theorem half_test : half_test_stmt := by
  intro X ix π H p q hπ hp hq d n hx
  linarith only [hx, split_risk p q hπ hp hq d n]

def hidden_path_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {π : X → ℝ} {H : ℝ} {k : ℕ}
    (p : X → Bool → Kernel) (q : X → Kernel), 0 < k → Prior π →
    (∀ i b, Sized H (p i b)) → (∀ i, Interior (q i)) →
    ∀ (y : X → Tape → ℕ → ℝ) n,
    (8*H)*avg π (fun i => expense (q i) (p i) n) ≤ 1/32 →
    3 / (32 * (k : ℝ)^2) ≤ avg π (fun i => path_cost k (p i) (y i) n)

theorem hidden_path : hidden_path_stmt := by
  intro X ix π H k p q hk hπ hp hq y n hc
  let d : X → Tape → Bool := fun i w => decode k (y i w)
  calc
    _ = penalty k * (3 / 8) := by unfold penalty; ring
    _ ≤ penalty k * avg π (fun i => errors (p i) (d i) n) :=
      mul_le_mul_of_nonneg_left (half_test p q hπ hp hq d n hc) (penalty_pos hk).le
    _ ≤ _ := by
      rw [← avg_scale]
      exact avg_cost hπ fun i => charged_test hk (fun b => (hp i b).1) (y i) n

/-! ## Queries fixed before a batch

A latent point can contain all the unexposed labels. A slot indexes a
pair of as yet unexposed positions. Relabeling slots must preserve
the query and the probability weight including any chance of a visit.
This statement only concerns the prefix before this batch.
-/

def hit {Y : Type} (u v : Y) : ℝ := by
  classical
  exact if u = v then 1 else 0

def hit_self_stmt : Prop :=
  ∀ {Y : Type} (u : Y), hit u u = 1

theorem hit_self : hit_self_stmt := by
  intro Y u
  unfold hit
  rw [if_pos rfl]

def hit_miss_stmt : Prop :=
  ∀ {Y : Type} {u v : Y}, u ≠ v → hit u v = 0

theorem hit_miss : hit_miss_stmt := by
  intro Y u v h
  unfold hit
  rw [if_neg h]

def one_address_stmt : Prop :=
  ∀ {I Y : Type} [Fintype I] {f : I → Y},
    Function.Injective f → ∀ y : Y, (∑ i, hit (f i) y) ≤ 1

theorem one_address : one_address_stmt := by
  intro I Y ii f hf y
  classical
  by_cases h : ∃ i, f i = y
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · rw [hi, hit_self]
    · intro j _ hji
      exact hit_miss fun hj => hji (hf (hj.trans hi.symm))
    · intro hu
      exact (hu (mem_univ _)).elim
  · rw [sum_eq_zero fun i _ => hit_miss (fun hi => h ⟨i, hi⟩)]
    exact zero_le_one

structure Unseen {X I Y : Type}
    (μ : X → ℝ) (addr : X → I → Y) (ask : X → Y) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  unique : ∀ x, Function.Injective (addr x)
  reindex : ∀ i j, ∃ e : X ≃ X, ∀ x,
    μ (e x) = μ x ∧ ask (e x) = ask x ∧ addr (e x) i = addr x j

def cost_at {X I Y : Type} [Fintype X]
    (μ : X → ℝ) (addr : X → I → Y) (ask : X → Y) (i : I) : ℝ :=
  avg μ fun x => hit (addr x i) (ask x)

def equal_cost_stmt : Prop :=
  ∀ {X I Y : Type} [Fintype X] {μ : X → ℝ} {addr : X → I → Y} {ask : X → Y},
    Unseen μ addr ask → ∀ i j, cost_at μ addr ask i = cost_at μ addr ask j

theorem equal_cost : equal_cost_stmt := by
  intro X I Y ix μ addr ask h i j
  obtain ⟨e, he⟩ := h.reindex i j
  unfold cost_at avg
  rw [← Equiv.sum_comp e (fun x => μ x * hit (addr x i) (ask x))]
  apply sum_congr rfl
  intro x _
  change μ (e x) * hit (addr (e x) i) (ask (e x)) = _
  rw [(he x).1, (he x).2.1, (he x).2.2]

def one_slot_stmt : Prop :=
  ∀ {X I Y : Type} [Fintype X] [Fintype I]
    {μ : X → ℝ} {addr : X → I → Y} {ask : X → Y}, Unseen μ addr ask →
    ∀ i, (Fintype.card I : ℝ) * cost_at μ addr ask i ≤ ∑ x, μ x

theorem one_slot : one_slot_stmt := by
  intro X I Y ix ii μ addr ask h i
  calc
    _ = ∑ _j : I, cost_at μ addr ask i := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ j : I, cost_at μ addr ask j := sum_congr rfl fun j _ => equal_cost h i j
    _ ≤ _ := by
      unfold cost_at avg
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (one_address (h.unique x) (ask x))
        (h.nonneg x)).trans_eq (mul_one _)

def hidden_cost_stmt : Prop :=
  ∀ {X I Y : Type} [Fintype X] [Fintype I]
    {μ : X → ℝ} {addr : X → I → Y} {ask : X → Y}, Unseen μ addr ask →
    ∀ (unseen : Finset I) (e : X → ℝ) (δ : ℝ),
    (∀ x, (e x)^2 ≤ δ^2 * ∑ i ∈ unseen, hit (addr x i) (ask x)) →
    (Fintype.card I : ℝ) * avg μ (fun x => (e x)^2) ≤
      δ^2 * ((unseen.card : ℝ) * ∑ x, μ x)

theorem hidden_cost : hidden_cost_stmt := by
  intro X I Y ix ii μ addr ask h unseen e δ hs
  have hb : avg μ (fun x => (e x)^2) ≤
      avg μ (fun x => δ^2 * ∑ i ∈ unseen, hit (addr x i) (ask x)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hs x) (h.nonneg x)
  have ht :
      avg μ (fun x => ∑ i ∈ unseen, hit (addr x i) (ask x)) =
      ∑ i ∈ unseen, cost_at μ addr ask i := by
    unfold avg cost_at
    simp only [avg, mul_sum]
    rw [sum_comm]
  rw [avg_scale, ht] at hb
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card I))).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ = ∑ i ∈ unseen, (Fintype.card I : ℝ) * cost_at μ addr ask i := by rw [mul_sum]
    _ ≤ ∑ _i ∈ unseen, ∑ x, μ x := sum_le_sum fun i _ => one_slot h i
    _ = _ := by rw [sum_const, nsmul_eq_mul]

def exchange {I : Type} [DecidableEq I] (i j : I) : Equiv.Perm I ≃ Equiv.Perm I where
  toFun e := (Equiv.swap i j).trans e
  invFun e := (Equiv.swap i j).trans e
  left_inv e := by
    ext a
    change e ((Equiv.swap i j) ((Equiv.swap i j) a)) = e a
    exact congrArg e (Equiv.swap_apply_self i j a)
  right_inv e := by
    ext a
    change e ((Equiv.swap i j) ((Equiv.swap i j) a)) = e a
    exact congrArg e (Equiv.swap_apply_self i j a)

def pairMap {A B : Type} (e : Equiv.Perm A × Equiv.Perm B) (i : A × B) :=
  (e.1 i.1, e.2 i.2)

def pair_labels_stmt : Prop :=
  ∀ {A B : Type} (addr : A × B) (c : ℝ), 0 ≤ c →
    Unseen (fun _ : Equiv.Perm A × Equiv.Perm B => c) pairMap (fun _ => addr)

theorem pair_labels : pair_labels_stmt := by
  intro A B addr c hc
  classical
  refine ⟨fun _ => hc, ?_, ?_⟩
  · intro e i j h
    exact Prod.ext (e.1.injective (congrArg Prod.fst h)) (e.2.injective (congrArg Prod.snd h))
  · intro i j
    refine ⟨(exchange i.1 j.1).prodCongr (exchange i.2 j.2), ?_⟩
    intro e
    refine ⟨rfl, rfl, ?_⟩
    change (e.1 ((Equiv.swap i.1 j.1) i.1), e.2 ((Equiv.swap i.2 j.2) i.2)) =
      (e.1 j.1, e.2 j.2)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]

def uniform_edges_stmt : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] [Fintype (Equiv.Perm A)] [Fintype (Equiv.Perm B)]
    (addr : A × B) (s : Finset (A × B))
    (f : Equiv.Perm A × Equiv.Perm B → ℝ) (δ : ℝ),
    (∀ e, (f e)^2 ≤ δ^2 * ∑ i ∈ s, hit (pairMap e i) addr) →
    (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * (∑ e, (f e)^2) ≤
      δ^2 * ((s.card : ℝ) * (Fintype.card (Equiv.Perm A × Equiv.Perm B) : ℝ))

theorem uniform_edges : uniform_edges_stmt := by
  intro A B ia ib ipa ipb addr s f δ hf
  have h := hidden_cost (pair_labels addr 1 zero_le_one) s f δ hf
  simpa only [avg, one_mul, Fintype.card_prod, Nat.cast_mul, sum_const, card_univ,
    nsmul_eq_mul, mul_one] using h

/-! ## From local mistakes to a probability estimate -/

def step_loss_stmt : Prop :=
  ∀ {k : ℕ} {z L r D H : ℝ}, 0 < k → 0 < D → 0 < H →
    0 ≤ z → 1/(2*D) ≤ r → H/8 ≤ L → ∀ b y,
    (if decode k y = b then 0 else 1) * (z*H/(64*D*(k : ℝ)^2)) ≤
      r * (z*L) * loss k b y

theorem step_loss : step_loss_stmt := by
  intro k z L r D H hk hd hh hz hr hl b y
  have h0 : 0 ≤ H/8 := by positivity
  have h1 : 0 ≤ 1/(2*D) := by positivity
  have hr0 := h1.trans hr
  have hl0 := h0.trans hl
  have h2 := mul_le_mul hr (mul_le_mul_of_nonneg_left hl hz)
    (mul_nonneg hz h0) (h1.trans hr)
  have h3 : 0 ≤ (if decode k y = b then (0 : ℝ) else 1) * penalty k :=
    mul_nonneg (by split <;> norm_num) (penalty_pos hk).le
  apply le_trans _ (mul_le_mul h2 (charge hk b y) h3 (by positivity))
  unfold penalty
  apply le_of_eq
  ring

def fraction_tail_stmt : Prop :=
  ∀ {X : Type} [Fintype X] {π : X → ℝ} (z : X → ℝ),
    Prior π → (∀ i, z i ≤ 1) → 3/8 ≤ avg π z →
    1/6 ≤ avg π (fun i => if 1/4 ≤ z i then 1 else 0)

theorem fraction_tail : fraction_tail_stmt := by
  intro X ix π z hp hz h
  let high := fun i => if 1/4 ≤ z i then (1 : ℝ) else 0
  have aux : avg π z ≤ avg π (fun i => 1/4 * (1 : ℝ) + 3/4 * high i) := by
    apply avg_cost hp
    intro i
    unfold high
    split
    · linarith [hz i]
    · linarith
  rw [avg_two π (fun _ => 1) high (1/4) (3/4), avg_const hp] at aux
  change 1 / 6 ≤ avg π high
  linarith

/-! ## Residual corrections with changing support

Here a and b are square roots of the two density vectors.
The component not seen under b is paid for by the quadratic term.
-/

def density_shift_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (a b w : X → ℝ),
    (∑ i, (a i ^ 2 - b i ^ 2) * w i) =
      2 * (∑ i, (a i - b i) * (b i * w i)) + ∑ i, (a i - b i)^2 * w i

theorem density_shift : density_shift_stmt := by
  intro X ix a b w
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

def residual_upper_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (a b w : X → ℝ) {u v H : ℝ},
    0 ≤ u → 0 ≤ v → 0 ≤ H → (∀ i, w i ≤ H) →
    (∑ i, (a i - b i)^2) ≤ u^2 → (∑ i, (b i * w i)^2) ≤ v^2 →
    (∑ i, (a i ^ 2 - b i ^ 2) * w i) ≤ 2*u*v + H*u^2

theorem residual_upper : residual_upper_stmt := by
  intro X ix a b w u v H hu hv hh hw he hf
  rw [density_shift]
  have hmul := sum_mul_sq_le_sq_mul_sq univ (fun i => a i-b i) (fun i => b i*w i)
  have hprod := mul_le_mul he hf (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg u)
  have hs : (∑ i, (a i-b i)*(b i*w i)) ≤ u*v := by
    apply le_of_sq_le_sq _ (mul_nonneg hu hv)
    rw [mul_pow]
    exact hmul.trans hprod
  have hr : (∑ i, (a i-b i)^2*w i) ≤ u^2*H := by
    apply le_trans _ (mul_le_mul_of_nonneg_right he hh)
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (sq_nonneg _)
  linarith only [hs, hr]

def residual_abs_stmt : Prop :=
  ∀ {X : Type} [Fintype X] (a b w : X → ℝ) {u v H : ℝ},
    0 ≤ u → 0 ≤ v → 0 ≤ H → (∀ i, |w i| ≤ H) →
    (∑ i, (a i - b i)^2) ≤ u^2 → (∑ i, (b i * w i)^2) ≤ v^2 →
    |∑ i, (a i ^ 2 - b i ^ 2) * w i| ≤ 2*u*v + H*u^2

theorem residual_abs : residual_abs_stmt := by
  intro X ix a b w u v H hu hv hh hw he hf
  apply abs_le.mpr
  constructor
  · have h := residual_upper a b (fun i => -w i) hu hv hh
      (fun i => (neg_le_abs _).trans (hw i)) he (by simpa only [mul_neg, neg_sq] using hf)
    simp only [mul_neg, sum_neg_distrib] at h
    linarith only [h]
  · exact residual_upper a b w hu hv hh (fun i => (le_abs_self _).trans (hw i)) he hf

end

end BatchPath

-- Public statement comparisons and dependency reports.
example : BatchPath.top_nonnegative_stmt := BatchPath.top_nonnegative
#print axioms BatchPath.top_nonnegative
example : BatchPath.top_control_stmt := BatchPath.top_control
#print axioms BatchPath.top_control
example : BatchPath.telescoping_stmt := BatchPath.telescoping
#print axioms BatchPath.telescoping
example : BatchPath.row_bound_stmt := BatchPath.row_bound
#print axioms BatchPath.row_bound
example : BatchPath.secure_stmt := BatchPath.secure
#print axioms BatchPath.secure
example : BatchPath.equal_feasible_stmt := BatchPath.equal_feasible
#print axioms BatchPath.equal_feasible
example : BatchPath.ramp_feasible_stmt := BatchPath.ramp_feasible
#print axioms BatchPath.ramp_feasible
example : BatchPath.on_equal_stmt := BatchPath.on_equal
#print axioms BatchPath.on_equal
example : BatchPath.on_ramp_stmt := BatchPath.on_ramp
#print axioms BatchPath.on_ramp
example : BatchPath.low_witness_stmt := BatchPath.low_witness
#print axioms BatchPath.low_witness
example : BatchPath.high_witness_stmt := BatchPath.high_witness
#print axioms BatchPath.high_witness
example : BatchPath.path_value_stmt := BatchPath.path_value
#print axioms BatchPath.path_value
example : BatchPath.penalty_pos_stmt := BatchPath.penalty_pos
#print axioms BatchPath.penalty_pos
example : BatchPath.false_error_stmt := BatchPath.false_error
#print axioms BatchPath.false_error
example : BatchPath.true_error_stmt := BatchPath.true_error
#print axioms BatchPath.true_error
example : BatchPath.charge_stmt := BatchPath.charge
#print axioms BatchPath.charge
example : BatchPath.mix_mono_stmt := BatchPath.mix_mono
#print axioms BatchPath.mix_mono
example : BatchPath.mix_pos_stmt := BatchPath.mix_pos
#print axioms BatchPath.mix_pos
example : BatchPath.mix_affine_stmt := BatchPath.mix_affine
#print axioms BatchPath.mix_affine
example : BatchPath.entropy_piece_stmt := BatchPath.entropy_piece
#print axioms BatchPath.entropy_piece
example : BatchPath.entropy_step_stmt := BatchPath.entropy_step
#print axioms BatchPath.entropy_step
example : BatchPath.bernoulli_bound_stmt := BatchPath.bernoulli_bound
#print axioms BatchPath.bernoulli_bound
example : BatchPath.local_cost_stmt := BatchPath.local_cost
#print axioms BatchPath.local_cost
example : BatchPath.observation_window_stmt := BatchPath.observation_window
#print axioms BatchPath.observation_window
example : BatchPath.log_spread_stmt := BatchPath.log_spread
#print axioms BatchPath.log_spread
example : BatchPath.constant_read_stmt := BatchPath.constant_read
#print axioms BatchPath.constant_read
example : BatchPath.read_add_stmt := BatchPath.read_add
#print axioms BatchPath.read_add
example : BatchPath.read_affine_stmt := BatchPath.read_affine
#print axioms BatchPath.read_affine
example : BatchPath.read_pos_stmt := BatchPath.read_pos
#print axioms BatchPath.read_pos
example : BatchPath.read_order_stmt := BatchPath.read_order
#print axioms BatchPath.read_order
example : BatchPath.bill_order_stmt := BatchPath.bill_order
#print axioms BatchPath.bill_order
example : BatchPath.bill_scale_stmt := BatchPath.bill_scale
#print axioms BatchPath.bill_scale
example : BatchPath.tree_entropy_stmt := BatchPath.tree_entropy
#print axioms BatchPath.tree_entropy
example : BatchPath.test_lift_stmt := BatchPath.test_lift
#print axioms BatchPath.test_lift
example : BatchPath.tree_cost_stmt := BatchPath.tree_cost
#print axioms BatchPath.tree_cost
example : BatchPath.stake_pos_stmt := BatchPath.stake_pos
#print axioms BatchPath.stake_pos
example : BatchPath.fair_logs_stmt := BatchPath.fair_logs
#print axioms BatchPath.fair_logs
example : BatchPath.read_logs_stmt := BatchPath.read_logs
#print axioms BatchPath.read_logs
example : BatchPath.read_cost_stmt := BatchPath.read_cost
#print axioms BatchPath.read_cost
example : BatchPath.tradeoff_stmt := BatchPath.tradeoff
#print axioms BatchPath.tradeoff
example : BatchPath.charged_tree_stmt := BatchPath.charged_tree
#print axioms BatchPath.charged_tree
example : BatchPath.charged_test_stmt := BatchPath.charged_test
#print axioms BatchPath.charged_test
example : BatchPath.avg_cost_stmt := BatchPath.avg_cost
#print axioms BatchPath.avg_cost
example : BatchPath.avg_const_stmt := BatchPath.avg_const
#print axioms BatchPath.avg_const
example : BatchPath.avg_two_stmt := BatchPath.avg_two
#print axioms BatchPath.avg_two
example : BatchPath.avg_scale_stmt := BatchPath.avg_scale
#print axioms BatchPath.avg_scale
example : BatchPath.split_risk_stmt := BatchPath.split_risk
#print axioms BatchPath.split_risk
example : BatchPath.half_test_stmt := BatchPath.half_test
#print axioms BatchPath.half_test
example : BatchPath.hidden_path_stmt := BatchPath.hidden_path
#print axioms BatchPath.hidden_path
example : BatchPath.hit_self_stmt := BatchPath.hit_self
#print axioms BatchPath.hit_self
example : BatchPath.hit_miss_stmt := BatchPath.hit_miss
#print axioms BatchPath.hit_miss
example : BatchPath.one_address_stmt := BatchPath.one_address
#print axioms BatchPath.one_address
example : BatchPath.equal_cost_stmt := BatchPath.equal_cost
#print axioms BatchPath.equal_cost
example : BatchPath.one_slot_stmt := BatchPath.one_slot
#print axioms BatchPath.one_slot
example : BatchPath.hidden_cost_stmt := BatchPath.hidden_cost
#print axioms BatchPath.hidden_cost
example : BatchPath.pair_labels_stmt := BatchPath.pair_labels
#print axioms BatchPath.pair_labels
example : BatchPath.uniform_edges_stmt := BatchPath.uniform_edges
#print axioms BatchPath.uniform_edges
example : BatchPath.step_loss_stmt := BatchPath.step_loss
#print axioms BatchPath.step_loss
example : BatchPath.fraction_tail_stmt := BatchPath.fraction_tail
#print axioms BatchPath.fraction_tail
example : BatchPath.density_shift_stmt := BatchPath.density_shift
#print axioms BatchPath.density_shift
example : BatchPath.residual_upper_stmt := BatchPath.residual_upper
#print axioms BatchPath.residual_upper
example : BatchPath.residual_abs_stmt := BatchPath.residual_abs
#print axioms BatchPath.residual_abs

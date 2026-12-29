import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# What a control experiment reveals

Two stochastic processes can be compared on a common finite state space.
The state may include the whole observation history and the random seed.
We use nonnegative square roots of masses throughout. A zero mass under
one sign causes no division and places no restrictions on the other sign.

A second calculation bounds propagation of errors by two different
contracting recurrences. We work on arbitrary finite prefixes.
-/

open Finset
namespace InputPrice
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Vec n

def energy {n} (p : Vec n) := ∑ i, p i ^ 2
def overlap {n} (p q : Vec n) := ∑ i, p i * q i
def expect {n} (p f : Vec n) := ∑ i, p i ^ 2 * f i
def distTV {n} (p q : Vec n) := (∑ i, |p i ^ 2 - q i ^ 2|) / 2
def mix {n} (p q f : Vec n) := (expect p f + expect q f) / 2

structure RootLaw {n} (p : Vec n) : Prop where
  nn : ∀ i, 0 ≤ p i
  unit : energy p = 1

def square_test_stmt : Prop :=
  ∀ {x y : ℝ}, 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y

theorem square_test : square_test_stmt := by
  intro x y hy he
  by_contra! h
  nlinarith

def overlap_self_stmt : Prop :=
  ∀ {n} {p : Vec n}, RootLaw p → overlap p p = 1

theorem overlap_self : overlap_self_stmt := by
  intro n p hp
  simpa only [energy, overlap, sq] using hp.unit

def overlap_nonneg_stmt : Prop :=
  ∀ {n} {p q : Vec n}, RootLaw p → RootLaw q → 0 ≤ overlap p q

theorem overlap_nonneg : overlap_nonneg_stmt := by
  intro n p q hp hq
  exact sum_nonneg fun i _ => mul_nonneg (hp.nn i) (hq.nn i)

def overlap_bound_stmt : Prop :=
  ∀ {n} {p q : Vec n}, RootLaw p → RootLaw q → overlap p q ≤ 1

theorem overlap_bound : overlap_bound_stmt := by
  intro n p q hp hq
  have h : overlap p q ^ 2 ≤ energy p * energy q :=
    sum_mul_sq_le_sq_mul_sq univ p q
  rw [hp.unit, hq.unit] at h
  exact square_test zero_le_one (by simpa only [one_mul, one_pow] using h)

def affinity_product_stmt : Prop :=
  ∀ {n m} (p q : Vec n) (f g : Vec m),
    (∑ i, ∑ j, (p i * f j) * (q i * g j)) = overlap p q * overlap f g

theorem affinity_product : affinity_product_stmt := by
  intro n m p q f g
  unfold overlap
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

def product_loss_stmt : Prop :=
  ∀ {x y : ℝ}, x ≤ 1 → y ≤ 1 → 1 - x*y ≤ (1-x) + (1-y)

theorem product_loss : product_loss_stmt := by
  intro x y hx hy
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

def tv_positive_stmt : Prop :=
  ∀ {n} (p q : Vec n), 0 ≤ distTV p q

theorem tv_positive : tv_positive_stmt := by
  intro n p q
  exact div_nonneg (sum_nonneg fun i _ => abs_nonneg _) (by norm_num)

def tv_unit_stmt : Prop :=
  ∀ {n} {p q : Vec n}, RootLaw p → RootLaw q → distTV p q ≤ 1

theorem tv_unit : tv_unit_stmt := by
  intro n p q hp hq
  have h : (∑ i, |p i ^ 2 - q i ^ 2|) ≤ energy p + energy q := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p i), sq_nonneg (q i)]
  rw [hp.unit, hq.unit] at h
  unfold distTV
  linarith

def difference_energy_stmt : Prop :=
  ∀ {n} {p q : Vec n}, RootLaw p → RootLaw q →
    (∑ i, |p i - q i| ^ 2) = 2 - 2 * overlap p q

theorem difference_energy : difference_energy_stmt := by
  intro n p q hp hq
  calc
    _ = energy p + energy q - 2 * overlap p q := by
      unfold energy overlap
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [sq_abs]; ring
    _ = _ := by rw [hp.unit, hq.unit]; ring

def sum_energy_stmt : Prop :=
  ∀ {n} {p q : Vec n}, RootLaw p → RootLaw q →
    (∑ i, (p i + q i) ^ 2) = 2 + 2 * overlap p q

theorem sum_energy : sum_energy_stmt := by
  intro n p q hp hq
  calc
    _ = energy p + energy q + 2 * overlap p q := by
      unfold energy overlap
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hp.unit, hq.unit]; ring

def tv_affinity_stmt : Prop :=
  ∀ {n} {p q : Vec n}, RootLaw p → RootLaw q →
    distTV p q ^ 2 ≤ 1 - overlap p q ^ 2

theorem tv_affinity : tv_affinity_stmt := by
  intro n p q hp hq
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => |p i - q i|) (fun i => p i + q i)
  have he : (∑ i, |p i - q i| * (p i + q i)) = 2 * distTV p q := by
    calc
      _ = ∑ i, |p i ^ 2 - q i ^ 2| := by
        refine sum_congr rfl fun i _ => ?_
        rw [show p i ^ 2 - q i ^ 2 = (p i - q i) * (p i + q i) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (hp.nn i) (hq.nn i))]
      _ = _ := by unfold distTV; ring
  rw [he, difference_energy hp hq, sum_energy hp hq] at h
  linarith

def tv_deficit_stmt : Prop :=
  ∀ {n} {p q : Vec n}, RootLaw p → RootLaw q →
    distTV p q ^ 2 ≤ 2 * (1 - overlap p q)

theorem tv_deficit : tv_deficit_stmt := by
  intro n p q hp hq
  linarith [tv_affinity hp hq, sq_nonneg (1 - overlap p q)]

/- A step can merge histories. Each kernel is normalized at every
state, including any state of zero probability under its own sign. -/

structure Step {n} (p u : Vec n) (P : Mat n) : Prop where
  row : ∀ i, RootLaw (P i)
  positive : ∀ j, 0 ≤ u j
  push : ∀ j, u j ^ 2 = ∑ i, (p i * P i j) ^ 2

def preserve_energy_stmt : Prop :=
  ∀ {n} {p u : Vec n} {P : Mat n}, Step p u P → energy u = energy p

theorem preserve_energy : preserve_energy_stmt := by
  intro n p u P h
  unfold energy
  simp_rw [h.push]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_pow, ← mul_sum]
  have hr : (∑ j, P i j ^ 2) = 1 := (h.row i).unit
  rw [hr, mul_one]

def next_law_stmt : Prop :=
  ∀ {n} {p u : Vec n} {P : Mat n}, Step p u P → RootLaw p → RootLaw u

theorem next_law : next_law_stmt := by
  intro n p u P h hp
  exact ⟨h.positive, (preserve_energy h).trans hp.unit⟩

def merge_column_stmt : Prop :=
  ∀ {n} {p q u v : Vec n} {P Q : Mat n}, Step p u P → Step q v Q →
    ∀ j, ∑ i, (p i * P i j) * (q i * Q i j) ≤ u j * v j

theorem merge_column : merge_column_stmt := by
  intro n p q u v P Q hp hq j
  apply square_test (mul_nonneg (hp.positive j) (hq.positive j))
  rw [mul_pow, hp.push, hq.push]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => p i * P i j) (fun i => q i * Q i j)

def coarsen_stmt : Prop :=
  ∀ {n} {p q u v : Vec n} {P Q : Mat n}, Step p u P → Step q v Q →
    ∑ i, p i * q i * overlap (P i) (Q i) ≤ overlap u v

theorem coarsen : coarsen_stmt := by
  intro n p q u v P Q hp hq
  calc
    _ = ∑ i, ∑ j, (p i * P i j) * (q i * Q i j) := by
      refine sum_congr rfl fun i _ => ?_
      unfold overlap
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => merge_column hp hq j

def deficit {n} (P Q : Mat n) : Vec n := fun i => 1 - overlap (P i) (Q i)

def deficit_nn_stmt : Prop :=
  ∀ {n} {p q u v : Vec n} {P Q : Mat n}, Step p u P → Step q v Q →
    ∀ i, 0 ≤ deficit P Q i

theorem deficit_nn : deficit_nn_stmt := by
  intro n p q u v P Q hp hq i
  exact sub_nonneg.mpr (overlap_bound (hp.row i) (hq.row i))

def am_gm_deficit_stmt : Prop :=
  ∀ {n} (p q f : Vec n), (∀ i, 0 ≤ f i) →
    ∑ i, p i * q i * f i ≤ mix p q f

theorem am_gm_deficit : am_gm_deficit_stmt := by
  intro n p q f hf
  unfold mix expect
  rw [le_div_iff₀ (show (0:ℝ) < 2 by norm_num), sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith [mul_nonneg (sq_nonneg (p i - q i)) (hf i)]

def layer_loss_stmt : Prop :=
  ∀ {n} {p q u v : Vec n} {P Q : Mat n}, Step p u P → Step q v Q →
    overlap p q - overlap u v ≤ mix p q (deficit P Q)

theorem layer_loss : layer_loss_stmt := by
  intro n p q u v P Q hp hq
  refine le_trans ?_ (am_gm_deficit p q _ (deficit_nn hp hq))
  simp only [deficit, mul_sub, mul_one, sum_sub_distrib]
  exact sub_le_sub le_rfl (coarsen hp hq)

structure Chain (n : ℕ) where
  state : ℕ → Vec n
  kernel : ℕ → Mat n

structure Valid {n} (a : Chain n) (T : ℕ) : Prop where
  initial : RootLaw (a.state 0)
  update : ∀ t, t < T → Step (a.state t) (a.state (t+1)) (a.kernel t)

def layer {n} (a b : Chain n) (t : ℕ) :=
  mix (a.state t) (b.state t) (deficit (a.kernel t) (b.kernel t))

def valid_law_stmt : Prop :=
  ∀ {n T} {a : Chain n}, Valid a T → ∀ t, t ≤ T → RootLaw (a.state t)

theorem valid_law : valid_law_stmt := by
  intro n T a ha t ht
  induction t with
  | zero => exact ha.initial
  | succ t ih =>
    exact next_law (ha.update t ht) (ih (Nat.le_of_succ_le ht))

def chain_loss_stmt : Prop :=
  ∀ {n T} {a b : Chain n}, Valid a T → Valid b T → a.state 0 = b.state 0 →
    ∀ m, m ≤ T → 1 - overlap (a.state m) (b.state m) ≤ ∑ t ∈ range m, layer a b t

theorem chain_loss : chain_loss_stmt := by
  intro n T a b ha hb he m hm
  induction m with
  | zero =>
    rw [he, overlap_self hb.initial, sub_self, range_zero, sum_empty]
  | succ m ih =>
    rw [sum_range_succ]
    have hd : overlap (a.state m) (b.state m) - overlap (a.state (m+1)) (b.state (m+1)) ≤
        layer a b m := layer_loss (ha.update m hm) (hb.update m hm)
    linarith [ih (Nat.le_of_succ_le hm)]

def sequential_testing_stmt : Prop :=
  ∀ {n T} {a b : Chain n}, Valid a T → Valid b T → a.state 0 = b.state 0 →
    distTV (a.state T) (b.state T) ^ 2 ≤ 2 * ∑ t ∈ range T, layer a b t

theorem sequential_testing : sequential_testing_stmt := by
  intro n T a b ha hb he
  have hp := valid_law ha T le_rfl
  have hq := valid_law hb T le_rfl
  exact (tv_deficit hp hq).trans
    (mul_le_mul_of_nonneg_left (chain_loss ha hb he T le_rfl) (by norm_num))

/- Polynomial affinity of the compactly supported noise on the part
where the two translated supports intersect, in units of their radius. -/

def loss (b : ℝ) := 5*b^2/4 - b^3*(20 - b^2)/32

def contact_stmt : Prop := loss 0 = 0 ∧ loss 2 = 1

theorem contact : contact_stmt := by
  norm_num [contact_stmt, loss]

def factor_overlap_stmt : Prop :=
  ∀ b, 1 - loss b = (2-b)^3 * (b^2 + 6*b + 4) / 32

theorem factor_overlap : factor_overlap_stmt := by
  intro b
  unfold loss
  ring

def shift_price_stmt : Prop :=
  ∀ {b : ℝ}, 0 ≤ b → b ≤ 2 → loss b ≤ min 1 (5*b^2/4)

theorem shift_price : shift_price_stmt := by
  intro b hb hu
  apply le_min
  · apply sub_nonneg.mp
    rw [factor_overlap]
    have h : 0 ≤ 2-b := sub_nonneg.mpr hu
    positivity
  · apply sub_le_self
    have h : 0 ≤ 20-b^2 := by nlinarith
    positivity

def scaled_shift_stmt : Prop :=
  ∀ {d e x : ℝ}, 0 ≤ d → 0 ≤ e → 16*d*e*|x| ≤ 2 →
    loss (16*d*e*|x|) ≤ min 1 (320*e^2*d^2*x^2)

theorem scaled_shift : scaled_shift_stmt := by
  intro d e x hd he hu
  have h := shift_price (by positivity) hu
  rwa [show 5*(16*d*e*|x|)^2/4 = 320*e^2*d^2*x^2 by
    rw [mul_pow, sq_abs]; ring] at h

def truncation_power_stmt : Prop :=
  ∀ {x p : ℝ}, 0 ≤ x → 1 ≤ p → p ≤ 2 →
    min 1 (320*x^2) ≤ 320*x^p

theorem truncation_power : truncation_power_stmt := by
  intro x p hx hp hp2
  have h0 : 0 ≤ p := by linarith
  rcases le_total x 1 with h | h
  · have he := Real.rpow_le_rpow_of_exponent_ge' hx h h0 hp2
    rw [Real.rpow_two] at he
    exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith [Real.one_le_rpow h h0])

def large_excursion_stmt : Prop :=
  ∀ {x e p : ℝ}, 0 ≤ x → 0 ≤ e → 1 ≤ p → p ≤ 2 →
    min 1 (320*(e*x)^2) ≤ 320*e^p*x^p

theorem large_excursion : large_excursion_stmt := by
  intro x e p hx he hp hp2
  have h := truncation_power (mul_nonneg he hx) hp hp2
  rwa [Real.mul_rpow he hx, ← mul_assoc] at h

def peak_power_stmt : Prop :=
  ∀ {x U p : ℝ}, 0 ≤ x → x ≤ U → 1 ≤ p → p ≤ 2 →
    x^2 ≤ U^((2:ℝ)-p) * x^p

theorem peak_power : peak_power_stmt := by
  intro x U p hx hu hp hp2
  have h0 : 0 ≤ p := by linarith
  have h2 := sub_nonneg.mpr hp2
  have h := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hu h2)
    (Real.rpow_nonneg hx p)
  rwa [← Real.rpow_add_of_nonneg hx h2 h0, sub_add_cancel, Real.rpow_two] at h

def effective (e U p : ℝ) := min (e^p) (e^2 * U^((2:ℝ)-p))

def effective_nn_stmt : Prop :=
  ∀ {e U : ℝ} (p : ℝ), 0 ≤ e → 0 ≤ U → 0 ≤ effective e U p

theorem effective_nn : effective_nn_stmt := by
  intro e U p he hu
  exact le_min (Real.rpow_nonneg he _) (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hu _))

def excursion_price_stmt : Prop :=
  ∀ {x e U p : ℝ}, 0 ≤ x → x ≤ U → 0 ≤ e → 1 ≤ p → p ≤ 2 →
    min 1 (320*(e*x)^2) ≤ 320*effective e U p*x^p

theorem excursion_price : excursion_price_stmt := by
  intro x e U p hx hu he hp hp2
  unfold effective
  rcases le_total (e^p) (e^2 * U^((2:ℝ)-p)) with h | h
  · rw [min_eq_left h]
    exact large_excursion hx he hp hp2
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    have hc := mul_le_mul_of_nonneg_left (peak_power hx hu hp hp2) (sq_nonneg e)
    linarith

def tight_peak_stmt : Prop :=
  ∀ {e U : ℝ}, 0 ≤ e → 0 ≤ U → e * U ≤ 1 → effective e U 1 = e^2 * U

theorem tight_peak : tight_peak_stmt := by
  intro e U he _ hu
  unfold effective
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  exact min_eq_right (by nlinarith [mul_le_mul_of_nonneg_left hu he])

def quadratic_peak_stmt : Prop :=
  ∀ e U, effective e U 2 = e^2

theorem quadratic_peak : quadratic_peak_stmt := by
  intro e U
  simp [effective]

def expect_mono_stmt : Prop :=
  ∀ {n} (p : Vec n) {f g : Vec n}, (∀ i, f i ≤ g i) → expect p f ≤ expect p g

theorem expect_mono : expect_mono_stmt := by
  intro n p f g hf
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (sq_nonneg _)

def mix_mono_stmt : Prop :=
  ∀ {n} (p q : Vec n) {f g : Vec n}, (∀ i, f i ≤ g i) → mix p q f ≤ mix p q g

theorem mix_mono : mix_mono_stmt := by
  intro n p q f g hf
  unfold mix
  linarith [expect_mono p hf, expect_mono q hf]

def mix_nn_stmt : Prop :=
  ∀ {n} (p q f : Vec n), (∀ i, 0 ≤ f i) → 0 ≤ mix p q f

theorem mix_nn : mix_nn_stmt := by
  intro n p q f hf
  have h : ∀ u : Vec n, 0 ≤ expect u f :=
    fun _ => sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hf i)
  exact div_nonneg (add_nonneg (h p) (h q)) (by norm_num)

def expect_linear_stmt : Prop :=
  ∀ {n} (p f g : Vec n) (x y : ℝ),
    expect p (fun i => x * f i + y * g i) = x * expect p f + y * expect p g

theorem expect_linear : expect_linear_stmt := by
  intro n p f g x y
  unfold expect
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

def mix_linear_stmt : Prop :=
  ∀ {n} (p q f g : Vec n) (x y : ℝ),
    mix p q (fun i => x * f i + y * g i) = x * mix p q f + y * mix p q g

theorem mix_linear : mix_linear_stmt := by
  intro n p q f g x y
  unfold mix
  rw [expect_linear, expect_linear]
  ring

def clip (x : ℝ) := max (-1) (min 1 x)

def clip_range_stmt : Prop :=
  ∀ x, |clip x| ≤ 1

theorem clip_range : clip_range_stmt := by
  intro x
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

def clip_move_stmt : Prop :=
  ∀ x y, |clip x - clip y| ≤ |x-y|

theorem clip_move : clip_move_stmt := by
  intro x y
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  unfold clip
  rw [abs_le]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

def square_move_stmt : Prop :=
  ∀ {x : ℝ}, |x| ≤ 2 → x^2 ≤ 2*|x|

theorem square_move : square_move_stmt := by
  intro x hx
  have h := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
  rw [← sq, sq_abs] at h
  exact h

def clip_square_stmt : Prop :=
  ∀ x y, (clip x - clip y)^2 ≤ 2*|x-y|

theorem clip_square : clip_square_stmt := by
  intro x y
  have hx := abs_le.mp (clip_range x)
  have hy := abs_le.mp (clip_range y)
  have hb : |clip x - clip y| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
  linarith [square_move hb, clip_move x y]

def cut_load_stmt : Prop :=
  ∀ {T : ℕ} {d : ℝ} (mask : ℕ → ℕ → ℝ) (cost : ℕ → ℝ),
    (∀ i, i < T → 0 ≤ cost i) →
    (∀ i, i < T → ∑ t ∈ range T, mask t i ≤ d) →
    (∑ t ∈ range T, ∑ i ∈ range T, mask t i * cost i) ≤ d * ∑ i ∈ range T, cost i

theorem cut_load : cut_load_stmt := by
  intro T d mask cost hn hm
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm i (mem_range.mp hi)) (hn i (mem_range.mp hi))

def compressed_move_stmt : Prop :=
  ∀ {n} (p q x : Vec n), (∀ i, |x i| ≤ 2) →
    mix p q (fun i => x i ^ 2) ≤ 2 * mix p q (fun i => |x i|)

theorem compressed_move : compressed_move_stmt := by
  intro n p q x hx
  have h := mix_linear p q (fun i => |x i|) x 2 0
  rw [zero_mul, add_zero] at h
  rw [← h]
  exact mix_mono p q fun i => by simpa only [zero_mul, add_zero] using square_move (hx i)

/- Each row t records the variation of an ordinary input across a
parent interval and the absolute size of the last excursion. A column
of the interval matrix is a cut. Its load is independent of the sign.
The average variation charged to a cut is taken over both signs. -/

structure Costs (n : ℕ) where
  jump : ℕ → Vec n
  excess : ℕ → Vec n
  mask : ℕ → ℕ → ℝ
  walk : ℕ → ℝ

def both {n} (a b : Chain n) (t : ℕ) := mix (a.state t) (b.state t)

def excursion {n} (c : Costs n) (p : ℝ) (t : ℕ) : Vec n :=
  fun i => (c.excess t i)^p

def drift {n} (c : Costs n) (t : ℕ) : Vec n := fun i => (c.jump t i)^2

def charge {n} (a b : Chain n) (c : Costs n) (T : ℕ) (p : ℝ) :=
  (∑ s ∈ range T, c.walk s) + ∑ t ∈ range T, both a b t (excursion c p t)

structure Measured {n} (a b : Chain n) (c : Costs n) (T : ℕ) (d e U : ℝ) : Prop where
  fee : ∀ s, s < T → 0 ≤ c.walk s
  bounded : ∀ t, t < T → ∀ i, |c.jump t i| ≤ 2
  range_excess : ∀ t, t < T → ∀ i, 0 ≤ c.excess t i ∧ c.excess t i ≤ U
  load : ∀ s, s < T → ∑ t ∈ range T, c.mask t s ≤ d
  changes : ∀ t, t < T → both a b t (fun i => |c.jump t i|) ≤
    ∑ s ∈ range T, c.mask t s * c.walk s
  local_loss : ∀ t, t < T → ∀ i,
    deficit (a.kernel t) (b.kernel t) i ≤
      320*e^2*d^2*(c.jump t i)^2 + min 1 (320*(e*c.excess t i)^2)

def cost_nonneg_stmt : Prop :=
  ∀ {n T} {a b : Chain n} {c : Costs n} {d e U : ℝ}, Measured a b c T d e U →
    ∀ p, 0 ≤ ∑ t ∈ range T, both a b t (excursion c p t)

theorem cost_nonneg : cost_nonneg_stmt := by
  intro n T a b c d e U hm p
  refine sum_nonneg fun t ht => mix_nn _ _ _ fun i => ?_
  exact Real.rpow_nonneg (hm.range_excess t (mem_range.mp ht) i).1 p

def walk_nonneg_stmt : Prop :=
  ∀ {n T} {a b : Chain n} {c : Costs n} {d e U : ℝ}, Measured a b c T d e U →
    0 ≤ ∑ s ∈ range T, c.walk s

theorem walk_nonneg : walk_nonneg_stmt := by
  intro n T a b c d e U hm
  exact sum_nonneg fun s hs => hm.fee s (mem_range.mp hs)

def charge_nonneg_stmt : Prop :=
  ∀ {n T} {a b : Chain n} {c : Costs n} {d e U : ℝ}, Measured a b c T d e U →
    ∀ p, 0 ≤ charge a b c T p

theorem charge_nonneg : charge_nonneg_stmt := by
  intro n T a b c d e U hm p
  exact add_nonneg (walk_nonneg hm) (cost_nonneg hm p)

def drift_cost_stmt : Prop :=
  ∀ {n T} {a b : Chain n} {c : Costs n} {d e U : ℝ}, Measured a b c T d e U →
    ∑ t ∈ range T, both a b t (drift c t) ≤ 2*d*∑ s ∈ range T, c.walk s

theorem drift_cost : drift_cost_stmt := by
  intro n T a b c d e U hm
  calc
    _ ≤ 2 * ∑ t ∈ range T, ∑ s ∈ range T, c.mask t s * c.walk s := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have ht' := mem_range.mp ht
      exact (compressed_move (a.state t) (b.state t) (c.jump t) (hm.bounded t ht')).trans
        (mul_le_mul_of_nonneg_left (hm.changes t ht') (by norm_num))
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cut_load c.mask c.walk hm.fee hm.load) (by norm_num)

def local_price_stmt : Prop :=
  ∀ {n T} {a b : Chain n} {c : Costs n} {d e U p : ℝ}, Measured a b c T d e U →
    0 ≤ e → 1 ≤ p → p ≤ 2 → ∀ t, t < T →
    layer a b t ≤ 320*e^2*d^2 * both a b t (drift c t) +
      320*effective e U p * both a b t (excursion c p t)

theorem local_price : local_price_stmt := by
  intro n T a b c d e U p hm he hp hp2 t ht
  unfold both
  rw [← mix_linear]
  refine mix_mono _ _ fun i => (hm.local_loss t ht i).trans ?_
  have hx := hm.range_excess t ht i
  exact add_le_add le_rfl (excursion_price hx.1 hx.2 he hp hp2)

def total_price_stmt : Prop :=
  ∀ {n T} {a b : Chain n} {c : Costs n} {d e U p : ℝ}, Measured a b c T d e U →
    0 ≤ e → 1 ≤ p → p ≤ 2 →
    ∑ t ∈ range T, layer a b t ≤
      640*e^2*d^3 * (∑ s ∈ range T, c.walk s) +
      320*effective e U p * ∑ t ∈ range T, both a b t (excursion c p t)

theorem total_price : total_price_stmt := by
  intro n T a b c d e U p hm he hp hp2
  have h := sum_le_sum (s := range T) fun t ht =>
    local_price hm he hp hp2 t (mem_range.mp ht)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  refine h.trans (add_le_add ?_ le_rfl)
  have hf : 0 ≤ 320*e^2*d^2 := by positivity
  have hg := mul_le_mul_of_nonneg_left (drift_cost hm) hf
  linarith

def information_price_stmt : Prop :=
  ∀ {n T} {a b : Chain n} {c : Costs n} {d e U p : ℝ},
    Valid a T → Valid b T → a.state 0 = b.state 0 →
    Measured a b c T d e U → 0 ≤ d → 0 ≤ e → 0 ≤ U → 1 ≤ p → p ≤ 2 →
    distTV (a.state T) (b.state T) ^ 2 ≤
      1280 * (e^2*d^3 + effective e U p) * charge a b c T p

theorem information_price : information_price_stmt := by
  intro n T a b c d e U p ha hb hi hm hd he hu hp hp2
  have h := sequential_testing ha hb hi
  have ht := total_price hm he hp hp2
  have hx := cost_nonneg hm p
  have hy := walk_nonneg hm
  have hk := effective_nn p he hu
  have hw : 0 ≤ e^2*d^3 := by positivity
  unfold charge
  linarith [mul_nonneg hk hx, mul_nonneg hk hy, mul_nonneg hw hx]

/- A bounded statistic of the last history can be the sum of the
first T-1 clipped inputs. We bound the average regret under both signs. -/

def dual_tv_stmt : Prop :=
  ∀ {n} (p q x : Vec n) {B : ℝ}, (∀ i, |x i| ≤ B) →
    expect q x - expect p x ≤ 2 * B * distTV p q

theorem dual_tv : dual_tv_stmt := by
  intro n p q x B hb
  calc
    _ ≤ ∑ i, B * |p i ^ 2 - q i ^ 2| := by
      unfold expect
      rw [← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      calc
        _ = x i * (q i ^ 2 - p i ^ 2) := by ring
        _ ≤ |x i * (q i ^ 2 - p i ^ 2)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
    _ = _ := by rw [← mul_sum]; unfold distTV; ring

def expected_price_stmt : Prop :=
  ∀ {n} (p q x : Vec n) {B e R S f g : ℝ}, (∀ i, |x i| ≤ B) → 0 ≤ e →
    f + e * (B + expect p x) ≤ R + 1 → g + e * (B - expect q x) ≤ S + 1 →
    (f+g)/2 + e * B * (1-distTV p q) ≤ (R+S)/2+1

theorem expected_price : expected_price_stmt := by
  intro n p q x B e R S f g hx he hr hs
  have h := mul_le_mul_of_nonneg_left (dual_tv p q x hx) he
  linarith

def small_gap_stmt : Prop :=
  ∀ {D a b C z : ℝ}, D^2 ≤ 1280*(a+b)*C → a*C ≤ z^3 → b*C ≤ z^2 →
    z = 1/256 → D ≤ 1/5

theorem small_gap : small_gap_stmt := by
  intro D a b C z h ha hb hz
  subst z
  apply square_test (by norm_num)
  linarith

def lower_branch_stmt : Prop :=
  ∀ {D T e a b C R : ℝ}, 2 ≤ T → 0 ≤ e → 0 ≤ C → 0 ≤ a → 0 ≤ b →
    D ≤ 1 → D^2 ≤ 1280*(a+b)*C → a*(e*T) ≤ (1/256)^3 → b*(e*T) ≤ (1/256)^2 →
    C + e * (T-1) * (1-D) ≤ R + 1 → e*T/4 ≤ R + 1

theorem lower_branch : lower_branch_stmt := by
  intro D T e a b C R ht he hc ha hb hd hi hx hy hr
  have hn : 0 ≤ e*(T-1) := mul_nonneg he (by linarith)
  rcases le_total C (e*T) with h | h
  · have hh := small_gap hi ((mul_le_mul_of_nonneg_left h ha).trans hx)
      ((mul_le_mul_of_nonneg_left h hb).trans hy) rfl
    linarith [mul_nonneg hn (show 0 ≤ 1/5-D by linarith),
      mul_nonneg he (show 0 ≤ T-2 by linarith)]
  · linarith [mul_nonneg hn (sub_nonneg.mpr hd), mul_nonneg he (show 0 ≤ T by linarith)]

def regret_floor_stmt : Prop :=
  ∀ {n T} {a b : Chain n} {c : Costs n} {d e U p : ℝ} (x : Vec n) (R S f g : ℝ),
    Valid a T → Valid b T → a.state 0 = b.state 0 →
    Measured a b c T d e U → 0 ≤ d → 0 ≤ e → 0 ≤ U → 1 ≤ p → p ≤ 2 →
    2 ≤ (T : ℝ) → e^2*d^3*(e*T) ≤ (1/256)^3 →
    effective e U p*(e*T) ≤ (1/256)^2 → (∀ i, |x i| ≤ (T : ℝ)-1) →
    f + e * ((T:ℝ)-1 + expect (a.state T) x) ≤ R + 1 →
    g + e * ((T:ℝ)-1 - expect (b.state T) x) ≤ S + 1 →
    charge a b c T p ≤ (f+g)/2 → e*T/4 ≤ (R+S)/2 + 1

theorem regret_floor : regret_floor_stmt := by
  intro n T a b c d e U p x R S f g ha hb hi hm hd he hu hp hp2 ht hx hy hv hr hs hc
  have hh := information_price ha hb hi hm hd he hu hp hp2
  have htv := tv_unit (valid_law ha T le_rfl) (valid_law hb T le_rfl)
  have hz := expected_price _ _ x hv he hr hs
  exact lower_branch ht he (charge_nonneg hm p) (by positivity) (effective_nn p he hu)
    htv hh hx hy ((add_le_add hc le_rfl).trans hz)

/- A nontrivial finite experiment. Only the second observation
depends on the sign. The first cut carries a unit change. -/

def leftRoot : Vec 2 := fun i => if i = 0 then 1 else 0
def slant : Vec 2 := fun i => if i = 0 then 39999/40001 else 400/40001

def left_law_stmt : Prop := RootLaw leftRoot

theorem left_law : left_law_stmt := by
  constructor
  · intro i
    unfold leftRoot
    split <;> norm_num
  · norm_num [energy, leftRoot, Fin.sum_univ_two]

def slant_law_stmt : Prop := RootLaw slant

theorem slant_law : slant_law_stmt := by
  constructor
  · intro i
    unfold slant
    split <;> norm_num
  · norm_num [energy, slant, Fin.sum_univ_two]

def reset_step_stmt : Prop :=
  ∀ {n} {p q : Vec n}, RootLaw p → RootLaw q → Step p q (fun _ => q)

theorem reset_step : reset_step_stmt := by
  intro n p q hp hq
  refine ⟨fun _ => hq, hq.nn, ?_⟩
  intro j
  have hu : (∑ i, p i ^ 2) = 1 := hp.unit
  simp_rw [mul_pow, ← sum_mul, hu, one_mul]

def trial (q : Vec 2) : Chain 2 where
  state t := if t ≤ 1 then leftRoot else q
  kernel t _ := if t = 0 then leftRoot else q

def trial_valid_stmt : Prop :=
  ∀ {q : Vec 2}, RootLaw q → Valid (trial q) 2

theorem trial_valid : trial_valid_stmt := by
  intro q hq
  refine ⟨left_law, ?_⟩
  intro t ht
  have h : t = 0 ∨ t = 1 := by omega
  rcases h with rfl | rfl
  · exact reset_step left_law left_law
  · exact reset_step left_law hq

def bill : Costs 2 where
  jump t _ := if t = 0 then 0 else 1
  excess _ _ := 0
  mask t s := if t = 1 ∧ s = 0 then 1 else 0
  walk s := if s = 0 then 1 else 0

def trial_measured_stmt : Prop :=
  Measured (trial leftRoot) (trial slant) bill 2 1 (1/512) 1

theorem trial_measured : trial_measured_stmt := by
  constructor
  · intro s _
    simp only [bill]
    split <;> norm_num
  · intro t _ i
    simp only [bill]
    split <;> norm_num
  · intro t _ i
    norm_num [bill]
  · intro s hs
    have h : s = 0 ∨ s = 1 := by omega
    rcases h with rfl | rfl <;> norm_num [bill, sum_range_succ]
  · intro t ht
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with rfl | rfl <;>
      norm_num [bill, sum_range_succ, both, mix, expect, trial, leftRoot, Fin.sum_univ_two]
  · intro t ht i
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with rfl | rfl <;>
      norm_num [bill, deficit, overlap, trial, leftRoot, slant, Fin.sum_univ_two]

def charged_trial_stmt : Prop :=
  let a := trial leftRoot
  let b := trial slant
  0 < distTV (a.state 2) (b.state 2) ∧ charge a b bill 2 2 = 1 ∧
    distTV (a.state 2) (b.state 2)^2 ≤ 1280 * ((1/512)^2 + (1/512)^2)

theorem charged_trial : charged_trial_stmt := by
  have h := information_price (trial_valid left_law) (trial_valid slant_law) rfl
    trial_measured (by norm_num) (by norm_num) (by norm_num) (p := 2) (by norm_num) le_rfl
  have hc : charge (trial leftRoot) (trial slant) bill 2 2 = 1 := by
    norm_num [charge, both, mix, expect, excursion, bill, Real.rpow_two, sum_range_succ]
  refine ⟨?_, hc, ?_⟩
  · norm_num [distTV, trial, leftRoot, slant, Fin.sum_univ_two]
  · rw [quadratic_peak, hc] at h
    simpa only [one_pow, mul_one] using h

/- Delayed feedback. The observation at t+1 charges input t. The
movement fee and the excursion penalty are paid at the time of input. -/

def tailSize (u : ℝ) := |u-clip u|

def clipped_tail_stmt : Prop :=
  ∀ u, tailSize u = max 0 (|u|-1)

theorem clipped_tail : clipped_tail_stmt := by
  intro u
  unfold tailSize clip
  rcases le_or_gt u (-1) with h | h
  · rw [min_eq_right (by linarith : u ≤ 1), max_eq_left h,
      abs_of_nonpos (by linarith : u - -1 ≤ 0), abs_of_nonpos (by linarith : u ≤ 0),
      max_eq_right (by linarith : 0 ≤ -u-1)]
    ring
  · rcases le_or_gt u 1 with ht | ht
    · rw [min_eq_right ht, max_eq_right h.le, sub_self, abs_zero,
        max_eq_left (by linarith [show |u| ≤ 1 from abs_le.mpr ⟨h.le, ht⟩] : |u|-1 ≤ 0)]
    · rw [min_eq_left ht.le, max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
        abs_of_nonneg (by linarith : 0 ≤ u-1), abs_of_nonneg (by linarith : 0 ≤ u),
        max_eq_right (by linarith : 0 ≤ u-1)]

def hinge (e sign u noise : ℝ) := max 0 (1 + noise + sign * e * u)

def protected_input_stmt : Prop :=
  ∀ {e sign x : ℝ}, sign^2 = 1 → 0 ≤ e → e ≤ 1/4 → |x| ≤ 1/4 →
    hinge e sign (-sign) x = 1 + x - e

theorem protected_input : protected_input_stmt := by
  intro e sign x h _ hu hx
  have h₁ := (abs_le.mp hx).1
  unfold hinge
  rw [show 1+x+sign*e*(-sign) = 1+x-e by linarith [congrArg (fun z => z*e) h]]
  exact max_eq_right (by linarith)

def sign_tail_stmt : Prop :=
  ∀ {e sign : ℝ}, sign^2 = 1 → 0 ≤ e → e ≤ 1/4 →
    ∀ u, e * (1 + sign * clip u) ≤ e + sign * e * u + 2 * tailSize u

theorem sign_tail : sign_tail_stmt := by
  intro e sign hs he hu u
  have h : |sign| = 1 := by
    have ha : |sign| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg sign]
  have ht := neg_le_abs (sign * (u - clip u))
  rw [abs_mul, h, one_mul] at ht
  unfold tailSize
  linarith [mul_le_mul_of_nonneg_left ht he,
    mul_le_mul_of_nonneg_right hu (abs_nonneg (u-clip u)), abs_nonneg (u-clip u)]

def delayed_price_stmt : Prop :=
  ∀ {e sign x : ℝ}, sign^2 = 1 → 0 ≤ e → e ≤ 1/4 → |x| ≤ 1/4 →
    ∀ u, e * (1+sign*clip u) ≤ hinge e sign u x - hinge e sign (-sign) x + 2*tailSize u

theorem delayed_price : delayed_price_stmt := by
  intro e sign x hs he hu hx u
  rw [protected_input hs he hu hx]
  have hl : 1+x+sign*e*u ≤ hinge e sign u x := le_max_right _ _
  linarith [sign_tail hs he hu u]

def delayed_total_stmt : Prop :=
  ∀ {e sign : ℝ}, sign^2 = 1 → 0 ≤ e → e ≤ 1/4 →
    ∀ (I : Finset ℕ) (u x : ℕ → ℝ), (∀ t ∈ I, |x (t+1)| ≤ 1/4) →
    e * ∑ t ∈ I, (1 + sign * clip (u t)) ≤
      (∑ t ∈ I, (hinge e sign (u t) (x (t+1)) - hinge e sign (-sign) (x (t+1)))) +
      2 * ∑ t ∈ I, tailSize (u t)

theorem delayed_total : delayed_total_stmt := by
  intro e sign hs he hu I u x hx
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun t ht => delayed_price hs he hu (hx t ht) (u t)

def sign_win_stmt : Prop :=
  ∀ {N e sign V S R : ℝ}, 2 ≤ N → 0 < e → 0 ≤ V → -(N-1) ≤ sign*S →
    V + e * (N - 1 + sign * S) ≤ R + 1 → R + 1 < e*N/4 → V < e*N ∧ sign*S < 0

theorem sign_win : sign_win_stmt := by
  intro N e sign V S R hn he hv hf hr hh
  constructor
  · linarith [mul_nonneg he.le (show 0 ≤ N-1+sign*S by linarith),
      mul_pos he (show 0 < N by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg he.le h]

/- Propagation on any finite prefix. A lag-j contribution appears
at most once in a column, regardless of the length of the prefix. -/

def mass {n} (v : Vec n) := ∑ i, |v i|
def act {n} (M : Mat n) (v : Vec n) : Vec n := fun i => ∑ j, M i j * v j
def Half {n} (M : Mat n) := ∀ j, (∑ i, |M i j|) ≤ 1/2

def mass_sub_stmt : Prop :=
  ∀ {n} (u v : Vec n), mass (fun i => u i - v i) ≤ mass u + mass v

theorem mass_sub : mass_sub_stmt := by
  intro n u v
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  change |u i - v i| ≤ |u i| + |v i|
  rw [sub_eq_add_neg]
  simpa only [abs_neg] using abs_add_le (u i) (-v i)

def column_contraction_stmt : Prop :=
  ∀ {n} {M : Mat n}, Half M → ∀ v, mass (act M v) ≤ mass v / 2

theorem column_contraction : column_contraction_stmt := by
  intro n M hm v
  calc
    _ ≤ ∑ i, ∑ j, |M i j| * |v j| := by
      refine sum_le_sum fun i _ => ?_
      simp_rw [← abs_mul]
      exact abs_sum_le_sum_abs (fun j => M i j * v j) univ
    _ ≤ (1/2) * mass v := by
      unfold mass
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hm j) (abs_nonneg _)
    _ = _ := by ring

def solve_filter_stmt : Prop :=
  ∀ {n} {M : Mat n}, Half M → ∀ u v : Vec n,
    (∀ i, u i = v i + act M u i) → mass u ≤ 2 * mass v

theorem solve_filter : solve_filter_stmt := by
  intro n M hm u v h
  have hc : mass u ≤ mass v + mass (act M u) := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    conv_lhs => rw [h i]
    exact abs_add_le _ _
  linarith [column_contraction hm u]

def perturbation_stmt : Prop :=
  ∀ {n} {c x y : Vec n} {r : ℝ}, 0 ≤ r → mass c ≤ 1/2 →
    (∀ i, |x i - y i| ≤ r) → |overlap c x - overlap c y| ≤ r/2

theorem perturbation : perturbation_stmt := by
  intro n c x y r hr hc he
  unfold overlap
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |c i*x i - c i*y i| := abs_sum_le_sum_abs _ _
    _ ≤ mass c * r := by
      unfold mass
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hc hr]

def defect (v : ℝ) {n} (c x : Vec n) := v - overlap c x

def defect_shift_stmt : Prop :=
  ∀ {n} {c x y : Vec n} {v w r : ℝ}, 0 ≤ r → mass c ≤ 1/2 →
    |v-w| ≤ r → (∀ i, |x i - y i| ≤ r) →
    |defect v c x - defect w c y| ≤ 3*r/2

theorem defect_shift : defect_shift_stmt := by
  intro n c x y v w r hr hc hv he
  have h₀ := abs_le.mp hv
  have h₁ := abs_le.mp (perturbation hr hc he)
  unfold defect
  rw [abs_le]
  constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2]

def fit_quality_stmt : Prop :=
  ∀ {n} {c a x y : Vec n} {v w r : ℝ}, 0 ≤ r → mass c ≤ 1/2 → mass a ≤ 1/2 →
    |v-w| ≤ r → (∀ i, |x i - y i| ≤ r) → defect v c x = 0 →
    |defect w a y| ≤ 3*r/2 → |defect w c y| ≤ 3*r/2 ∧ |defect v a x| ≤ 3*r

theorem fit_quality : fit_quality_stmt := by
  intro n c a x y v w r hr hc ha hv he hz hf
  have h₁ := defect_shift hr hc hv he
  rw [hz, zero_sub, abs_neg] at h₁
  have h₂ := abs_le.mp (defect_shift hr ha hv he)
  have ht := abs_le.mp hf
  refine ⟨h₁, abs_le.mpr ?_⟩
  constructor <;> linarith [h₂.1, h₂.2, ht.1, ht.2]

def two_filters_stmt : Prop :=
  ∀ {n} {C A : Mat n}, Half C → Half A → ∀ (r z u v : Vec n) (b : ℝ),
    (∀ i, r i = u i + act C r i) → (∀ i, z i = (v i - r i) + act A z i) →
    mass u ≤ 3*b → mass v ≤ b → mass z ≤ 14*b

theorem two_filters : two_filters_stmt := by
  intro n C A hc ha r z u v b hr hz hu hv
  have h₁ := solve_filter hc r u hr
  have h₂ := solve_filter ha z (fun i => v i-r i) hz
  linarith [mass_sub v r]

/- Actual lag filters, with zero extension to negative time. In the
scalar reconstruction n is the realization order, M the prefix length. -/

abbrev Signal := ℕ → ℝ

def delay (x : Signal) (d t : ℕ) := if d ≤ t then x (t-d) else 0
def history (n : ℕ) (x : Signal) (t : ℕ) : Vec n := fun i => delay x (i.val+1) t
def smear {n} (a : Vec n) (x : Signal) (t : ℕ) := overlap a (history n x t)
def residual {n} (a : Vec n) (x : Signal) : Signal := fun t => x t - smear a x t
def tally (x : Signal) (M : ℕ) := ∑ t ∈ range M, |x t|

def delay_zero_stmt : Prop :=
  ∀ x t, delay x 0 t = x t

theorem delay_zero : delay_zero_stmt := by
  intro x t
  simp [delay]

def delay_add_stmt : Prop :=
  ∀ x d e t, delay (delay x d) e t = delay x (d+e) t

theorem delay_add : delay_add_stmt := by
  intro x d e t
  by_cases h : d+e ≤ t
  · have h₁ : e ≤ t := by omega
    have h₂ : d ≤ t-e := by omega
    simp [delay, h, h₁, h₂, Nat.sub_sub, Nat.add_comm e d]
  · by_cases h₁ : e ≤ t
    · have h₂ : ¬ d ≤ t-e := by omega
      simp [delay, h, h₁, h₂]
    · simp [delay, h, h₁]

def shift_overlap_stmt : Prop :=
  ∀ {n} (a : Vec n) (x : Signal) d t,
    delay (smear a x) d t = ∑ j, a j * delay x (j.val+1+d) t

theorem shift_overlap : shift_overlap_stmt := by
  intro n a x d t
  have step (j : Fin n) : delay x (j.val+1+d) t = delay (delay x (j.val+1)) d t :=
    (delay_add x _ _ t).symm
  simp_rw [step]
  by_cases h : d ≤ t
  · simp only [delay, if_pos h, smear, overlap, history]
  · simp [delay, h]

def lag_commute_stmt : Prop :=
  ∀ {n} (a c : Vec n) (x : Signal) t,
    smear a (smear c x) t = smear c (smear a x) t

theorem lag_commute : lag_commute_stmt := by
  intro n a c x t
  have formula (u v : Vec n) :
      smear u (smear v x) t =
        ∑ i, ∑ j, u i * (v j * delay x (j.val+1+(i.val+1)) t) := by
    change (∑ i, u i * delay (smear v x) (i.val+1) t) = _
    refine sum_congr rfl fun i _ => ?_
    rw [shift_overlap, mul_sum]
  rw [formula, formula c a, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm (j.val+1) (i.val+1)]
  ring

def smear_sub_stmt : Prop :=
  ∀ {n} (a : Vec n) (x y : Signal) t,
    smear a (fun s => x s - y s) t = smear a x t - smear a y t

theorem smear_sub : smear_sub_stmt := by
  intro n a x y t
  unfold smear overlap history
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j.val+1 ≤ t <;> simp [delay, h, mul_sub]

def residual_commute_stmt : Prop :=
  ∀ {n} (a c : Vec n) (x : Signal) t,
    residual c (residual a x) t = residual a (residual c x) t

theorem residual_commute : residual_commute_stmt := by
  intro n a c x t
  unfold residual
  rw [smear_sub, smear_sub a, lag_commute c a]
  ring

def delay_mass_stmt : Prop :=
  ∀ (x : Signal) (M d : ℕ), tally (delay x d) M ≤ tally x M

theorem delay_mass : delay_mass_stmt := by
  intro x M
  induction M with
  | zero => intro d; simp [tally]
  | succ M ih =>
    intro d
    cases d with
    | zero => simp [tally, delay]
    | succ d =>
      have he : tally (delay x (d+1)) (M+1) = tally (delay x d) M := by
        unfold tally
        rw [sum_range_succ']
        simp [delay]
      rw [he]
      refine (ih d).trans ?_
      unfold tally
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (abs_nonneg _)

def smear_mass_stmt : Prop :=
  ∀ {n} (a : Vec n) (x : Signal) (M : ℕ), tally (smear a x) M ≤ mass a * tally x M

theorem smear_mass : smear_mass_stmt := by
  intro n a x M
  calc
    _ ≤ ∑ t ∈ range M, ∑ i, |a i| * |delay x (i.val+1) t| := by
      refine sum_le_sum fun t _ => ?_
      simp_rw [← abs_mul]
      exact abs_sum_le_sum_abs (fun i : Fin n => a i * delay x (i.val+1) t) univ
    _ ≤ _ := by
      unfold mass
      rw [sum_comm, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (delay_mass x M (i.val+1)) (abs_nonneg _)

def contraction_bound_stmt : Prop :=
  ∀ {n} {a : Vec n}, mass a ≤ 1/2 → ∀ (x : Signal) (M : ℕ),
    tally (smear a x) M ≤ tally x M / 2

theorem contraction_bound : contraction_bound_stmt := by
  intro n a ha x M
  have h : 0 ≤ tally x M := sum_nonneg fun _ _ => abs_nonneg _
  linarith [smear_mass a x M, mul_le_mul_of_nonneg_right ha h]

def truncateHead (x : Signal) (n : ℕ) : Signal :=
  fun t => if n ≤ t then x t else 0

def history_congr_stmt : Prop :=
  ∀ {n} (a : Vec n) {x y : Signal} {t : ℕ}, n ≤ t →
    (∀ s, t-n ≤ s → s < t → x s = y s) → smear a x t = smear a y t

theorem history_congr : history_congr_stmt := by
  intro n a x y t ht h
  unfold smear overlap history
  refine sum_congr rfl fun i _ => ?_
  have hl : i.val+1 ≤ t := by omega
  simp only [delay, if_pos hl, h (t - (i.val+1)) (by omega) (by omega)]

def no_history_stmt : Prop :=
  ∀ {n} (a : Vec n) {x : Signal} {t : ℕ}, n ≤ t →
    (∀ s, t-n ≤ s → s < t → x s = 0) → smear a x t = 0

theorem no_history : no_history_stmt := by
  intro n a x t ht h
  have he := history_congr a (x := x) (y := fun _ => 0) ht h
  rw [he]
  simp [smear, overlap, history, delay]

def propagated_residual_stmt : Prop :=
  ∀ {n} (c a : Vec n) (x : Signal), (∀ t, n ≤ t → residual c x t = 0) →
    ∀ t, n+n ≤ t → residual c (truncateHead (residual a x) n) t = 0

theorem propagated_residual : propagated_residual_stmt := by
  intro n c a x hx t ht
  have h₀ : n ≤ t := by omega
  have h₁ : residual c (truncateHead (residual a x) n) t =
      residual c (residual a x) t := by
    have hm : smear c (truncateHead (residual a x) n) t = smear c (residual a x) t := by
      apply history_congr c h₀
      intro s hs _
      exact if_pos (by omega : n ≤ s)
    change truncateHead (residual a x) n t - smear c (truncateHead (residual a x) n) t =
      residual a x t - smear c (residual a x) t
    rw [hm]
    exact congrArg (fun z => z - smear c (residual a x) t)
      (show truncateHead (residual a x) n t = residual a x t from if_pos h₀)
  rw [h₁, residual_commute a c, residual, hx t h₀,
    no_history a h₀ (fun s hs _ => hx s (by omega)), sub_zero]

def prefix_dominance_stmt : Prop :=
  ∀ (x : Signal) (m M : ℕ), m ≤ M → tally x m ≤ tally x M

theorem prefix_dominance : prefix_dominance_stmt := by
  intro x m M h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => abs_nonneg (x i)

def bound_tail_stmt : Prop :=
  ∀ {n} {a : Vec n}, mass a ≤ 1/2 → ∀ (x : Signal) (m M : ℕ),
    (∀ t, m ≤ t → residual a x t = 0) → tally x M ≤ 2 * tally x m

theorem bound_tail : bound_tail_stmt := by
  intro n a ha x m M he
  have hh : tally x (m+M) ≤ tally x m + tally (smear a x) (m+M) := by
    unfold tally
    rw [sum_range_add, sum_range_add (fun t => |smear a x t|)]
    refine add_le_add le_rfl ?_
    have hn : 0 ≤ ∑ i ∈ range m, |smear a x i| := sum_nonneg fun _ _ => abs_nonneg _
    refine le_add_of_nonneg_of_le hn (le_of_eq (sum_congr rfl ?_))
    intro i _
    exact congrArg abs (sub_eq_zero.mp (he (m+i) (by omega)))
  have hp := prefix_dominance x M (m+M) (by omega)
  linarith [contraction_bound ha x (m+M)]

def residual_price_stmt : Prop :=
  ∀ {n} {c a : Vec n} {x : Signal} {r : ℝ}, mass c ≤ 1/2 →
    (∀ t, n ≤ t → residual c x t = 0) →
    (∀ t, n ≤ t → t < n+n → |residual a x t| ≤ 3*r) →
    ∀ M, tally (truncateHead (residual a x) n) M ≤ 6*(n:ℝ)*r

theorem residual_price : residual_price_stmt := by
  intro n c a x r hc hx hfit M
  let w := truncateHead (residual a x) n
  have h₀ : tally w n = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [w, truncateHead, not_le.mpr (mem_range.mp hi)]
  have h₁ : tally w (n+n) ≤ n*(3*r) := by
    have hz : (∑ i ∈ range n, |w i|) = 0 := h₀
    unfold tally
    rw [sum_range_add, hz, zero_add]
    calc
      _ ≤ ∑ _i ∈ range n, 3*r := by
        refine sum_le_sum fun i hi => ?_
        have h := mem_range.mp hi
        have hle : n ≤ n+i := by omega
        simpa only [w, truncateHead, if_pos hle] using hfit (n+i) hle (by omega)
      _ = _ := by simp
  have h₂ : tally w M ≤ 2 * tally w (n+n) :=
    bound_tail hc w (n+n) M (propagated_residual c a x hx)
  change tally w M ≤ _
  linarith

def perturbed_tail_stmt : Prop :=
  ∀ {n} {a : Vec n}, mass a ≤ 1/2 → ∀ (x z : Signal) (M : ℕ),
    (∀ t, n ≤ t → residual a z t = 0) →
    let y := fun t => z t - x t
    let w := truncateHead (residual a x) n
    tally y M ≤ 2 * (tally y n + tally w M)

theorem perturbed_tail : perturbed_tail_stmt := by
  intro n a ha x z M hz y w
  have hrec (t : ℕ) (ht : n ≤ t) : y t = smear a y t - w t := by
    have hv : z t - smear a z t = 0 := hz t ht
    have hw : w t = x t - smear a x t := if_pos ht
    rw [hw]
    unfold y
    rw [smear_sub]
    linarith
  have hp : tally y M ≤ tally y n + tally (smear a y) M + tally w M := by
    rcases le_or_gt M n with h | h
    · have h₁ : 0 ≤ tally (smear a y) M := sum_nonneg fun _ _ => abs_nonneg _
      have h₂ : 0 ≤ tally w M := sum_nonneg fun _ _ => abs_nonneg _
      linarith [prefix_dominance y M n h]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
      have hd : ∀ v : Signal,
          (∑ i ∈ range k, |v (n+i)|) ≤ tally v (n+k) := by
        intro v
        unfold tally
        rw [sum_range_add]
        exact le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)
      have ht : tally y (n+k) = tally y n + ∑ i ∈ range k, |y (n+i)| :=
        sum_range_add _ _ _
      rw [ht, add_assoc]
      refine add_le_add le_rfl (le_trans ?_ (add_le_add (hd (smear a y)) (hd w)))
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [hrec (n+i) (by omega), sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (smear a y (n+i)) (-w (n+i))
  linarith [contraction_bound ha y M]

def recover_scalar_stmt : Prop :=
  ∀ {n} (c a : Vec n) (x z : Signal) (r : ℝ), mass c ≤ 1/2 → mass a ≤ 1/2 →
    (∀ t, n ≤ t → residual c x t = 0) → (∀ t, n ≤ t → residual a z t = 0) →
    (∀ t, t < n → |z t - x t| ≤ r) →
    (∀ t, n ≤ t → t < n+n → |residual a x t| ≤ 3*r) →
    ∀ M, tally (fun i => z i - x i) M ≤ 14*(n:ℝ)*r

theorem recover_scalar : recover_scalar_stmt := by
  intro n c a x z r hc ha hx hz hb hf M
  have hbase : tally (fun i => z i - x i) n ≤ (n : ℝ)*r := by
    calc
      _ ≤ ∑ _i ∈ range n, r := sum_le_sum fun t ht => hb t (mem_range.mp ht)
      _ = _ := by simp
  have h₁ := residual_price hc hx hf M
  have h₂ := perturbed_tail ha x z M hz
  dsimp only at h₂
  linarith

def reconstruct_stmt : Prop :=
  ∀ {n} (c a : Vec n) (x y z : Signal) (r : ℝ), 0 ≤ r →
    mass c ≤ 1/2 → mass a ≤ 1/2 →
    (∀ t, n ≤ t → residual c x t = 0) → (∀ t, n ≤ t → residual a z t = 0) →
    (∀ t, t < n → z t = y t) →
    (∀ t, t < n+n → |x t - y t| ≤ r) →
    (∀ t, n ≤ t → t < n+n → |residual a y t| ≤ 3*r/2) →
    ∀ M, tally (fun i => z i - x i) M ≤ 14*(n:ℝ)*r

theorem reconstruct : reconstruct_stmt := by
  intro n c a x y z r hr hc ha hx hz hinit hdata hfit
  refine recover_scalar c a x z r hc ha hx hz ?_ ?_
  · intro t ht
    rw [hinit t ht, abs_sub_comm]
    exact hdata t (by omega)
  · intro t ht hu
    have hh : ∀ i, |history n x t i - history n y t i| ≤ r := by
      intro i
      have hle : i.val+1 ≤ t := by omega
      simp only [history, delay, if_pos hle]
      exact hdata _ (by omega)
    exact (fit_quality hr hc ha (hdata t hu) hh (hx t ht) (hfit t ht hu)).2

end

end InputPrice

-- Public statement comparisons and dependency reports.
example : InputPrice.square_test_stmt := InputPrice.square_test
#print axioms InputPrice.square_test
example : InputPrice.overlap_self_stmt := InputPrice.overlap_self
#print axioms InputPrice.overlap_self
example : InputPrice.overlap_nonneg_stmt := InputPrice.overlap_nonneg
#print axioms InputPrice.overlap_nonneg
example : InputPrice.overlap_bound_stmt := InputPrice.overlap_bound
#print axioms InputPrice.overlap_bound
example : InputPrice.affinity_product_stmt := InputPrice.affinity_product
#print axioms InputPrice.affinity_product
example : InputPrice.product_loss_stmt := InputPrice.product_loss
#print axioms InputPrice.product_loss
example : InputPrice.tv_positive_stmt := InputPrice.tv_positive
#print axioms InputPrice.tv_positive
example : InputPrice.tv_unit_stmt := InputPrice.tv_unit
#print axioms InputPrice.tv_unit
example : InputPrice.difference_energy_stmt := InputPrice.difference_energy
#print axioms InputPrice.difference_energy
example : InputPrice.sum_energy_stmt := InputPrice.sum_energy
#print axioms InputPrice.sum_energy
example : InputPrice.tv_affinity_stmt := InputPrice.tv_affinity
#print axioms InputPrice.tv_affinity
example : InputPrice.tv_deficit_stmt := InputPrice.tv_deficit
#print axioms InputPrice.tv_deficit
example : InputPrice.preserve_energy_stmt := InputPrice.preserve_energy
#print axioms InputPrice.preserve_energy
example : InputPrice.next_law_stmt := InputPrice.next_law
#print axioms InputPrice.next_law
example : InputPrice.merge_column_stmt := InputPrice.merge_column
#print axioms InputPrice.merge_column
example : InputPrice.coarsen_stmt := InputPrice.coarsen
#print axioms InputPrice.coarsen
example : InputPrice.deficit_nn_stmt := InputPrice.deficit_nn
#print axioms InputPrice.deficit_nn
example : InputPrice.am_gm_deficit_stmt := InputPrice.am_gm_deficit
#print axioms InputPrice.am_gm_deficit
example : InputPrice.layer_loss_stmt := InputPrice.layer_loss
#print axioms InputPrice.layer_loss
example : InputPrice.valid_law_stmt := InputPrice.valid_law
#print axioms InputPrice.valid_law
example : InputPrice.chain_loss_stmt := InputPrice.chain_loss
#print axioms InputPrice.chain_loss
example : InputPrice.sequential_testing_stmt := InputPrice.sequential_testing
#print axioms InputPrice.sequential_testing
example : InputPrice.contact_stmt := InputPrice.contact
#print axioms InputPrice.contact
example : InputPrice.factor_overlap_stmt := InputPrice.factor_overlap
#print axioms InputPrice.factor_overlap
example : InputPrice.shift_price_stmt := InputPrice.shift_price
#print axioms InputPrice.shift_price
example : InputPrice.scaled_shift_stmt := InputPrice.scaled_shift
#print axioms InputPrice.scaled_shift
example : InputPrice.truncation_power_stmt := InputPrice.truncation_power
#print axioms InputPrice.truncation_power
example : InputPrice.large_excursion_stmt := InputPrice.large_excursion
#print axioms InputPrice.large_excursion
example : InputPrice.peak_power_stmt := InputPrice.peak_power
#print axioms InputPrice.peak_power
example : InputPrice.effective_nn_stmt := InputPrice.effective_nn
#print axioms InputPrice.effective_nn
example : InputPrice.excursion_price_stmt := InputPrice.excursion_price
#print axioms InputPrice.excursion_price
example : InputPrice.tight_peak_stmt := InputPrice.tight_peak
#print axioms InputPrice.tight_peak
example : InputPrice.quadratic_peak_stmt := InputPrice.quadratic_peak
#print axioms InputPrice.quadratic_peak
example : InputPrice.expect_mono_stmt := InputPrice.expect_mono
#print axioms InputPrice.expect_mono
example : InputPrice.mix_mono_stmt := InputPrice.mix_mono
#print axioms InputPrice.mix_mono
example : InputPrice.mix_nn_stmt := InputPrice.mix_nn
#print axioms InputPrice.mix_nn
example : InputPrice.expect_linear_stmt := InputPrice.expect_linear
#print axioms InputPrice.expect_linear
example : InputPrice.mix_linear_stmt := InputPrice.mix_linear
#print axioms InputPrice.mix_linear
example : InputPrice.clip_range_stmt := InputPrice.clip_range
#print axioms InputPrice.clip_range
example : InputPrice.clip_move_stmt := InputPrice.clip_move
#print axioms InputPrice.clip_move
example : InputPrice.square_move_stmt := InputPrice.square_move
#print axioms InputPrice.square_move
example : InputPrice.clip_square_stmt := InputPrice.clip_square
#print axioms InputPrice.clip_square
example : InputPrice.cut_load_stmt := InputPrice.cut_load
#print axioms InputPrice.cut_load
example : InputPrice.compressed_move_stmt := InputPrice.compressed_move
#print axioms InputPrice.compressed_move
example : InputPrice.cost_nonneg_stmt := InputPrice.cost_nonneg
#print axioms InputPrice.cost_nonneg
example : InputPrice.walk_nonneg_stmt := InputPrice.walk_nonneg
#print axioms InputPrice.walk_nonneg
example : InputPrice.charge_nonneg_stmt := InputPrice.charge_nonneg
#print axioms InputPrice.charge_nonneg
example : InputPrice.drift_cost_stmt := InputPrice.drift_cost
#print axioms InputPrice.drift_cost
example : InputPrice.local_price_stmt := InputPrice.local_price
#print axioms InputPrice.local_price
example : InputPrice.total_price_stmt := InputPrice.total_price
#print axioms InputPrice.total_price
example : InputPrice.information_price_stmt := InputPrice.information_price
#print axioms InputPrice.information_price
example : InputPrice.dual_tv_stmt := InputPrice.dual_tv
#print axioms InputPrice.dual_tv
example : InputPrice.expected_price_stmt := InputPrice.expected_price
#print axioms InputPrice.expected_price
example : InputPrice.small_gap_stmt := InputPrice.small_gap
#print axioms InputPrice.small_gap
example : InputPrice.lower_branch_stmt := InputPrice.lower_branch
#print axioms InputPrice.lower_branch
example : InputPrice.regret_floor_stmt := InputPrice.regret_floor
#print axioms InputPrice.regret_floor
example : InputPrice.left_law_stmt := InputPrice.left_law
#print axioms InputPrice.left_law
example : InputPrice.slant_law_stmt := InputPrice.slant_law
#print axioms InputPrice.slant_law
example : InputPrice.reset_step_stmt := InputPrice.reset_step
#print axioms InputPrice.reset_step
example : InputPrice.trial_valid_stmt := InputPrice.trial_valid
#print axioms InputPrice.trial_valid
example : InputPrice.trial_measured_stmt := InputPrice.trial_measured
#print axioms InputPrice.trial_measured
example : InputPrice.charged_trial_stmt := InputPrice.charged_trial
#print axioms InputPrice.charged_trial
example : InputPrice.clipped_tail_stmt := InputPrice.clipped_tail
#print axioms InputPrice.clipped_tail
example : InputPrice.protected_input_stmt := InputPrice.protected_input
#print axioms InputPrice.protected_input
example : InputPrice.sign_tail_stmt := InputPrice.sign_tail
#print axioms InputPrice.sign_tail
example : InputPrice.delayed_price_stmt := InputPrice.delayed_price
#print axioms InputPrice.delayed_price
example : InputPrice.delayed_total_stmt := InputPrice.delayed_total
#print axioms InputPrice.delayed_total
example : InputPrice.sign_win_stmt := InputPrice.sign_win
#print axioms InputPrice.sign_win
example : InputPrice.mass_sub_stmt := InputPrice.mass_sub
#print axioms InputPrice.mass_sub
example : InputPrice.column_contraction_stmt := InputPrice.column_contraction
#print axioms InputPrice.column_contraction
example : InputPrice.solve_filter_stmt := InputPrice.solve_filter
#print axioms InputPrice.solve_filter
example : InputPrice.perturbation_stmt := InputPrice.perturbation
#print axioms InputPrice.perturbation
example : InputPrice.defect_shift_stmt := InputPrice.defect_shift
#print axioms InputPrice.defect_shift
example : InputPrice.fit_quality_stmt := InputPrice.fit_quality
#print axioms InputPrice.fit_quality
example : InputPrice.two_filters_stmt := InputPrice.two_filters
#print axioms InputPrice.two_filters
example : InputPrice.delay_zero_stmt := InputPrice.delay_zero
#print axioms InputPrice.delay_zero
example : InputPrice.delay_add_stmt := InputPrice.delay_add
#print axioms InputPrice.delay_add
example : InputPrice.shift_overlap_stmt := InputPrice.shift_overlap
#print axioms InputPrice.shift_overlap
example : InputPrice.lag_commute_stmt := InputPrice.lag_commute
#print axioms InputPrice.lag_commute
example : InputPrice.smear_sub_stmt := InputPrice.smear_sub
#print axioms InputPrice.smear_sub
example : InputPrice.residual_commute_stmt := InputPrice.residual_commute
#print axioms InputPrice.residual_commute
example : InputPrice.delay_mass_stmt := InputPrice.delay_mass
#print axioms InputPrice.delay_mass
example : InputPrice.smear_mass_stmt := InputPrice.smear_mass
#print axioms InputPrice.smear_mass
example : InputPrice.contraction_bound_stmt := InputPrice.contraction_bound
#print axioms InputPrice.contraction_bound
example : InputPrice.history_congr_stmt := InputPrice.history_congr
#print axioms InputPrice.history_congr
example : InputPrice.no_history_stmt := InputPrice.no_history
#print axioms InputPrice.no_history
example : InputPrice.propagated_residual_stmt := InputPrice.propagated_residual
#print axioms InputPrice.propagated_residual
example : InputPrice.prefix_dominance_stmt := InputPrice.prefix_dominance
#print axioms InputPrice.prefix_dominance
example : InputPrice.bound_tail_stmt := InputPrice.bound_tail
#print axioms InputPrice.bound_tail
example : InputPrice.residual_price_stmt := InputPrice.residual_price
#print axioms InputPrice.residual_price
example : InputPrice.perturbed_tail_stmt := InputPrice.perturbed_tail
#print axioms InputPrice.perturbed_tail
example : InputPrice.recover_scalar_stmt := InputPrice.recover_scalar
#print axioms InputPrice.recover_scalar
example : InputPrice.reconstruct_stmt := InputPrice.reconstruct
#print axioms InputPrice.reconstruct

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Predictable menus and hidden directions

In a three-dimensional linear bandit one coordinate fixes the baseline.
Rotate the other two coordinates so that the four hidden directions are
the signed axes. Each tree specifies a deterministic policy after fixing
its random seed, with arbitrary terminal payoffs. The null experiment
uses exactly the same functions of observable history as the alternative.
-/

open Finset
namespace MovingMenus
noncomputable section

abbrev Weights := Fin 4 → ℝ

def four (v : Weights) : ℝ := v 0 + v 1 + v 2 + v 3
def avg (p v : Weights) : ℝ := four (fun i => p i * v i)
def Law (p : Weights) : Prop := (∀ i, 0 ≤ p i) ∧ four p = 1
def start : Weights := fun _ => 1/4
def dx (p : Weights) := p 0 - p 1
def dy (p : Weights) := p 2 - p 3

def initial_law_stmt : Prop := Law start

theorem initial_law : initial_law_stmt := by
  constructor
  · intro i
    norm_num [start]
  · norm_num [four, start]

def coordinate_le_one_stmt : Prop :=
  ∀ {p : Weights}, Law p → ∀ i, p i ≤ 1

theorem coordinate_le_one : coordinate_le_one_stmt := by
  rintro p ⟨hp, hs⟩ i
  unfold four at hs
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl <;> linarith [hp 0, hp 1, hp 2, hp 3]

def sum_order_stmt : Prop :=
  ∀ {u v : Weights}, (∀ i, u i ≤ v i) → four u ≤ four v

theorem sum_order : sum_order_stmt := by
  intro u v h
  unfold four
  exact add_le_add (add_le_add (add_le_add (h 0) (h 1)) (h 2)) (h 3)

def constant_mean_stmt : Prop :=
  ∀ {p : Weights}, Law p → ∀ z : ℝ, avg p (fun _ => z) = z

theorem constant_mean : constant_mean_stmt := by
  intro p hp z
  calc
    _ = four p * z := by unfold avg four; ring
    _ = z := by rw [hp.2, one_mul]

/-- Entries of the two-dimensional projection, in order F₁₁, F₂₂, F₁₂. -/
def first (x y : ℝ) := if x^2+y^2=0 then 1 else y^2/(x^2+y^2)
def second (x y : ℝ) := first y x
def cross (x y : ℝ) := -(x*y)/(x^2+y^2)

def diagonal_bounds_stmt : Prop :=
  ∀ x y : ℝ, 0 ≤ first x y ∧ first x y ≤ 1

theorem diagonal_bounds : diagonal_bounds_stmt := by
  intro x y
  unfold first
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · rename_i hn
    have hd : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm hn)
    exact ⟨div_nonneg (sq_nonneg y) hd.le,
      (div_le_iff₀ hd).2 (by linarith [sq_nonneg x])⟩

def swapped_cross_stmt : Prop := ∀ x y : ℝ, cross y x = cross x y

theorem swapped_cross : swapped_cross_stmt := by
  intro x y
  unfold cross
  rw [mul_comm y x, add_comm (y^2) (x^2)]

def row_identity_stmt : Prop :=
  ∀ x y : ℝ, x * first x y + y * cross x y = 0 ∧
    (first x y)^2 + (cross x y)^2 = first x y

theorem row_identity : row_identity_stmt := by
  intro x y
  unfold first cross
  by_cases h : x^2+y^2=0
  · have hx : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg x]
    rw [if_pos h, h]
    simp [hx]
  · rw [if_neg h]
    constructor <;> field_simp <;> ring

def projection_trace_stmt : Prop :=
  ∀ x y : ℝ, 1 ≤ first x y + second x y

theorem projection_trace : projection_trace_stmt := by
  intro x y
  unfold second first
  rw [add_comm (y^2) (x^2)]
  by_cases h : x^2+y^2=0
  · norm_num [h]
  · rw [if_neg h, if_neg h, ← add_div, add_comm (y^2) (x^2), div_self h]

def cross_bounds_stmt : Prop :=
  ∀ x y : ℝ, -1 ≤ cross x y ∧ cross x y ≤ 1

theorem cross_bounds : cross_bounds_stmt := by
  intro x y
  have he := (row_identity x y).2
  have hd := (diagonal_bounds x y).2
  constructor <;> nlinarith [sq_nonneg (first x y), sq_nonneg (cross x y + 1),
    sq_nonneg (cross x y - 1)]

def retained (p : Weights) (i : Fin 4) :=
  if i.val < 2 then first (dx p) (dy p) else second (dx p) (dy p)

def retained_bounds_stmt : Prop :=
  ∀ (p : Weights) (i : Fin 4), 0 ≤ retained p i ∧ retained p i ≤ 1

theorem retained_bounds : retained_bounds_stmt := by
  intro p i
  unfold retained second
  split <;> apply diagonal_bounds

def retained_total_stmt : Prop :=
  ∀ p : Weights, 2 ≤ four (retained p)

theorem retained_total : retained_total_stmt := by
  intro p
  norm_num [four, retained]
  linarith [projection_trace (dx p) (dy p)]

inductive Play
  | safe | right | left | up | down

def risky : Play → ℝ
  | .safe => 0
  | _ => 1

def column (a b : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then a else if i=1 then -a else if i=2 then b else -b

def score (p : Weights) : Play → Weights
  | .safe => fun _ => 0
  | .right => column (first (dx p) (dy p)) (cross (dx p) (dy p))
  | .left => column (-first (dx p) (dy p)) (-cross (dx p) (dy p))
  | .up => column (cross (dx p) (dy p)) (second (dx p) (dy p))
  | .down => column (-cross (dx p) (dy p)) (-second (dx p) (dy p))

def choose (i : Fin 4) : Play :=
  if i=0 then .right else if i=1 then .left else if i=2 then .up else .down

def oracle_choice_stmt : Prop :=
  ∀ (p : Weights) (i : Fin 4), risky (choose i) = 1 ∧ score p (choose i) i = retained p i

theorem oracle_choice : oracle_choice_stmt := by
  intro p i
  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases4 with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, neg_neg (first (dx p) (dy p))⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, neg_neg (second (dx p) (dy p))⟩

def column_mean_stmt : Prop :=
  ∀ p a b, avg p (column a b) = dx p * a + dy p * b

theorem column_mean : column_mean_stmt := by
  intro p a b
  change p 0*a + p 1*(-a) + p 2*b + p 3*(-b) = (p 0-p 1)*a + (p 2-p 3)*b
  ring

def zero_score_stmt : Prop :=
  ∀ p a, avg p (score p a) = 0

theorem zero_score : zero_score_stmt := by
  intro p a
  have h₁ := (row_identity (dx p) (dy p)).1
  have h₂ := (row_identity (dy p) (dx p)).1
  rw [swapped_cross (dx p) (dy p)] at h₂
  cases a with
  | safe => simp [score, avg, four]
  | right => exact (column_mean _ _ _).trans h₁
  | left => rw [score, column_mean p]; linarith
  | up => rw [score, column_mean p, second]; linarith
  | down => rw [score, column_mean p, second]; linarith

def risk_range_stmt : Prop :=
  ∀ a : Play, risky a = 0 ∨ risky a = 1

theorem risk_range : risk_range_stmt := by
  intro a
  cases a <;> simp [risky]

def column_range_stmt : Prop :=
  ∀ {x y : ℝ}, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
    ∀ i, -1 ≤ column x y i ∧ column x y i ≤ 1

theorem column_range : column_range_stmt := by
  intro x y hx hx' hy hy' i
  unfold column
  split_ifs <;> constructor <;> linarith

def score_range_stmt : Prop :=
  ∀ p a i, -risky a ≤ score p a i ∧ score p a i ≤ risky a

theorem score_range : score_range_stmt := by
  intro p a i
  obtain ⟨hl, hu⟩ := diagonal_bounds (dx p) (dy p)
  obtain ⟨gl, gu⟩ := diagonal_bounds (dy p) (dx p)
  obtain ⟨cl, cu⟩ := cross_bounds (dx p) (dy p)
  cases a with
  | safe => simp [score, risky]
  | right | left =>
    simp only [risky, score]
    apply column_range <;> linarith
  | up | down =>
    simp only [risky, score, second]
    apply column_range <;> linarith

def Small (d : ℝ) : Prop := 0 < d ∧ d ≤ 1/8
def bit (d : ℝ) (a : Play) := 1/4 - d/64 * risky a
def likelihood (d : ℝ) (p : Weights) (a : Play) (i : Fin 4) :=
  bit d a + d/2 * score p a i

def bit_interval_stmt : Prop :=
  ∀ {d : ℝ}, Small d → ∀ a, 1/8 ≤ bit d a ∧ bit d a ≤ 3/8

theorem bit_interval : bit_interval_stmt := by
  rintro d ⟨hd, hu⟩ a
  unfold bit
  rcases risk_range a with h|h <;> rw [h] <;> constructor <;> linarith

def bit_product_stmt : Prop :=
  ∀ {d : ℝ}, Small d → ∀ a, 0 < bit d a ∧ 0 < 1 - bit d a ∧
    1/16 ≤ bit d a * (1 - bit d a)

theorem bit_product : bit_product_stmt := by
  intro d hd a
  obtain ⟨hl, hu⟩ := bit_interval hd a
  have ht : (1:ℝ)/8 * (1/2) ≤ bit d a * (1-bit d a) :=
    mul_le_mul hl (by linarith) (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

def likelihood_interval_stmt : Prop :=
  ∀ {d : ℝ}, Small d → ∀ p a i, 1/8 ≤ likelihood d p a i ∧ likelihood d p a i ≤ 3/8

theorem likelihood_interval : likelihood_interval_stmt := by
  rintro d ⟨hd, hu⟩ p a i
  obtain ⟨hl, hh⟩ := score_range p a i
  have low := mul_le_mul_of_nonneg_left hl hd.le
  have high := mul_le_mul_of_nonneg_left hh hd.le
  unfold likelihood bit
  rcases risk_range a with h|h <;> rw [h] at low high ⊢ <;> constructor <;> linarith

def predictive_stmt : Prop :=
  ∀ {p : Weights}, Law p → ∀ d a, avg p (likelihood d p a) = bit d a

theorem predictive : predictive_stmt := by
  intro p hp d a
  calc
    _ = avg p (fun _ => bit d a) + d/2 * avg p (score p a) := by
      unfold likelihood avg four
      ring
    _ = _ := by rw [constant_mean hp, zero_score p a, mul_zero, add_zero]

def update (p l : Weights) (q : ℝ) : Weights := fun i => p i * l i / q
def upBit (d : ℝ) (a : Play) (p : Weights) :=
  update p (likelihood d p a) (bit d a)
def downBit (d : ℝ) (a : Play) (p : Weights) :=
  update p (fun i => 1 - likelihood d p a i) (1-bit d a)

def update_law_stmt : Prop :=
  ∀ {p l : Weights} {q : ℝ}, Law p → (∀ i, 0 ≤ l i) → 0 < q →
    avg p l = q → Law (update p l q)

theorem update_law : update_law_stmt := by
  intro p l q hp hl hq he
  constructor
  · intro i
    exact div_nonneg (mul_nonneg (hp.1 i) (hl i)) hq.le
  · calc
      _ = avg p l / q := by unfold avg four update; ring
      _ = 1 := by rw [he, div_self hq.ne']

def posterior_laws_stmt : Prop :=
  ∀ {p d}, Law p → Small d → ∀ a, Law (upBit d a p) ∧ Law (downBit d a p)

theorem posterior_laws : posterior_laws_stmt := by
  intro p d hp hd a
  obtain ⟨hq, hn, _⟩ := bit_product hd a
  constructor
  · exact update_law hp (fun i => by linarith [(likelihood_interval hd p a i).1])
      hq (predictive hp d a)
  · refine update_law hp ?_ hn ?_
    · intro i
      linarith [(likelihood_interval hd p a i).2]
    · calc
        _ = four p - avg p (likelihood d p a) := by unfold avg four; ring
        _ = _ := by rw [hp.2, predictive hp d a]

def mix (q x y : ℝ) := q*x + (1-q)*y

def reweight_stmt : Prop :=
  ∀ (p l u : Weights) {q : ℝ}, 0 < q →
    avg p (fun i => l i * u i) = q * avg (update p l q) u

theorem reweight : reweight_stmt := by
  intro p l u q hq
  unfold avg four update
  field_simp

def bayes_step_stmt : Prop :=
  ∀ {d : ℝ}, Small d → ∀ (p x y z : Weights) (a : Play),
    avg p (fun i => z i + mix (likelihood d p a i) (x i) (y i)) =
    avg p z + mix (bit d a) (avg (upBit d a p) x) (avg (downBit d a p) y)

theorem bayes_step : bayes_step_stmt := by
  intro d hd p x y z a
  obtain ⟨hq, hn, _⟩ := bit_product hd a
  calc
    _ = avg p z + (avg p (fun i => likelihood d p a i * x i) +
        avg p (fun i => (1 - likelihood d p a i) * y i)) := by
      unfold mix avg four
      ring
    _ = _ := by
      rw [reweight p (likelihood d p a) x hq, reweight p _ y hn]
      rfl

inductive Tree
  | leaf (value : ℝ)
  | fork (action : Play) (yes no : Tree)

abbrev Reward := Weights → Play → Weights

/-- For fixed hidden direction i, evaluate a sum along the observation path. -/
def alternative (d : ℝ) (r : Reward) (i : Fin 4) : Tree → Weights → ℝ
  | .leaf z, _ => z
  | .fork a u v, p =>
    r p a i + mix (likelihood d p a i)
      (alternative d r i u (upBit d a p)) (alternative d r i v (downBit d a p))

/-- Null history law. The running payoff is already averaged at each node. -/
def stationary (d : ℝ) (r : Weights → Play → ℝ) : Tree → Weights → ℝ
  | .leaf z, _ => z
  | .fork a u v, p =>
    r p a + mix (bit d a)
      (stationary d r u (upBit d a p)) (stationary d r v (downBit d a p))

def same_history_stmt : Prop :=
  ∀ {d : ℝ}, Small d → ∀ (r : Reward) (t : Tree) {p : Weights}, Law p →
    avg p (fun i => alternative d r i t p) =
    stationary d (fun w a => avg w (r w a)) t p

theorem same_history : same_history_stmt := by
  intro d hd r t
  induction t with
  | leaf z =>
    intro p hp
    exact constant_mean hp z
  | fork a u v hu hv =>
    intro p hp
    obtain ⟨hy, hn⟩ := posterior_laws hp hd a
    simp only [alternative, stationary]
    rw [bayes_step hd p (fun i => alternative d r i u (upBit d a p))
      (fun i => alternative d r i v (downBit d a p)) (r p a) a, hu hy, hv hn]

def mist (x : ℝ) : ℝ := (x-1/4)^2
def dispersion (p : Weights) := four (fun i => mist (p i))

def initial_value_stmt : Prop := dispersion start = 0

theorem initial_value : initial_value_stmt := by
  norm_num [initial_value_stmt, dispersion, four, mist, start]

def fair_residual_stmt : Prop :=
  ∀ (p : Weights), 1/4 - 2 * dispersion p ≤ avg p (retained p)

theorem fair_residual : fair_residual_stmt := by
  intro p
  have h (i : Fin 4) : retained p i / 8 - 2 * mist (p i) ≤ p i * retained p i := by
    have h₁ : 0 ≤ (p i)^2 * retained p i :=
      mul_nonneg (sq_nonneg _) (retained_bounds p i).1
    have h₂ := mul_nonneg (sq_nonneg (p i - 1/4))
      (sub_nonneg.mpr (retained_bounds p i).2)
    unfold mist
    linarith
  have ht := retained_total p
  unfold dispersion avg
  unfold four at ht ⊢
  linarith [h 0, h 1, h 2, h 3]

def surprise (p l q : ℝ) := p^2 * (l-q)^2 / (q*(1-q))

def posterior_difference_stmt : Prop :=
  ∀ (p l : ℝ) {q : ℝ}, 0 < q → 0 < 1-q →
    mix q (mist (p*l/q)) (mist (p*(1-l)/(1-q))) = mist p + surprise p l q

theorem posterior_difference : posterior_difference_stmt := by
  intro p l q hq hn
  unfold mix mist surprise
  field_simp
  ring

def exact_change_stmt : Prop :=
  ∀ {d : ℝ}, Small d → ∀ p a,
    mix (bit d a) (dispersion (upBit d a p)) (dispersion (downBit d a p)) =
      dispersion p + four (fun i => surprise (p i) (likelihood d p a i) (bit d a))

theorem exact_change : exact_change_stmt := by
  intro d hd p a
  obtain ⟨hq, hn, _⟩ := bit_product hd a
  have h (i : Fin 4) :
      mix (bit d a) (mist (upBit d a p i)) (mist (downBit d a p i)) =
      mist (p i) + surprise (p i) (likelihood d p a i) (bit d a) :=
    posterior_difference _ _ hq hn
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  unfold dispersion four
  unfold mix at h₀ h₁ h₂ h₃ ⊢
  linarith

def deviation_stmt : Prop :=
  ∀ (d : ℝ) p a i, (likelihood d p a i - bit d a)^2 ≤ d^2/4 * risky a

theorem deviation : deviation_stmt := by
  intro d p a i
  obtain ⟨hl, hu⟩ := score_range p a i
  have hs : (score p a i)^2 ≤ risky a := by
    rcases risk_range a with h|h <;> rw [h] at hl hu ⊢ <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  unfold likelihood
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg d)]

def surprise_bound_stmt : Prop :=
  ∀ {d p}, Small d → Law p → ∀ a i, surprise (p i) (likelihood d p a i) (bit d a) ≤
    4*d^2 * risky a * p i

theorem surprise_bound : surprise_bound_stmt := by
  intro d p hd hp a i
  have hq := (bit_product hd a).2.2
  have hb : 0 ≤ risky a := by rcases risk_range a with h|h <;> norm_num [h]
  have h₁ : (p i)^2 ≤ p i := by nlinarith [hp.1 i, coordinate_le_one hp i]
  have h₂ := mul_le_mul h₁ (deviation d p a i) (sq_nonneg _) (hp.1 i)
  have hs := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ 4*d^2 * risky a * p i from
      mul_nonneg (mul_nonneg (by positivity) hb) (hp.1 i))
  apply (div_le_iff₀ (show 0 < bit d a * (1-bit d a) by linarith)).2
  linarith

def dispersion_step_stmt : Prop :=
  ∀ {d p}, Small d → Law p → ∀ a, mix (bit d a)
    (dispersion (upBit d a p)) (dispersion (downBit d a p)) ≤
    dispersion p + 4*d^2 * risky a

theorem dispersion_step : dispersion_step_stmt := by
  intro d p hd hp a
  rw [exact_change hd p a]
  refine add_le_add le_rfl ?_
  refine (sum_order (surprise_bound hd hp a)).trans (le_of_eq ?_)
  calc
    _ = 4*d^2 * risky a * four p := by unfold four; ring
    _ = _ := by rw [hp.2, mul_one]

def gain (d : ℝ) : Reward := fun p a i =>
  likelihood d p (choose i) i - likelihood d p a i

def advantage (d : ℝ) (p : Weights) (a : Play) := avg p (gain d p a)

def oracle_mean_stmt : Prop :=
  ∀ {p : Weights}, Law p → ∀ d a,
    advantage d p a = d/2 * avg p (retained p) - d/64 + d/64 * risky a

theorem oracle_mean : oracle_mean_stmt := by
  intro p hp d a
  have h (i : Fin 4) :
      gain d p a i = (1/4 - d/64) + d/2 * retained p i - likelihood d p a i := by
    unfold gain
    obtain ⟨h₁, h₂⟩ := oracle_choice p i
    unfold likelihood bit
    rw [h₁, h₂, mul_one]
  calc
    _ = avg p (fun _ => 1/4-d/64) + d/2 * avg p (retained p) -
          avg p (likelihood d p a) := by
      simp only [advantage, avg, four, h]
      ring
    _ = _ := by
      rw [constant_mean hp, predictive hp d a]
      unfold bit
      ring

def local_gain_stmt : Prop :=
  ∀ {d p}, Small d → Law p → ∀ a, 7*d/64 ≤ advantage d p a + d * dispersion p

theorem local_gain : local_gain_stmt := by
  intro d p hd hp a
  rw [oracle_mean hp d a]
  have h := mul_le_mul_of_nonneg_left (fair_residual p) hd.1.le
  rcases risk_range a with hr|hr <;> rw [hr] <;> linarith [hd.1]

/-- All leaves have zero terminal payoff and all paths have length n. -/
inductive Full : Tree → ℕ → Prop
  | stop : Full (.leaf 0) 0
  | step (a : Play) {u v : Tree} {n : ℕ} :
      Full u n → Full v n → Full (.fork a u v) (n+1)

def steps (d : ℝ) := stationary d (fun _ a => risky a)
def profit (d : ℝ) := stationary d (advantage d)

def mix_order_stmt : Prop :=
  ∀ {q x y a b : ℝ}, 0 ≤ q → 0 ≤ 1-q → x ≤ a → y ≤ b → mix q x y ≤ mix q a b

theorem mix_order : mix_order_stmt := by
  intro q x y a b hq hn hx hy
  exact add_le_add (mul_le_mul_of_nonneg_left hx hq) (mul_le_mul_of_nonneg_left hy hn)

def steps_nonnegative_stmt : Prop :=
  ∀ {d t n}, Small d → Full t n → ∀ p, 0 ≤ steps d t p

theorem steps_nonnegative : steps_nonnegative_stmt := by
  intro d t n hd ht
  induction ht with
  | stop => intro p; exact le_rfl
  | @step a u v n _ _ hu hv =>
    intro p
    obtain ⟨hq, hn, _⟩ := bit_product hd a
    have hr : 0 ≤ risky a := by rcases risk_range a with h|h <;> norm_num [h]
    exact add_nonneg hr (add_nonneg (mul_nonneg hq.le (hu (upBit d a p)))
      (mul_nonneg hn.le (hv (downBit d a p))))

def continuation_stmt : Prop :=
  ∀ {d : ℝ}, Small d → ∀ (a : Play) (x y z s b c : ℝ),
    s ≤ x + z*b → s ≤ y + z*c → s ≤ mix (bit d a) x y + z * mix (bit d a) b c

theorem continuation : continuation_stmt := by
  intro d hd a x y z s b c hx hy
  obtain ⟨hq, hn, _⟩ := bit_product hd a
  have h := mix_order hq.le hn.le hx hy
  unfold mix at h ⊢
  linarith

def combine_values_stmt : Prop :=
  ∀ {d : ℝ}, Small d → ∀ (a : Play) (x y b c g h z w s : ℝ),
    s ≤ x + z*b + w*g → s ≤ y + z*c + w*h →
    s ≤ mix (bit d a) x y + z * mix (bit d a) b c + w * mix (bit d a) g h

theorem combine_values : combine_values_stmt := by
  intro d hd a x y b c g h z w s hx hy
  have ht := continuation hd a _ _ _ _ _ _ hx hy
  unfold mix at ht ⊢
  linarith

def accounts_stmt : Prop :=
  ∀ {d t n}, Small d → Full t n → ∀ {p}, Law p →
    7*d*n/64 ≤ profit d t p + d*n*dispersion p + 4*d^3*n*steps d t p

theorem accounts : accounts_stmt := by
  intro d t n hd ht
  induction ht with
  | stop =>
    intro p _
    norm_num [profit, steps, stationary]
  | @step a u v n ht₁ ht₂ hu hv =>
    intro p hp
    obtain ⟨hy, hn⟩ := posterior_laws hp hd a
    have hf := combine_values hd a _ _ _ _ _ _ _ _ _ (hu hy) (hv hn)
    have hg := local_gain hd hp a
    have h₀ := hd.1
    have hw := mul_le_mul_of_nonneg_left (dispersion_step hd hp a)
      (show 0 ≤ d * (n:ℝ) by positivity)
    have hpos := mul_nonneg (show 0 ≤ 4*d^3 by positivity)
      (steps_nonnegative hd (Full.step a ht₁ ht₂) p)
    rw [Nat.cast_succ]
    change _ ≤ (advantage d p a +
      mix (bit d a) (profit d u (upBit d a p)) (profit d v (downBit d a p))) +
      d*((n:ℝ)+1)*dispersion p + 4*d^3*((n:ℝ)+1)*
      (risky a + mix (bit d a) (steps d u (upBit d a p)) (steps d v (downBit d a p)))
    change 0 ≤ 4*d^3*(risky a +
      mix (bit d a) (steps d u (upBit d a p)) (steps d v (downBit d a p))) at hpos
    linarith only [hf, hg, hw, hpos]

def hidden_profit (d : ℝ) (t : Tree) :=
  avg start (fun i => alternative d (gain d) i t start)

def fresh_block_stmt : Prop :=
  ∀ {d t n}, Small d → Full t n →
    7*d*n/64 ≤ hidden_profit d t + 4*d^3*n*steps d t start

theorem fresh_block : fresh_block_stmt := by
  intro d t n hd ht
  have h := accounts hd ht initial_law
  rw [show dispersion start = 0 from initial_value, mul_zero, add_zero] at h
  unfold hidden_profit
  rw [same_history hd (gain d) t initial_law]
  exact h

def visible_count_stmt : Prop :=
  ∀ {d}, Small d → ∀ t {p}, Law p →
    avg p (fun i => alternative d (fun _ a _ => risky a) i t p) = steps d t p

theorem visible_count : visible_count_stmt := by
  intro d hd t p hp
  rw [same_history hd (fun _ a _ => risky a) t hp]
  induction t generalizing p with
  | leaf z => rfl
  | fork a u v hu hv =>
    obtain ⟨hy, hn⟩ := posterior_laws hp hd a
    rw [stationary, constant_mean hp, hu hy, hv hn]
    rfl

def safeTree : ℕ → Tree
  | 0 => .leaf 0
  | n+1 => .fork .safe (safeTree n) (safeTree n)

def safe_length_stmt : Prop := ∀ n, Full (safeTree n) n

theorem safe_length : safe_length_stmt := by
  intro n
  induction n with
  | zero => exact Full.stop
  | succ n ih => exact Full.step .safe ih ih

def safe_count_stmt : Prop :=
  ∀ d n p, steps d (safeTree n) p = 0

theorem safe_count : safe_count_stmt := by
  intro d n
  unfold steps
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    rw [safeTree, stationary, ih, ih]
    simp [mix, risky]

def safe_lower_stmt : Prop :=
  ∀ {d}, Small d → ∀ n : ℕ, 7*d*(n:ℝ)/64 ≤ hidden_profit d (safeTree n)

theorem safe_lower : safe_lower_stmt := by
  intro d hd n
  have h := fresh_block hd (safe_length n)
  rw [safe_count d n, mul_zero, add_zero] at h
  exact h

def long_block_stmt : Prop :=
  ∀ {t n d T S}, Small d → Full t n → 0 < (S : ℝ) → (n:ℝ)*S ≤ 2*T →
    (7*d*S/64)*(n:ℝ) ≤ S*hidden_profit d t + 8*d^3*T*steps d t start

theorem long_block : long_block_stmt := by
  intro t n d T S hd ht hs hl
  have h₀ := hd.1
  have h₁ := mul_le_mul_of_nonneg_left (fresh_block hd ht) hs.le
  have h₂ := mul_le_mul_of_nonneg_right hl
    (mul_nonneg (show 0 ≤ 4*d^3 by positivity) (steps_nonnegative hd ht start))
  linarith

def stationary_budget_stmt : Prop :=
  ∀ {d T S R c : ℝ}, Small d → 0 ≤ T → 0 < S → d/64*c ≤ R →
    d*R ≤ S/16384 → 8*d^3*T*c ≤ d*T*S/32

theorem stationary_budget : stationary_budget_stmt := by
  intro d T S R c hd ht _ hc hr
  have h₁ := mul_le_mul_of_nonneg_left hc hd.1.le
  have h₂ : d^2*c ≤ S/256 := by linarith
  linarith [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hd.1.le ht)]

/-- The finite weights can index both blocks and possible incoming histories. -/
def block_bound_stmt : Prop :=
  ∀ {k : ℕ} {d T S R : ℝ} (w : Fin k → ℝ) (t : Fin k → Tree) (n : Fin k → ℕ),
    Small d → 0 ≤ T → 0 < S → (∀ j, 0 ≤ w j) →
    (∀ j, Full (t j) (n j)) → (∀ j, (n j:ℝ)*S ≤ 2*T) →
    (∑ j, w j * (n j:ℝ)) = T →
    d/64 * (∑ j, w j * steps d (t j) start) ≤ R →
    d*R ≤ S/16384 → 5*d*T/64 ≤ ∑ j, w j * hidden_profit d (t j)

theorem block_bound : block_bound_stmt := by
  intro k d T S R w t n hd ht hs hw hf hl hn hc hr
  have h : (∑ j, 7*d*S/64 * (w j * (n j:ℝ))) ≤
      ∑ j, (S * (w j * hidden_profit d (t j)) +
        8*d^3*T * (w j * steps d (t j) start)) := by
    apply sum_le_sum
    intro j _
    have hx := mul_le_mul_of_nonneg_left (long_block hd (hf j) hs (hl j)) (hw j)
    linarith
  rw [← mul_sum, hn, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  have ha := stationary_budget hd ht hs hc hr
  apply le_of_mul_le_mul_left _ hs
  linarith

/-! ## Prediction on changing menus -/

def weighted_row_stmt : Prop :=
  ∀ {k : ℕ} (q K Y : Fin k → ℝ) (H r : ℝ),
    (∀ j, 0 ≤ q j) → (∀ j, (Y j)^2 ≤ H^2) → (∑ j, q j * (K j)^2) = r →
    (∑ j, q j * (K j * Y j)^2) ≤ H^2 * r

theorem weighted_row : weighted_row_stmt := by
  intro k q K Y H r hq hy h
  rw [← h, mul_sum]
  apply sum_le_sum
  intro j _
  have hx := mul_le_mul_of_nonneg_left (hy j) (mul_nonneg (hq j) (sq_nonneg (K j)))
  linarith

/-- On a support indexed by labels, K is the matrix of inverse moment
inner products. The row identity uses K diag(q) K = K. -/
def finite_variance_stmt : Prop :=
  ∀ {k : ℕ} (p q Y : Fin k → ℝ) (K : Fin k → Fin k → ℝ) (H d : ℝ),
    (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, p i ≤ 2*q i) →
    (∀ i, (Y i)^2 ≤ H^2) → (∀ i, (∑ j, q j * (K i j)^2) = K i i) →
    (∑ i, q i * K i i) ≤ d →
    (∑ i, p i * (∑ j, q j * (K i j * Y j)^2)) ≤ 2*d*H^2

theorem finite_variance : finite_variance_stmt := by
  intro k p q Y K H d hp hq hm hy hr ht
  calc
    _ ≤ ∑ i, (2*H^2) * (q i * K i i) := by
      apply sum_le_sum
      intro i _
      have hn : 0 ≤ K i i := by
        rw [← hr i]
        exact sum_nonneg (fun j _ => mul_nonneg (hq j) (sq_nonneg _))
      have h₁ := mul_le_mul_of_nonneg_left (weighted_row q (K i) Y H _ hq hy (hr i)) (hp i)
      have h₂ := mul_le_mul_of_nonneg_right (hm i) (mul_nonneg (sq_nonneg H) hn)
      linarith
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left ht (sq_nonneg H)]

def unbiased_stmt : Prop :=
  ∀ {k r : ℕ} (q : Fin k → ℝ) (K : Fin k → Fin k → ℝ)
    (v : Fin k → Fin r → ℝ) (θ : Fin r → ℝ),
    (∀ i b, (∑ j, q j * K i j * v j b) = v i b) →
    ∀ i, (∑ j, q j * K i j * (∑ b, v j b * θ b)) = ∑ b, v i b * θ b

theorem unbiased : unbiased_stmt := by
  intro k r q K v θ h i
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_mul, h]

def trace_identity_stmt : Prop :=
  ∀ {k r : ℕ} (q : Fin k → ℝ) (u v : Fin k → Fin r → ℝ),
    (∀ b, (∑ j, q j * (u j b * v j b)) = 1) →
    (∑ j, q j * (∑ b, u j b * v j b)) = (r:ℝ)

theorem trace_identity : trace_identity_stmt := by
  intro k r q u v h
  simp only [mul_sum]
  rw [sum_comm]
  simp [h]

def clipping_stmt : Prop :=
  ∀ {k : ℕ} (q K u v : Fin k → ℝ) (e b : ℝ), 0 ≤ b →
    (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 → (∀ j, |K j| ≤ b) →
    (∀ j, |u j - v j| ≤ e) →
    |(∑ j, q j * K j * u j) - (∑ j, q j * K j * v j)| ≤ b*e

theorem clipping : clipping_stmt := by
  intro k q K u v e b hb hq ht hk hv
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |q j * K j * u j - q j * K j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, q j * (b*e) := by
      apply sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hq j), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hk j) (hv j) (abs_nonneg _) hb) (hq j)
    _ = b*e := by rw [← sum_mul, ht, one_mul]

def exp_quadratic_stmt : Prop :=
  ∀ {z : ℝ}, |z| ≤ 1 → Real.exp z ≤ 1 + z + z^2

theorem exp_quadratic : exp_quadratic_stmt := by
  intro z hz
  have h := (abs_le.mp (Real.exp_bound hz (n := 2) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial, sq_abs] at h
  linarith [sq_nonneg z]

def normalizer {k : ℕ} (p v : Fin k → ℝ) (e : ℝ) :=
  ∑ i, p i * Real.exp (e*v i)

def meanScore {k : ℕ} (p v : Fin k → ℝ) := ∑ i, p i * v i
def meanSquare {k : ℕ} (p v : Fin k → ℝ) := ∑ i, p i * (v i)^2

def norm_bound_stmt : Prop :=
  ∀ {k : ℕ} (p v : Fin k → ℝ) (e : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, |e*v i| ≤ 1) →
    normalizer p v e ≤ 1 + e*meanScore p v + e^2*meanSquare p v

theorem norm_bound : norm_bound_stmt := by
  intro k p v e hp ht h
  calc
    _ ≤ ∑ i, (p i + e * (p i * v i) + e^2 * (p i * (v i)^2)) := by
      apply sum_le_sum
      intro i _
      linarith [mul_le_mul_of_nonneg_left (exp_quadratic (h i)) (hp i)]
    _ = _ := by
      unfold meanScore meanSquare
      rw [sum_add_distrib, sum_add_distrib, ht, ← mul_sum, ← mul_sum]

def log_bound_stmt : Prop :=
  ∀ {k : ℕ} (p v : Fin k → ℝ) (e : ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, |e*v i| ≤ 1) →
    0 < normalizer p v e ∧ Real.log (normalizer p v e) ≤
      e * meanScore p v + e^2 * meanSquare p v

theorem log_bound : log_bound_stmt := by
  intro k p v e hp ht h
  have hz : 0 < normalizer p v e := by
    have ht₁ : 0 < ∑ i, p i := by rw [ht]; norm_num
    obtain ⟨j, hpos⟩ : ∃ j, 0 < p j := by
      by_contra hn
      exact ht₁.not_ge (sum_nonpos (fun i _ => le_of_not_gt (fun h => hn ⟨i,h⟩)))
    exact sum_pos' (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le)
      ⟨j, mem_univ _, mul_pos hpos (Real.exp_pos _)⟩
  exact ⟨hz, by linarith [Real.log_le_sub_one_of_pos hz, norm_bound p v e hp ht h]⟩

def nextWeight {k : ℕ} (p v : Fin k → ℝ) (e : ℝ) (i : Fin k) :=
  p i * Real.exp (e*v i) / normalizer p v e

def log_step_stmt : Prop :=
  ∀ {k : ℕ} (p v : Fin k → ℝ) (i : Fin k) (e c w : ℝ),
    (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 → (∀ j, |e*v j| ≤ 1) →
    0 < p i → 0 < c → c * nextWeight p v e i ≤ w →
    e*(v i - meanScore p v) ≤ Real.log w - Real.log (p i) -
      Real.log c + e^2 * meanSquare p v

theorem log_step : log_step_stmt := by
  intro k p v i e c w hp ht hv hi hc hw
  obtain ⟨hz, hl⟩ := log_bound p v e hp ht hv
  have hn := mul_pos hi (Real.exp_pos (e*v i))
  have hr := div_pos hn hz
  have h := Real.log_le_log (mul_pos hc hr) hw
  rw [Real.log_mul hc.ne' hr.ne', Real.log_div hn.ne' hz.ne',
      Real.log_mul hi.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith

def share (s u : ℝ) {k : ℕ} (i j : Fin k) := if i=j then 1-s else s*u

def share_transfer_stmt : Prop :=
  ∀ {k : ℕ} (p : Fin k → ℝ) (i j : Fin k) {s u : ℝ},
    0 ≤ p i → p i ≤ 1 → 0 ≤ p j →
    0 < s → s < 1 → 0 < u →
    0 < share s u i j ∧ share s u i j * p i ≤ (1-s) * p j + s*u

theorem share_transfer : share_transfer_stmt := by
  intro k p i j s u hi hb hj hs hs' hu
  have hn := sub_pos.mpr hs'
  have hg := mul_pos hs hu
  unfold share
  split
  · rename_i he
    subst j
    exact ⟨hn, by linarith⟩
  · exact ⟨hg, by linarith [mul_le_mul_of_nonneg_left hb hg.le, mul_nonneg hn.le hj]⟩

def update_interval_stmt : Prop :=
  ∀ {k : ℕ} (p v : Fin k → ℝ) (i : Fin k) (e : ℝ), (∀ j, 0 ≤ p j) →
    0 < normalizer p v e → 0 ≤ nextWeight p v e i ∧ nextWeight p v e i ≤ 1

theorem update_interval : update_interval_stmt := by
  intro k p v i e hp hz
  have hn (j) := mul_nonneg (hp j) (Real.exp_pos (e*v j)).le
  refine ⟨div_nonneg (hn i) hz.le, (div_le_iff₀ hz).2 ?_⟩
  rw [one_mul]
  exact single_le_sum (f := fun j => p j * Real.exp (e*v j)) (fun j _ => hn j) (mem_univ i)

def tracking_step_stmt : Prop :=
  ∀ {k : ℕ} (p v : Fin k → ℝ) (i j : Fin k) (e s u : ℝ),
    (∀ l, 0 ≤ p l) → (∑ l, p l) = 1 → (∀ l, |e*v l| ≤ 1) →
    0 < p i → 0 < s → s < 1 → 0 < u →
    e*(v i - meanScore p v) ≤
      Real.log ((1-s)*nextWeight p v e j + s*u) - Real.log (p i) -
      Real.log (share s u i j) + e^2 * meanSquare p v

theorem tracking_step : tracking_step_stmt := by
  intro k p v i j e s u hp ht hv hi hs hs' hu
  have hz := (log_bound p v e hp ht hv).1
  obtain ⟨ha,hb⟩ := update_interval p v i e hp hz
  have h₁ := (update_interval p v j e hp hz).1
  obtain ⟨hc,hh⟩ := share_transfer (nextWeight p v e) i j ha hb h₁ hs hs' hu
  exact log_step p v i e _ _ hp ht hv hi hc hh

def telescope_stmt : Prop :=
  ∀ (f : ℕ → ℝ) (T : ℕ), (∑ t ∈ range T, (f (t+1) - f t)) = f T - f 0

theorem telescope : telescope_stmt := by
  intro f T
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, ih]; ring

def tracking_stmt : Prop :=
  ∀ {k : ℕ} (T : ℕ) (p v : ℕ → Fin k → ℝ) (i : ℕ → Fin k) (e s u : ℝ),
    0 < s → s < 1 → 0 < u →
    (∀ t < T, ∀ j, 0 ≤ p t j) → (∀ t < T, (∑ j, p t j) = 1) →
    (∀ t < T, ∀ j, |e*v t j| ≤ 1) → (∀ t < T, 0 < p t (i t)) →
    (∀ t < T, ∀ j, p (t+1) j = (1-s)*nextWeight (p t) (v t) e j + s*u) →
    e * (∑ t ∈ range T, (v t (i t) - meanScore (p t) (v t))) ≤
      Real.log (p T (i T)) - Real.log (p 0 (i 0)) -
      (∑ t ∈ range T, Real.log (share s u (i t) (i (t+1)))) +
      e^2 * ∑ t ∈ range T, meanSquare (p t) (v t)

theorem tracking : tracking_stmt := by
  intro k T p v i e s u hs hs' hu hp ht hv hi hh
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ range T, ((Real.log (p (t+1) (i (t+1))) - Real.log (p t (i t))) -
        Real.log (share s u (i t) (i (t+1))) + e^2 * meanSquare (p t) (v t)) := by
      apply sum_le_sum
      intro t h
      have hl := mem_range.mp h
      rw [hh t hl]
      exact tracking_step (p t) (v t) (i t) (i (t+1)) e s u
        (hp t hl) (ht t hl) (hv t hl) (hi t hl) hs hs' hu
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum,
        telescope (fun t => Real.log (p t (i t))) T]

def keep_label_stmt : Prop :=
  ∀ {s : ℝ}, 0 < s → s ≤ 1/2 → -Real.log (1-s) ≤ 2*s

theorem keep_label : keep_label_stmt := by
  intro s hs hu
  have h : 0 < 1-s := by linarith
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at ht
  have hh : (1-s)⁻¹ ≤ 1 + 2*s := by
    rw [← one_div]
    apply (div_le_iff₀ h).2
    nlinarith [mul_nonneg hs.le (show 0 ≤ 1-2*s by linarith)]
  linarith

def path_penalty_stmt : Prop :=
  ∀ {k : ℕ} (T : ℕ) (i : ℕ → Fin k) {s u : ℝ}, 0 < s → s ≤ 1/2 →
    -(∑ t ∈ range T, Real.log (share s u (i t) (i (t+1)))) ≤
    2*s*T + (∑ t ∈ range T, if i t = i (t+1) then (0:ℝ) else 1) * (-Real.log (s*u))

theorem path_penalty : path_penalty_stmt := by
  intro k T i s u hs hu
  rw [← sum_neg_distrib]
  calc
    _ ≤ ∑ t ∈ range T, (2*s +
        (if i t = i (t+1) then (0:ℝ) else 1)*(-Real.log (s*u))) := by
      apply sum_le_sum
      intro t _
      unfold share
      split
      · simpa using keep_label hs hu
      · linarith
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]; ring

def same_label_stmt : Prop :=
  ∀ x y u v b : ℝ, x - u ≤ b → v - y ≤ b → u ≤ v → x - y ≤ 2*b

theorem same_label : same_label_stmt := by
  intro x y u v b hx hy ho
  linarith

/-- Individual menus can change arbitrarily. On each round, x and y are the
true rewards of an optimal action and a label's recommendation, while u and v
are the corresponding scores under this label. -/
def block_error_stmt : Prop :=
  ∀ {n : ℕ} (x y u v : Fin n → ℝ) (a b : ℝ),
    (∀ t, x t - u t ≤ a+b) → (∀ t, v t - y t ≤ a+b) →
    (∀ t, u t ≤ v t) → (∑ t, (x t - y t)) ≤ 2*(n:ℝ)*(a+b)

theorem block_error : block_error_stmt := by
  intro n x y u v a b hx hy ho
  calc
    _ ≤ ∑ _t : Fin n, 2*(a+b) := sum_le_sum
      (fun t _ => same_label _ _ _ _ _ (hx t) (hy t) (ho t))
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

def across_blocks_stmt : Prop :=
  ∀ {k : ℕ} (n v loss : Fin k → ℝ) (a h T P : ℝ), 0 ≤ h →
    (∀ j, n j ≤ h) → (∀ j, 0 ≤ v j) →
    (∑ j, n j) = T → (∑ j, v j) ≤ P →
    (∀ j, loss j ≤ 2*n j*(a+v j)) → (∑ j, loss j) ≤ 2*T*a + 2*h*P

theorem across_blocks : across_blocks_stmt := by
  intro k n v loss a h T P hh hn hv ht hp hl
  calc
    _ ≤ ∑ j, (2*a*n j + 2*h*v j) := by
      apply sum_le_sum
      intro j _
      linarith [hl j, mul_le_mul_of_nonneg_right (hn j) (hv j)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ht]
      linarith [mul_le_mul_of_nonneg_left hp hh]

/-- z represents the square root of P/B. Rounding the positive block
count up from zB/d costs at most one extra stationary term. -/
def rounded_blocks_stmt : Prop :=
  ∀ {d m P B T z : ℝ}, 0 < d → 0 < m → 0 ≤ T → 0 < B → 0 ≤ z →
    B*z^2 = P → z*B ≤ d*m → d*m ≤ z*B + d → d^2*T ≤ B^2 →
    B + d^2*T*m/B + T*P/m ≤ 2*B + 2*d*T*z

theorem rounded_blocks : rounded_blocks_stmt := by
  intro d m P B T z hd hm ht hb hz he hl hu hs
  have h₁ : d^2*T*m/B ≤ d*T*z + B := by
    apply (div_le_iff₀ hb).2
    linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg hd.le ht)]
  have h₂ : T*P/m ≤ d*T*z := by
    apply (div_le_iff₀ hm).2
    rw [← he]
    linarith [mul_le_mul_of_nonneg_left hl (mul_nonneg ht hz)]
  linarith

def known_budget_stmt : Prop :=
  ∀ {d m P B T z : ℝ}, 0 < d → 0 < m → 0 ≤ T → 0 < B → 0 ≤ z →
    B*z^2 = P → z*B ≤ d*m → d*m ≤ z*B + d → d^2*T ≤ B^2 →
    d^2*P*T^2 ≤ B^3 → B + d^2*T*m/B + T*P/m ≤ 4*B

theorem known_budget : known_budget_stmt := by
  intro d m P B T z hd hm ht hb hz he hl hu hs h
  have hc : (d*T*z)^2 ≤ B^2 := by
    apply le_of_mul_le_mul_left _ hb
    rw [← he] at h
    linarith
  have hbnd : d*T*z ≤ B := by nlinarith [sq_nonneg (d*T*z-B)]
  linarith [rounded_blocks hd hm ht hb hz he hl hu hs]

/-! ## Fourth-power horizons in three dimensions -/

def sizeAt (b m : ℝ) := 1/(16384*b*m)

def unit_variation_stmt : Prop :=
  ∀ {b m : ℝ}, 1 ≤ b → 1 ≤ m →
    Small (sizeAt b m) ∧ 2*sizeAt b m*m ≤ 1 ∧
    sizeAt b m*(b*m^2) = m/16384

theorem unit_variation : unit_variation_stmt := by
  intro b m hb hm
  have hb' : 0 < b := by linarith
  have hm' : 0 < m := by linarith
  unfold Small sizeAt
  refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul hb hm zero_le_one hb'.le]
  · field_simp
    linarith
  · field_simp

/-- With m balanced blocks of length m³ and a stationary guarantee b m²,
the dynamical comparison costs order m³/b on variation at most one. -/
def fourth_power_stmt : Prop :=
  ∀ {k : ℕ} (b m : ℝ) (w : Fin k → ℝ) (t : Fin k → Tree) (n : Fin k → ℕ),
    1 ≤ b → 1 ≤ m → (∀ j, 0 ≤ w j) → (∀ j, Full (t j) (n j)) →
    (∀ j, (n j:ℝ) = m^3) → (∑ j, w j * (n j:ℝ)) = m^4 →
    sizeAt b m/64 * (∑ j, w j * steps (sizeAt b m) (t j) start) ≤ b*m^2 →
    5*m^3/(1048576*b) ≤ ∑ j, w j * hidden_profit (sizeAt b m) (t j)

theorem fourth_power : fourth_power_stmt := by
  intro k b m w t n hb hm hw hf hl hn hc
  have hb' : 0 < b := by linarith
  have hm' : 0 < m := by linarith
  obtain ⟨hd,_,he⟩ := unit_variation hb hm
  have hr (j : Fin k) : (n j:ℝ)*m ≤ 2*m^4 := by
    rw [hl j]
    linarith [show 0 ≤ m^4 by positivity]
  have ha := block_bound w t n hd (by positivity : 0 ≤ m^4) hm' hw hf hr hn hc he.le
  calc
    _ = 5 * sizeAt b m * m^4/64 := by unfold sizeAt; field_simp; ring
    _ ≤ _ := ha

end

end MovingMenus

-- Public statement comparisons and dependency reports.
example : MovingMenus.initial_law_stmt := MovingMenus.initial_law
#print axioms MovingMenus.initial_law
example : MovingMenus.coordinate_le_one_stmt := MovingMenus.coordinate_le_one
#print axioms MovingMenus.coordinate_le_one
example : MovingMenus.sum_order_stmt := MovingMenus.sum_order
#print axioms MovingMenus.sum_order
example : MovingMenus.constant_mean_stmt := MovingMenus.constant_mean
#print axioms MovingMenus.constant_mean
example : MovingMenus.diagonal_bounds_stmt := MovingMenus.diagonal_bounds
#print axioms MovingMenus.diagonal_bounds
example : MovingMenus.swapped_cross_stmt := MovingMenus.swapped_cross
#print axioms MovingMenus.swapped_cross
example : MovingMenus.row_identity_stmt := MovingMenus.row_identity
#print axioms MovingMenus.row_identity
example : MovingMenus.projection_trace_stmt := MovingMenus.projection_trace
#print axioms MovingMenus.projection_trace
example : MovingMenus.cross_bounds_stmt := MovingMenus.cross_bounds
#print axioms MovingMenus.cross_bounds
example : MovingMenus.retained_bounds_stmt := MovingMenus.retained_bounds
#print axioms MovingMenus.retained_bounds
example : MovingMenus.retained_total_stmt := MovingMenus.retained_total
#print axioms MovingMenus.retained_total
example : MovingMenus.oracle_choice_stmt := MovingMenus.oracle_choice
#print axioms MovingMenus.oracle_choice
example : MovingMenus.column_mean_stmt := MovingMenus.column_mean
#print axioms MovingMenus.column_mean
example : MovingMenus.zero_score_stmt := MovingMenus.zero_score
#print axioms MovingMenus.zero_score
example : MovingMenus.risk_range_stmt := MovingMenus.risk_range
#print axioms MovingMenus.risk_range
example : MovingMenus.column_range_stmt := MovingMenus.column_range
#print axioms MovingMenus.column_range
example : MovingMenus.score_range_stmt := MovingMenus.score_range
#print axioms MovingMenus.score_range
example : MovingMenus.bit_interval_stmt := MovingMenus.bit_interval
#print axioms MovingMenus.bit_interval
example : MovingMenus.bit_product_stmt := MovingMenus.bit_product
#print axioms MovingMenus.bit_product
example : MovingMenus.likelihood_interval_stmt := MovingMenus.likelihood_interval
#print axioms MovingMenus.likelihood_interval
example : MovingMenus.predictive_stmt := MovingMenus.predictive
#print axioms MovingMenus.predictive
example : MovingMenus.update_law_stmt := MovingMenus.update_law
#print axioms MovingMenus.update_law
example : MovingMenus.posterior_laws_stmt := MovingMenus.posterior_laws
#print axioms MovingMenus.posterior_laws
example : MovingMenus.reweight_stmt := MovingMenus.reweight
#print axioms MovingMenus.reweight
example : MovingMenus.bayes_step_stmt := MovingMenus.bayes_step
#print axioms MovingMenus.bayes_step
example : MovingMenus.same_history_stmt := MovingMenus.same_history
#print axioms MovingMenus.same_history
example : MovingMenus.initial_value_stmt := MovingMenus.initial_value
#print axioms MovingMenus.initial_value
example : MovingMenus.fair_residual_stmt := MovingMenus.fair_residual
#print axioms MovingMenus.fair_residual
example : MovingMenus.posterior_difference_stmt := MovingMenus.posterior_difference
#print axioms MovingMenus.posterior_difference
example : MovingMenus.exact_change_stmt := MovingMenus.exact_change
#print axioms MovingMenus.exact_change
example : MovingMenus.deviation_stmt := MovingMenus.deviation
#print axioms MovingMenus.deviation
example : MovingMenus.surprise_bound_stmt := MovingMenus.surprise_bound
#print axioms MovingMenus.surprise_bound
example : MovingMenus.dispersion_step_stmt := MovingMenus.dispersion_step
#print axioms MovingMenus.dispersion_step
example : MovingMenus.oracle_mean_stmt := MovingMenus.oracle_mean
#print axioms MovingMenus.oracle_mean
example : MovingMenus.local_gain_stmt := MovingMenus.local_gain
#print axioms MovingMenus.local_gain
example : MovingMenus.mix_order_stmt := MovingMenus.mix_order
#print axioms MovingMenus.mix_order
example : MovingMenus.steps_nonnegative_stmt := MovingMenus.steps_nonnegative
#print axioms MovingMenus.steps_nonnegative
example : MovingMenus.continuation_stmt := MovingMenus.continuation
#print axioms MovingMenus.continuation
example : MovingMenus.combine_values_stmt := MovingMenus.combine_values
#print axioms MovingMenus.combine_values
example : MovingMenus.accounts_stmt := MovingMenus.accounts
#print axioms MovingMenus.accounts
example : MovingMenus.fresh_block_stmt := MovingMenus.fresh_block
#print axioms MovingMenus.fresh_block
example : MovingMenus.visible_count_stmt := MovingMenus.visible_count
#print axioms MovingMenus.visible_count
example : MovingMenus.safe_length_stmt := MovingMenus.safe_length
#print axioms MovingMenus.safe_length
example : MovingMenus.safe_count_stmt := MovingMenus.safe_count
#print axioms MovingMenus.safe_count
example : MovingMenus.safe_lower_stmt := MovingMenus.safe_lower
#print axioms MovingMenus.safe_lower
example : MovingMenus.long_block_stmt := MovingMenus.long_block
#print axioms MovingMenus.long_block
example : MovingMenus.stationary_budget_stmt := MovingMenus.stationary_budget
#print axioms MovingMenus.stationary_budget
example : MovingMenus.block_bound_stmt := MovingMenus.block_bound
#print axioms MovingMenus.block_bound
example : MovingMenus.weighted_row_stmt := MovingMenus.weighted_row
#print axioms MovingMenus.weighted_row
example : MovingMenus.finite_variance_stmt := MovingMenus.finite_variance
#print axioms MovingMenus.finite_variance
example : MovingMenus.unbiased_stmt := MovingMenus.unbiased
#print axioms MovingMenus.unbiased
example : MovingMenus.trace_identity_stmt := MovingMenus.trace_identity
#print axioms MovingMenus.trace_identity
example : MovingMenus.clipping_stmt := MovingMenus.clipping
#print axioms MovingMenus.clipping
example : MovingMenus.exp_quadratic_stmt := MovingMenus.exp_quadratic
#print axioms MovingMenus.exp_quadratic
example : MovingMenus.norm_bound_stmt := MovingMenus.norm_bound
#print axioms MovingMenus.norm_bound
example : MovingMenus.log_bound_stmt := MovingMenus.log_bound
#print axioms MovingMenus.log_bound
example : MovingMenus.log_step_stmt := MovingMenus.log_step
#print axioms MovingMenus.log_step
example : MovingMenus.share_transfer_stmt := MovingMenus.share_transfer
#print axioms MovingMenus.share_transfer
example : MovingMenus.update_interval_stmt := MovingMenus.update_interval
#print axioms MovingMenus.update_interval
example : MovingMenus.tracking_step_stmt := MovingMenus.tracking_step
#print axioms MovingMenus.tracking_step
example : MovingMenus.telescope_stmt := MovingMenus.telescope
#print axioms MovingMenus.telescope
example : MovingMenus.tracking_stmt := MovingMenus.tracking
#print axioms MovingMenus.tracking
example : MovingMenus.keep_label_stmt := MovingMenus.keep_label
#print axioms MovingMenus.keep_label
example : MovingMenus.path_penalty_stmt := MovingMenus.path_penalty
#print axioms MovingMenus.path_penalty
example : MovingMenus.same_label_stmt := MovingMenus.same_label
#print axioms MovingMenus.same_label
example : MovingMenus.block_error_stmt := MovingMenus.block_error
#print axioms MovingMenus.block_error
example : MovingMenus.across_blocks_stmt := MovingMenus.across_blocks
#print axioms MovingMenus.across_blocks
example : MovingMenus.rounded_blocks_stmt := MovingMenus.rounded_blocks
#print axioms MovingMenus.rounded_blocks
example : MovingMenus.known_budget_stmt := MovingMenus.known_budget
#print axioms MovingMenus.known_budget
example : MovingMenus.unit_variation_stmt := MovingMenus.unit_variation
#print axioms MovingMenus.unit_variation
example : MovingMenus.fourth_power_stmt := MovingMenus.fourth_power
#print axioms MovingMenus.fourth_power
